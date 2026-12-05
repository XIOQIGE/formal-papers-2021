module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron R. Wolfe, Jingkang Yang, Fangshuo
   Liao, Arindam Chowdhury, Chen Dun, Artun Bayer, Santiago Segarra, Anastasios Kyrillidis,
   "GIST: Distributed Training for Large-Scale Graph Convolutional Networks", ICML 2022 /
   arXiv:2102.10424 (updated 2022-03-14), https://arxiv.org/abs/2102.10424. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_10424.Defs

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Probability and Concentration Bounds for GIST

This module formalizes the probabilistic marginals, coordinate independence, initialization bounds,
and kernel/neuron-flip concentration inequalities for the joint `GIST` sampling measure
`gistMeasure` (ICML 2022 / `arXiv:2102.10424`).

## Main declarations

- **Coordinate marginals and mutual independence**:
  `measurePreserving_gistMeasure_theta`, `measurePreserving_gistMeasure_rademacher`,
  `measurePreserving_gistMeasure_maskSeq`, `gistMeasure_map_theta_coord`,
  `gistMeasure_map_rademacher_coord`, `gistMeasure_map_mask_coord`,
  `uniformMaskMeasure_real_singleton`, `measurePreserving_gistMeasure_theta_prod_mask`,
  `gistMeasure_map_theta_prod_mask_coord`, `iIndepFun_gistMeasure_theta`,
  `iIndepFun_gistMeasure_theta_mask`.
- **Initialization weight Frobenius and initial loss bounds**:
  `initThetaMeasure_initWeightFrobSq_gt_le`, `gistMeasure_initWeightFrobSq_gt_le`,
  `init_error_bound`.
- **Kernel Hoeffding concentration**:
  `integral_hSub_entry_eq_hInf`, `gistMeasure_real_abs_hSub_sub_hInf_gt_le`.
- **Gaussian slab anti-concentration, Chernoff flip bounds, and `KernelGoodEvent`**:
  `stdGaussian_real_abs_inner_le_mul_norm_le`, `gistMeasure_real_global_flip_gt_le`,
  `gistMeasure_real_sub_flip_gt_le`, `gistMeasure_kernelGoodEvent_compl_le`.

## Source correspondence

Corresponds to `example_paper.tex` (ICML 2022 / `arXiv:2102.10424`, updated 2022-03-14):
- Appendix C.1 (`example_paper.tex:1098-1115`): coordinate marginals and independence under
  `gistMeasure`.
- Appendix C.4 & C.6 (`example_paper.tex:1223-1229, 1423-1437`): Hoeffding concentration of
  `hSub` around `hInf`, Gaussian slab anti-concentration, multiplicative Chernoff bounds on global
  and subnetwork flip neuron counts, and the union bound on `(KernelGoodEvent)ᶜ`.
- Appendix C.5 (`example_paper.tex:1279-1284`): Chebyshev tail bound on `initWeightFrobSq`.
- Appendix C.5 & C.6, Lemma 6 (`example_paper.tex:1384-1390, 1639-1658`):
  `init_error_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_10424

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace NNReal ENNReal

/-! ### 1. Marginals and Coordinate Independence under `gistMeasure` -/

section MarginalsAndIndependence

private lemma integral_comp_measurePreserving {α β G : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure α}
    {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν) {g : β → G}
    (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have hg' : AEStronglyMeasurable g (μ.map f) := by rwa [hf.map_eq]
  rw [← integral_map hf.measurable.aemeasurable hg', hf.map_eq]

private lemma iIndepFun_of_measurePreserving {Ω Ω' ι : Type*} [Finite ι]
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] {g : Ω → Ω'} (hg : MeasurePreserving g μ ν)
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {X : ∀ i, Ω' → β i}
    (hX : ∀ i, AEMeasurable (X i) ν) (h_indep : iIndepFun X ν) :
    iIndepFun (fun i ω ↦ X i (g ω)) μ := by
  have := Fintype.ofFinite ι
  have hX' : ∀ i, AEMeasurable (fun ω ↦ X i (g ω)) μ :=
    fun i ↦ (hX i).comp_quasiMeasurePreserving hg.quasiMeasurePreserving
  rw [iIndepFun_iff_map_fun_eq_pi_map hX']
  have hmap1 : μ.map (fun ω i ↦ X i (g ω)) = ν.map (fun y i ↦ X i y) := by
    rw [← hg.map_eq, AEMeasurable.map_map_of_aemeasurable _ hg.measurable.aemeasurable]
    · rfl
    · exact AEMeasurable.of_eval fun i ↦ by rw [hg.map_eq]; exact hX i
  have hmap2 : (fun i ↦ μ.map (fun ω ↦ X i (g ω))) = fun i ↦ ν.map (X i) := by
    funext i
    rw [← hg.map_eq, AEMeasurable.map_map_of_aemeasurable _ hg.measurable.aemeasurable]
    · rfl
    · rw [hg.map_eq]; exact hX i
  rw [hmap1, hmap2]
  exact h_indep.map_fun_eq_pi_map hX

private lemma measurePreserving_initTheta_eval (d : ℕ) {d₁ : ℕ} (r : Fin d₁) :
    MeasurePreserving (Function.eval r) (initThetaMeasure d d₁)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rw [initThetaMeasure_def]
  exact measurePreserving_eval _ r

private lemma measurePreserving_initRademacher_eval {d₁ : ℕ} (r : Fin d₁) :
    MeasurePreserving (Function.eval r) (initRademacherMeasure d₁)
      TauCeti.Probability.rademacherMeasure := by
  rw [initRademacherMeasure_def]
  exact measurePreserving_eval _ r

/-- Projection of `gistMeasure` onto the initial hidden-layer weights `θ` preserves
`initThetaMeasure`. -/
theorem measurePreserving_gistMeasure_theta {d d₁ m T : ℕ} (hm : 0 < m) :
    MeasurePreserving Prod.fst (gistMeasure d d₁ m T) (initThetaMeasure d d₁) := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [gistMeasure_def]
  exact measurePreserving_fst

/-- Projection of `gistMeasure` onto the second-layer Rademacher vector `a` preserves
`initRademacherMeasure`. -/
theorem measurePreserving_gistMeasure_rademacher {d d₁ m T : ℕ} (hm : 0 < m) :
    MeasurePreserving (fun ω ↦ ω.2.1) (gistMeasure d d₁ m T) (initRademacherMeasure d₁) := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [gistMeasure_def]
  exact measurePreserving_fst.comp measurePreserving_snd

/-- Projection of `gistMeasure` onto the mask sequence `m_seq` preserves `maskSeqMeasure`. -/
theorem measurePreserving_gistMeasure_maskSeq {d d₁ m T : ℕ} (hm : 0 < m) :
    MeasurePreserving (fun ω ↦ ω.2.2) (gistMeasure d d₁ m T) (maskSeqMeasure m d₁ T) := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [gistMeasure_def]
  exact measurePreserving_snd.comp measurePreserving_snd

/-- Single-neuron marginal of `θ r` under `gistMeasure` is `stdGaussian`. -/
theorem gistMeasure_map_theta_coord {d d₁ m T : ℕ} (hm : 0 < m) (r : Fin d₁) :
    (gistMeasure d d₁ m T).map (fun ω ↦ ω.1 r) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) :=
  ((measurePreserving_initTheta_eval d r).comp
    (measurePreserving_gistMeasure_theta (d := d) (d₁ := d₁) (T := T) hm)).map_eq

/-- Single-neuron marginal of `a r` under `gistMeasure` is `rademacherMeasure`. -/
theorem gistMeasure_map_rademacher_coord {d d₁ m T : ℕ} (hm : 0 < m) (r : Fin d₁) :
    (gistMeasure d d₁ m T).map (fun ω ↦ ω.2.1 r) =
      TauCeti.Probability.rademacherMeasure :=
  ((measurePreserving_initRademacher_eval r).comp
    (measurePreserving_gistMeasure_rademacher (d := d) (d₁ := d₁) (T := T) hm)).map_eq

/-- Single-neuron mask marginal `m_seq t r` under `gistMeasure` is `uniformMaskMeasure m`. -/
theorem gistMeasure_map_mask_coord {d d₁ m T : ℕ} (hm : 0 < m) (t : Fin T) (r : Fin d₁) :
    (gistMeasure d d₁ m T).map (fun ω ↦ ω.2.2 t r) = uniformMaskMeasure m := by
  have : NeZero m := ⟨hm.ne'⟩
  have h1 : MeasurePreserving (Function.eval t) (maskSeqMeasure m d₁ T)
      (Measure.pi fun _ : Fin d₁ ↦ uniformMaskMeasure m) := by
    rw [maskSeqMeasure_def]
    exact measurePreserving_eval _ t
  have h2 := measurePreserving_eval (fun _ : Fin d₁ ↦ uniformMaskMeasure m) r
  have h3 := measurePreserving_gistMeasure_maskSeq (d := d) (d₁ := d₁) (m := m) (T := T) hm
  exact ((h2.comp h1).comp h3).map_eq

/-- Singleton probability mass under `uniformMaskMeasure m`. -/
theorem uniformMaskMeasure_real_singleton {m : ℕ} (_hm : 0 < m) (j : Fin m) :
    (uniformMaskMeasure m).real {j} = (m : ℝ)⁻¹ := by
  rw [Measure.real, uniformMaskMeasure_def, smul_apply, Measure.count_singleton,
    smul_eq_mul, mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Joint projection `(θ r, m_seq t r)_{r < d₁}` preserves the product law over `r : Fin d₁`. -/
theorem measurePreserving_gistMeasure_theta_prod_mask {d d₁ m T : ℕ} (hm : 0 < m)
    (t : Fin T) :
    MeasurePreserving (fun ω ↦ fun r : Fin d₁ ↦ (ω.1 r, ω.2.2 t r))
      (gistMeasure d d₁ m T)
      (Measure.pi fun _ : Fin d₁ ↦
        (stdGaussian (EuclideanSpace ℝ (Fin d))).prod (uniformMaskMeasure m)) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hmask : MeasurePreserving (fun q : (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m) ↦ q.2 t)
      ((initRademacherMeasure d₁).prod (maskSeqMeasure m d₁ T))
      (Measure.pi fun _ : Fin d₁ ↦ uniformMaskMeasure m) := by
    have hev := measurePreserving_eval
      (fun _ : Fin T ↦ Measure.pi fun _ : Fin d₁ ↦ uniformMaskMeasure m) t
    rw [← maskSeqMeasure_def] at hev
    exact hev.comp measurePreserving_snd
  have hpair : MeasurePreserving
      (Prod.map (id : (Fin d₁ → EuclideanSpace ℝ (Fin d)) → _)
        (fun q : (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m) ↦ q.2 t))
      (gistMeasure d d₁ m T)
      ((Measure.pi fun _ : Fin d₁ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (Measure.pi fun _ : Fin d₁ ↦ uniformMaskMeasure m)) := by
    rw [gistMeasure_def, initThetaMeasure_def]
    exact (MeasurePreserving.id
      (Measure.pi fun _ : Fin d₁ ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))).prod hmask
  have hregroup := (measurePreserving_arrowProdEquivProdArrow (EuclideanSpace ℝ (Fin d))
    (Fin m) (Fin d₁) (fun _ ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
    (fun _ ↦ uniformMaskMeasure m)).symm
  exact hregroup.comp hpair

/-- Single-neuron pair marginal `(θ r, m_seq t r)` under `gistMeasure` is
`(stdGaussian E).prod (uniformMaskMeasure m)`. -/
theorem gistMeasure_map_theta_prod_mask_coord {d d₁ m T : ℕ} (hm : 0 < m)
    (t : Fin T) (r : Fin d₁) :
    (gistMeasure d d₁ m T).map (fun ω ↦ (ω.1 r, ω.2.2 t r)) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).prod (uniformMaskMeasure m) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hev := measurePreserving_eval
    (fun _ : Fin d₁ ↦ (stdGaussian (EuclideanSpace ℝ (Fin d))).prod (uniformMaskMeasure m)) r
  have hmp := measurePreserving_gistMeasure_theta_prod_mask (d := d) (d₁ := d₁) hm t
  exact (hev.comp hmp).map_eq

/-- Functions of `(θ r, m_seq t r)` are mutually independent across `r : Fin d₁` under
`gistMeasure`. -/
theorem iIndepFun_gistMeasure_theta_mask {d d₁ m T : ℕ} (hm : 0 < m) (t : Fin T)
    {β : Fin d₁ → Type*} [∀ r, MeasurableSpace (β r)]
    {f : ∀ r : Fin d₁, EuclideanSpace ℝ (Fin d) × Fin m → β r}
    (hf : ∀ r, Measurable (f r)) :
    iIndepFun (fun r ω ↦ f r (ω.1 r, ω.2.2 t r)) (gistMeasure d d₁ m T) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hmp := measurePreserving_gistMeasure_theta_prod_mask (d := d) (d₁ := d₁) hm t
  have hind := iIndepFun_pi (μ := fun _ : Fin d₁ ↦
    (stdGaussian (EuclideanSpace ℝ (Fin d))).prod (uniformMaskMeasure m))
    (X := f) fun r ↦ (hf r).aemeasurable
  exact iIndepFun_of_measurePreserving hmp
    (fun r ↦ ((hf r).comp (measurable_pi_apply r)).aemeasurable) hind

/-- Functions of `θ r` alone are mutually independent across `r : Fin d₁` under `gistMeasure`. -/
theorem iIndepFun_gistMeasure_theta {d d₁ m T : ℕ} (hm : 0 < m)
    {β : Fin d₁ → Type*} [∀ r, MeasurableSpace (β r)]
    {f : ∀ r : Fin d₁, EuclideanSpace ℝ (Fin d) → β r}
    (hf : ∀ r, Measurable (f r)) :
    iIndepFun (fun r ω ↦ f r (ω.1 r)) (gistMeasure d d₁ m T) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hmp : MeasurePreserving Prod.fst (gistMeasure d d₁ m T)
      (Measure.pi fun _ : Fin d₁ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [← initThetaMeasure_def]
    exact measurePreserving_gistMeasure_theta hm
  have hind := iIndepFun_pi (μ := fun _ : Fin d₁ ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
    (X := f) fun r ↦ (hf r).aemeasurable
  exact iIndepFun_of_measurePreserving hmp
    (fun r ↦ ((hf r).comp (measurable_pi_apply r)).aemeasurable) hind

end MarginalsAndIndependence

/-! ### 2. Initial Weight Frobenius Norm Tail Bound (`initWeightFrobSq`) -/

section InitFrobeniusBound

private lemma memLp_sq_gaussianReal :
    MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 1) := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.coe_ofNat (n := 4), ← ENNReal.coe_ofNat (n := 2),
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
    exact congrArg ((↑) : ℝ≥0 → ENNReal) (by norm_num)⟩
  have h4 : MemLp (fun x : ℝ ↦ x) 4 (gaussianReal 0 1) := memLp_id_gaussianReal 4
  have hsq : (fun x : ℝ ↦ x ^ 2) = (fun x : ℝ ↦ x) * (fun x : ℝ ↦ x) := funext fun x ↦ sq x
  rw [hsq]
  exact h4.mul h4

private lemma integral_sq_id_gaussianReal :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  rw [TauCeti.Probability.integral_sq_gaussianReal]
  norm_num

private lemma variance_sq_gaussianReal :
    Var[fun x : ℝ ↦ x ^ 2; gaussianReal 0 1] = 2 := by
  rw [variance_eq_sub memLp_sq_gaussianReal]
  have h4 : ∫ x : ℝ, (x ^ 2) ^ 2 ∂gaussianReal 0 1 = 3 := by
    have h := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    simpa only [sub_zero, NNReal.coe_one, one_pow, mul_one, ← pow_mul] using h
  change (∫ x : ℝ, (x ^ 2) ^ 2 ∂gaussianReal 0 1) -
      (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) ^ 2 = 2
  rw [h4, integral_sq_id_gaussianReal]
  norm_num

private lemma memLp_norm_sq_stdGaussian (d : ℕ) :
    MemLp (fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖θ‖ ^ 2) 2
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖θ‖ ^ 2) :=
    continuous_norm.pow 2
  rw [← map_pi_eq_stdGaussian, memLp_map_measure_iff hcont.aestronglyMeasurable
    (PiLp.continuous_toLp 2 _).measurable.aemeasurable]
  have hsum : ((fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖θ‖ ^ 2) ∘ WithLp.toLp 2) =
      fun x : Fin d → ℝ ↦ ∑ k : Fin d, x k ^ 2 := by
    funext x
    exact EuclideanSpace.real_norm_sq_eq _
  rw [hsum]
  exact memLp_finsetSum _ fun k _ ↦
    memLp_sq_gaussianReal.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) k)

private lemma integrable_eval_norm_sq_initTheta (d d₁ : ℕ) (r : Fin d₁) :
    Integrable (fun θ : Fin d₁ → EuclideanSpace ℝ (Fin d) ↦ ‖θ r‖ ^ 2)
      (initThetaMeasure d d₁) :=
  (measurePreserving_initTheta_eval d r).integrable_comp_of_integrable
    ((memLp_norm_sq_stdGaussian d).integrable one_le_two)

private lemma integral_norm_sq_stdGaussian (d : ℕ) :
    ∫ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (d : ℝ) := by
  have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖θ‖ ^ 2) :=
    continuous_norm.pow 2
  rw [← map_pi_eq_stdGaussian, integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable
    hcont.aestronglyMeasurable]
  have hsum : (fun x : Fin d → ℝ ↦ ‖WithLp.toLp 2 x‖ ^ 2) =
      fun x ↦ ∑ k : Fin d, x k ^ 2 := by
    funext x
    exact EuclideanSpace.real_norm_sq_eq _
  rw [hsum, integral_finsetSum]
  · have hk : ∀ k : Fin d,
        ∫ x : Fin d → ℝ, x k ^ 2 ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) = 1 :=
      fun k ↦ by
        have hev := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) k
        change ∫ x : Fin d → ℝ, (fun u : ℝ ↦ u ^ 2) (Function.eval k x)
            ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) = 1
        rw [integral_comp_measurePreserving hev (continuous_pow 2).aestronglyMeasurable,
          integral_sq_id_gaussianReal]
    simp [hk]
  · intro k _
    have hev := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) k
    exact hev.integrable_comp_of_integrable (memLp_sq_gaussianReal.integrable one_le_two)

private lemma integral_eval_norm_sq_initTheta (d d₁ : ℕ) (r : Fin d₁) :
    ∫ θ : Fin d₁ → EuclideanSpace ℝ (Fin d), ‖θ r‖ ^ 2 ∂initThetaMeasure d d₁ = (d : ℝ) := by
  have hmp := measurePreserving_initTheta_eval d r
  have hg : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := (continuous_norm.pow 2).aestronglyMeasurable
  change ∫ θ : Fin d₁ → EuclideanSpace ℝ (Fin d),
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) (Function.eval r θ)
      ∂initThetaMeasure d d₁ = (d : ℝ)
  rw [integral_comp_measurePreserving hmp hg, integral_norm_sq_stdGaussian]

private lemma variance_norm_sq_stdGaussian (d : ℕ) :
    Var[fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖θ‖ ^ 2;
      stdGaussian (EuclideanSpace ℝ (Fin d))] = 2 * (d : ℝ) := by
  have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖θ‖ ^ 2) :=
    continuous_norm.pow 2
  rw [← map_pi_eq_stdGaussian, variance_map hcont.aestronglyMeasurable.aemeasurable
    (PiLp.continuous_toLp 2 _).measurable.aemeasurable]
  have hsum : ((fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖θ‖ ^ 2) ∘ WithLp.toLp 2) =
      ∑ k : Fin d, fun x : Fin d → ℝ ↦ x k ^ 2 := by
    funext x
    simp only [Function.comp_apply, Finset.sum_apply, EuclideanSpace.real_norm_sq_eq]
  rw [hsum, variance_sum_pi (fun _ ↦ memLp_sq_gaussianReal)]
  simp [variance_sq_gaussianReal, mul_comm]

/-- Chebyshev concentration bound for `initWeightFrobSq` under `initThetaMeasure d d₁`. -/
theorem initThetaMeasure_initWeightFrobSq_gt_le {d d₁ : ℕ} (hd : 0 < d) (hd₁ : 0 < d₁) :
    (initThetaMeasure d d₁).real {θ | 2 * (d₁ : ℝ) * d < initWeightFrobSq θ} ≤
      2 / ((d₁ : ℝ) * d) := by
  have hfun : (initWeightFrobSq (d := d) (d₁ := d₁)) =
      ∑ r : Fin d₁, fun θ : Fin d₁ → EuclideanSpace ℝ (Fin d) ↦ ‖θ r‖ ^ 2 := by
    funext θ
    rw [initWeightFrobSq_def, Finset.sum_apply]
  have hLp : MemLp (initWeightFrobSq (d := d) (d₁ := d₁)) 2 (initThetaMeasure d d₁) := by
    rw [hfun]
    exact memLp_finsetSum' Finset.univ fun r _ ↦
      (memLp_norm_sq_stdGaussian d).comp_measurePreserving (measurePreserving_initTheta_eval d r)
  have hint : (initThetaMeasure d d₁)[initWeightFrobSq (d := d) (d₁ := d₁)] =
      (d₁ : ℝ) * d := by
    simp_rw [initWeightFrobSq_def]
    rw [integral_finsetSum _ fun r _ ↦ integrable_eval_norm_sq_initTheta d d₁ r]
    have hr : ∀ r : Fin d₁,
        ∫ θ : Fin d₁ → EuclideanSpace ℝ (Fin d), ‖θ r‖ ^ 2 ∂(initThetaMeasure d d₁) =
          (d : ℝ) := fun r ↦ integral_eval_norm_sq_initTheta d d₁ r
    simp [hr]
  have hvar : Var[initWeightFrobSq (d := d) (d₁ := d₁); initThetaMeasure d d₁] =
      2 * (d₁ : ℝ) * d := by
    rw [initThetaMeasure_def, hfun, variance_sum_pi (fun _ ↦ memLp_norm_sq_stdGaussian d)]
    simp [variance_norm_sq_stdGaussian]
    ring
  have hc : (0 : ℝ) < (d₁ : ℝ) * d := by positivity
  have hsub : {θ : Fin d₁ → EuclideanSpace ℝ (Fin d) |
      2 * (d₁ : ℝ) * d < initWeightFrobSq θ} ⊆
      {θ | (d₁ : ℝ) * d ≤ |initWeightFrobSq θ -
        (initThetaMeasure d d₁)[initWeightFrobSq (d := d) (d₁ := d₁)]|} := by
    intro θ hθ
    rw [mem_ofPred_eq, hint]
    exact (le_abs_self _).trans' (by linarith [mem_ofPred_eq.mp hθ])
  have hcheb := meas_ge_le_variance_div_sq hLp hc
  have hreal : (initThetaMeasure d d₁).real
      {θ | (d₁ : ℝ) * d ≤ |initWeightFrobSq θ -
        (initThetaMeasure d d₁)[initWeightFrobSq (d := d) (d₁ := d₁)]|} ≤
      2 / ((d₁ : ℝ) * d) := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / ((d₁ : ℝ) * d))]
    refine ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcheb.trans ?_)
    rw [hvar]
    apply ENNReal.ofReal_le_ofReal
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hd1_ne : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁.ne'
    have heq : 2 * (d₁ : ℝ) * d / ((d₁ : ℝ) * d) ^ 2 = 2 / ((d₁ : ℝ) * d) := by field_simp
    exact heq.le
  exact (measureReal_mono hsub).trans hreal

/-- Chebyshev tail bound for `initWeightFrobSq` under the full joint measure `gistMeasure`. -/
theorem gistMeasure_initWeightFrobSq_gt_le {d d₁ m T : ℕ} (hd : 0 < d) (hd₁ : 0 < d₁) :
    (gistMeasure d d₁ m T).real {ω | 2 * (d₁ : ℝ) * d < initWeightFrobSq ω.1} ≤
      2 / ((d₁ : ℝ) * d) := by
  have hunif_le : uniformMaskMeasure m Set.univ ≤ 1 := by
    by_cases hm0 : m = 0
    · subst hm0
      rw [uniformMaskMeasure_def, smul_apply, Measure.count_univ]
      simp
    · have : NeZero m := ⟨hm0⟩
      rw [measure_univ]
  have hmask_le : maskSeqMeasure m d₁ T Set.univ ≤ 1 := by
    rw [maskSeqMeasure_def]
    have hinner : (Measure.pi fun _ : Fin d₁ ↦ uniformMaskMeasure m) Set.univ ≤ 1 := by
      have : ∀ _ : Fin d₁, IsFiniteMeasure (uniformMaskMeasure m) := fun _ ↦
        ⟨hunif_le.trans_lt ENNReal.one_lt_top⟩
      rw [Measure.pi_univ]
      exact Finset.prod_le_one (fun _ _ ↦ hunif_le)
    have : ∀ _ : Fin T, IsFiniteMeasure (Measure.pi fun _ : Fin d₁ ↦ uniformMaskMeasure m) :=
      fun _ ↦ ⟨hinner.trans_lt ENNReal.one_lt_top⟩
    rw [Measure.pi_univ]
    exact Finset.prod_le_one (fun _ _ ↦ hinner)
  have hrad_mask_le : ((initRademacherMeasure d₁).prod (maskSeqMeasure m d₁ T)) Set.univ ≤ 1 := by
    have : IsFiniteMeasure (maskSeqMeasure m d₁ T) := ⟨hmask_le.trans_lt ENNReal.one_lt_top⟩
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul]
    exact hmask_le
  have hfin : IsFiniteMeasure ((initRademacherMeasure d₁).prod (maskSeqMeasure m d₁ T)) :=
    ⟨hrad_mask_le.trans_lt ENNReal.one_lt_top⟩
  let S : Set (Fin d₁ → EuclideanSpace ℝ (Fin d)) :=
    {θ | 2 * (d₁ : ℝ) * d < initWeightFrobSq θ}
  have hpre : {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) ×
      ((Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) |
      2 * (d₁ : ℝ) * d < initWeightFrobSq ω.1} = S ×ˢ Set.univ := by
    ext ω
    simp [S]
  have hle : (gistMeasure d d₁ m T).real {ω | 2 * (d₁ : ℝ) * d < initWeightFrobSq ω.1} ≤
      (initThetaMeasure d d₁).real S := by
    rw [Measure.real, Measure.real, hpre, gistMeasure_def, Measure.prod_prod, ENNReal.toReal_mul]
    calc
      (initThetaMeasure d d₁ S).toReal *
          (((initRademacherMeasure d₁).prod (maskSeqMeasure m d₁ T)) Set.univ).toReal
        ≤ (initThetaMeasure d d₁ S).toReal * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top hrad_mask_le
      _ = (initThetaMeasure d d₁ S).toReal := mul_one _
  exact hle.trans (initThetaMeasure_initWeightFrobSq_gt_le hd hd₁)

end InitFrobeniusBound

/-! ### 3. Initial Prediction Error Bound (`init_error_bound`, Lemma 6) -/

section InitErrorBound

private lemma aggMatrix_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ aggMatrix G i j := by
  rw [aggMatrix_apply]
  split_ifs <;> positivity

private lemma sum_sq_sum_aggMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : V, (∑ i' : V, aggMatrix G i i') ^ 2 = aggSquaredL11 G := by
  rw [aggSquaredL11_def]
  have hsym : ∀ a b : V, aggMatrix G a b = aggMatrix G b a := fun a b ↦ by
    have h := (isHermitian_aggMatrix G).apply b a
    rw [star_trivial] at h
    exact h
  simp_rw [Matrix.mul_apply, sq, Finset.sum_mul, Finset.mul_sum]
  calc
    ∑ i : V, ∑ i' : V, ∑ i'' : V, aggMatrix G i i' * aggMatrix G i i''
      = ∑ i' : V, ∑ i : V, ∑ i'' : V, aggMatrix G i i' * aggMatrix G i i'' := Finset.sum_comm
    _ = ∑ i' : V, ∑ i'' : V, ∑ i : V, aggMatrix G i' i * aggMatrix G i i'' := by
        refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun i'' _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hsym i i']

private lemma integral_rademacher_coord {d₁ : ℕ} (r : Fin d₁) :
    ∫ a : Fin d₁ → ℝ, a r ∂initRademacherMeasure d₁ = 0 := by
  have hev := measurePreserving_initRademacher_eval r
  have hg : AEStronglyMeasurable (fun x : ℝ ↦ x) TauCeti.Probability.rademacherMeasure :=
    continuous_id.aestronglyMeasurable
  change ∫ a : Fin d₁ → ℝ, (fun x : ℝ ↦ x) (Function.eval r a)
      ∂initRademacherMeasure d₁ = 0
  rw [integral_comp_measurePreserving hev hg, TauCeti.Probability.integral_id_rademacherMeasure]

private lemma integral_rademacher_coord_mul {d₁ : ℕ} (r₁ r₂ : Fin d₁) :
    ∫ a : Fin d₁ → ℝ, a r₁ * a r₂ ∂initRademacherMeasure d₁ =
      if r₁ = r₂ then 1 else 0 := by
  by_cases h : r₁ = r₂
  · subst h
    simp only [↓reduceIte, ← sq]
    have hev := measurePreserving_initRademacher_eval r₁
    have hg : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2)
        TauCeti.Probability.rademacherMeasure := (continuous_pow 2).aestronglyMeasurable
    change ∫ a : Fin d₁ → ℝ, (fun x : ℝ ↦ x ^ 2) (Function.eval r₁ a)
        ∂initRademacherMeasure d₁ = 1
    rw [integral_comp_measurePreserving hev hg,
      TauCeti.Probability.integral_pow_rademacherMeasure 2]
    norm_num
  · simp only [h, ↓reduceIte]
    have hpair : MeasurePreserving (fun a : Fin d₁ → ℝ ↦ (a r₁, a r₂))
        (initRademacherMeasure d₁)
        (TauCeti.Probability.rademacherMeasure.prod
          TauCeti.Probability.rademacherMeasure) := by
      rw [initRademacherMeasure_def]
      exact TauCeti.measurePreserving_eval_pair _ h
    have hg : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 * p.2)
        (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure) :=
      (continuous_fst.mul continuous_snd).aestronglyMeasurable
    change ∫ a : Fin d₁ → ℝ, (fun p : ℝ × ℝ ↦ p.1 * p.2) (a r₁, a r₂)
        ∂initRademacherMeasure d₁ = 0
    rw [integral_comp_measurePreserving hpair hg,
      integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun x : ℝ ↦ x),
      TauCeti.Probability.integral_id_rademacherMeasure, mul_zero]

private lemma ae_abs_eq_one_initRademacherMeasure (d₁ : ℕ) :
    ∀ᵐ a ∂initRademacherMeasure d₁, ∀ r : Fin d₁, |a r| = 1 := by
  rw [Filter.eventually_all]
  intro r
  have hmap : (initRademacherMeasure d₁).map (fun a : Fin d₁ → ℝ ↦ a r) =
      TauCeti.Probability.rademacherMeasure :=
    (measurePreserving_initRademacher_eval r).map_eq
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap]
    with a ha
  rcases ha with h | h <;> simp [h]

private lemma integrable_rademacher_coord {d₁ : ℕ} (r : Fin d₁) :
    Integrable (fun a : Fin d₁ → ℝ ↦ a r) (initRademacherMeasure d₁) :=
  (measurePreserving_initRademacher_eval r).integrable_comp_of_integrable
    (TauCeti.Probability.integrable_rademacherMeasure id)

private lemma integrable_rademacher_coord_mul {d₁ : ℕ} (r₁ r₂ : Fin d₁) :
    Integrable (fun a : Fin d₁ → ℝ ↦ a r₁ * a r₂) (initRademacherMeasure d₁) := by
  have hcont : Continuous (fun a : Fin d₁ → ℝ ↦ a r₁ * a r₂) :=
    (continuous_apply r₁).mul (continuous_apply r₂)
  refine Integrable.of_mem_Icc (-1) 1 hcont.measurable.aemeasurable ?_
  filter_upwards [ae_abs_eq_one_initRademacherMeasure d₁] with a ha
  rw [Set.mem_Icc, ← abs_le, abs_mul, ha r₁, ha r₂, mul_one]

private lemma continuous_gcnOneLayerPred_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ : ℕ} (m : ℕ)
    (X : V → EuclideanSpace ℝ (Fin d)) (i : V) :
    Continuous (fun p : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ↦
      gcnOneLayerPred G m X p.2 p.1 i) := by
  have hfun : (fun p : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ↦
      gcnOneLayerPred G m X p.2 p.1 i) =
      fun p ↦ (m : ℝ)⁻¹ * ((Real.sqrt d₁)⁻¹ * ∑ i' : V, ∑ r : Fin d₁,
        aggMatrix G i i' * p.2 r * Real.relu ⟪transformedFeature G X i', p.1 r⟫_ℝ) := by
    funext p
    rw [gcnOneLayerPred_apply]
  rw [hfun]
  refine continuous_const.mul (continuous_const.mul ?_)
  refine continuous_finsetSum _ fun i' _ ↦ continuous_finsetSum _ fun r _ ↦ ?_
  refine (continuous_const.mul ((continuous_apply r).comp continuous_snd)).mul ?_
  exact Real.continuous_relu.comp
    (continuous_const.inner ((continuous_apply r).comp continuous_fst))

private lemma abs_gcnOneLayerPred_apply_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ : ℕ} (m : ℕ)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    {a : Fin d₁ → ℝ} (ha : ∀ r, |a r| = 1) (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (i : V) :
    |gcnOneLayerPred G m X a θ i| ≤
      (m : ℝ)⁻¹ * (Real.sqrt d₁)⁻¹ *
        (∑ i' : V, aggMatrix G i i') * ∑ r : Fin d₁, ‖θ r‖ := by
  rw [gcnOneLayerPred_apply, abs_mul, abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  calc
    (m : ℝ)⁻¹ * ((Real.sqrt d₁)⁻¹ *
        |∑ i' : V, ∑ r : Fin d₁, aggMatrix G i i' * a r *
          Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ|)
      ≤ (m : ℝ)⁻¹ * ((Real.sqrt d₁)⁻¹ *
          ∑ i' : V, ∑ r : Fin d₁,
            |aggMatrix G i i' * a r * Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ|) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i' _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (m : ℝ)⁻¹ * ((Real.sqrt d₁)⁻¹ *
          ∑ i' : V, ∑ r : Fin d₁, aggMatrix G i i' * ‖θ r‖) := by
        gcongr with i' _ r _
        rw [abs_mul, abs_mul, abs_of_nonneg (aggMatrix_nonneg G i i'), ha r, mul_one,
          abs_of_nonneg (Real.relu_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (aggMatrix_nonneg G i i')
        calc
          Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ
            ≤ |⟪transformedFeature G X i', θ r⟫_ℝ| := Real.relu_le_abs _
          _ ≤ ‖transformedFeature G X i'‖ * ‖θ r‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * ‖θ r‖ := mul_le_mul_of_nonneg_right (hxhat_le i') (norm_nonneg _)
          _ = ‖θ r‖ := one_mul _
    _ = (m : ℝ)⁻¹ * (Real.sqrt d₁)⁻¹ *
          (∑ i' : V, aggMatrix G i i') * ∑ r : Fin d₁, ‖θ r‖ := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        ring

private lemma integrable_sq_norm_sub_gcnOneLayerPred {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ : ℕ} (m : ℕ)
    (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1) :
    Integrable (fun p : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ↦
      ‖y - gcnOneLayerPred G m X p.2 p.1‖ ^ 2)
      ((initThetaMeasure d d₁).prod (initRademacherMeasure d₁)) := by
  have hcont : Continuous (fun p : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ↦
      ‖y - gcnOneLayerPred G m X p.2 p.1‖ ^ 2) := by
    have hfun : (fun p : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ↦
        ‖y - gcnOneLayerPred G m X p.2 p.1‖ ^ 2) =
        fun p ↦ ∑ i : V, (y i - gcnOneLayerPred G m X p.2 p.1 i) ^ 2 := by
      funext p
      exact EuclideanSpace.real_norm_sq_eq _
    rw [hfun]
    exact continuous_finsetSum _ fun i _ ↦
      (continuous_const.sub (continuous_gcnOneLayerPred_apply G m X i)).pow 2
  let C₁ : ℝ := 2 * ∑ i : V, (y i) ^ 2
  let C₂ : ℝ := 2 * (m : ℝ)⁻¹ ^ 2 * (Real.sqrt d₁)⁻¹ ^ 2 *
    (∑ i : V, (∑ i' : V, aggMatrix G i i') ^ 2) * (d₁ : ℝ)
  let K : ℝ := C₁ + C₂
  let dom : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) → ℝ :=
    fun p ↦ K * (1 + ∑ r : Fin d₁, ‖p.1 r‖ ^ 2)
  have hint_dom : Integrable dom ((initThetaMeasure d d₁).prod (initRademacherMeasure d₁)) :=
    measurePreserving_fst.integrable_comp_of_integrable <|
      Integrable.const_mul ((integrable_const (1 : ℝ)).add
        (integrable_finsetSum _ fun r _ ↦ integrable_eval_norm_sq_initTheta d d₁ r)) K
  refine hint_dom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_abs_eq_one_initRademacherMeasure d₁)]
    with p hp
  rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.real_norm_sq_eq]
  have hterm : ∀ i : V, (y i - gcnOneLayerPred G m X p.2 p.1 i) ^ 2 ≤
      2 * (y i) ^ 2 + 2 * ((m : ℝ)⁻¹ * (Real.sqrt d₁)⁻¹ *
        (∑ i' : V, aggMatrix G i i')) ^ 2 * ((d₁ : ℝ) * ∑ r : Fin d₁, ‖p.1 r‖ ^ 2) := fun i ↦ by
    have hpred := abs_gcnOneLayerPred_apply_le G m X hxhat_le hp p.1 i
    have hsq : (gcnOneLayerPred G m X p.2 p.1 i) ^ 2 ≤
        ((m : ℝ)⁻¹ * (Real.sqrt d₁)⁻¹ * (∑ i' : V, aggMatrix G i i')) ^ 2 *
          (∑ r : Fin d₁, ‖p.1 r‖) ^ 2 := by
      rw [← sq_abs (gcnOneLayerPred G m X p.2 p.1 i)]
      exact (pow_le_pow_left₀ (abs_nonneg _) hpred 2).trans_eq (by ring)
    have hcs : (∑ r : Fin d₁, ‖p.1 r‖) ^ 2 ≤ (d₁ : ℝ) * ∑ r : Fin d₁, ‖p.1 r‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d₁))
        (fun _ ↦ (1 : ℝ)) (fun r ↦ ‖p.1 r‖)
    have h2 : (y i - gcnOneLayerPred G m X p.2 p.1 i) ^ 2 ≤
        2 * (y i) ^ 2 + 2 * (gcnOneLayerPred G m X p.2 p.1 i) ^ 2 := by
      nlinarith [sq_nonneg (y i + gcnOneLayerPred G m X p.2 p.1 i)]
    nlinarith [sq_nonneg ((m : ℝ)⁻¹ * (Real.sqrt d₁)⁻¹ * (∑ i' : V, aggMatrix G i i'))]
  calc
    ∑ i : V, ((y - gcnOneLayerPred G m X p.2 p.1) i) ^ 2
      ≤ ∑ i : V, (2 * (y i) ^ 2 + 2 * ((m : ℝ)⁻¹ * (Real.sqrt d₁)⁻¹ *
          (∑ i' : V, aggMatrix G i i')) ^ 2 *
          ((d₁ : ℝ) * ∑ r : Fin d₁, ‖p.1 r‖ ^ 2)) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = C₁ + C₂ * ∑ r : Fin d₁, ‖p.1 r‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp_rw [mul_pow, ← Finset.sum_mul]
        dsimp only [C₁, C₂]
        simp_rw [← Finset.mul_sum]
        ring
    _ ≤ (C₁ + C₂) * (1 + ∑ r : Fin d₁, ‖p.1 r‖ ^ 2) := by
        have hC₁ : 0 ≤ C₁ := by positivity
        have hC₂ : 0 ≤ C₂ := by positivity
        have hS : 0 ≤ ∑ r : Fin d₁, ‖p.1 r‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        nlinarith

private lemma integral_rademacher_sq_sub_gcnOneLayerPred {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ : ℕ} (_hd₁ : 0 < d₁) (m : ℕ)
    (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    ∫ a : Fin d₁ → ℝ, ‖y - gcnOneLayerPred G m X a θ‖ ^ 2 ∂initRademacherMeasure d₁ ≤
      ∑ i : V, (y i) ^ 2 + (m : ℝ)⁻¹ ^ 2 * (d₁ : ℝ)⁻¹ *
        aggSquaredL11 G * ∑ r : Fin d₁, ‖θ r‖ ^ 2 := by
  let c : V → Fin d₁ → ℝ := fun i r ↦
    ∑ i' : V, aggMatrix G i i' * Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ
  have hpred : ∀ (a : Fin d₁ → ℝ) (i : V),
      gcnOneLayerPred G m X a θ i =
        (m : ℝ)⁻¹ * (Real.sqrt d₁)⁻¹ * ∑ r : Fin d₁, a r * c i r := fun a i ↦ by
    rw [gcnOneLayerPred_apply]
    dsimp only [c]
    rw [Finset.sum_comm, mul_assoc]
    congr 2
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ by ring
  have hint_a : ∀ i : V, Integrable (fun a : Fin d₁ → ℝ ↦
      (y i - gcnOneLayerPred G m X a θ i) ^ 2) (initRademacherMeasure d₁) := fun i ↦ by
    have hcont : Continuous (fun a : Fin d₁ → ℝ ↦
        (y i - gcnOneLayerPred G m X a θ i) ^ 2) :=
      (continuous_const.sub ((continuous_gcnOneLayerPred_apply G m X i).comp
        (continuous_const.prodMk continuous_id))).pow 2
    let B : ℝ := (|y i| + (m : ℝ)⁻¹ * (Real.sqrt d₁)⁻¹ *
      (∑ i' : V, aggMatrix G i i') * ∑ r : Fin d₁, ‖θ r‖) ^ 2
    refine Integrable.of_mem_Icc 0 B hcont.measurable.aemeasurable ?_
    filter_upwards [ae_abs_eq_one_initRademacherMeasure d₁] with a ha
    refine ⟨sq_nonneg _, ?_⟩
    rw [← sq_abs (y i - gcnOneLayerPred G m X a θ i)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    exact (abs_sub _ _).trans
      (add_le_add le_rfl (abs_gcnOneLayerPred_apply_le G m X hxhat_le ha θ i))
  have hint_r : ∀ i r, Integrable (fun a : Fin d₁ → ℝ ↦ a r * c i r)
      (initRademacherMeasure d₁) :=
    fun i r ↦ (integrable_rademacher_coord r).mul_const (c i r)
  have hint_lin : ∀ i : V, Integrable (fun a : Fin d₁ → ℝ ↦
      gcnOneLayerPred G m X a θ i) (initRademacherMeasure d₁) := fun i ↦ by
    simp_rw [hpred]
    exact Integrable.const_mul (integrable_finsetSum Finset.univ fun r _ ↦ hint_r i r) _
  have hint_sq : ∀ i : V, Integrable (fun a : Fin d₁ → ℝ ↦
      (gcnOneLayerPred G m X a θ i) ^ 2) (initRademacherMeasure d₁) := fun i ↦ by
    simp_rw [hpred, mul_pow]
    refine Integrable.const_mul ?_ _
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine integrable_finsetSum Finset.univ fun r₁ _ ↦
      integrable_finsetSum Finset.univ fun r₂ _ ↦ ?_
    have hmul : (fun a : Fin d₁ → ℝ ↦ a r₁ * c i r₁ * (a r₂ * c i r₂)) =
        fun a ↦ (a r₁ * a r₂) * (c i r₁ * c i r₂) := funext fun a ↦ by ring
    rw [hmul]
    exact (integrable_rademacher_coord_mul r₁ r₂).mul_const _
  have hnorm_eq : (fun a : Fin d₁ → ℝ ↦ ‖y - gcnOneLayerPred G m X a θ‖ ^ 2) =
      fun a ↦ ∑ i : V, (y i - gcnOneLayerPred G m X a θ i) ^ 2 :=
    funext fun _ ↦ EuclideanSpace.real_norm_sq_eq _
  rw [hnorm_eq, integral_finsetSum _ fun i _ ↦ hint_a i]
  have hi_eval : ∀ i : V,
      ∫ a : Fin d₁ → ℝ, (y i - gcnOneLayerPred G m X a θ i) ^ 2 ∂initRademacherMeasure d₁ =
        (y i) ^ 2 + (m : ℝ)⁻¹ ^ 2 * (d₁ : ℝ)⁻¹ * ∑ r : Fin d₁, (c i r) ^ 2 := fun i ↦ by
    have hlin0 : ∫ a : Fin d₁ → ℝ, gcnOneLayerPred G m X a θ i ∂initRademacherMeasure d₁ = 0 := by
      simp_rw [hpred, integral_const_mul]
      rw [integral_finsetSum Finset.univ fun r _ ↦ hint_r i r]
      simp [integral_mul_const, integral_rademacher_coord]
    have hsq_eval : ∫ a : Fin d₁ → ℝ, (gcnOneLayerPred G m X a θ i) ^ 2 ∂initRademacherMeasure d₁ =
        (m : ℝ)⁻¹ ^ 2 * (d₁ : ℝ)⁻¹ * ∑ r : Fin d₁, (c i r) ^ 2 := by
      simp_rw [hpred, mul_pow, integral_const_mul]
      simp_rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg d₁)]
      congr 1
      have hsum_sq : (fun a : Fin d₁ → ℝ ↦ (∑ r : Fin d₁, a r * c i r) ^ 2) =
          fun a ↦ ∑ r₁ : Fin d₁, ∑ r₂ : Fin d₁, (a r₁ * a r₂) * (c i r₁ * c i r₂) := by
        funext a
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₂ _ ↦ by ring
      rw [hsum_sq, integral_finsetSum]
      · refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun r₂ _ ↦
          (integrable_rademacher_coord_mul r₁ r₂).mul_const _]
        simp_rw [integral_mul_const, integral_rademacher_coord_mul]
        simp [sq]
      · exact fun r₁ _ ↦ integrable_finsetSum _ fun r₂ _ ↦
          (integrable_rademacher_coord_mul r₁ r₂).mul_const _
    have hexp : (fun a : Fin d₁ → ℝ ↦ (y i - gcnOneLayerPred G m X a θ i) ^ 2) =
        fun a ↦ ((y i) ^ 2 - (2 * y i) * gcnOneLayerPred G m X a θ i) +
          (gcnOneLayerPred G m X a θ i) ^ 2 := funext fun a ↦ by ring
    have hint_sub : Integrable (fun a : Fin d₁ → ℝ ↦
        (y i) ^ 2 - (2 * y i) * gcnOneLayerPred G m X a θ i) (initRademacherMeasure d₁) :=
      (integrable_const ((y i) ^ 2)).sub ((hint_lin i).const_mul (2 * y i))
    have hint_lin2 : Integrable (fun a : Fin d₁ → ℝ ↦
        (2 * y i) * gcnOneLayerPred G m X a θ i) (initRademacherMeasure d₁) :=
      (hint_lin i).const_mul (2 * y i)
    rw [hexp, integral_add hint_sub (hint_sq i),
      integral_sub (integrable_const ((y i) ^ 2)) hint_lin2,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, hlin0, mul_zero, sub_zero, hsq_eval]
  simp_rw [hi_eval, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add le_rfl ?_
  have hc_le : ∀ i r, (c i r) ^ 2 ≤ (∑ i' : V, aggMatrix G i i') ^ 2 * ‖θ r‖ ^ 2 := fun i r ↦ by
    have hnonneg : 0 ≤ c i r := Finset.sum_nonneg fun i' _ ↦
      mul_nonneg (aggMatrix_nonneg G i i') (Real.relu_nonneg _)
    have hbd : c i r ≤ (∑ i' : V, aggMatrix G i i') * ‖θ r‖ := by
      calc
        c i r ≤ ∑ i' : V, aggMatrix G i i' * ‖θ r‖ := by
          refine Finset.sum_le_sum fun i' _ ↦
            mul_le_mul_of_nonneg_left ?_ (aggMatrix_nonneg G i i')
          exact (Real.relu_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_right (hxhat_le i') (norm_nonneg _)).trans_eq (one_mul _)))
        _ = (∑ i' : V, aggMatrix G i i') * ‖θ r‖ := (Finset.sum_mul _ _ _).symm
    exact (pow_le_pow_left₀ hnonneg hbd 2).trans_eq (by ring)
  calc
    (m : ℝ)⁻¹ ^ 2 * (d₁ : ℝ)⁻¹ * ∑ i : V, ∑ r : Fin d₁, (c i r) ^ 2
      ≤ (m : ℝ)⁻¹ ^ 2 * (d₁ : ℝ)⁻¹ *
          ∑ i : V, ∑ r : Fin d₁, (∑ i' : V, aggMatrix G i i') ^ 2 * ‖θ r‖ ^ 2 := by
        gcongr with i _ r _
        exact hc_le i r
    _ = (m : ℝ)⁻¹ ^ 2 * (d₁ : ℝ)⁻¹ *
          (∑ i : V, (∑ i' : V, aggMatrix G i i') ^ 2) * ∑ r : Fin d₁, ‖θ r‖ ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        ring
    _ = _ := by rw [sum_sq_sum_aggMatrix G]

/-- **Lemma 6 (`\label{init_error_bound}`)**: expected squared prediction error at initialization
under `gistMeasure` satisfies
`E[‖y - ŷ(0)‖²] ≤ C² n + (d / m²) ‖\bar{A}²‖_{1,1}`. -/
theorem init_error_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m T : ℕ} (hm : 0 < m) (hd₁ : 0 < d₁)
    (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V) {ε C : ℝ}
    (hdata : DataBounded X y ε C) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1) :
    ∫ ω, ‖y - gcnOneLayerPred G m X ω.2.1 ω.1‖ ^ 2 ∂gistMeasure d d₁ m T ≤
      C ^ 2 * (Fintype.card V : ℝ) + (d : ℝ) / (m : ℝ) ^ 2 * aggSquaredL11 G := by
  have : NeZero m := ⟨hm.ne'⟩
  have hproj : MeasurePreserving
      (Prod.map (id : (Fin d₁ → EuclideanSpace ℝ (Fin d)) → _)
        (Prod.fst : (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m) → _))
      (gistMeasure d d₁ m T) ((initThetaMeasure d d₁).prod (initRademacherMeasure d₁)) := by
    rw [gistMeasure_def]
    exact (MeasurePreserving.id (initThetaMeasure d d₁)).prod measurePreserving_fst
  have hint_prod := integrable_sq_norm_sub_gcnOneLayerPred (d₁ := d₁) G m X y hxhat_le
  have hred : ∫ ω, ‖y - gcnOneLayerPred G m X ω.2.1 ω.1‖ ^ 2 ∂gistMeasure d d₁ m T =
      ∫ p : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ),
        ‖y - gcnOneLayerPred G m X p.2 p.1‖ ^ 2
        ∂((initThetaMeasure d d₁).prod (initRademacherMeasure d₁)) := by
    change ∫ ω, (fun p : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ↦
        ‖y - gcnOneLayerPred G m X p.2 p.1‖ ^ 2) (Prod.map id Prod.fst ω)
        ∂gistMeasure d d₁ m T = _
    exact integral_comp_measurePreserving hproj hint_prod.aestronglyMeasurable
  rw [hred, integral_prod _ hint_prod]
  have hint_theta_rhs : Integrable (fun θ : Fin d₁ → EuclideanSpace ℝ (Fin d) ↦
      ∑ i : V, (y i) ^ 2 + (m : ℝ)⁻¹ ^ 2 * (d₁ : ℝ)⁻¹ *
        aggSquaredL11 G * ∑ r : Fin d₁, ‖θ r‖ ^ 2) (initThetaMeasure d d₁) :=
    (integrable_const _).add (Integrable.const_mul
      (integrable_finsetSum _ fun r _ ↦ integrable_eval_norm_sq_initTheta d d₁ r) _)
  calc
    ∫ θ : Fin d₁ → EuclideanSpace ℝ (Fin d),
        ∫ a : Fin d₁ → ℝ, ‖y - gcnOneLayerPred G m X a θ‖ ^ 2 ∂initRademacherMeasure d₁
        ∂initThetaMeasure d d₁
      ≤ ∫ θ : Fin d₁ → EuclideanSpace ℝ (Fin d),
          (∑ i : V, (y i) ^ 2 + (m : ℝ)⁻¹ ^ 2 * (d₁ : ℝ)⁻¹ *
            aggSquaredL11 G * ∑ r : Fin d₁, ‖θ r‖ ^ 2)
          ∂initThetaMeasure d d₁ :=
        integral_mono hint_prod.integral_prod_left hint_theta_rhs fun θ ↦
          integral_rademacher_sq_sub_gcnOneLayerPred G hd₁ m X y hxhat_le θ
    _ = ∑ i : V, (y i) ^ 2 + (m : ℝ)⁻¹ ^ 2 * (d₁ : ℝ)⁻¹ * aggSquaredL11 G *
          ((d₁ : ℝ) * d) := by
        rw [integral_add (integrable_const _) (Integrable.const_mul
          (integrable_finsetSum _ fun r _ ↦ integrable_eval_norm_sq_initTheta d d₁ r) _),
          integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
        congr 2
        rw [integral_finsetSum _ fun r _ ↦ integrable_eval_norm_sq_initTheta d d₁ r]
        have hr : ∀ r : Fin d₁,
            ∫ θ : Fin d₁ → EuclideanSpace ℝ (Fin d), ‖θ r‖ ^ 2 ∂initThetaMeasure d d₁ =
              (d : ℝ) := fun r ↦ integral_eval_norm_sq_initTheta d d₁ r
        simp [hr]
    _ ≤ C ^ 2 * (Fintype.card V : ℝ) + (d : ℝ) / (m : ℝ) ^ 2 * aggSquaredL11 G := by
        rcases (dataBounded_iff X y ε C).mp hdata with ⟨_, _, hy_bd, _⟩
        have hy_sum : ∑ i : V, (y i) ^ 2 ≤ C ^ 2 * (Fintype.card V : ℝ) := by
          calc
            ∑ i : V, (y i) ^ 2 = ∑ i : V, |y i| ^ 2 := by simp_rw [sq_abs]
            _ ≤ ∑ _i : V, C ^ 2 := Finset.sum_le_sum fun i _ ↦
                pow_le_pow_left₀ (abs_nonneg _) (hy_bd i) 2
            _ = C ^ 2 * (Fintype.card V : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        have hd1_ne : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁.ne'
        have halg : (m : ℝ)⁻¹ ^ 2 * (d₁ : ℝ)⁻¹ * aggSquaredL11 G * ((d₁ : ℝ) * d) =
            (d : ℝ) / (m : ℝ) ^ 2 * aggSquaredL11 G := by
          rw [inv_pow, div_eq_mul_inv]
          field_simp [hd1_ne]
        linarith

end InitErrorBound

/-! ### 4. Hoeffding Concentration of `hSub` around `hInf` -/

section KernelHoeffding

private lemma measurable_inner_nonneg_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (x y : E) :
    Measurable (fun θ : E ↦ if 0 ≤ ⟪x, θ⟫_ℝ ∧ 0 ≤ ⟪y, θ⟫_ℝ then (1 : ℝ) else 0) := by
  have hset : MeasurableSet {θ : E | 0 ≤ ⟪x, θ⟫_ℝ ∧ 0 ≤ ⟪y, θ⟫_ℝ} :=
    (isClosed_le continuous_const (innerSL ℝ x).continuous).measurableSet.inter
      (isClosed_le continuous_const (innerSL ℝ y).continuous).measurableSet
  exact Measurable.ite hset measurable_const measurable_const

/-- Single-neuron expectation of `maskEntry * I{0 ≤ ⟪x̂ u, θ r⟫, 0 ≤ ⟪x̂ v, θ r⟫}` under
`gistMeasure` equals `(1/m) E[I{0 ≤ ⟪x̂ u, θ⟫, 0 ≤ ⟪x̂ v, θ⟫}]`. -/
theorem integral_hSub_entry_eq_hInf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (t : Fin T) (j : Fin m) (r : Fin d₁) (u v : V) :
    ∫ ω,
        maskEntry (ω.2.2 t) j r *
          (if 0 ≤ ⟪transformedFeature G X u, ω.1 r⟫_ℝ ∧
              0 ≤ ⟪transformedFeature G X v, ω.1 r⟫_ℝ then (1 : ℝ) else 0)
        ∂gistMeasure d d₁ m T =
      (m : ℝ)⁻¹ *
        ∫ θ : EuclideanSpace ℝ (Fin d),
          (if 0 ≤ ⟪transformedFeature G X u, θ⟫_ℝ ∧
              0 ≤ ⟪transformedFeature G X v, θ⟫_ℝ then (1 : ℝ) else 0)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let g1 : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦
    if 0 ≤ ⟪transformedFeature G X u, θ⟫_ℝ ∧
        0 ≤ ⟪transformedFeature G X v, θ⟫_ℝ then 1 else 0
  let g2 : Fin m → ℝ := fun z ↦ if z = j then 1 else 0
  let φ : EuclideanSpace ℝ (Fin d) × Fin m → ℝ := fun p ↦ g1 p.1 * g2 p.2
  have hmeas_g1 : Measurable g1 :=
    measurable_inner_nonneg_pair (transformedFeature G X u) (transformedFeature G X v)
  have hmeas_g2 : Measurable g2 := Measurable.of_discrete
  have hmeas_φ : Measurable φ := (hmeas_g1.comp measurable_fst).mul (hmeas_g2.comp measurable_snd)
  have hfun : (fun ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) ×
        ((Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) ↦
      maskEntry (ω.2.2 t) j r * g1 (ω.1 r)) = fun ω ↦ φ (ω.1 r, ω.2.2 t r) := by
    funext ω
    rw [maskEntry_def]
    exact mul_comm _ _
  have hpair_meas : Measurable (fun ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) ×
        ((Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) ↦ (ω.1 r, ω.2.2 t r)) :=
    ((measurable_pi_apply r).comp measurable_fst).prodMk
      ((measurable_pi_apply r).comp
        ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)))
  rw [hfun, ← integral_map hpair_meas.aemeasurable hmeas_φ.aestronglyMeasurable,
    gistMeasure_map_theta_prod_mask_coord hm t r]
  dsimp only [φ]
  rw [integral_prod_mul (f := g1) (g := g2), mul_comm]
  congr 1
  have hind : g2 = ({j} : Set (Fin m)).indicator 1 := by
    ext z
    simp [g2, Set.indicator_apply, eq_comm]
  rw [hind, integral_indicator_one (measurableSet_singleton j),
    uniformMaskMeasure_real_singleton hm j]

/-- Hoeffding concentration of finite-width subnetwork Gram entry `hSub` around `hInf` under
`gistMeasure` (`example_paper.tex:1424-1427`). -/
theorem gistMeasure_real_abs_hSub_sub_hInf_gt_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd₁ : 0 < d₁) (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    {s₀ : ℝ} (hs₀ : 0 ≤ s₀) (t : Fin T) (j : Fin m) (u v : V) :
    (gistMeasure d d₁ m T).real {ω | s₀ < |hSub G X (ω.2.2 t) j ω.1 u v - hInf G m X u v|} ≤
      2 * Real.exp (-2 * (d₁ : ℝ) * s₀ ^ 2) := by
  have : NeZero m := ⟨hm.ne'⟩
  let c : ℝ := ⟪transformedFeature G X u, transformedFeature G X v⟫_ℝ
  have hc_abs : |c| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hxhat_le u) (hxhat_le v) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  let g1 : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦
    if 0 ≤ ⟪transformedFeature G X u, θ⟫_ℝ ∧
        0 ≤ ⟪transformedFeature G X v, θ⟫_ℝ then 1 else 0
  let g2 : Fin m → ℝ := fun z ↦ if z = j then 1 else 0
  let φ : EuclideanSpace ℝ (Fin d) × Fin m → ℝ := fun p ↦ c * (g2 p.2 * g1 p.1)
  have hmeas_g1 : Measurable g1 :=
    measurable_inner_nonneg_pair (transformedFeature G X u) (transformedFeature G X v)
  have hmeas_φ : Measurable φ :=
    measurable_const.mul (((Measurable.of_discrete (f := g2)).comp measurable_snd).mul
      (hmeas_g1.comp measurable_fst))
  let W : Fin d₁ →
      ((Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) → ℝ :=
    fun r ω ↦ φ (ω.1 r, ω.2.2 t r)
  have hW_indep : iIndepFun W (gistMeasure d d₁ m T) :=
    iIndepFun_gistMeasure_theta_mask hm t (fun _ ↦ hmeas_φ)
  have hW_meas : ∀ r : Fin d₁, Measurable (W r) := fun r ↦
    hmeas_φ.comp (((measurable_pi_apply r).comp measurable_fst).prodMk
      ((measurable_pi_apply r).comp
        ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))))
  have hW_int : ∀ r : Fin d₁, (gistMeasure d d₁ m T)[W r] = hInf G m X u v := fun r ↦ by
    have hfun : W r = fun ω ↦ c * (maskEntry (ω.2.2 t) j r * g1 (ω.1 r)) := by
      funext ω; dsimp only [W, φ, g2]; rw [maskEntry_def]
    rw [hfun, integral_const_mul, integral_hSub_entry_eq_hInf G hm X t j r u v, hInf_apply]
    ring
  let a₀ : ℝ := min 0 c
  let b₀ : ℝ := a₀ + 1
  have hW_mem : ∀ r : Fin d₁, ∀ ω, W r ω ∈ Set.Icc a₀ b₀ := fun r ω ↦ by
    dsimp only [W, φ, g1, g2, a₀, b₀]
    set z : ℝ := (if ω.2.2 t r = j then (1 : ℝ) else 0) *
      (if 0 ≤ ⟪transformedFeature G X u, ω.1 r⟫_ℝ ∧
          0 ≤ ⟪transformedFeature G X v, ω.1 r⟫_ℝ then (1 : ℝ) else 0)
    have hz0 : 0 ≤ z := by dsimp only [z]; split_ifs <;> norm_num
    have hz1 : z ≤ 1 := by dsimp only [z]; split_ifs <;> norm_num
    have hc_mem := abs_le.mp hc_abs
    rcases le_total 0 c with hc0 | hc0
    · rw [min_eq_left hc0]
      exact ⟨mul_nonneg hc0 hz0, (mul_le_of_le_one_right hc0 hz1).trans (by linarith [hc_mem.2])⟩
    · rw [min_eq_right hc0]
      exact ⟨by nlinarith, (mul_nonpos_of_nonpos_of_nonneg hc0 hz0).trans (by linarith [hc_mem.1])⟩
  let μ := gistMeasure d d₁ m T
  let Y : Fin d₁ → _ → ℝ := fun r ω ↦ W r ω - hInf G m X u v
  have hY_subG : ∀ r : Fin d₁, HasSubgaussianMGF (Y r) ((1 / 2 : ℝ≥0) ^ 2) μ := fun r ↦ by
    have hnn : ‖b₀ - a₀‖₊ / 2 = (1 / 2 : ℝ≥0) := by
      dsimp only [b₀]
      rw [add_sub_cancel_left, nnNorm_one, one_div]
    have hsubG := hasSubgaussianMGF_of_mem_Icc (μ := μ) (hW_meas r).aemeasurable
      (Filter.Eventually.of_forall (hW_mem r))
    rw [hW_int r, hnn] at hsubG
    exact hsubG
  have hY_indep : iIndepFun Y μ :=
    hW_indep.comp (fun _ x ↦ x - hInf G m X u v) (fun _ ↦ measurable_id.sub_const _)
  have hnegY_indep : iIndepFun (fun r ω ↦ -Y r ω) μ :=
    hY_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hdiff_eq : ∀ ω, hSub G X (ω.2.2 t) j ω.1 u v - hInf G m X u v =
      (d₁ : ℝ)⁻¹ * ∑ r : Fin d₁, Y r ω := fun ω ↦ by
    rw [hSub_apply]
    have hd1_ne : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁.ne'
    have hsum_const : (d₁ : ℝ)⁻¹ * ∑ _r : Fin d₁, hInf G m X u v = hInf G m X u v := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ hd1_ne]
    calc
      (d₁ : ℝ)⁻¹ * c * ∑ r : Fin d₁, maskEntry (ω.2.2 t) j r * g1 (ω.1 r) - hInf G m X u v
        = (d₁ : ℝ)⁻¹ * (∑ r : Fin d₁, W r ω) -
            (d₁ : ℝ)⁻¹ * ∑ _r : Fin d₁, hInf G m X u v := by
          rw [hsum_const, mul_assoc, Finset.mul_sum]
          congr 2
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          dsimp only [W, φ, g2]
          rw [maskEntry_def]
      _ = (d₁ : ℝ)⁻¹ * ∑ r : Fin d₁, Y r ω := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hd1_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hsub_union : {ω | s₀ < |hSub G X (ω.2.2 t) j ω.1 u v - hInf G m X u v|} ⊆
      {ω | (d₁ : ℝ) * s₀ ≤ ∑ r : Fin d₁, Y r ω} ∪
      {ω | (d₁ : ℝ) * s₀ ≤ ∑ r : Fin d₁, (-Y r ω)} := by
    intro ω hω
    rw [mem_ofPred_eq, hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hd1_pos.le)] at hω
    have hlt : (d₁ : ℝ) * s₀ < |∑ r : Fin d₁, Y r ω| := (lt_inv_mul_iff₀ hd1_pos).mp hω
    rcases lt_abs.mp hlt with hpos | hneg
    · exact Or.inl hpos.le
    · refine Or.inr ?_
      simpa only [mem_ofPred_eq, Finset.sum_neg_distrib] using hneg.le
  have hupper := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep
    (s := (Finset.univ : Finset (Fin d₁))) (c := fun _ ↦ (1 / 2 : ℝ≥0) ^ 2)
    (fun r _ ↦ hY_subG r) (mul_nonneg hd1_pos.le hs₀)
  have hlower := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hnegY_indep
    (s := (Finset.univ : Finset (Fin d₁))) (c := fun _ ↦ (1 / 2 : ℝ≥0) ^ 2)
    (fun r _ ↦ (hY_subG r).neg) (mul_nonneg hd1_pos.le hs₀)
  have hexp_eq : -((d₁ : ℝ) * s₀) ^ 2 /
      (2 * (((∑ _r : Fin d₁, (1 / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ))) =
      -2 * (d₁ : ℝ) * s₀ ^ 2 := by
    have hd1_ne : (d₁ : ℝ) ≠ 0 := hd1_pos.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    field_simp [hd1_ne]
  rw [hexp_eq] at hupper hlower
  calc
    μ.real {ω | s₀ < |hSub G X (ω.2.2 t) j ω.1 u v - hInf G m X u v|}
      ≤ μ.real ({ω | (d₁ : ℝ) * s₀ ≤ ∑ r : Fin d₁, Y r ω} ∪
          {ω | (d₁ : ℝ) * s₀ ≤ ∑ r : Fin d₁, (-Y r ω)}) := measureReal_mono hsub_union
    _ ≤ μ.real {ω | (d₁ : ℝ) * s₀ ≤ ∑ r : Fin d₁, Y r ω} +
          μ.real {ω | (d₁ : ℝ) * s₀ ≤ ∑ r : Fin d₁, (-Y r ω)} := measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (d₁ : ℝ) * s₀ ^ 2) + Real.exp (-2 * (d₁ : ℝ) * s₀ ^ 2) :=
        add_le_add hupper hlower
    _ = 2 * Real.exp (-2 * (d₁ : ℝ) * s₀ ^ 2) := (two_mul _).symm

end KernelHoeffding

/-! ### 5. Gaussian Slab Anti-Concentration, Flip Bounds, and `KernelGoodEvent` -/

section FlipBoundsAndGoodEvent

private lemma measurableSet_inner_slab {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (x : E) (rTraj : ℝ) :
    MeasurableSet {θ : E | |⟪x, θ⟫_ℝ| ≤ rTraj * ‖x‖} :=
  (isClosed_le (innerSL ℝ x).continuous.abs continuous_const).measurableSet

/-- Gaussian slab anti-concentration: `P(|⟪x, θ⟫| ≤ rTraj ‖x‖) ≤ (4/5) rTraj` for `x ≠ 0` and
`0 ≤ rTraj`. -/
theorem stdGaussian_real_abs_inner_le_mul_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {x : E} (hx : x ≠ 0) {rTraj : ℝ} (hr : 0 ≤ rTraj) :
    (stdGaussian E).real {θ | |⟪x, θ⟫_ℝ| ≤ rTraj * ‖x‖} ≤ (4 / 5 : ℝ) * rTraj := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hmap : (stdGaussian E).map (innerSL ℝ x) =
      gaussianReal 0 (‖x‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal (innerSL ℝ x), integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm]
  let v : ℝ≥0 := (‖x‖ ^ 2).toNNReal
  have hv_coe : (v : ℝ) = ‖x‖ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hv_ne : v ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_eq_zero, hv_coe]
    exact (sq_pos_of_pos hnx).ne'
  let a : ℝ := rTraj * ‖x‖
  have ha : 0 ≤ a := mul_nonneg hr hnx.le
  have hpre : {θ : E | |⟪x, θ⟫_ℝ| ≤ a} = (innerSL ℝ x) ⁻¹' Set.Icc (-a) a := by
    ext θ
    simp only [mem_ofPred_eq, mem_preimage, mem_Icc, innerSL_apply_apply, abs_le]
  have hmeas_map : (stdGaussian E).real {θ | |⟪x, θ⟫_ℝ| ≤ a} =
      (gaussianReal 0 v).real (Set.Icc (-a) a) := by
    rw [hpre, Measure.real, Measure.real,
      ← Measure.map_apply (innerSL ℝ x).continuous.measurable measurableSet_Icc, hmap]
  rw [hmeas_map, Measure.real, gaussianReal_apply_eq_integral 0 hv_ne (Set.Icc (-a) a),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _)]
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (√(2 * Real.pi * (v : ℝ)))⁻¹)
      (Set.Icc (-a) a) volume :=
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have hmono : ∫ z in Set.Icc (-a) a, gaussianPDFReal 0 v z ≤
      ∫ _z in Set.Icc (-a) a, (√(2 * Real.pi * (v : ℝ)))⁻¹ := by
    refine setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn hconst_int
      measurableSet_Icc fun z _ ↦ ?_
    rw [gaussianPDFReal_def]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hval : ∫ _z in Set.Icc (-a) a, (√(2 * Real.pi * (v : ℝ)))⁻¹ =
      (2 / √(2 * Real.pi)) * rTraj := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith), hv_coe]
    have hsqrt : √(2 * Real.pi * ‖x‖ ^ 2) = √(2 * Real.pi) * ‖x‖ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hnx.le]
    rw [hsqrt]
    have hpi_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    dsimp only [a]
    field_simp [hnx.ne', hpi_pos.ne']
    ring
  have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
  have hsqrt_ge : (5 / 2 : ℝ) ≤ √(2 * Real.pi) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hcoef_le : 2 / √(2 * Real.pi) ≤ 4 / 5 := by
    have hpos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith
  exact hmono.trans (hval.le.trans (mul_le_mul_of_nonneg_right hcoef_le hr))

/-- Multiplicative Chernoff bound on the global near-boundary neuron count
(`example_paper.tex:1454-1456`). -/
theorem gistMeasure_real_global_flip_gt_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) {u : V} (hxhat_ne : transformedFeature G X u ≠ 0)
    {rTraj : ℝ} (hr : 0 ≤ rTraj) :
    (gistMeasure d d₁ m T).real
      {ω | 4 * (d₁ : ℝ) * rTraj <
        ∑ r : Fin d₁,
          if |⟪transformedFeature G X u, ω.1 r⟫_ℝ| ≤
            rTraj * ‖transformedFeature G X u‖ then (1 : ℝ) else 0} ≤
      Real.exp (-(d₁ : ℝ) * rTraj) := by
  have : NeZero m := ⟨hm.ne'⟩
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {θ | |⟪transformedFeature G X u, θ⟫_ℝ| ≤ rTraj * ‖transformedFeature G X u‖}
  have hS_meas : MeasurableSet S := measurableSet_inner_slab (transformedFeature G X u) rTraj
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦ if θ ∈ S then 1 else 0
  have hf_meas : Measurable f := Measurable.ite hS_meas measurable_const measurable_const
  let Z : Fin d₁ →
      ((Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) → ℝ :=
    fun r ω ↦ f (ω.1 r)
  have hZ_indep : iIndepFun Z (gistMeasure d d₁ m T) :=
    iIndepFun_gistMeasure_theta hm (fun _ ↦ hf_meas)
  have hZ_meas : ∀ r : Fin d₁, AEMeasurable (Z r) (gistMeasure d d₁ m T) := fun r ↦
    (hf_meas.comp ((measurable_pi_apply r).comp measurable_fst)).aemeasurable
  have hZ_01 : ∀ r : Fin d₁, ∀ᵐ ω ∂gistMeasure d d₁ m T, Z r ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by dsimp only [Z, f]; split_ifs <;> norm_num
  have hint_Z : ∀ r : Fin d₁, (gistMeasure d d₁ m T)[Z r] ≤ (4 / 5 : ℝ) * rTraj := fun r ↦ by
    have hmap := gistMeasure_map_theta_coord (d := d) (d₁ := d₁) (T := T) hm r
    have hmeas_map : Measurable (fun ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) ×
        ((Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) ↦ ω.1 r) :=
      (measurable_pi_apply r).comp measurable_fst
    have hind : f = S.indicator 1 := by
      ext θ
      simp [f, Set.indicator_apply]
    calc
      (gistMeasure d d₁ m T)[Z r]
        = ∫ θ : EuclideanSpace ℝ (Fin d), f θ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
          rw [← hmap, integral_map hmeas_map.aemeasurable hf_meas.aestronglyMeasurable]
      _ = (stdGaussian (EuclideanSpace ℝ (Fin d))).real S := by
          rw [hind, integral_indicator_one hS_meas]
      _ ≤ (4 / 5 : ℝ) * rTraj := stdGaussian_real_abs_inner_le_mul_norm_le hxhat_ne hr
  have hint_exp : Integrable (fun ω ↦ Real.exp (1 * ∑ r : Fin d₁, Z r ω))
      (gistMeasure d d₁ m T) :=
    hZ_indep.integrable_exp_mul_sum_of_ae_mem_Icc (s := Finset.univ)
      (fun r _ ↦ hZ_meas r) (fun r _ ↦ hZ_01 r) 1
  have hmgf := hZ_indep.mgf_sum_le_exp_mul_exp_sub_one (s := Finset.univ)
    (fun r _ ↦ hZ_meas r) (fun r _ ↦ hZ_01 r) 1
  have hmarkov := measure_ge_le_exp_mul_mgf (4 * (d₁ : ℝ) * rTraj) zero_le_one hint_exp
  have hsub : {ω | 4 * (d₁ : ℝ) * rTraj <
      ∑ r : Fin d₁,
        if |⟪transformedFeature G X u, ω.1 r⟫_ℝ| ≤
          rTraj * ‖transformedFeature G X u‖ then (1 : ℝ) else 0} ⊆
      {ω | 4 * (d₁ : ℝ) * rTraj ≤ ∑ r : Fin d₁, Z r ω} := by
    intro ω hω
    rw [mem_ofPred_eq] at hω
    exact hω.le
  calc
    (gistMeasure d d₁ m T).real {ω | 4 * (d₁ : ℝ) * rTraj <
        ∑ r : Fin d₁,
          if |⟪transformedFeature G X u, ω.1 r⟫_ℝ| ≤
            rTraj * ‖transformedFeature G X u‖ then (1 : ℝ) else 0}
      ≤ (gistMeasure d d₁ m T).real {ω | 4 * (d₁ : ℝ) * rTraj ≤ ∑ r : Fin d₁, Z r ω} :=
        measureReal_mono hsub
    _ ≤ Real.exp (-1 * (4 * (d₁ : ℝ) * rTraj)) *
          mgf (fun ω ↦ ∑ r : Fin d₁, Z r ω) (gistMeasure d d₁ m T) 1 := hmarkov
    _ ≤ Real.exp (-1 * (4 * (d₁ : ℝ) * rTraj)) *
          Real.exp ((∑ r : Fin d₁, (gistMeasure d d₁ m T)[Z r]) * (Real.exp 1 - 1)) := by
        gcongr
    _ = Real.exp (-1 * (4 * (d₁ : ℝ) * rTraj) +
          (∑ r : Fin d₁, (gistMeasure d d₁ m T)[Z r]) * (Real.exp 1 - 1)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(d₁ : ℝ) * rTraj) := by
        refine Real.exp_le_exp.mpr ?_
        have hexp0 : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
        have hexp2 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_three]
        have hsum_le : ∑ r : Fin d₁, (gistMeasure d d₁ m T)[Z r] ≤
            (d₁ : ℝ) * ((4 / 5 : ℝ) * rTraj) := by
          calc
            ∑ r : Fin d₁, (gistMeasure d d₁ m T)[Z r]
              ≤ ∑ _r : Fin d₁, (4 / 5 : ℝ) * rTraj := Finset.sum_le_sum fun r _ ↦ hint_Z r
            _ = (d₁ : ℝ) * ((4 / 5 : ℝ) * rTraj) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hprod_le : (∑ r : Fin d₁, (gistMeasure d d₁ m T)[Z r]) * (Real.exp 1 - 1) ≤
            (d₁ : ℝ) * ((4 / 5 : ℝ) * rTraj) * 2 :=
          mul_le_mul hsum_le hexp2 hexp0 (by positivity)
        have hd1_r : 0 ≤ (d₁ : ℝ) * rTraj := by positivity
        linarith

/-- Multiplicative Chernoff bound on the subnetwork near-boundary neuron count
(`example_paper.tex:1428-1431`). -/
theorem gistMeasure_real_sub_flip_gt_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) {u : V} (hxhat_ne : transformedFeature G X u ≠ 0)
    {rTraj : ℝ} (hr : 0 ≤ rTraj) (t : Fin T) (j : Fin m) :
    (gistMeasure d d₁ m T).real
      {ω | 3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ)) <
        ∑ r : Fin d₁,
          maskEntry (ω.2.2 t) j r *
            if |⟪transformedFeature G X u, ω.1 r⟫_ℝ| ≤
              rTraj * ‖transformedFeature G X u‖ then (1 : ℝ) else 0} ≤
      Real.exp (-((d₁ : ℝ) * rTraj / (10 * (m : ℝ)))) := by
  have : NeZero m := ⟨hm.ne'⟩
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {θ | |⟪transformedFeature G X u, θ⟫_ℝ| ≤ rTraj * ‖transformedFeature G X u‖}
  have hS_meas : MeasurableSet S := measurableSet_inner_slab (transformedFeature G X u) rTraj
  let g1 : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦ if θ ∈ S then 1 else 0
  let g2 : Fin m → ℝ := fun z ↦ if z = j then 1 else 0
  let φ : EuclideanSpace ℝ (Fin d) × Fin m → ℝ := fun p ↦ g2 p.2 * g1 p.1
  have hmeas_g1 : Measurable g1 :=
    Measurable.ite hS_meas (measurable_const (a := (1 : ℝ))) (measurable_const (a := (0 : ℝ)))
  have hmeas_φ : Measurable φ :=
    ((Measurable.of_discrete (f := g2)).comp measurable_snd).mul (hmeas_g1.comp measurable_fst)
  let Y : Fin d₁ →
      ((Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) → ℝ :=
    fun r ω ↦ φ (ω.1 r, ω.2.2 t r)
  have hY_indep : iIndepFun Y (gistMeasure d d₁ m T) :=
    iIndepFun_gistMeasure_theta_mask hm t (fun _ ↦ hmeas_φ)
  have hY_meas : ∀ r : Fin d₁, AEMeasurable (Y r) (gistMeasure d d₁ m T) := fun r ↦
    (hmeas_φ.comp (((measurable_pi_apply r).comp measurable_fst).prodMk
      ((measurable_pi_apply r).comp
        ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))))).aemeasurable
  have hY_01 : ∀ r : Fin d₁, ∀ᵐ ω ∂gistMeasure d d₁ m T, Y r ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [Y, φ, g1, g2]
      split_ifs <;> norm_num
  have hint_Y : ∀ r : Fin d₁, (gistMeasure d d₁ m T)[Y r] ≤ (4 / 5 : ℝ) * rTraj / (m : ℝ) :=
    fun r ↦ by
    have hmap := gistMeasure_map_theta_prod_mask_coord (d := d) (d₁ := d₁) hm t r
    have hpair_meas : Measurable (fun ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) ×
        ((Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) ↦ (ω.1 r, ω.2.2 t r)) :=
      ((measurable_pi_apply r).comp measurable_fst).prodMk
        ((measurable_pi_apply r).comp
          ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)))
    have h1 : g1 = S.indicator 1 := by ext θ; simp [g1, Set.indicator_apply]
    have h2 : g2 = ({j} : Set (Fin m)).indicator 1 := by
      ext z; simp [g2, Set.indicator_apply, eq_comm]
    calc
      (gistMeasure d d₁ m T)[Y r]
        = ∫ p : EuclideanSpace ℝ (Fin d) × Fin m, φ p
            ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (uniformMaskMeasure m)) := by
          rw [← hmap, integral_map hpair_meas.aemeasurable hmeas_φ.aestronglyMeasurable]
      _ = (∫ θ : EuclideanSpace ℝ (Fin d), g1 θ ∂stdGaussian (EuclideanSpace ℝ (Fin d))) *
            (∫ z : Fin m, g2 z ∂uniformMaskMeasure m) := by
          have hφ_swap : φ = fun p ↦ g1 p.1 * g2 p.2 := funext fun p ↦ mul_comm _ _
          rw [hφ_swap, integral_prod_mul (f := g1) (g := g2)]
      _ = (stdGaussian (EuclideanSpace ℝ (Fin d))).real S * (m : ℝ)⁻¹ := by
          rw [h1, h2, integral_indicator_one hS_meas,
            integral_indicator_one (measurableSet_singleton j),
            uniformMaskMeasure_real_singleton hm j]
      _ ≤ ((4 / 5 : ℝ) * rTraj) * (m : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (stdGaussian_real_abs_inner_le_mul_norm_le hxhat_ne hr) (by positivity)
      _ = (4 / 5 : ℝ) * rTraj / (m : ℝ) := (div_eq_mul_inv _ _).symm
  have hint_exp : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * ∑ r : Fin d₁, Y r ω))
      (gistMeasure d d₁ m T) :=
    hY_indep.integrable_exp_mul_sum_of_ae_mem_Icc (s := Finset.univ)
      (fun r _ ↦ hY_meas r) (fun r _ ↦ hY_01 r) (1 / 2)
  have hmgf := hY_indep.mgf_sum_le_exp_mul_exp_sub_one (s := Finset.univ)
    (fun r _ ↦ hY_meas r) (fun r _ ↦ hY_01 r) (1 / 2)
  have hmarkov := measure_ge_le_exp_mul_mgf (3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hint_exp
  have hsub : {ω | 3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ)) <
      ∑ r : Fin d₁,
        maskEntry (ω.2.2 t) j r *
          if |⟪transformedFeature G X u, ω.1 r⟫_ℝ| ≤
            rTraj * ‖transformedFeature G X u‖ then (1 : ℝ) else 0} ⊆
      {ω | 3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ)) ≤ ∑ r : Fin d₁, Y r ω} := by
    intro ω hω
    rw [mem_ofPred_eq] at hω
    refine hω.le.trans_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
    simp only [Y, φ, g1, g2, S, maskEntry_def, mem_ofPred_eq]
  have hexp_half : Real.exp (1 / 2 : ℝ) < 33 / 20 := by
    by_contra hge
    push Not at hge
    have hsq : (33 / 20 : ℝ) ^ 2 ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hge 2
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq
    linarith [Real.exp_one_lt_d9]
  calc
    (gistMeasure d d₁ m T).real {ω | 3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ)) <
        ∑ r : Fin d₁,
          maskEntry (ω.2.2 t) j r *
            if |⟪transformedFeature G X u, ω.1 r⟫_ℝ| ≤
              rTraj * ‖transformedFeature G X u‖ then (1 : ℝ) else 0}
      ≤ (gistMeasure d d₁ m T).real
          {ω | 3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ)) ≤ ∑ r : Fin d₁, Y r ω} :=
        measureReal_mono hsub
    _ ≤ Real.exp (-(1 / 2 : ℝ) * (3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ)))) *
          mgf (fun ω ↦ ∑ r : Fin d₁, Y r ω) (gistMeasure d d₁ m T) (1 / 2) := hmarkov
    _ ≤ Real.exp (-(1 / 2 : ℝ) * (3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ)))) *
          Real.exp ((∑ r : Fin d₁, (gistMeasure d d₁ m T)[Y r]) * (Real.exp (1 / 2) - 1)) := by
        gcongr
    _ = Real.exp (-(1 / 2 : ℝ) * (3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ))) +
          (∑ r : Fin d₁, (gistMeasure d d₁ m T)[Y r]) * (Real.exp (1 / 2) - 1)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (-((d₁ : ℝ) * rTraj / (10 * (m : ℝ)))) := by
        refine Real.exp_le_exp.mpr ?_
        have hexp0 : 0 ≤ Real.exp (1 / 2 : ℝ) - 1 :=
          sub_nonneg.mpr (Real.one_le_exp (by norm_num))
        have hexp_ub : Real.exp (1 / 2 : ℝ) - 1 ≤ 13 / 20 := by linarith
        have hsum_le : ∑ r : Fin d₁, (gistMeasure d d₁ m T)[Y r] ≤
            (4 / 5 : ℝ) * ((d₁ : ℝ) * rTraj / (m : ℝ)) := by
          calc
            ∑ r : Fin d₁, (gistMeasure d d₁ m T)[Y r]
              ≤ ∑ _r : Fin d₁, (4 / 5 : ℝ) * rTraj / (m : ℝ) :=
                Finset.sum_le_sum fun r _ ↦ hint_Y r
            _ = (4 / 5 : ℝ) * ((d₁ : ℝ) * rTraj / (m : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
        have hprod_le : (∑ r : Fin d₁, (gistMeasure d d₁ m T)[Y r]) * (Real.exp (1 / 2) - 1) ≤
            ((4 / 5 : ℝ) * ((d₁ : ℝ) * rTraj / (m : ℝ))) * (13 / 20) :=
          mul_le_mul hsum_le hexp_ub hexp0 (by positivity)
        have hq_nn : 0 ≤ (d₁ : ℝ) * rTraj / (m : ℝ) := by positivity
        have halg : -((d₁ : ℝ) * rTraj / (10 * (m : ℝ))) =
            -(1 / 10 : ℝ) * ((d₁ : ℝ) * rTraj / (m : ℝ)) := by ring
        rw [halg]
        linarith

/-- Union failure probability bound for `KernelGoodEvent` under `gistMeasure`. -/
theorem gistMeasure_kernelGoodEvent_compl_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd₁ : 0 < d₁) (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0) {s₀ rTraj : ℝ} (hs₀ : 0 ≤ s₀)
    (hrTraj : 0 ≤ rTraj) :
    (gistMeasure d d₁ m T).real {ω | ¬KernelGoodEvent G X s₀ rTraj ω.1 ω.2.2} ≤
      2 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 * Real.exp (-2 * d₁ * s₀ ^ 2) +
        (Fintype.card V : ℝ) * Real.exp (-d₁ * rTraj) +
        (T : ℝ) * m * (Fintype.card V : ℝ) * Real.exp (-d₁ * rTraj / (10 * m)) := by
  have : NeZero m := ⟨hm.ne'⟩
  let μ := gistMeasure d d₁ m T
  let E1 : Fin T → Fin m → V → V → Set _ := fun t j u v ↦
    {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) ×
        ((Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) |
      s₀ < |hSub G X (ω.2.2 t) j ω.1 u v - hInf G m X u v|}
  let E2 : V → Set _ := fun u ↦
    {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) ×
        ((Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) |
      4 * (d₁ : ℝ) * rTraj <
        ∑ r : Fin d₁,
          if |⟪transformedFeature G X u, ω.1 r⟫_ℝ| ≤
            rTraj * ‖transformedFeature G X u‖ then (1 : ℝ) else 0}
  let E3 : Fin T → Fin m → V → Set _ := fun t j u ↦
    {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) ×
        ((Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) |
      3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ)) <
        ∑ r : Fin d₁,
          maskEntry (ω.2.2 t) j r *
            if |⟪transformedFeature G X u, ω.1 r⟫_ℝ| ≤
              rTraj * ‖transformedFeature G X u‖ then (1 : ℝ) else 0}
  have hsub : {ω | ¬KernelGoodEvent G X s₀ rTraj ω.1 ω.2.2} ⊆
      ((⋃ t : Fin T, ⋃ j : Fin m, ⋃ u : V, ⋃ v : V, E1 t j u v) ∪ (⋃ u : V, E2 u)) ∪
        (⋃ t : Fin T, ⋃ j : Fin m, ⋃ u : V, E3 t j u) := by
    intro ω hω
    rw [mem_ofPred_eq, kernelGoodEvent_iff] at hω
    push Not at hω
    by_cases h1 : ∀ t : Fin T, ∀ j : Fin m, ∀ u v : V,
        |hSub G X (ω.2.2 t) j ω.1 u v - hInf G m X u v| ≤ s₀
    · obtain hrest := hω h1
      by_cases h2 : ∀ u : V,
          (∑ r : Fin d₁,
            if |⟪transformedFeature G X u, ω.1 r⟫_ℝ| ≤
              rTraj * ‖transformedFeature G X u‖ then (1 : ℝ) else 0) ≤
            4 * (d₁ : ℝ) * rTraj
      · obtain ⟨t, j, u, h3⟩ := hrest h2
        exact Or.inr (mem_iUnion.2 ⟨t, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨u, h3⟩⟩⟩)
      · push Not at h2
        obtain ⟨u, hu⟩ := h2
        exact Or.inl (Or.inr (mem_iUnion.2 ⟨u, hu⟩))
    · push Not at h1
      obtain ⟨t, j, u, v, huv⟩ := h1
      exact Or.inl (Or.inl
        (mem_iUnion.2 ⟨t, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨v, huv⟩⟩⟩⟩))
  have hbd1 : μ.real (⋃ t : Fin T, ⋃ j : Fin m, ⋃ u : V, ⋃ v : V, E1 t j u v) ≤
      2 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 * Real.exp (-2 * d₁ * s₀ ^ 2) := by
    calc
      μ.real (⋃ t : Fin T, ⋃ j : Fin m, ⋃ u : V, ⋃ v : V, E1 t j u v)
        ≤ ∑ t : Fin T, μ.real (⋃ j : Fin m, ⋃ u : V, ⋃ v : V, E1 t j u v) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ t : Fin T, ∑ j : Fin m, μ.real (⋃ u : V, ⋃ v : V, E1 t j u v) :=
          Finset.sum_le_sum fun t _ ↦ measureReal_iUnion_fintype_le _
      _ ≤ ∑ t : Fin T, ∑ j : Fin m, ∑ u : V, μ.real (⋃ v : V, E1 t j u v) :=
          Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ measureReal_iUnion_fintype_le _
      _ ≤ ∑ t : Fin T, ∑ j : Fin m, ∑ u : V, ∑ v : V, μ.real (E1 t j u v) :=
          Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun u _ ↦
            measureReal_iUnion_fintype_le _
      _ ≤ ∑ _t : Fin T, ∑ _j : Fin m, ∑ _u : V, ∑ _v : V,
            2 * Real.exp (-2 * (d₁ : ℝ) * s₀ ^ 2) :=
          Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun u _ ↦
            Finset.sum_le_sum fun v _ ↦
              gistMeasure_real_abs_hSub_sub_hInf_gt_le G hd₁ hm X hxhat_le hs₀ t j u v
      _ = 2 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 * Real.exp (-2 * d₁ * s₀ ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hbd2 : μ.real (⋃ u : V, E2 u) ≤ (Fintype.card V : ℝ) * Real.exp (-d₁ * rTraj) := by
    calc
      μ.real (⋃ u : V, E2 u)
        ≤ ∑ u : V, μ.real (E2 u) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _u : V, Real.exp (-(d₁ : ℝ) * rTraj) :=
          Finset.sum_le_sum fun u _ ↦
            gistMeasure_real_global_flip_gt_le G hm X (hxhat_ne u) hrTraj
      _ = (Fintype.card V : ℝ) * Real.exp (-d₁ * rTraj) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hbd3 : μ.real (⋃ t : Fin T, ⋃ j : Fin m, ⋃ u : V, E3 t j u) ≤
      (T : ℝ) * m * (Fintype.card V : ℝ) * Real.exp (-d₁ * rTraj / (10 * m)) := by
    calc
      μ.real (⋃ t : Fin T, ⋃ j : Fin m, ⋃ u : V, E3 t j u)
        ≤ ∑ t : Fin T, μ.real (⋃ j : Fin m, ⋃ u : V, E3 t j u) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ t : Fin T, ∑ j : Fin m, μ.real (⋃ u : V, E3 t j u) :=
          Finset.sum_le_sum fun t _ ↦ measureReal_iUnion_fintype_le _
      _ ≤ ∑ t : Fin T, ∑ j : Fin m, ∑ u : V, μ.real (E3 t j u) :=
          Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ measureReal_iUnion_fintype_le _
      _ ≤ ∑ _t : Fin T, ∑ _j : Fin m, ∑ _u : V,
            Real.exp (-((d₁ : ℝ) * rTraj / (10 * (m : ℝ)))) :=
          Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun u _ ↦
            gistMeasure_real_sub_flip_gt_le G hm X (hxhat_ne u) hrTraj t j
      _ = (T : ℝ) * m * (Fintype.card V : ℝ) * Real.exp (-d₁ * rTraj / (10 * m)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hexp : -((d₁ : ℝ) * rTraj / (10 * (m : ℝ))) =
              -(d₁ : ℝ) * rTraj / (10 * (m : ℝ)) := by ring
          rw [hexp]
          ring
  calc
    μ.real {ω | ¬KernelGoodEvent G X s₀ rTraj ω.1 ω.2.2}
      ≤ μ.real (((⋃ t : Fin T, ⋃ j : Fin m, ⋃ u : V, ⋃ v : V, E1 t j u v) ∪
          (⋃ u : V, E2 u)) ∪ (⋃ t : Fin T, ⋃ j : Fin m, ⋃ u : V, E3 t j u)) :=
        measureReal_mono hsub
    _ ≤ μ.real ((⋃ t : Fin T, ⋃ j : Fin m, ⋃ u : V, ⋃ v : V, E1 t j u v) ∪
          (⋃ u : V, E2 u)) +
          μ.real (⋃ t : Fin T, ⋃ j : Fin m, ⋃ u : V, E3 t j u) :=
        measureReal_union_le _ _
    _ ≤ μ.real (⋃ t : Fin T, ⋃ j : Fin m, ⋃ u : V, ⋃ v : V, E1 t j u v) +
          μ.real (⋃ u : V, E2 u) +
          μ.real (⋃ t : Fin T, ⋃ j : Fin m, ⋃ u : V, E3 t j u) :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ 2 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 * Real.exp (-2 * d₁ * s₀ ^ 2) +
          (Fintype.card V : ℝ) * Real.exp (-d₁ * rTraj) +
          (T : ℝ) * m * (Fintype.card V : ℝ) * Real.exp (-d₁ * rTraj / (10 * m)) :=
        add_le_add (add_le_add hbd1 hbd2) hbd3

end FlipBoundsAndGoodEvent

end Papers.arxiv_2102_10424

end
