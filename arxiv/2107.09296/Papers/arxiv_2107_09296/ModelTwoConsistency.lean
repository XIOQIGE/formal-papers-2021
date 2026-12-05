module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Greenshtein, Ya'acov Ritov,
   "Generalized maximum likelihood estimation of the mean of parameters of mixtures, with
   applications to sampling", arXiv:2107.09296, https://arxiv.org/abs/2107.09296. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2107_09296.PoissonIdentifiability

import PaperLib.MeasureTheory.Integral.WeakSemicontinuity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.StrongLaw

/-!
# Model (ii) GMLE Weak Consistency and Functional Consistency (`arXiv:2107.09296`, Section 3.1.1)

This module formalizes Section 3.1.1 of Eitan Greenshtein and Ya'acov Ritov,
*Generalized maximum likelihood estimation of the mean of parameters of mixtures, with applications
to sampling* (`arXiv:2107.09296`):

* `avg_div_mixingDensity_le_one_of_isGMLE`: Lindsay's first-order optimality inequality for any
  generalized maximum likelihood estimator (GMLE).
* `tendsto_bivPoisson_gmle_of_empFreq`: deterministic weak consistency of bivariate independent
  Poisson GMLEs whenever empirical frequencies converge pointwise to the true mixture density.
* `theorem_modelTwo_gmle_weak_consistency`: Theorem 1, almost-sure weak
  consistency of $\hat{G}_\xi$ in Model (ii) under i.i.d. observations.
* `corollary_modelTwo_eta_consistency` and `corollary_modelTwo_eta_consistency_ae_continuous`:
  Corollary 1, consistency of $E_{\hat{G}}[\eta(\theta)]$ for bounded continuous (and bounded
  $G_\xi$-a.e. continuous) functions $\eta(\theta) = \psi(\xi_1, \xi_2)$.
* `psiEps` and `theorem_modelTwo_mean_p_consistency`: consistency of $E_{\hat{G}}[p]$ for
  $E_G[p]$ in Model (ii) whenever $G(\{\lambda = 0\}) = 0$, proved via the paper's
  $\psi_\varepsilon$ sandwich approximation.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_09296

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal unitInterval BigOperators

/-! ### Section 1: Lindsay's First-Order GMLE Optimality Inequality -/

/-- Lindsay's first-order optimality inequality for a GMLE: for any finite nonempty sample `w`,
nonnegative kernel `f`, GMLE `G` with positive sample mixture densities, and any probability
measure `H` integrating `f (w i)`, the average likelihood ratio satisfies
$\frac{1}{n} \sum_{i=1}^n \frac{f_H(w_i)}{f_G(w_i)} \le 1$. -/
theorem avg_div_mixingDensity_le_one_of_isGMLE
    {ι Y Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {f : Y → Θ → ℝ} {w : ι → Y} {G H : ProbabilityMeasure Θ}
    (hf_nn : ∀ i θ, 0 ≤ f (w i) θ)
    (hG_pos : ∀ i, 0 < mixingDensity f G (w i))
    (hG_int : ∀ i, Integrable (f (w i)) (G : Measure Θ))
    (hH_int : ∀ i, Integrable (f (w i)) (H : Measure Θ))
    (hG : IsGMLE f w G) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, mixingDensity f H (w i) / mixingDensity f G (w i) ≤ 1 := by
  let a : ι → ℝ := fun i ↦ mixingDensity f G (w i)
  let b : ι → ℝ := fun i ↦ mixingDensity f H (w i)
  have hb_nn : ∀ i, 0 ≤ b i := fun i ↦ mixingDensity_nonneg (hf_nn i)
  let φ : ℝ → ℝ := fun t ↦ ∑ i, Real.log ((1 - t) * a i + t * b i)
  have hφ_le : ∀ t ∈ Ioo (0 : ℝ) 1, φ t ≤ φ 0 := by
    intro t ht
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr (le_of_lt ht.2)
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have hab : ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
      rw [← ENNReal.ofReal_add h1t ht0]
      simp
    let Gt : ProbabilityMeasure Θ := G.convexComb hab H
    have hGt_dens : ∀ i, mixingDensity f Gt (w i) = (1 - t) * a i + t * b i := fun i ↦ by
      rw [mixingDensity_convexComb hab (hG_int i) (hH_int i),
        ENNReal.toReal_ofReal h1t, ENNReal.toReal_ofReal ht0]
    have hGt_pos : ∀ i, 0 < mixingDensity f Gt (w i) := fun i ↦ by
      rw [hGt_dens i]
      linarith [mul_pos (sub_pos.mpr ht.2) (hG_pos i), mul_nonneg ht0 (hb_nn i)]
    have hlik : mixtureLikelihood f w Gt ≤ mixtureLikelihood f w G := (isGMLE_iff.mp hG) Gt
    rw [← exp_mixtureLogLikelihood hGt_pos, ← exp_mixtureLogLikelihood hG_pos,
      Real.exp_le_exp] at hlik
    simpa [φ, mixtureLogLikelihood_def, hGt_dens] using hlik
  have hderiv : HasDerivAt φ (∑ i, (b i - a i) / a i) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * a i) (-a i) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const (a i)
    have h2 : HasDerivAt (fun t : ℝ ↦ t * b i) (b i) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (b i)
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * a i + t * b i) (b i - a i) 0 := by
      simpa [sub_eq_add_neg, add_comm] using h1.fun_add h2
    have hval : (1 - (0 : ℝ)) * a i + (0 : ℝ) * b i ≠ 0 := by simpa using ne_of_gt (hG_pos i)
    simpa using hlin.log hval
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0)) (𝓝[>] 0)
      (𝓝 (∑ i, (b i - a i) / a i)) := by
    simpa [slope_def_field, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
  have hnonpos : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (φ t - φ 0) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht.1))
      (sub_nonpos.mpr (hφ_le t ht))
  have hsum_le : ∑ i, (b i - a i) / a i ≤ 0 := le_of_tendsto hslope hnonpos
  have hrew : ∑ i, (b i - a i) / a i = (∑ i, b i / a i) - (Fintype.card ι : ℝ) := by
    have hterm : ∀ i, (b i - a i) / a i = b i / a i - 1 := fun i ↦ by
      rw [sub_div, div_self (ne_of_gt (hG_pos i))]
    simp [hterm]
  rw [hrew, sub_nonpos] at hsum_le
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), mul_one]
  exact hsum_le

/-! ### Section 2: Deterministic Bivariate Poisson GMLE Weak Consistency -/

private lemma integrable_bivPoissonKernel (G : ProbabilityMeasure (ℝ≥0 × ℝ≥0)) (x : ℕ × ℕ) :
    Integrable (bivPoissonKernel x) (G : Measure (ℝ≥0 × ℝ≥0)) :=
  Integrable.of_bound (continuous_bivPoissonKernel x).aestronglyMeasurable 1
    (ae_of_all _ fun ξ ↦ by
      rw [Real.norm_of_nonneg (bivPoissonKernel_nonneg x ξ)]
      exact bivPoissonKernel_le_one x ξ)

private lemma mixingDensity_compactBivPoissonKernel_map_expEmbed
    (G : ProbabilityMeasure (ℝ≥0 × ℝ≥0)) (x : ℕ × ℕ) :
    mixingDensity compactBivPoissonKernel (G.map expEmbed) x =
      mixingDensity bivPoissonKernel G x := by
  rw [mixingDensity_apply, mixingDensity_apply, ProbabilityMeasure.toMeasure_map,
    integral_map measurable_expEmbed.aemeasurable
      (continuous_compactBivPoissonKernel x).aestronglyMeasurable]
  congr 1
  funext ξ
  exact compactBivPoissonKernel_expEmbed x ξ

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ ∧
      ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hi_int : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_insert hi]
      exact hi_int.add hs_int
    · simp_rw [Finset.sum_insert hi]
      rw [integral_add hi_int hs_int, hs_eq]

private lemma tendsto_finset_sum_real {α β : Type*} {l : Filter β} (s : Finset α)
    {f : α → β → ℝ} {a : α → ℝ} (hf : ∀ c ∈ s, Tendsto (f c) l (𝓝 (a c))) :
    Tendsto (fun b ↦ ∑ c ∈ s, f c b) l (𝓝 (∑ c ∈ s, a c)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert c s hc ih =>
    have hc_lim := hf c (Finset.mem_insert_self c s)
    have hs_lim := ih fun d hd ↦ hf d (Finset.mem_insert_of_mem hd)
    simpa [Finset.sum_insert hc] using hc_lim.add hs_lim

private lemma summable_mixingDensity_compactBivPoissonKernel
    (H : ProbabilityMeasure (I × I)) :
    Summable (mixingDensity compactBivPoissonKernel H) := by
  refine summable_of_sum_le (c := 1)
    (fun x ↦ mixingDensity_nonneg (compactBivPoissonKernel_nonneg x)) fun F ↦ ?_
  have hint : ∀ x ∈ F, Integrable (compactBivPoissonKernel x) (H : Measure (I × I)) :=
    fun x _ ↦ (continuous_compactBivPoissonKernel x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨hsum_int, hsum_eq⟩ := integral_finset_sum_real F hint
  calc ∑ x ∈ F, mixingDensity compactBivPoissonKernel H x
      = ∫ u, (∑ x ∈ F, compactBivPoissonKernel x u) ∂(H : Measure (I × I)) := by
          simp_rw [mixingDensity_apply]
          exact hsum_eq.symm
    _ ≤ ∫ _ : I × I, (1 : ℝ) ∂(H : Measure (I × I)) := by
          refine integral_mono hsum_int (integrable_const 1) fun u ↦ ?_
          have hsum := hasSum_compactBivPoissonKernel u
          have hle := hsum.summable.sum_le_tsum F
            (fun x _ ↦ compactBivPoissonKernel_nonneg x u)
          rw [hsum.tsum_eq] at hle
          split_ifs at hle <;> linarith
    _ = 1 := by simp

private lemma hasSum_mixingDensity_bivPoissonKernel (G : ProbabilityMeasure (ℝ≥0 × ℝ≥0)) :
    HasSum (mixingDensity bivPoissonKernel G) 1 := by
  have heq : mixingDensity bivPoissonKernel G =
      mixingDensity compactBivPoissonKernel (G.map expEmbed) :=
    funext fun x ↦ (mixingDensity_compactBivPoissonKernel_map_expEmbed G x).symm
  rw [heq]
  have hsum := summable_mixingDensity_compactBivPoissonKernel (G.map expEmbed)
  have htsum := tsum_mixingDensity_compactBivPoissonKernel (G.map expEmbed)
  let s : Set (I × I) := {u | 0 < (u.1 : ℝ) ∧ 0 < (u.2 : ℝ)}
  have hs_meas : MeasurableSet s :=
    ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))).measurableSet
  have hpre : expEmbed ⁻¹' s = Set.univ := by
    ext ξ
    exact ⟨fun _ ↦ trivial, fun _ ↦ expEmbed_pos ξ⟩
  have hreal : ((G.map expEmbed : ProbabilityMeasure (I × I)) : Measure (I × I)).real s = 1 := by
    rw [Measure.real, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply measurable_expEmbed hs_meas, hpre, measure_univ, ENNReal.toReal_one]
  rw [hreal] at htsum
  rw [← htsum]
  exact hsum.hasSum

private lemma continuousAt_negLogProj_of_pos {u : I × I}
    (hu : 0 < (u.1 : ℝ) ∧ 0 < (u.2 : ℝ)) :
    ContinuousAt negLogProj u := by
  rw [negLogProj_def]
  have h1 : ContinuousAt (fun v : I × I ↦ Real.toNNReal (-Real.log (v.1 : ℝ))) u := by
    have hlog : ContinuousAt (fun v : I × I ↦ Real.log (v.1 : ℝ)) u :=
      ContinuousAt.comp (g := Real.log) (f := fun v : I × I ↦ (v.1 : ℝ))
        (Real.continuousAt_log (ne_of_gt hu.1))
        (continuous_subtype_val.comp continuous_fst).continuousAt
    exact continuous_real_toNNReal.continuousAt.comp hlog.neg
  have h2 : ContinuousAt (fun v : I × I ↦ Real.toNNReal (-Real.log (v.2 : ℝ))) u := by
    have hlog : ContinuousAt (fun v : I × I ↦ Real.log (v.2 : ℝ)) u :=
      ContinuousAt.comp (g := Real.log) (f := fun v : I × I ↦ (v.2 : ℝ))
        (Real.continuousAt_log (ne_of_gt hu.2))
        (continuous_subtype_val.comp continuous_snd).continuousAt
    exact continuous_real_toNNReal.continuousAt.comp hlog.neg
  exact h1.prodMk h2

private lemma preimage_closure_image_expEmbed_eq {F : Set (ℝ≥0 × ℝ≥0)} (hF : IsClosed F) :
    expEmbed ⁻¹' closure (expEmbed '' F) = F := by
  ext ξ
  constructor
  · intro hξ
    change expEmbed ξ ∈ closure (expEmbed '' F) at hξ
    have hcont : ContinuousAt negLogProj (expEmbed ξ) :=
      continuousAt_negLogProj_of_pos (expEmbed_pos ξ)
    have hmem : negLogProj (expEmbed ξ) ∈ closure (negLogProj '' (expEmbed '' F)) := by
      rw [mem_closure_iff_nhds] at hξ ⊢
      intro V hV
      obtain ⟨y, hyV, hyF⟩ := hξ (negLogProj ⁻¹' V) (hcont.preimage_mem_nhds hV)
      exact ⟨negLogProj y, hyV, ⟨y, hyF, rfl⟩⟩
    have himg : negLogProj '' (expEmbed '' F) = F := by
      ext η
      exact ⟨fun ⟨_, ⟨ζ, hζ, rfl⟩, h⟩ ↦ by simpa [← h] using hζ,
        fun hη ↦ ⟨expEmbed η, ⟨η, hη, rfl⟩, negLogProj_expEmbed η⟩⟩
    rw [negLogProj_expEmbed, himg, hF.closure_eq] at hmem
    exact hmem
  · intro hξ
    exact subset_closure ⟨ξ, hξ, rfl⟩

/-- Deterministic weak consistency of the bivariate independent Poisson GMLE: whenever the
empirical frequencies of samples `w n : Fin (n + 1) → ℕ × ℕ` converge pointwise to the true
mixture density `mixingDensity bivPoissonKernel G₀` and every observed outcome has positive true
mixture density, any sequence of GMLEs `Ghat n` converges weakly to `G₀`. -/
theorem tendsto_bivPoisson_gmle_of_empFreq
    (G₀ : ProbabilityMeasure (ℝ≥0 × ℝ≥0))
    (w : (n : ℕ) → Fin (n + 1) → ℕ × ℕ)
    (Ghat : ℕ → ProbabilityMeasure (ℝ≥0 × ℝ≥0))
    (hGMLE : ∀ n, IsGMLE bivPoissonKernel (w n) (Ghat n))
    (hpos : ∀ n i, 0 < mixingDensity bivPoissonKernel G₀ (w n i))
    (hemp : ∀ x : ℕ × ℕ, Tendsto
      (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ *
        ((Finset.univ.filter fun i : Fin (n + 1) ↦ w n i = x).card : ℝ)))
      atTop (𝓝 (mixingDensity bivPoissonKernel G₀ x))) :
    Tendsto Ghat atTop (𝓝 G₀) := by
  let μn : ℕ → ProbabilityMeasure (I × I) := fun n ↦ (Ghat n).map expEmbed
  let μ₀ : ProbabilityMeasure (I × I) := G₀.map expEmbed
  let f₀ : ℕ × ℕ → ℝ := mixingDensity bivPoissonKernel G₀
  let fn : ℕ → ℕ × ℕ → ℝ := fun n ↦ mixingDensity bivPoissonKernel (Ghat n)
  let empFreq : ℕ → ℕ × ℕ → ℝ := fun n x ↦
    (n + 1 : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin (n + 1) ↦ w n i = x).card : ℝ)
  have hfn_pos : ∀ n i, 0 < fn n (w n i) := fun n i ↦
    (hGMLE n).mixingDensity_pos (fun j ξ ↦ bivPoissonKernel_nonneg (w n j) ξ) ⟨G₀, hpos n⟩ i
  have hlindsay_box : ∀ (n : ℕ) (F : Finset (ℕ × ℕ)),
      ∑ x ∈ F, empFreq n x * (f₀ x / fn n x) ≤ 1 := by
    intro n F
    have havg := avg_div_mixingDensity_le_one_of_isGMLE
      (hf_nn := fun i ξ ↦ bivPoissonKernel_nonneg (w n i) ξ)
      (hG_pos := hfn_pos n)
      (hG_int := fun i ↦ integrable_bivPoissonKernel (Ghat n) (w n i))
      (hH_int := fun i ↦ integrable_bivPoissonKernel G₀ (w n i))
      (hGMLE n)
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at havg
    have hgroup : ∀ x : ℕ × ℕ,
        empFreq n x * (f₀ x / fn n x) =
          (n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ w n i = x),
            f₀ (w n i) / fn n (w n i) := by
      intro x
      have hcongr :
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ w n i = x),
            f₀ (w n i) / fn n (w n i) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ w n i = x),
            f₀ x / fn n x :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hdisj : Set.PairwiseDisjoint (F : Set (ℕ × ℕ))
        (fun x ↦ Finset.univ.filter (fun i : Fin (n + 1) ↦ w n i = x)) := by
      intro x _ y _ hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hix hiy
      exact hxy ((Finset.mem_filter.mp hix).2.symm.trans (Finset.mem_filter.mp hiy).2)
    calc ∑ x ∈ F, empFreq n x * (f₀ x / fn n x)
        = (n + 1 : ℝ)⁻¹ * ∑ x ∈ F,
            ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ w n i = x),
              f₀ (w n i) / fn n (w n i) := by simp_rw [hgroup, ← Finset.mul_sum]
      _ = (n + 1 : ℝ)⁻¹ *
            ∑ i ∈ F.biUnion (fun x ↦ Finset.univ.filter (fun i : Fin (n + 1) ↦ w n i = x)),
              f₀ (w n i) / fn n (w n i) := by rw [Finset.sum_biUnion hdisj]
      _ ≤ (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), f₀ (w n i) / fn n (w n i) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_univ_sum_of_nonneg fun i ↦
              div_nonneg (mixingDensity_nonneg (bivPoissonKernel_nonneg _))
                (le_of_lt (hfn_pos n i))
      _ ≤ 1 := havg
  -- Every cluster point of `μn` along `atTop` equals `μ₀`.
  have hcluster_eq : ∀ (l : Filter ℕ) [l.NeBot] (μ_star : ProbabilityMeasure (I × I)),
      l ≤ atTop → Tendsto μn l (𝓝 μ_star) → μ_star = μ₀ := by
    intro l _ μ_star hl hμ_lim
    let f_star : ℕ × ℕ → ℝ := mixingDensity compactBivPoissonKernel μ_star
    have hfn_lim : ∀ x : ℕ × ℕ, Tendsto (fun n ↦ fn n x) l (𝓝 (f_star x)) := fun x ↦ by
      have hcont := (continuous_compactBivPoissonKernel x).continuous_integral_probabilityMeasure
      refine ((hcont.tendsto μ_star).comp hμ_lim).congr fun n ↦ ?_
      exact mixingDensity_compactBivPoissonKernel_map_expEmbed (Ghat n) x
    have hf_star_pos : ∀ x : ℕ × ℕ, 0 < f₀ x → 0 < f_star x := by
      intro x hx
      have hemp_l : Tendsto (fun n ↦ empFreq n x) l (𝓝 (f₀ x)) := (hemp x).mono_left hl
      have hev_le : ∀ᶠ n in l, empFreq n x * f₀ x ≤ fn n x := by
        filter_upwards [hemp_l.eventually (lt_mem_nhds hx)] with n hn
        have hcard_pos : 0 < (Finset.univ.filter fun i : Fin (n + 1) ↦ w n i = x).card := by
          by_contra h0
          push Not at h0
          simp [empFreq, Nat.eq_zero_of_le_zero h0] at hn
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard_pos
        have hfnx_pos : 0 < fn n x := by
          rw [← (Finset.mem_filter.mp hi).2]
          exact hfn_pos n i
        have h1 : empFreq n x * f₀ x / fn n x ≤ 1 := by
          simpa [mul_div_assoc] using hlindsay_box n {x}
        exact (div_le_one hfnx_pos).mp h1
      have hsq_le : f₀ x * f₀ x ≤ f_star x :=
        le_of_tendsto_of_tendsto (hemp_l.mul_const (f₀ x)) (hfn_lim x) hev_le
      exact lt_of_lt_of_le (mul_pos hx hx) hsq_le
    have hratio_box : ∀ F : Finset (ℕ × ℕ), ∑ x ∈ F, f₀ x ^ 2 / f_star x ≤ 1 := by
      intro F
      let Fpos := F.filter (fun x ↦ 0 < f₀ x)
      have hlim_Fpos : Tendsto (fun n ↦ ∑ x ∈ Fpos, empFreq n x * (f₀ x / fn n x))
          l (𝓝 (∑ x ∈ Fpos, f₀ x ^ 2 / f_star x)) := by
        refine tendsto_finset_sum_real Fpos fun x hx ↦ ?_
        have hstar_ne : f_star x ≠ 0 := ne_of_gt (hf_star_pos x (Finset.mem_filter.mp hx).2)
        have hmul : Tendsto (fun n ↦ empFreq n x * (f₀ x / fn n x))
            l (𝓝 (f₀ x * (f₀ x / f_star x))) :=
          ((hemp x).mono_left hl).mul
            ((tendsto_const_nhds (x := f₀ x)).div (hfn_lim x) hstar_ne)
        convert hmul using 2
        ring
      have hle_Fpos : ∑ x ∈ Fpos, f₀ x ^ 2 / f_star x ≤ 1 :=
        le_of_tendsto hlim_Fpos (Eventually.of_forall fun n ↦ hlindsay_box n Fpos)
      have hsum_eq : ∑ x ∈ F, f₀ x ^ 2 / f_star x = ∑ x ∈ Fpos, f₀ x ^ 2 / f_star x := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ F) fun x hx hxnot ↦ ?_
        have hle0 : f₀ x ≤ 0 := not_lt.mp fun hlt ↦ hxnot (Finset.mem_filter.mpr ⟨hx, hlt⟩)
        have h0 : f₀ x = 0 := le_antisymm hle0 (mixingDensity_nonneg (bivPoissonKernel_nonneg x))
        simp [h0]
      rw [hsum_eq]
      exact hle_Fpos
    have hratio_nn : ∀ x : ℕ × ℕ, 0 ≤ f₀ x ^ 2 / f_star x := fun x ↦
      div_nonneg (sq_nonneg _) (mixingDensity_nonneg (compactBivPoissonKernel_nonneg x))
    have hsum_ratio : Summable (fun x : ℕ × ℕ ↦ f₀ x ^ 2 / f_star x) :=
      summable_of_sum_le (c := 1) hratio_nn hratio_box
    have htsum_ratio : ∑' x : ℕ × ℕ, f₀ x ^ 2 / f_star x ≤ 1 :=
      Real.tsum_le_of_sum_le hratio_nn hratio_box
    have hsum_f0 : HasSum f₀ 1 := hasSum_mixingDensity_bivPoissonKernel G₀
    have hsum_star : Summable f_star := summable_mixingDensity_compactBivPoissonKernel μ_star
    have htsum_star : ∑' x : ℕ × ℕ, f_star x ≤ 1 := by
      rw [tsum_mixingDensity_compactBivPoissonKernel μ_star, Measure.real, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    -- Chi-square divergence vanishes, forcing `f_star = f₀`.
    let g : ℕ × ℕ → ℝ := fun x ↦ if 0 < f₀ x then (f₀ x - f_star x) ^ 2 / f_star x else f_star x
    have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
      dsimp only [g]
      split_ifs with hx
      · exact div_nonneg (sq_nonneg _) (le_of_lt (hf_star_pos x hx))
      · exact mixingDensity_nonneg (compactBivPoissonKernel_nonneg x)
    have hg_eq : ∀ x, g x = f₀ x ^ 2 / f_star x - 2 * f₀ x + f_star x := fun x ↦ by
      dsimp only [g]
      split_ifs with hx
      · have hsne : f_star x ≠ 0 := ne_of_gt (hf_star_pos x hx)
        field_simp [hsne]
        ring
      · have h0 : f₀ x = 0 := le_antisymm (not_lt.mp hx)
          (mixingDensity_nonneg (bivPoissonKernel_nonneg x))
        simp [h0]
    have hg_sum : Summable g :=
      ((hsum_ratio.sub (hsum_f0.summable.mul_left 2)).add hsum_star).congr fun x ↦ (hg_eq x).symm
    have htsum_g : ∑' x : ℕ × ℕ, g x ≤ 0 := by
      have heq_tsum : ∑' x : ℕ × ℕ, g x =
          (∑' x : ℕ × ℕ, f₀ x ^ 2 / f_star x) - 2 * (∑' x : ℕ × ℕ, f₀ x) +
            (∑' x : ℕ × ℕ, f_star x) := by
        rw [tsum_congr hg_eq,
          (hsum_ratio.sub (hsum_f0.summable.mul_left 2)).tsum_add hsum_star,
          hsum_ratio.tsum_sub (hsum_f0.summable.mul_left 2), tsum_mul_left]
      rw [heq_tsum, hsum_f0.tsum_eq]
      linarith
    have hf_eq : ∀ x, f_star x = f₀ x := fun x ↦ by
      have hgx0 : g x = 0 :=
        le_antisymm ((hg_sum.le_tsum x fun y _ ↦ hg_nn y).trans htsum_g) (hg_nn x)
      dsimp only [g] at hgx0
      split_ifs at hgx0 with hx
      · have hsq0 : (f₀ x - f_star x) ^ 2 = 0 :=
          (div_eq_zero_iff.mp hgx0).resolve_right (ne_of_gt (hf_star_pos x hx))
        linarith [sq_eq_zero_iff.mp hsq0]
      · have h0 : f₀ x = 0 := le_antisymm (not_lt.mp hx)
          (mixingDensity_nonneg (bivPoissonKernel_nonneg x))
        rw [hgx0, h0]
    -- `μ_star` concentrates on `(0, 1]^2` and pulls back to `G₀`.
    let s : Set (I × I) := {u | 0 < (u.1 : ℝ) ∧ 0 < (u.2 : ℝ)}
    have hs_meas : MeasurableSet s :=
      ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))).measurableSet
    have hμs_real : (μ_star : Measure (I × I)).real s = 1 := by
      rw [← tsum_mixingDensity_compactBivPoissonKernel μ_star]
      change ∑' x, f_star x = 1
      rw [tsum_congr hf_eq, hsum_f0.tsum_eq]
    have hμs_one : (μ_star : Measure (I × I)) s = 1 := by
      rw [Measure.real, ← ENNReal.toReal_one] at hμs_real
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp hμs_real
    have hμsc_zero : (μ_star : Measure (I × I)) sᶜ = 0 := by
      rw [prob_compl_eq_one_sub hs_meas, hμs_one, tsub_self]
    let G_star : ProbabilityMeasure (ℝ≥0 × ℝ≥0) := μ_star.map negLogProj
    have hG_star_map : G_star.map expEmbed = μ_star := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map measurable_expEmbed measurable_negLogProj]
      have hae : (expEmbed ∘ negLogProj) =ᵐ[(μ_star : Measure (I × I))] id := by
        rw [Filter.EventuallyEq, ae_iff]
        have hsub : {u : I × I | ¬ (expEmbed ∘ negLogProj) u = id u} ⊆ sᶜ :=
          fun u hu hus ↦ hu (expEmbed_negLogProj hus)
        exact measure_mono_null hsub hμsc_zero
      rw [Measure.map_congr hae, Measure.map_id]
    have hmix_eq : mixingDensity bivPoissonKernel G_star = mixingDensity bivPoissonKernel G₀ := by
      funext x
      rw [← mixingDensity_compactBivPoissonKernel_map_expEmbed G_star x, hG_star_map]
      exact hf_eq x
    have hG_eq : G_star = G₀ :=
      (isMixtureIdentifiable_iff.mp isMixtureIdentifiable_bivPoissonKernel) G_star G₀ hmix_eq
    rw [← hG_star_map, hG_eq]
  -- Deduce `Tendsto μn atTop (𝓝 μ₀)` from compactness of `ProbabilityMeasure (I × I)`.
  have hμ_tendsto : Tendsto μn atTop (𝓝 μ₀) := by
    have : CompactSpace (ProbabilityMeasure (I × I)) :=
      compactSpace_iff_compactSpace_probabilityMeasure.mp inferInstance
    by_contra hnot
    rw [tendsto_nhds] at hnot
    push Not at hnot
    obtain ⟨U, hUopen, hμ₀U, hfreq⟩ := hnot
    let F : Filter ℕ := atTop ⊓ 𝓟 (μn ⁻¹' Uᶜ)
    have hF_ne : F.NeBot :=
      Filter.frequently_iff_neBot.mp (by simpa [Filter.Frequently] using hfreq)
    have hmap_le : Filter.map μn F ≤ 𝓟 Uᶜ := by
      rw [Filter.map_le_iff_le_comap, Filter.comap_principal]
      exact inf_le_right
    obtain ⟨μ_star, hμ_star_mem, hcl⟩ :=
      hUopen.isClosed_compl.isCompact.exists_clusterPt hmap_le
    let l : Filter ℕ := F ⊓ comap μn (𝓝 μ_star)
    have hl_ne : l.NeBot := by
      have hmap_ne : (Filter.map μn l).NeBot := by
        rw [Filter.push_pull, inf_comm]
        exact hcl
      exact Filter.NeBot.of_map hmap_ne
    have heq : μ_star = μ₀ :=
      hcluster_eq l μ_star (inf_le_left.trans inf_le_left)
        (Filter.tendsto_comap.mono_left inf_le_right)
    exact hμ_star_mem (heq ▸ hμ₀U)
  -- Pull weak convergence back from `[0, 1]^2` to `ℝ≥0^2` via Portmanteau.
  refine MeasureTheory.tendsto_of_forall_isClosed_limsup_le' fun F hF ↦ ?_
  let K : Set (I × I) := closure (expEmbed '' F)
  have hK_closed : IsClosed K := isClosed_closure
  have hpre : expEmbed ⁻¹' K = F := preimage_closure_image_expEmbed_eq hF
  have hmeas_eq : ∀ G : ProbabilityMeasure (ℝ≥0 × ℝ≥0),
      ((G.map expEmbed : ProbabilityMeasure (I × I)) : Measure (I × I)) K =
        (G : Measure (ℝ≥0 × ℝ≥0)) F := fun G ↦ by
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply measurable_expEmbed hK_closed.measurableSet, hpre]
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ_tendsto hK_closed
  simpa only [μn, μ₀, hmeas_eq] using hlim

/-! ### Section 3: Theorem 1: Almost-Sure Weak Consistency in Model (ii) -/

/-- Theorem 1: under i.i.d. observations $(W_{i1}, W_{i2})$ drawn from the
bivariate independent Poisson mixture with mixing distribution $G_\xi$, any sequence of GMLEs
$\hat{G}_\xi$ converges weakly to $G_\xi$ almost surely. -/
theorem theorem_modelTwo_gmle_weak_consistency
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsProbabilityMeasure P]
    {G_xi : ProbabilityMeasure (ℝ≥0 × ℝ≥0)}
    {W : ℕ → Ω_prob → ℕ × ℕ}
    (hW_meas : ∀ i, Measurable (W i))
    (hW_indep : Pairwise fun i j ↦ IndepFun (W i) (W j) P)
    (hW_ident : ∀ i, IdentDistrib (W i) (W 0) P P)
    (hW_law : ∀ x : ℕ × ℕ, P.real {ω | W 0 ω = x} = mixingDensity bivPoissonKernel G_xi x)
    {Ghat : ℕ → Ω_prob → ProbabilityMeasure (ℝ≥0 × ℝ≥0)}
    (hGMLE : ∀ n ω, IsGMLE bivPoissonKernel (fun i : Fin (n + 1) ↦ W i ω) (Ghat n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ Ghat n ω) atTop (𝓝 G_xi) := by
  have hemp_ae : ∀ x : ℕ × ℕ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ *
        ((Finset.univ.filter fun i : Fin (n + 1) ↦ W i ω = x).card : ℝ)))
      atTop (𝓝 (mixingDensity bivPoissonKernel G_xi x)) := by
    intro x
    let g : ℕ × ℕ → ℝ := fun y ↦ if y = x then 1 else 0
    have hg_meas : Measurable g :=
      Measurable.ite (measurableSet_singleton x) measurable_const measurable_const
    let X : ℕ → Ω_prob → ℝ := fun i ω ↦ g (W i ω)
    have hX_int : Integrable (X 0) P :=
      Integrable.of_bound (hg_meas.comp (hW_meas 0)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by dsimp only [X, g]; split_ifs <;> simp)
    have hX_mean : ∫ ω, X 0 ω ∂P = mixingDensity bivPoissonKernel G_xi x := by
      have hind : X 0 = (W 0 ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) := by
        funext ω
        by_cases h : W 0 ω = x
        · simp [X, g, h]
        · simp [X, g, h]
      rw [hind, integral_indicator_const _ ((hW_meas 0) (measurableSet_singleton x)),
        smul_eq_mul, mul_one]
      exact hW_law x
    have hslln := ProbabilityTheory.strong_law_ae_real X hX_int
      (fun i j hij ↦ (hW_indep hij).comp hg_meas hg_meas)
      (fun i ↦ (hW_ident i).comp hg_meas)
    rw [hX_mean] at hslln
    filter_upwards [hslln] with ω hω
    refine (hω.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    have hsum : ∑ i ∈ Finset.range (n + 1), X i ω =
        ((Finset.univ.filter fun i : Fin (n + 1) ↦ W i ω = x).card : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ X i ω)]
      simp [X, g, Finset.sum_boole]
    change (∑ i ∈ Finset.range (n + 1), X i ω) / ((n + 1 : ℕ) : ℝ) = _
    rw [hsum, Nat.cast_add, Nat.cast_one, div_eq_inv_mul]
  have hpos_ae : ∀ i : ℕ, ∀ᵐ ω ∂P, 0 < mixingDensity bivPoissonKernel G_xi (W i ω) := by
    intro i
    rw [ae_iff]
    let Z : Set (ℕ × ℕ) := {x | mixingDensity bivPoissonKernel G_xi x = 0}
    have hsub : {ω | ¬ 0 < mixingDensity bivPoissonKernel G_xi (W i ω)} =
        ⋃ x ∈ Z, {ω | W i ω = x} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, Z]
      exact ⟨fun h ↦ ⟨W i ω, le_antisymm (not_lt.mp h)
        (mixingDensity_nonneg (bivPoissonKernel_nonneg _)), rfl⟩,
        fun ⟨x, hx, hEq⟩ ↦ by rw [hEq, hx]; exact lt_irrefl 0⟩
    rw [hsub, measure_biUnion_null_iff (Set.to_countable Z)]
    intro x hx
    have hset_i : {ω | W i ω = x} = W i ⁻¹' {x} := rfl
    have hset_0 : {ω | W 0 ω = x} = W 0 ⁻¹' {x} := rfl
    rw [hset_i, (hW_ident i).measure_mem_eq (measurableSet_singleton x), ← hset_0]
    have hreal : P.real {ω | W 0 ω = x} = 0 := by rw [hW_law x]; exact hx
    rw [Measure.real, ← ENNReal.toReal_zero] at hreal
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) ENNReal.zero_ne_top).mp hreal
  filter_upwards [ae_all_iff.mpr hemp_ae, ae_all_iff.mpr hpos_ae] with ω hω_emp hω_pos
  exact tendsto_bivPoisson_gmle_of_empFreq G_xi
    (fun n (i : Fin (n + 1)) ↦ W i ω) (fun n ↦ Ghat n ω)
    (fun n ↦ hGMLE n ω) (fun n i ↦ hω_pos i) hω_emp

/-! ### Section 4: Corollary 1 and Consistency for $\eta(\lambda, p) = p$ -/

/-- Corollary 1 (continuous bounded case): under the setup of Theorem 1, if
$\eta(\theta) = \psi(\xi_1, \xi_2)$ for a bounded continuous function $\psi$ on
$\mathbb{R}_{\ge 0}^2$, then $E_{\hat{G}}[\eta(\theta)] \to E_G[\eta(\theta)]$ almost surely. -/
theorem corollary_modelTwo_eta_consistency
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsProbabilityMeasure P]
    {G : ProbabilityMeasure (ℝ≥0 × I)}
    {G_xi : ProbabilityMeasure (ℝ≥0 × ℝ≥0)}
    (hG_xi : G_xi = G.map reparamXi)
    {W : ℕ → Ω_prob → ℕ × ℕ}
    (hW_meas : ∀ i, Measurable (W i))
    (hW_indep : Pairwise fun i j ↦ IndepFun (W i) (W j) P)
    (hW_ident : ∀ i, IdentDistrib (W i) (W 0) P P)
    (hW_law : ∀ x : ℕ × ℕ, P.real {ω | W 0 ω = x} = mixingDensity bivPoissonKernel G_xi x)
    {Ghat : ℕ → Ω_prob → ProbabilityMeasure (ℝ≥0 × ℝ≥0)}
    {Ghat_theta : ℕ → Ω_prob → ProbabilityMeasure (ℝ≥0 × I)}
    (hGhat : ∀ n ω, Ghat n ω = (Ghat_theta n ω).map reparamXi)
    (hGMLE : ∀ n ω, IsGMLE bivPoissonKernel (fun i : Fin (n + 1) ↦ W i ω) (Ghat n ω))
    {η : ℝ≥0 × I → ℝ} {ψ : ℝ≥0 × ℝ≥0 → ℝ}
    (hη : η = ψ ∘ reparamXi)
    (hψ_cont : Continuous ψ)
    (hψ_bdd : Bornology.IsBounded (Set.range ψ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ etaFunctional η (Ghat_theta n ω)) atTop (𝓝 (etaFunctional η G)) := by
  have hweak := theorem_modelTwo_gmle_weak_consistency hW_meas hW_indep hW_ident hW_law hGMLE
  have heta_eq : ∀ H : ProbabilityMeasure (ℝ≥0 × I),
      ∫ ξ, ψ ξ ∂((H.map reparamXi : ProbabilityMeasure (ℝ≥0 × ℝ≥0)) : Measure (ℝ≥0 × ℝ≥0)) =
        etaFunctional η H := fun H ↦ by
    rw [etaFunctional_apply, hη, ProbabilityMeasure.toMeasure_map,
      integral_map measurable_reparamXi.aemeasurable hψ_cont.aestronglyMeasurable]
    rfl
  filter_upwards [hweak] with ω hω
  have hint := ProbabilityTheory.tendsto_integral_of_tendsto_probabilityMeasure
    hψ_cont hψ_bdd hω
  rw [hG_xi, heta_eq G] at hint
  exact hint.congr fun n ↦ by rw [hGhat n ω, heta_eq]

private lemma measurable_measure_lt {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {g : X → ℝ} (hg_meas : Measurable g) :
    Measurable (fun t : ℝ ↦ ν {x | t < g x}) := by
  let A : Set (ℝ × X) := {p | p.1 < g p.2}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_fst (hg_meas.comp measurable_snd)
  have hrew : (fun t : ℝ ↦ ν {x | t < g x}) = fun t ↦ ∫⁻ x, A.indicator 1 (t, x) ∂ν := by
    funext t
    have hsec : (fun x ↦ A.indicator (1 : ℝ × X → ℝ≥0∞) (t, x)) =
        ({x | t < g x}).indicator 1 := by
      funext x
      simp [A, Set.indicator_apply]
    rw [hsec, lintegral_indicator_one (measurableSet_lt measurable_const hg_meas)]
  rw [hrew]
  exact (measurable_const.indicator hA_meas).lintegral_prod_right'

private lemma integral_eq_integral_Ioo_measureReal_gt {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {g : X → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hg_nn : ∀ x, 0 ≤ g x) (hg_le : ∀ x, g x ≤ M) :
    ∫ x, g x ∂ν = ∫ t in Ioo (0 : ℝ) M, ν.real {x | t < g x} := by
  have hg_int : Integrable g ν :=
    Integrable.of_bound hg_meas.aestronglyMeasurable M (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hg_nn x)]
      exact hg_le x)
  let A : Set (ℝ × X) := {p | p.1 < g p.2}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_fst (hg_meas.comp measurable_snd)
  have htonelli :
      ∫⁻ t in Ioo (0 : ℝ) M, ν {x | t < g x} = ∫⁻ x, ENNReal.ofReal (g x) ∂ν := by
    calc ∫⁻ t in Ioo (0 : ℝ) M, ν {x | t < g x}
        = ∫⁻ t in Ioo (0 : ℝ) M, ∫⁻ x, A.indicator 1 (t, x) ∂ν := by
            congr 1; funext t
            have hsec : (fun x ↦ A.indicator (1 : ℝ × X → ℝ≥0∞) (t, x)) =
                ({x | t < g x}).indicator 1 := funext fun x ↦ by simp [A, Set.indicator_apply]
            rw [hsec, lintegral_indicator_one (measurableSet_lt measurable_const hg_meas)]
      _ = ∫⁻ x, ∫⁻ t in Ioo (0 : ℝ) M, A.indicator 1 (t, x) ∂volume ∂ν :=
            lintegral_lintegral_swap (measurable_const.indicator hA_meas).aemeasurable
      _ = ∫⁻ x, ENNReal.ofReal (g x) ∂ν := by
            congr 1; funext x
            have hsec : (fun t : ℝ ↦ A.indicator (1 : ℝ × X → ℝ≥0∞) (t, x)) =
                (Iio (g x)).indicator 1 := funext fun t ↦ by simp [A, Set.indicator_apply]
            rw [hsec, lintegral_indicator_one measurableSet_Iio,
              Measure.restrict_apply measurableSet_Iio]
            have hinter : Iio (g x) ∩ Ioo (0 : ℝ) M = Ioo (0 : ℝ) (g x) := by
              ext t
              exact ⟨fun ⟨htg, ht0, _⟩ ↦ ⟨ht0, htg⟩,
                fun ⟨ht0, htg⟩ ↦ ⟨htg, ht0, lt_of_lt_of_le htg (hg_le x)⟩⟩
            rw [hinter, Real.volume_Ioo, sub_zero]
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) M)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hrhs_int : Integrable (fun t : ℝ ↦ ν.real {x | t < g x})
      (volume.restrict (Ioo (0 : ℝ) M)) :=
    Integrable.of_bound
      (ENNReal.measurable_toReal.comp (measurable_measure_lt ν hg_meas)).aestronglyMeasurable 1
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg, Measure.real, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
  have hlhs := ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)
  have hrhs : ENNReal.ofReal (∫ t in Ioo (0 : ℝ) M, ν.real {x | t < g x}) =
      ∫⁻ t in Ioo (0 : ℝ) M, ν {x | t < g x} := by
    rw [ofReal_integral_eq_lintegral_ofReal hrhs_int (ae_of_all _ fun _ ↦ measureReal_nonneg)]
    congr 1; funext t
    exact ENNReal.ofReal_toReal (measure_ne_top ν _)
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg_nn)
    (integral_nonneg fun _ ↦ measureReal_nonneg)).mp (hlhs.trans (htonelli.symm.trans hrhs.symm))

private lemma tendsto_integral_of_ae_continuousAt {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ))
    {ψ : X → ℝ} (hψ_meas : Measurable ψ)
    (hψ_bdd : Bornology.IsBounded (Set.range ψ))
    (hψ_cont : ∀ᵐ x ∂(μ : Measure X), ContinuousAt ψ x) :
    Tendsto (fun n ↦ ∫ x, ψ x ∂(μs n : Measure X)) atTop
      (𝓝 (∫ x, ψ x ∂(μ : Measure X))) := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hψ_bdd
  let C' : ℝ := max C 0
  have hψ_le : ∀ x, |ψ x| ≤ C' := fun x ↦ by
    have hx := hC ⟨x, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
    exact hx.trans (le_max_left C 0)
  let g : X → ℝ := fun x ↦ ψ x + C'
  let M : ℝ := 2 * C'
  have hg_meas : Measurable g := hψ_meas.add_const C'
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by linarith [(abs_le.mp (hψ_le x)).1]
  have hg_le : ∀ x, g x ≤ M := fun x ↦ by linarith [(abs_le.mp (hψ_le x)).2]
  have hg_cont : ∀ᵐ x ∂(μ : Measure X), ContinuousAt g x :=
    hψ_cont.mono fun _ hx ↦ hx.add continuousAt_const
  -- `μ {x | g x = t} = 0` for `volume`-a.e. `t`.
  have hatom_ae : ∀ᵐ t ∂(volume : Measure ℝ), (μ : Measure X) {x | g x = t} = 0 := by
    let D : Set (ℝ × X) := {p | p.1 = g p.2}
    have hD_meas : MeasurableSet D :=
      isClosed_diagonal.measurableSet.preimage (measurable_fst.prodMk (hg_meas.comp measurable_snd))
    have hsec_x : ∀ t : ℝ, (μ : Measure X) {x | g x = t} =
        ∫⁻ x, D.indicator 1 (t, x) ∂(μ : Measure X) := fun t ↦ by
      have hsec : (fun x ↦ D.indicator (1 : ℝ × X → ℝ≥0∞) (t, x)) =
          (g ⁻¹' {t}).indicator 1 := funext fun x ↦ by
        by_cases h : g x = t
        · have h1 : (t, x) ∈ D := h.symm
          have h2 : x ∈ g ⁻¹' {t} := h
          simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · have h1 : (t, x) ∉ D := fun ht ↦ h ht.symm
          have h2 : x ∉ g ⁻¹' {t} := h
          simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      rw [hsec, lintegral_indicator_one (hg_meas (measurableSet_singleton t))]
      rfl
    have hmeas_atom : Measurable (fun t : ℝ ↦ (μ : Measure X) {x | g x = t}) := by
      simp_rw [hsec_x]
      exact (measurable_const.indicator hD_meas).lintegral_prod_right'
    have hlint_zero : ∫⁻ t : ℝ, (μ : Measure X) {x | g x = t} ∂volume = 0 := by
      simp_rw [hsec_x]
      have hmeas_u : AEMeasurable (Function.uncurry fun t x ↦ D.indicator (1 : ℝ × X → ℝ≥0∞) (t, x))
          ((volume : Measure ℝ).prod (μ : Measure X)) :=
        (measurable_const.indicator hD_meas).aemeasurable
      rw [lintegral_lintegral_swap hmeas_u]
      have hzero : ∀ x : X, ∫⁻ t : ℝ, D.indicator 1 (t, x) ∂volume = 0 := fun x ↦ by
        have hsec : (fun t : ℝ ↦ D.indicator (1 : ℝ × X → ℝ≥0∞) (t, x)) =
            ({g x} : Set ℝ).indicator 1 := funext fun t ↦ by simp [D, Set.indicator_apply]
        rw [hsec, lintegral_indicator_one (measurableSet_singleton _), Real.volume_singleton]
      simp_rw [hzero, lintegral_zero]
    exact (lintegral_eq_zero_iff hmeas_atom).mp hlint_zero
  -- `frontier {x | t < g x} ⊆ {x | ¬ ContinuousAt g x} ∪ {x | g x = t}`.
  have hfront_sub : ∀ t : ℝ,
      frontier {x | t < g x} ⊆ {x | ¬ ContinuousAt g x} ∪ {x | g x = t} := by
    intro t x hx
    by_cases hcont : ContinuousAt g x
    · right
      have hge : t ≤ g x := by
        by_contra hlt
        push Not at hlt
        obtain ⟨y, hy1, hy2⟩ :=
          (mem_closure_iff_nhds.mp hx.1) _ (hcont.preimage_mem_nhds (gt_mem_nhds hlt))
        linarith [show g y < t from hy1, show t < g y from hy2]
      have hle : g x ≤ t := by
        by_contra hgt
        push Not at hgt
        exact hx.2 (mem_interior_iff_mem_nhds.mpr (hcont.preimage_mem_nhds (lt_mem_nhds hgt)))
      exact le_antisymm hle hge
    · exact Or.inl hcont
  have hfront_ae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) M)),
      Tendsto (fun n ↦ (μs n : Measure X).real {x | t < g x}) atTop
        (𝓝 ((μ : Measure X).real {x | t < g x})) := by
    filter_upwards [ae_restrict_of_ae hatom_ae] with t ht
    have hnull : (μ : Measure X) (frontier {x | t < g x}) = 0 := by
      have hle : (μ : Measure X) (frontier {x | t < g x}) ≤
          (μ : Measure X) {x | ¬ ContinuousAt g x} + (μ : Measure X) {x | g x = t} :=
        (measure_mono (hfront_sub t)).trans (measure_union_le _ _)
      rw [ae_iff.mp hg_cont, ht, zero_add] at hle
      exact le_antisymm hle bot_le
    have htend := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ hnull
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp htend
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) M)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hg_tendsto : Tendsto (fun n ↦ ∫ x, g x ∂(μs n : Measure X)) atTop
      (𝓝 (∫ x, g x ∂(μ : Measure X))) := by
    have hmeas_n : ∀ n, AEStronglyMeasurable (fun t : ℝ ↦ (μs n : Measure X).real {x | t < g x})
        (volume.restrict (Ioo (0 : ℝ) M)) := fun n ↦
      (ENNReal.measurable_toReal.comp
        (measurable_measure_lt (μs n : Measure X) hg_meas)).aestronglyMeasurable
    have hdom := tendsto_integral_of_dominated_convergence
      (F := fun n t ↦ (μs n : Measure X).real {x | t < g x})
      (f := fun t ↦ (μ : Measure X).real {x | t < g x})
      (fun _ ↦ (1 : ℝ)) hmeas_n (integrable_const 1)
      (fun n ↦ ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg, Measure.real, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
      hfront_ae
    rw [integral_eq_integral_Ioo_measureReal_gt (μ : Measure X) hg_meas hg_nn hg_le]
    exact hdom.congr fun n ↦
      (integral_eq_integral_Ioo_measureReal_gt (μs n : Measure X) hg_meas hg_nn hg_le).symm
  have hshift : ∀ ν : ProbabilityMeasure X,
      ∫ x, ψ x ∂(ν : Measure X) = (∫ x, g x ∂(ν : Measure X)) - C' := fun ν ↦ by
    have hψ_int : Integrable ψ (ν : Measure X) :=
      Integrable.of_bound hψ_meas.aestronglyMeasurable C' (ae_of_all _ hψ_le)
    have hadd : ∫ x, g x ∂(ν : Measure X) = (∫ x, ψ x ∂(ν : Measure X)) + C' := by
      simpa [g] using integral_add hψ_int (integrable_const C')
    linarith
  simpa [hshift] using hg_tendsto.sub_const C'

/-- Corollary 1 ($G_\xi$-a.e. continuous case): under the setup of Theorem 1, if
$\eta(\theta) = \psi(\xi_1, \xi_2)$ for a bounded measurable function $\psi$ that is continuous
at $G_\xi$-almost every point of $\mathbb{R}_{\ge 0}^2$, then
$E_{\hat{G}}[\eta(\theta)] \to E_G[\eta(\theta)]$ almost surely. -/
theorem corollary_modelTwo_eta_consistency_ae_continuous
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsProbabilityMeasure P]
    {G : ProbabilityMeasure (ℝ≥0 × I)}
    {G_xi : ProbabilityMeasure (ℝ≥0 × ℝ≥0)}
    (hG_xi : G_xi = G.map reparamXi)
    {W : ℕ → Ω_prob → ℕ × ℕ}
    (hW_meas : ∀ i, Measurable (W i))
    (hW_indep : Pairwise fun i j ↦ IndepFun (W i) (W j) P)
    (hW_ident : ∀ i, IdentDistrib (W i) (W 0) P P)
    (hW_law : ∀ x : ℕ × ℕ, P.real {ω | W 0 ω = x} = mixingDensity bivPoissonKernel G_xi x)
    {Ghat : ℕ → Ω_prob → ProbabilityMeasure (ℝ≥0 × ℝ≥0)}
    {Ghat_theta : ℕ → Ω_prob → ProbabilityMeasure (ℝ≥0 × I)}
    (hGhat : ∀ n ω, Ghat n ω = (Ghat_theta n ω).map reparamXi)
    (hGMLE : ∀ n ω, IsGMLE bivPoissonKernel (fun i : Fin (n + 1) ↦ W i ω) (Ghat n ω))
    {η : ℝ≥0 × I → ℝ} {ψ : ℝ≥0 × ℝ≥0 → ℝ}
    (hη : η = ψ ∘ reparamXi)
    (hψ_meas : Measurable ψ)
    (hψ_bdd : Bornology.IsBounded (Set.range ψ))
    (hψ_cont : ∀ᵐ ξ ∂(G_xi : Measure (ℝ≥0 × ℝ≥0)), ContinuousAt ψ ξ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ etaFunctional η (Ghat_theta n ω)) atTop (𝓝 (etaFunctional η G)) := by
  have hweak := theorem_modelTwo_gmle_weak_consistency hW_meas hW_indep hW_ident hW_law hGMLE
  have heta_eq : ∀ H : ProbabilityMeasure (ℝ≥0 × I),
      ∫ ξ, ψ ξ ∂((H.map reparamXi : ProbabilityMeasure (ℝ≥0 × ℝ≥0)) : Measure (ℝ≥0 × ℝ≥0)) =
        etaFunctional η H := fun H ↦ by
    rw [etaFunctional_apply, hη, ProbabilityMeasure.toMeasure_map,
      integral_map measurable_reparamXi.aemeasurable hψ_meas.aestronglyMeasurable]
    rfl
  filter_upwards [hweak] with ω hω
  have hint := tendsto_integral_of_ae_continuousAt hω hψ_meas hψ_bdd hψ_cont
  rw [hG_xi, heta_eq G] at hint
  exact hint.congr fun n ↦ by rw [hGhat n ω, heta_eq]

/-- Regularized ratio $\psi_\varepsilon(\xi_1, \xi_2) = \frac{\xi_1}{\xi_1 + \xi_2 + \varepsilon}$
from Section 3.1.1 of the paper. When $\varepsilon > 0$ it vanishes automatically at
$\xi_1 + \xi_2 = 0$, matching
$\frac{\xi_1}{\xi_1 + \xi_2 + \varepsilon} \mathbf{1}\{\xi_1 + \xi_2 > 0\}$. -/
noncomputable def psiEps (ε : ℝ) (ξ : ℝ≥0 × ℝ≥0) : ℝ :=
  (ξ.1 : ℝ) / ((ξ.1 : ℝ) + (ξ.2 : ℝ) + ε)

lemma psiEps_def (ε : ℝ) :
    psiEps ε = fun ξ : ℝ≥0 × ℝ≥0 ↦ (ξ.1 : ℝ) / ((ξ.1 : ℝ) + (ξ.2 : ℝ) + ε) := by
  rfl

@[simp]
lemma psiEps_apply (ε : ℝ) (ξ : ℝ≥0 × ℝ≥0) :
    psiEps ε ξ = (ξ.1 : ℝ) / ((ξ.1 : ℝ) + (ξ.2 : ℝ) + ε) := by
  rfl

lemma psiEps_nonneg {ε : ℝ} (hε : 0 < ε) (ξ : ℝ≥0 × ℝ≥0) :
    0 ≤ psiEps ε ξ := by
  rw [psiEps_apply]
  exact div_nonneg ξ.1.coe_nonneg (by linarith [ξ.1.coe_nonneg, ξ.2.coe_nonneg])

lemma psiEps_le_one {ε : ℝ} (hε : 0 < ε) (ξ : ℝ≥0 × ℝ≥0) :
    psiEps ε ξ ≤ 1 := by
  rw [psiEps_apply, div_le_one (by linarith [ξ.1.coe_nonneg, ξ.2.coe_nonneg])]
  linarith [ξ.2.coe_nonneg]

lemma continuous_psiEps {ε : ℝ} (hε : 0 < ε) : Continuous (psiEps ε) := by
  rw [psiEps_def]
  refine Continuous.div (NNReal.continuous_coe.comp continuous_fst)
    (((NNReal.continuous_coe.comp continuous_fst).add
      (NNReal.continuous_coe.comp continuous_snd)).add continuous_const) fun ξ ↦ ?_
  exact ne_of_gt (by linarith [ξ.1.coe_nonneg, ξ.2.coe_nonneg])

lemma bounded_psiEps {ε : ℝ} (hε : 0 < ε) :
    Bornology.IsBounded (Set.range (psiEps ε)) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨1, ?_⟩
  rintro _ ⟨ξ, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (psiEps_nonneg hε ξ)]
  exact psiEps_le_one hε ξ

/-- Model (ii) consistency for $\eta(\lambda, p) = p$ in Section 3.1.1: if
$G(\{\lambda = 0\}) = 0$, then the GMLE plug-in estimator $E_{\hat{G}}[p]$ converges almost
surely to $E_G[p]$. -/
theorem theorem_modelTwo_mean_p_consistency
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsProbabilityMeasure P]
    {G : ProbabilityMeasure (ℝ≥0 × I)}
    {G_xi : ProbabilityMeasure (ℝ≥0 × ℝ≥0)}
    (hG_xi : G_xi = G.map reparamXi)
    (hG_zero : (G : Measure (ℝ≥0 × I)) {θ | θ.1 = 0} = 0)
    {W : ℕ → Ω_prob → ℕ × ℕ}
    (hW_meas : ∀ i, Measurable (W i))
    (hW_indep : Pairwise fun i j ↦ IndepFun (W i) (W j) P)
    (hW_ident : ∀ i, IdentDistrib (W i) (W 0) P P)
    (hW_law : ∀ x : ℕ × ℕ, P.real {ω | W 0 ω = x} = mixingDensity bivPoissonKernel G_xi x)
    {Ghat_theta : ℕ → Ω_prob → ProbabilityMeasure (ℝ≥0 × I)}
    (hGMLE : ∀ n ω, IsGMLE bivPoissonKernel (fun i : Fin (n + 1) ↦ W i ω)
      ((Ghat_theta n ω).map reparamXi)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ etaFunctional (fun θ : ℝ≥0 × I ↦ (θ.2 : ℝ)) (Ghat_theta n ω))
      atTop (𝓝 (etaFunctional (fun θ : ℝ≥0 × I ↦ (θ.2 : ℝ)) G)) := by
  have hweak := theorem_modelTwo_gmle_weak_consistency hW_meas hW_indep hW_ident hW_law hGMLE
  let pFn : ℝ≥0 × I → ℝ := fun θ ↦ (θ.2 : ℝ)
  let ψL : ℝ → ℝ≥0 × ℝ≥0 → ℝ := fun ε ξ ↦ psiEps ε ξ
  let ψR : ℝ → ℝ≥0 × ℝ≥0 → ℝ := fun ε ξ ↦ 1 - psiEps ε (ξ.2, ξ.1)
  have hp_int : ∀ H : ProbabilityMeasure (ℝ≥0 × I), Integrable pFn (H : Measure (ℝ≥0 × I)) :=
    fun H ↦ Integrable.of_bound (continuous_subtype_val.comp continuous_snd).aestronglyMeasurable 1
      (ae_of_all _ fun θ ↦ by rw [Real.norm_of_nonneg θ.2.2.1]; exact θ.2.2.2)
  have hψL_cont : ∀ ε : ℝ, 0 < ε → Continuous (ψL ε) := fun _ hε ↦ continuous_psiEps hε
  have hψR_cont : ∀ ε : ℝ, 0 < ε → Continuous (ψR ε) := fun _ hε ↦
    continuous_const.sub ((continuous_psiEps hε).comp continuous_swap)
  have hψR_bdd : ∀ ε : ℝ, 0 < ε → Bornology.IsBounded (Set.range (ψR ε)) := fun ε hε ↦ by
    refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨1, ?_⟩
    rintro _ ⟨ξ, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
      abs_of_nonneg (sub_nonneg.mpr (psiEps_le_one hε (ξ.2, ξ.1)))]
    linarith [psiEps_nonneg hε (ξ.2, ξ.1)]
  have hsandL : ∀ (ε : ℝ), 0 < ε → ∀ θ : ℝ≥0 × I, ψL ε (reparamXi θ) ≤ pFn θ := by
    intro ε hε θ
    dsimp only [ψL, pFn]
    rw [psiEps_apply, reparamXi_sum_coe, reparamXi_fst_coe,
      div_le_iff₀ (by linarith [θ.1.coe_nonneg])]
    nlinarith [θ.2.2.1, hε]
  have hsandR : ∀ (ε : ℝ), 0 < ε → ∀ θ : ℝ≥0 × I, pFn θ ≤ ψR ε (reparamXi θ) := by
    intro ε hε θ
    dsimp only [ψR, pFn]
    rw [psiEps_apply]
    have hden : ((reparamXi θ).2 : ℝ) + ((reparamXi θ).1 : ℝ) + ε = (θ.1 : ℝ) + ε := by
      linarith [reparamXi_sum_coe θ]
    rw [hden, reparamXi_snd_coe]
    have hsub : (θ.1 : ℝ) * (1 - (θ.2 : ℝ)) / ((θ.1 : ℝ) + ε) ≤ 1 - (θ.2 : ℝ) := by
      rw [div_le_iff₀ (by linarith [θ.1.coe_nonneg])]
      nlinarith [sub_nonneg.mpr θ.2.2.2, hε]
    linarith
  have hcomp_int : ∀ (ε : ℝ) (hε : 0 < ε) (H : ProbabilityMeasure (ℝ≥0 × I)),
      Integrable (fun θ ↦ ψL ε (reparamXi θ)) (H : Measure (ℝ≥0 × I)) ∧
      Integrable (fun θ ↦ ψR ε (reparamXi θ)) (H : Measure (ℝ≥0 × I)) := fun ε hε H ↦
    ⟨Integrable.of_bound ((hψL_cont ε hε).comp continuous_reparamXi).aestronglyMeasurable 1
        (ae_of_all _ fun θ ↦ by
          rw [Real.norm_of_nonneg (psiEps_nonneg hε _)]; exact psiEps_le_one hε _),
      Integrable.of_bound ((hψR_cont ε hε).comp continuous_reparamXi).aestronglyMeasurable 1
        (ae_of_all _ fun θ ↦ by
          rw [Real.norm_of_nonneg (sub_nonneg.mpr (psiEps_le_one hε _))]
          linarith [psiEps_nonneg hε ((reparamXi θ).2, (reparamXi θ).1)])⟩
  let epsSeq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have heps_pos : ∀ k : ℕ, 0 < epsSeq k := fun k ↦ inv_pos.mpr (by positivity)
  have heps_lim : Tendsto epsSeq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hae_pos : ∀ᵐ θ ∂(G : Measure (ℝ≥0 × I)), 0 < (θ.1 : ℝ) := by
    rw [ae_iff]
    have hset : {θ : ℝ≥0 × I | ¬ 0 < (θ.1 : ℝ)} = {θ : ℝ≥0 × I | θ.1 = 0} := by
      ext θ; simp [NNReal.coe_pos, pos_iff_ne_zero]
    rw [hset]
    exact hG_zero
  have hlimL_G : Tendsto (fun k ↦ etaFunctional (ψL (epsSeq k) ∘ reparamXi) G)
      atTop (𝓝 (etaFunctional pFn G)) := by
    simp_rw [etaFunctional_apply]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ ((hψL_cont _ (heps_pos k)).comp continuous_reparamXi).aestronglyMeasurable)
      (integrable_const 1)
      (fun k ↦ ae_of_all _ fun θ ↦ by
        change |psiEps (epsSeq k) (reparamXi θ)| ≤ 1
        rw [abs_of_nonneg (psiEps_nonneg (heps_pos k) _)]
        exact psiEps_le_one (heps_pos k) _) ?_
    filter_upwards [hae_pos] with θ hθ
    have hrew : (fun k ↦ (ψL (epsSeq k) ∘ reparamXi) θ) =
        fun k ↦ (θ.1 : ℝ) * (θ.2 : ℝ) / ((θ.1 : ℝ) + epsSeq k) := funext fun k ↦ by
      dsimp only [Function.comp_apply, ψL]
      rw [psiEps_apply, reparamXi_sum_coe, reparamXi_fst_coe]
    rw [hrew]
    have hdiv : Tendsto (fun k ↦ (θ.1 : ℝ) * (θ.2 : ℝ) / ((θ.1 : ℝ) + epsSeq k))
        atTop (𝓝 ((θ.1 : ℝ) * (θ.2 : ℝ) / ((θ.1 : ℝ) + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add heps_lim) (by linarith)
    simpa [pFn, mul_div_cancel_left₀ _ (ne_of_gt hθ)] using hdiv
  have hlimR_G : Tendsto (fun k ↦ etaFunctional (ψR (epsSeq k) ∘ reparamXi) G)
      atTop (𝓝 (etaFunctional pFn G)) := by
    simp_rw [etaFunctional_apply]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ ((hψR_cont _ (heps_pos k)).comp continuous_reparamXi).aestronglyMeasurable)
      (integrable_const 1)
      (fun k ↦ ae_of_all _ fun θ ↦ by
        change |1 - psiEps (epsSeq k) ((reparamXi θ).2, (reparamXi θ).1)| ≤ 1
        rw [abs_of_nonneg (sub_nonneg.mpr (psiEps_le_one (heps_pos k) _))]
        linarith [psiEps_nonneg (heps_pos k) ((reparamXi θ).2, (reparamXi θ).1)]) ?_
    filter_upwards [hae_pos] with θ hθ
    have hrew : (fun k ↦ (ψR (epsSeq k) ∘ reparamXi) θ) =
        fun k ↦ 1 - (θ.1 : ℝ) * (1 - (θ.2 : ℝ)) / ((θ.1 : ℝ) + epsSeq k) := funext fun k ↦ by
      dsimp only [Function.comp_apply, ψR]
      rw [psiEps_apply]
      have hden : ((reparamXi θ).2 : ℝ) + ((reparamXi θ).1 : ℝ) + epsSeq k =
          (θ.1 : ℝ) + epsSeq k := by linarith [reparamXi_sum_coe θ]
      rw [hden, reparamXi_snd_coe]
    rw [hrew]
    have hdiv : Tendsto (fun k ↦ 1 - (θ.1 : ℝ) * (1 - (θ.2 : ℝ)) / ((θ.1 : ℝ) + epsSeq k))
        atTop (𝓝 (1 - (θ.1 : ℝ) * (1 - (θ.2 : ℝ)) / ((θ.1 : ℝ) + 0))) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div (tendsto_const_nhds.add heps_lim) (by linarith))
    simpa [pFn, mul_div_cancel_left₀ _ (ne_of_gt hθ)] using hdiv
  filter_upwards [hweak] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  obtain ⟨kL, hkL⟩ := (Metric.tendsto_atTop.mp hlimL_G) (δ / 2) hδ2
  obtain ⟨kR, hkR⟩ := (Metric.tendsto_atTop.mp hlimR_G) (δ / 2) hδ2
  let k : ℕ := max kL kR
  have hkL' : |etaFunctional (ψL (epsSeq k) ∘ reparamXi) G - etaFunctional pFn G| < δ / 2 := by
    simpa [Real.dist_eq] using hkL k (le_max_left kL kR)
  have hkR' : |etaFunctional (ψR (epsSeq k) ∘ reparamXi) G - etaFunctional pFn G| < δ / 2 := by
    simpa [Real.dist_eq] using hkR k (le_max_right kL kR)
  have heta_map : ∀ (ψ : ℝ≥0 × ℝ≥0 → ℝ) (_ : Continuous ψ) (H : ProbabilityMeasure (ℝ≥0 × I)),
      ∫ ξ, ψ ξ ∂((H.map reparamXi : ProbabilityMeasure (ℝ≥0 × ℝ≥0)) : Measure (ℝ≥0 × ℝ≥0)) =
        etaFunctional (ψ ∘ reparamXi) H := fun ψ hψ H ↦ by
    rw [etaFunctional_apply, ProbabilityMeasure.toMeasure_map,
      integral_map measurable_reparamXi.aemeasurable hψ.aestronglyMeasurable]
    rfl
  have hlimL_n : Tendsto (fun n ↦ etaFunctional (ψL (epsSeq k) ∘ reparamXi) (Ghat_theta n ω))
      atTop (𝓝 (etaFunctional (ψL (epsSeq k) ∘ reparamXi) G)) := by
    have h := ProbabilityTheory.tendsto_integral_of_tendsto_probabilityMeasure
      (hψL_cont _ (heps_pos k)) (bounded_psiEps (heps_pos k)) hω
    rw [hG_xi, heta_map _ (hψL_cont _ (heps_pos k)) G] at h
    exact h.congr fun n ↦ heta_map _ (hψL_cont _ (heps_pos k)) (Ghat_theta n ω)
  have hlimR_n : Tendsto (fun n ↦ etaFunctional (ψR (epsSeq k) ∘ reparamXi) (Ghat_theta n ω))
      atTop (𝓝 (etaFunctional (ψR (epsSeq k) ∘ reparamXi) G)) := by
    have h := ProbabilityTheory.tendsto_integral_of_tendsto_probabilityMeasure
      (hψR_cont _ (heps_pos k)) (hψR_bdd _ (heps_pos k)) hω
    rw [hG_xi, heta_map _ (hψR_cont _ (heps_pos k)) G] at h
    exact h.congr fun n ↦ heta_map _ (hψR_cont _ (heps_pos k)) (Ghat_theta n ω)
  obtain ⟨NL, hNL⟩ := (Metric.tendsto_atTop.mp hlimL_n) (δ / 2) hδ2
  obtain ⟨NR, hNR⟩ := (Metric.tendsto_atTop.mp hlimR_n) (δ / 2) hδ2
  refine ⟨max NL NR, fun n hn ↦ ?_⟩
  have hLn : |etaFunctional (ψL (epsSeq k) ∘ reparamXi) (Ghat_theta n ω) -
      etaFunctional (ψL (epsSeq k) ∘ reparamXi) G| < δ / 2 := by
    simpa [Real.dist_eq] using hNL n ((le_max_left NL NR).trans hn)
  have hRn : |etaFunctional (ψR (epsSeq k) ∘ reparamXi) (Ghat_theta n ω) -
      etaFunctional (ψR (epsSeq k) ∘ reparamXi) G| < δ / 2 := by
    simpa [Real.dist_eq] using hNR n ((le_max_right NL NR).trans hn)
  have hmonoL : etaFunctional (ψL (epsSeq k) ∘ reparamXi) (Ghat_theta n ω) ≤
      etaFunctional pFn (Ghat_theta n ω) := by
    rw [etaFunctional_apply, etaFunctional_apply]
    exact integral_mono (hcomp_int _ (heps_pos k) _).1 (hp_int _) (hsandL _ (heps_pos k))
  have hmonoR : etaFunctional pFn (Ghat_theta n ω) ≤
      etaFunctional (ψR (epsSeq k) ∘ reparamXi) (Ghat_theta n ω) := by
    rw [etaFunctional_apply, etaFunctional_apply]
    exact integral_mono (hp_int _) (hcomp_int _ (heps_pos k) _).2 (hsandR _ (heps_pos k))
  rw [Real.dist_eq, abs_lt]
  have hL1 := (abs_lt.mp hkL').1
  have hL2 := (abs_lt.mp hLn).1
  have hR1 := (abs_lt.mp hkR').2
  have hR2 := (abs_lt.mp hRn).2
  constructor <;> linarith

end Papers.arxiv_2107_09296
