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

public import Papers.arxiv_2107_09296.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Bivariate Poisson Mixture Identifiability and Compactification (`arXiv:2107.09296`)

This module proves the identifiability of bivariate independent Poisson mixtures (Karlis and
Xekalaki 2005, cited in Theorem 1 of `GMLE.june.2021.tex`) and develops the `[0, 1]^2`
compactification of `bivPoissonKernel` used for weak-compactness and GMLE consistency arguments.
All results are proved under standard Lean axioms.

## Main Definitions and Results

* `expEmbed` and `negLogProj`: the continuous, measurable, injective embedding
  $(\xi_1, \xi_2) \mapsto (e^{-\xi_1}, e^{-\xi_2})$ from $\mathbb{R}_{\ge 0}^2$ into $[0, 1]^2$
  and its measurable left inverse $(u_1, u_2) \mapsto (-\log u_1, -\log u_2)$.
* `compactPoisson1D` and `compactBivPoissonKernel`: continuous extension of the bivariate
  independent Poisson density to the compact parameter space $[0, 1]^2$, vanishing on the
  boundary $\{u_1 = 0\} \cup \{u_2 = 0\}$.
* `tsum_mixingDensity_compactBivPoissonKernel`: total mass of the compactified mixture density
  equals the measure of the open interior $(0, 1]^2$.
* `isMixtureIdentifiable_bivPoissonKernel`: identifiability of bivariate independent Poisson
  mixtures (`IsMixtureIdentifiable bivPoissonKernel`), proved via probability generating
  functions, analytic continuation of the bivariate Laplace transform, and Stone–Weierstrass
  moment determinacy on $[0, 1]^2$.
* `poissonKernel1D` and `isMixtureIdentifiable_poissonKernel1D`: one-dimensional Poisson mixture
  identifiability as an immediate corollary.
-/

public section

namespace Papers.arxiv_2107_09296

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal unitInterval BigOperators

/-! ### Exponential Embedding into $[0, 1]^2$ -/

/-- Continuous injective embedding $(\xi_1, \xi_2) \mapsto (e^{-\xi_1}, e^{-\xi_2})$ of
$\mathbb{R}_{\ge 0}^2$ into $[0, 1]^2$. -/
noncomputable def expEmbed (ξ : ℝ≥0 × ℝ≥0) : I × I :=
  (⟨Real.exp (-(ξ.1 : ℝ)),
      ⟨le_of_lt (Real.exp_pos _), Real.exp_le_one_iff.mpr (neg_nonpos.mpr ξ.1.coe_nonneg)⟩⟩,
   ⟨Real.exp (-(ξ.2 : ℝ)),
      ⟨le_of_lt (Real.exp_pos _), Real.exp_le_one_iff.mpr (neg_nonpos.mpr ξ.2.coe_nonneg)⟩⟩)

lemma expEmbed_def :
    expEmbed = fun ξ : ℝ≥0 × ℝ≥0 ↦
      (⟨Real.exp (-(ξ.1 : ℝ)),
          ⟨le_of_lt (Real.exp_pos _),
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr ξ.1.coe_nonneg)⟩⟩,
       ⟨Real.exp (-(ξ.2 : ℝ)),
          ⟨le_of_lt (Real.exp_pos _),
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr ξ.2.coe_nonneg)⟩⟩) := by
  rfl

@[simp]
lemma expEmbed_fst_coe (ξ : ℝ≥0 × ℝ≥0) :
    ((expEmbed ξ).1 : ℝ) = Real.exp (-(ξ.1 : ℝ)) := by
  rfl

@[simp]
lemma expEmbed_snd_coe (ξ : ℝ≥0 × ℝ≥0) :
    ((expEmbed ξ).2 : ℝ) = Real.exp (-(ξ.2 : ℝ)) := by
  rfl

lemma expEmbed_pos (ξ : ℝ≥0 × ℝ≥0) :
    0 < ((expEmbed ξ).1 : ℝ) ∧ 0 < ((expEmbed ξ).2 : ℝ) :=
  ⟨Real.exp_pos _, Real.exp_pos _⟩

lemma continuous_expEmbed : Continuous expEmbed := by
  refine Continuous.prodMk ?_ ?_
  · exact Continuous.subtype_mk
      (Real.continuous_exp.comp
        (continuous_neg.comp (NNReal.continuous_coe.comp continuous_fst))) _
  · exact Continuous.subtype_mk
      (Real.continuous_exp.comp
        (continuous_neg.comp (NNReal.continuous_coe.comp continuous_snd))) _

lemma measurable_expEmbed : Measurable expEmbed :=
  continuous_expEmbed.measurable

lemma injective_expEmbed : Function.Injective expEmbed := by
  intro ξ η h
  have h1 : Real.exp (-(ξ.1 : ℝ)) = Real.exp (-(η.1 : ℝ)) :=
    congrArg (fun p : I × I ↦ (p.1 : ℝ)) h
  have h2 : Real.exp (-(ξ.2 : ℝ)) = Real.exp (-(η.2 : ℝ)) :=
    congrArg (fun p : I × I ↦ (p.2 : ℝ)) h
  have h1' : (ξ.1 : ℝ) = (η.1 : ℝ) := neg_inj.mp (Real.exp_injective h1)
  have h2' : (ξ.2 : ℝ) = (η.2 : ℝ) := neg_inj.mp (Real.exp_injective h2)
  exact Prod.ext (NNReal.coe_injective h1') (NNReal.coe_injective h2')

/-- Measurable left inverse $(u_1, u_2) \mapsto (-\log u_1, -\log u_2)$ to `expEmbed` on
$[0, 1]^2$, extended by $0$ where a coordinate vanishes. -/
noncomputable def negLogProj (u : I × I) : ℝ≥0 × ℝ≥0 :=
  (Real.toNNReal (-Real.log (u.1 : ℝ)), Real.toNNReal (-Real.log (u.2 : ℝ)))

lemma negLogProj_def :
    negLogProj = fun u : I × I ↦
      (Real.toNNReal (-Real.log (u.1 : ℝ)), Real.toNNReal (-Real.log (u.2 : ℝ))) := by
  rfl

lemma negLogProj_apply (u : I × I) :
    negLogProj u =
      (Real.toNNReal (-Real.log (u.1 : ℝ)), Real.toNNReal (-Real.log (u.2 : ℝ))) := by
  rfl

lemma measurable_negLogProj : Measurable negLogProj := by
  refine Measurable.prodMk ?_ ?_
  · exact measurable_real_toNNReal.comp
      ((Real.measurable_log.comp (continuous_subtype_val.measurable.comp measurable_fst)).neg)
  · exact measurable_real_toNNReal.comp
      ((Real.measurable_log.comp (continuous_subtype_val.measurable.comp measurable_snd)).neg)

@[simp]
lemma negLogProj_expEmbed (ξ : ℝ≥0 × ℝ≥0) : negLogProj (expEmbed ξ) = ξ := by
  apply Prod.ext
  · simp [negLogProj_apply, expEmbed_fst_coe, Real.log_exp]
  · simp [negLogProj_apply, expEmbed_snd_coe, Real.log_exp]

lemma expEmbed_negLogProj {u : I × I} (hu : 0 < (u.1 : ℝ) ∧ 0 < (u.2 : ℝ)) :
    expEmbed (negLogProj u) = u := by
  have hlog1 : 0 ≤ -Real.log (u.1 : ℝ) :=
    neg_nonneg.mpr (Real.log_nonpos (le_of_lt hu.1) u.1.2.2)
  have hlog2 : 0 ≤ -Real.log (u.2 : ℝ) :=
    neg_nonneg.mpr (Real.log_nonpos (le_of_lt hu.2) u.2.2.2)
  apply Prod.ext <;> apply Subtype.ext
  · simp [expEmbed_fst_coe, negLogProj_apply, Real.coe_toNNReal _ hlog1, Real.exp_log hu.1]
  · simp [expEmbed_snd_coe, negLogProj_apply, Real.coe_toNNReal _ hlog2, Real.exp_log hu.2]

/-! ### Compactified Bivariate Poisson Kernel on $[0, 1]^2$ -/

/-- One-dimensional Poisson PMF extended continuously to $u = e^{-\xi} \in [0, 1]$ by setting the
value at $u = 0$ to $0$. -/
noncomputable def compactPoisson1D (k : ℕ) (u : I) : ℝ :=
  if (u : ℝ) = 0 then 0 else (u : ℝ) * (-Real.log (u : ℝ)) ^ k / (k.factorial : ℝ)

lemma compactPoisson1D_def (k : ℕ) :
    compactPoisson1D k = fun u : I ↦
      if (u : ℝ) = 0 then 0 else (u : ℝ) * (-Real.log (u : ℝ)) ^ k / (k.factorial : ℝ) := by
  rfl

@[simp]
lemma compactPoisson1D_apply (k : ℕ) (u : I) :
    compactPoisson1D k u =
      if (u : ℝ) = 0 then 0 else (u : ℝ) * (-Real.log (u : ℝ)) ^ k / (k.factorial : ℝ) := by
  rfl

lemma compactPoisson1D_nonneg (k : ℕ) (u : I) : 0 ≤ compactPoisson1D k u := by
  rw [compactPoisson1D_apply]
  split_ifs with h
  · exact le_rfl
  · have hpos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm h)
    have hlog : 0 ≤ -Real.log (u : ℝ) := neg_nonneg.mpr (Real.log_nonpos u.2.1 u.2.2)
    exact div_nonneg (mul_nonneg (le_of_lt hpos) (pow_nonneg hlog k)) (Nat.cast_nonneg _)

lemma compactPoisson1D_eq_poissonMeasure (k : ℕ) {u : I} (hu : 0 < (u : ℝ)) :
    compactPoisson1D k u = (poissonMeasure (Real.toNNReal (-Real.log (u : ℝ)))).real {k} := by
  have hlog : 0 ≤ -Real.log (u : ℝ) := neg_nonneg.mpr (Real.log_nonpos (le_of_lt hu) u.2.2)
  rw [compactPoisson1D_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hu)),
    poissonMeasure_real_singleton]
  simp [Real.coe_toNNReal _ hlog, Real.exp_log hu]

lemma compactPoisson1D_le_one (k : ℕ) (u : I) : compactPoisson1D k u ≤ 1 := by
  by_cases h : (u : ℝ) = 0
  · simp [compactPoisson1D_apply, h]
  · have hpos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm h)
    rw [compactPoisson1D_eq_poissonMeasure k hpos, Measure.real, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

lemma continuous_compactPoisson1D (k : ℕ) : Continuous (compactPoisson1D k) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : (u : ℝ) = 0
  · rw [ContinuousAt, compactPoisson1D_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hu h),
      Metric.tendsto_nhds]
    intro ε hε
    have hlim : Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-x) / (k.factorial : ℝ)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).div_const (k.factorial : ℝ)
    have hlog : Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝[>] 0) atTop :=
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hcomp : Tendsto
        (fun t : ℝ ↦ (-Real.log t) ^ k * Real.exp (-(-Real.log t)) / (k.factorial : ℝ))
        (𝓝[>] 0) (𝓝 0) :=
      hlim.comp hlog
    rw [Metric.tendsto_nhds] at hcomp
    have hev : {t : ℝ |
        dist ((-Real.log t) ^ k * Real.exp (-(-Real.log t)) / (k.factorial : ℝ)) 0 < ε} ∈
        𝓝[>] (0 : ℝ) :=
      hcomp ε hε
    rw [Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    have hopen : {v : I | (v : ℝ) < δ} ∈ 𝓝 u :=
      (isOpen_lt continuous_subtype_val continuous_const).mem_nhds (by simpa [hu] using hδ)
    filter_upwards [hopen] with v hv
    rw [Real.dist_eq, sub_zero, compactPoisson1D_apply]
    split_ifs with hv0
    · simpa using hε
    · have hvpos : 0 < (v : ℝ) := lt_of_le_of_ne v.2.1 (Ne.symm hv0)
      have hvball : (v : ℝ) ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hvpos]
        exact hv
      have hspec :
          dist ((-Real.log (v : ℝ)) ^ k * Real.exp (-(-Real.log (v : ℝ))) / (k.factorial : ℝ)) 0 <
            ε :=
        hball ⟨hvball, hvpos⟩
      rw [Real.dist_eq, sub_zero, neg_neg, Real.exp_log hvpos, mul_comm] at hspec
      exact hspec
  · have hopen : {v : I | (v : ℝ) ≠ 0} ∈ 𝓝 u :=
      (isOpen_ne.preimage continuous_subtype_val).mem_nhds hu
    have heq : compactPoisson1D k =ᶠ[𝓝 u]
        fun v : I ↦ (v : ℝ) * (-Real.log (v : ℝ)) ^ k / (k.factorial : ℝ) := by
      filter_upwards [hopen] with v hv
      rw [compactPoisson1D_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hv)]
    refine ContinuousAt.congr ?_ heq.symm
    have hlog : ContinuousAt (fun v : I ↦ Real.log (v : ℝ)) u :=
      (Real.continuousAt_log hu).comp continuous_subtype_val.continuousAt
    exact ((continuous_subtype_val.continuousAt.mul
      ((hlog.neg).pow k)).div_const (k.factorial : ℝ))

/-- Compactified bivariate independent Poisson kernel on $[0, 1]^2$, extending `bivPoissonKernel`
along `expEmbed` by $0$ on the boundary $\{u_1 = 0\} \cup \{u_2 = 0\}$. -/
noncomputable def compactBivPoissonKernel (w : ℕ × ℕ) (u : I × I) : ℝ :=
  compactPoisson1D w.1 u.1 * compactPoisson1D w.2 u.2

lemma compactBivPoissonKernel_def (w : ℕ × ℕ) :
    compactBivPoissonKernel w =
      fun u : I × I ↦ compactPoisson1D w.1 u.1 * compactPoisson1D w.2 u.2 := by
  rfl

@[simp]
lemma compactBivPoissonKernel_apply (w : ℕ × ℕ) (u : I × I) :
    compactBivPoissonKernel w u = compactPoisson1D w.1 u.1 * compactPoisson1D w.2 u.2 := by
  rfl

lemma compactBivPoissonKernel_nonneg (w : ℕ × ℕ) (u : I × I) :
    0 ≤ compactBivPoissonKernel w u :=
  mul_nonneg (compactPoisson1D_nonneg w.1 u.1) (compactPoisson1D_nonneg w.2 u.2)

lemma compactBivPoissonKernel_le_one (w : ℕ × ℕ) (u : I × I) :
    compactBivPoissonKernel w u ≤ 1 := by
  rw [compactBivPoissonKernel_apply]
  nlinarith [compactPoisson1D_nonneg w.1 u.1, compactPoisson1D_le_one w.1 u.1,
    compactPoisson1D_nonneg w.2 u.2, compactPoisson1D_le_one w.2 u.2]

lemma compactBivPoissonKernel_expEmbed (w : ℕ × ℕ) (ξ : ℝ≥0 × ℝ≥0) :
    compactBivPoissonKernel w (expEmbed ξ) = bivPoissonKernel w ξ := by
  rw [compactBivPoissonKernel_apply, bivPoissonKernel_eq_exp]
  simp [compactPoisson1D_apply, expEmbed_fst_coe, expEmbed_snd_coe,
    ne_of_gt (Real.exp_pos _), Real.log_exp]

lemma continuous_compactBivPoissonKernel (w : ℕ × ℕ) :
    Continuous (compactBivPoissonKernel w) :=
  ((continuous_compactPoisson1D w.1).comp continuous_fst).mul
    ((continuous_compactPoisson1D w.2).comp continuous_snd)

/-- The compactified bivariate Poisson kernel sums to $1$ on $(0, 1]^2$ and $0$ on the boundary
$\{u_1 = 0\} \cup \{u_2 = 0\}$. -/
theorem hasSum_compactBivPoissonKernel (u : I × I) :
    HasSum (fun w : ℕ × ℕ ↦ compactBivPoissonKernel w u)
      (if 0 < (u.1 : ℝ) ∧ 0 < (u.2 : ℝ) then 1 else 0) := by
  split_ifs with hu
  · have hrew : (fun w : ℕ × ℕ ↦ compactBivPoissonKernel w u) =
        fun w : ℕ × ℕ ↦ bivPoissonKernel w (negLogProj u) := by
      funext w
      rw [← compactBivPoissonKernel_expEmbed, expEmbed_negLogProj hu]
    rw [hrew]
    exact hasSum_bivPoissonKernel (negLogProj u)
  · have hzero : (fun w : ℕ × ℕ ↦ compactBivPoissonKernel w u) = fun _ ↦ 0 := by
      funext w
      rw [compactBivPoissonKernel_apply]
      by_cases h1 : (u.1 : ℝ) = 0
      · simp [compactPoisson1D_apply, h1]
      · have h1pos : 0 < (u.1 : ℝ) := lt_of_le_of_ne u.1.2.1 (Ne.symm h1)
        have h2 : (u.2 : ℝ) = 0 := by
          by_contra h2ne
          exact hu ⟨h1pos, lt_of_le_of_ne u.2.2.1 (Ne.symm h2ne)⟩
        simp [compactPoisson1D_apply, h2]
    rw [hzero]
    exact hasSum_zero

/-- The total mass of the mixture density of `compactBivPoissonKernel` under any probability
measure $H$ on $[0, 1]^2$ equals $H((0, 1]^2)$. -/
theorem tsum_mixingDensity_compactBivPoissonKernel (H : ProbabilityMeasure (I × I)) :
    ∑' w : ℕ × ℕ, mixingDensity compactBivPoissonKernel H w =
      (H : Measure (I × I)).real {u | 0 < (u.1 : ℝ) ∧ 0 < (u.2 : ℝ)} := by
  let μ : Measure (I × I) := (H : Measure (I × I))
  let s : Set (I × I) := {u | 0 < (u.1 : ℝ) ∧ 0 < (u.2 : ℝ)}
  have hs_meas : MeasurableSet s :=
    ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))).measurableSet
  have hint : ∀ w : ℕ × ℕ, Integrable (compactBivPoissonKernel w) μ := fun w ↦
    (continuous_compactBivPoissonKernel w).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have henn : ∑' w : ℕ × ℕ, ENNReal.ofReal (mixingDensity compactBivPoissonKernel H w) = μ s := by
    calc ∑' w : ℕ × ℕ, ENNReal.ofReal (mixingDensity compactBivPoissonKernel H w)
        = ∑' w : ℕ × ℕ, ∫⁻ u, ENNReal.ofReal (compactBivPoissonKernel w u) ∂μ := by
            congr 1
            funext w
            rw [mixingDensity_apply, ofReal_integral_eq_lintegral_ofReal (hint w)
              (ae_of_all _ (compactBivPoissonKernel_nonneg w))]
      _ = ∫⁻ u, ∑' w : ℕ × ℕ, ENNReal.ofReal (compactBivPoissonKernel w u) ∂μ := by
            rw [lintegral_tsum (fun w ↦
              ((continuous_compactBivPoissonKernel w).measurable.ennreal_ofReal).aemeasurable)]
      _ = ∫⁻ u, s.indicator 1 u ∂μ := by
            congr 1
            funext u
            have hsum := hasSum_compactBivPoissonKernel u
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun w ↦ compactBivPoissonKernel_nonneg w u)
              hsum.summable, hsum.tsum_eq]
            by_cases hu : 0 < (u.1 : ℝ) ∧ 0 < (u.2 : ℝ)
            · have hmem : u ∈ s := hu
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h), Set.indicator_of_mem hmem]
              simp
            · have hnmem : u ∉ s := hu
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu), Set.indicator_of_notMem hnmem]
              simp
      _ = μ s := by
            rw [lintegral_indicator_one hs_meas]
  have hreal := congrArg ENNReal.toReal henn
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)] at hreal
  have hcongr :
      (∑' w : ℕ × ℕ, (ENNReal.ofReal (mixingDensity compactBivPoissonKernel H w)).toReal) =
        ∑' w : ℕ × ℕ, mixingDensity compactBivPoissonKernel H w := by
    congr 1
    funext w
    exact ENNReal.toReal_ofReal (mixingDensity_nonneg (compactBivPoissonKernel_nonneg w))
  rw [hcongr] at hreal
  exact hreal

/-! ### Bivariate Poisson Mixture Identifiability (Karlis & Xekalaki 2005) -/

private lemma hasSum_pgf_poisson1D (t : ℝ) (ξ : ℝ≥0) :
    HasSum (fun k : ℕ ↦ t ^ k * (poissonMeasure ξ).real {k})
      (Real.exp (-(1 - t) * (ξ : ℝ))) := by
  have hexp : HasSum (fun k : ℕ ↦ (t * (ξ : ℝ)) ^ k / (k.factorial : ℝ))
      (Real.exp (t * (ξ : ℝ))) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (t * (ξ : ℝ))
  have hmul := hexp.mul_left (Real.exp (-(ξ : ℝ)))
  have hval : Real.exp (-(ξ : ℝ)) * Real.exp (t * (ξ : ℝ)) = Real.exp (-(1 - t) * (ξ : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hval] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [poissonMeasure_real_singleton, mul_pow]
  ring

private lemma hasSum_pgf_bivPoissonKernel (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (ξ : ℝ≥0 × ℝ≥0) :
    HasSum (fun w : ℕ × ℕ ↦ t₁ ^ w.1 * t₂ ^ w.2 * bivPoissonKernel w ξ)
      (Real.exp (-(1 - t₁) * (ξ.1 : ℝ) - (1 - t₂) * (ξ.2 : ℝ))) := by
  have h1 := hasSum_pgf_poisson1D t₁ ξ.1
  have h2 := hasSum_pgf_poisson1D t₂ ξ.2
  have hnn1 : ∀ k : ℕ, 0 ≤ t₁ ^ k * (poissonMeasure ξ.1).real {k} := fun k ↦
    mul_nonneg (pow_nonneg ht₁ k) measureReal_nonneg
  have hnn2 : ∀ k : ℕ, 0 ≤ t₂ ^ k * (poissonMeasure ξ.2).real {k} := fun k ↦
    mul_nonneg (pow_nonneg ht₂ k) measureReal_nonneg
  have hsum := h1.summable.mul_of_nonneg h2.summable hnn1 hnn2
  have hprod := h1.mul h2 hsum
  have hval : Real.exp (-(1 - t₁) * (ξ.1 : ℝ)) * Real.exp (-(1 - t₂) * (ξ.2 : ℝ)) =
      Real.exp (-(1 - t₁) * (ξ.1 : ℝ) - (1 - t₂) * (ξ.2 : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hval] at hprod
  refine hprod.congr_fun fun w ↦ ?_
  rw [bivPoissonKernel_apply]
  ring

private lemma tsum_pgf_eq_laplace (G : ProbabilityMeasure (ℝ≥0 × ℝ≥0))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) :
    ∑' w : ℕ × ℕ, t₁ ^ w.1 * t₂ ^ w.2 * mixingDensity bivPoissonKernel G w =
      ∫ ξ, Real.exp (-(1 - t₁) * (ξ.1 : ℝ) - (1 - t₂) * (ξ.2 : ℝ))
        ∂(G : Measure (ℝ≥0 × ℝ≥0)) := by
  let μ : Measure (ℝ≥0 × ℝ≥0) := (G : Measure (ℝ≥0 × ℝ≥0))
  have hterm_nn : ∀ w : ℕ × ℕ, ∀ ξ : ℝ≥0 × ℝ≥0,
      0 ≤ t₁ ^ w.1 * t₂ ^ w.2 * bivPoissonKernel w ξ := fun w ξ ↦
    mul_nonneg (mul_nonneg (pow_nonneg ht₁.1 w.1) (pow_nonneg ht₂.1 w.2))
      (bivPoissonKernel_nonneg w ξ)
  have hterm_int :
      ∀ w : ℕ × ℕ, Integrable (fun ξ ↦ t₁ ^ w.1 * t₂ ^ w.2 * bivPoissonKernel w ξ) μ := by
    intro w
    have hbd : ∀ ξ, ‖t₁ ^ w.1 * t₂ ^ w.2 * bivPoissonKernel w ξ‖ ≤ 1 := by
      intro ξ
      rw [Real.norm_of_nonneg (hterm_nn w ξ)]
      have h1 : t₁ ^ w.1 ≤ 1 := pow_le_one₀ ht₁.1 ht₁.2
      have h2 : t₂ ^ w.2 ≤ 1 := pow_le_one₀ ht₂.1 ht₂.2
      have h12 : t₁ ^ w.1 * t₂ ^ w.2 ≤ 1 := by
        nlinarith [pow_nonneg ht₁.1 w.1, pow_nonneg ht₂.1 w.2]
      have h3 : bivPoissonKernel w ξ ≤ 1 := bivPoissonKernel_le_one w ξ
      nlinarith [mul_nonneg (pow_nonneg ht₁.1 w.1) (pow_nonneg ht₂.1 w.2),
        bivPoissonKernel_nonneg w ξ]
    exact Integrable.of_bound
      ((continuous_const.mul (continuous_bivPoissonKernel w)).aestronglyMeasurable) 1
      (ae_of_all _ hbd)
  have hexp_int : Integrable
      (fun ξ : ℝ≥0 × ℝ≥0 ↦ Real.exp (-(1 - t₁) * (ξ.1 : ℝ) - (1 - t₂) * (ξ.2 : ℝ))) μ := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ξ ↦ ?_)
    · exact (Real.continuous_exp.comp
        ((continuous_const.mul (NNReal.continuous_coe.comp continuous_fst)).sub
          (continuous_const.mul
            (NNReal.continuous_coe.comp continuous_snd)))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)), Real.exp_le_one_iff]
      have h1 : 0 ≤ (1 - t₁) * (ξ.1 : ℝ) := mul_nonneg (sub_nonneg.mpr ht₁.2) ξ.1.coe_nonneg
      have h2 : 0 ≤ (1 - t₂) * (ξ.2 : ℝ) := mul_nonneg (sub_nonneg.mpr ht₂.2) ξ.2.coe_nonneg
      linarith
  have henn :
      ∑' w : ℕ × ℕ, ENNReal.ofReal (t₁ ^ w.1 * t₂ ^ w.2 * mixingDensity bivPoissonKernel G w) =
        ENNReal.ofReal (∫ ξ, Real.exp (-(1 - t₁) * (ξ.1 : ℝ) - (1 - t₂) * (ξ.2 : ℝ)) ∂μ) := by
    calc ∑' w : ℕ × ℕ, ENNReal.ofReal (t₁ ^ w.1 * t₂ ^ w.2 * mixingDensity bivPoissonKernel G w)
        = ∑' w : ℕ × ℕ, ∫⁻ ξ, ENNReal.ofReal (t₁ ^ w.1 * t₂ ^ w.2 * bivPoissonKernel w ξ) ∂μ := by
            congr 1
            funext w
            rw [mixingDensity_apply, ← integral_const_mul,
              ofReal_integral_eq_lintegral_ofReal (hterm_int w) (ae_of_all _ (hterm_nn w))]
      _ = ∫⁻ ξ, ∑' w : ℕ × ℕ, ENNReal.ofReal (t₁ ^ w.1 * t₂ ^ w.2 * bivPoissonKernel w ξ) ∂μ := by
            refine (lintegral_tsum (f := fun (w : ℕ × ℕ) (ξ : ℝ≥0 × ℝ≥0) ↦
              ENNReal.ofReal (t₁ ^ w.1 * t₂ ^ w.2 * bivPoissonKernel w ξ)) fun w ↦ ?_).symm
            have hcont : Continuous (fun ξ ↦ t₁ ^ w.1 * t₂ ^ w.2 * bivPoissonKernel w ξ) :=
              continuous_const.mul (continuous_bivPoissonKernel w)
            exact (hcont.measurable.ennreal_ofReal).aemeasurable
      _ = ∫⁻ ξ, ENNReal.ofReal (Real.exp (-(1 - t₁) * (ξ.1 : ℝ) - (1 - t₂) * (ξ.2 : ℝ))) ∂μ := by
            congr 1
            funext ξ
            have hsum := hasSum_pgf_bivPoissonKernel t₁ t₂ ht₁.1 ht₂.1 ξ
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun w ↦ hterm_nn w ξ) hsum.summable,
              hsum.tsum_eq]
      _ = ENNReal.ofReal (∫ ξ, Real.exp (-(1 - t₁) * (ξ.1 : ℝ) - (1 - t₂) * (ξ.2 : ℝ)) ∂μ) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hexp_int
              (ae_of_all _ fun _ ↦ le_of_lt (Real.exp_pos _))]
  have hreal := congrArg ENNReal.toReal henn
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ le_of_lt (Real.exp_pos _))] at hreal
  refine Eq.trans ?_ hreal
  congr 1
  funext w
  rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (pow_nonneg ht₁.1 w.1) (pow_nonneg ht₂.1 w.2))
    (mixingDensity_nonneg (bivPoissonKernel_nonneg w)))]

private noncomputable def laplaceHol (G : ProbabilityMeasure (ℝ≥0 × ℝ≥0)) (s₂ : ℝ) (z : ℂ) : ℂ :=
  ∫ ξ, Complex.exp (-z * (ξ.1 : ℂ) - (s₂ : ℂ) * (ξ.2 : ℂ)) ∂(G : Measure (ℝ≥0 × ℝ≥0))

private lemma mul_exp_neg_le_inv {δ x : ℝ} (hδ : 0 < δ) :
    x * Real.exp (-(δ * x)) ≤ δ⁻¹ := by
  have hexp : δ * x ≤ Real.exp (δ * x) := by
    linarith [Real.add_one_le_exp (δ * x)]
  have hpos : 0 < Real.exp (δ * x) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ hδ]
  linarith [mul_comm x δ]

private lemma analyticOnNhd_laplaceHol (G : ProbabilityMeasure (ℝ≥0 × ℝ≥0))
    {s₂ : ℝ} (hs₂ : 0 ≤ s₂) :
    AnalyticOnNhd ℂ (laplaceHol G s₂) {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro z₀ hz₀
  refine (DifferentiableAt.differentiableWithinAt ?_)
  let μ : Measure (ℝ≥0 × ℝ≥0) := (G : Measure (ℝ≥0 × ℝ≥0))
  let F : ℂ → ℝ≥0 × ℝ≥0 → ℂ :=
    fun z ξ ↦ Complex.exp (-z * (ξ.1 : ℂ) - (s₂ : ℂ) * (ξ.2 : ℂ))
  let F' : ℂ → ℝ≥0 × ℝ≥0 → ℂ :=
    fun z ξ ↦ -(ξ.1 : ℂ) * Complex.exp (-z * (ξ.1 : ℂ) - (s₂ : ℂ) * (ξ.2 : ℂ))
  let δ : ℝ := z₀.re / 2
  have hδ : 0 < δ := half_pos hz₀
  have hball_nhds : Metric.ball z₀ δ ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hδ
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ :=
    Eventually.of_forall fun z ↦ by
      have hcont : Continuous (F z) := by
        refine Complex.continuous_exp.comp ?_
        exact (continuous_const.mul
          (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp continuous_fst))).sub
          (continuous_const.mul
            (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp continuous_snd)))
      exact hcont.aestronglyMeasurable
  have hF_int : Integrable (F z₀) μ := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ξ ↦ ?_)
    · exact (Complex.continuous_exp.comp
        ((continuous_const.mul
          (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp continuous_fst))).sub
          (continuous_const.mul
            (Complex.continuous_ofReal.comp
              (NNReal.continuous_coe.comp continuous_snd))))).aestronglyMeasurable
    · rw [Complex.norm_exp]
      have hre : (-z₀ * (ξ.1 : ℂ) - (s₂ : ℂ) * (ξ.2 : ℂ)).re =
          -z₀.re * (ξ.1 : ℝ) - s₂ * (ξ.2 : ℝ) := by
        simp
      rw [hre, Real.exp_le_one_iff]
      have h1 : 0 ≤ z₀.re * (ξ.1 : ℝ) := mul_nonneg (le_of_lt hz₀) ξ.1.coe_nonneg
      have h2 : 0 ≤ s₂ * (ξ.2 : ℝ) := mul_nonneg hs₂ ξ.2.coe_nonneg
      linarith
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ := by
    have hcont : Continuous (F' z₀) := by
      refine (continuous_neg.comp
        (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp continuous_fst))).mul ?_
      refine Complex.continuous_exp.comp ?_
      exact (continuous_const.mul
        (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp continuous_fst))).sub
        (continuous_const.mul
          (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp continuous_snd)))
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᵐ ξ ∂μ, ∀ z ∈ Metric.ball z₀ δ, ‖F' z ξ‖ ≤ δ⁻¹ := by
    refine ae_of_all _ fun ξ z hz ↦ ?_
    have hzre : δ < z.re := by
      have hdist : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
      have hlt : ‖z - z₀‖ < δ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hneg := (abs_lt.mp (lt_of_le_of_lt hdist hlt)).1
      linarith [show z₀.re = 2 * δ by ring]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ξ.1.coe_nonneg,
      Complex.norm_exp]
    have hre : (-z * (ξ.1 : ℂ) - (s₂ : ℂ) * (ξ.2 : ℂ)).re =
        -z.re * (ξ.1 : ℝ) - s₂ * (ξ.2 : ℝ) := by
      simp
    rw [hre]
    have hle : -z.re * (ξ.1 : ℝ) - s₂ * (ξ.2 : ℝ) ≤ -(δ * (ξ.1 : ℝ)) := by
      have h1 : δ * (ξ.1 : ℝ) ≤ z.re * (ξ.1 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_of_lt hzre) ξ.1.coe_nonneg
      have h2 : 0 ≤ s₂ * (ξ.2 : ℝ) := mul_nonneg hs₂ ξ.2.coe_nonneg
      linarith
    calc (ξ.1 : ℝ) * Real.exp (-z.re * (ξ.1 : ℝ) - s₂ * (ξ.2 : ℝ))
        ≤ (ξ.1 : ℝ) * Real.exp (-(δ * (ξ.1 : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) ξ.1.coe_nonneg
      _ ≤ δ⁻¹ := mul_exp_neg_le_inv hδ
  have hderiv : ∀ᵐ ξ ∂μ, ∀ z ∈ Metric.ball z₀ δ, HasDerivAt (fun w ↦ F w ξ) (F' z ξ) z := by
    refine ae_of_all _ fun ξ z _ ↦ ?_
    have hlin :
        HasDerivAt (fun w : ℂ ↦ -w * (ξ.1 : ℂ) - (s₂ : ℂ) * (ξ.2 : ℂ)) (-(ξ.1 : ℂ)) z := by
      simpa using (((hasDerivAt_id z).neg).mul_const (ξ.1 : ℂ)).sub_const ((s₂ : ℂ) * (ξ.2 : ℂ))
    have hexp := hlin.cexp
    simpa [F, F', mul_comm] using hexp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds hF_meas hF_int hF'_meas
    hbound (integrable_const δ⁻¹) hderiv).2.differentiableAt

private lemma laplace_eq_pos_of_eq_Ioo {G₁ G₂ : ProbabilityMeasure (ℝ≥0 × ℝ≥0)}
    {s₂ : ℝ} (hs₂ : 0 ≤ s₂)
    (heq : ∀ s₁ ∈ Ioo (0 : ℝ) 1,
      ∫ ξ, Real.exp (-s₁ * (ξ.1 : ℝ) - s₂ * (ξ.2 : ℝ)) ∂(G₁ : Measure (ℝ≥0 × ℝ≥0)) =
      ∫ ξ, Real.exp (-s₁ * (ξ.1 : ℝ) - s₂ * (ξ.2 : ℝ)) ∂(G₂ : Measure (ℝ≥0 × ℝ≥0))) :
    ∀ s₁ : ℝ, 0 < s₁ →
      ∫ ξ, Real.exp (-s₁ * (ξ.1 : ℝ) - s₂ * (ξ.2 : ℝ)) ∂(G₁ : Measure (ℝ≥0 × ℝ≥0)) =
      ∫ ξ, Real.exp (-s₁ * (ξ.1 : ℝ) - s₂ * (ξ.2 : ℝ)) ∂(G₂ : Measure (ℝ≥0 × ℝ≥0)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_conv : Convex ℝ U := by
    intro z hz w hw a b ha hb hab
    change 0 < z.re at hz
    change 0 < w.re at hw
    change 0 < (a • z + b • w).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simpa [ha0, hb1] using hw
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [mul_pos ha_pos hz, mul_nonneg hb (le_of_lt hw)]
  have h1 := analyticOnNhd_laplaceHol G₁ hs₂
  have h2 := analyticOnNhd_laplaceHol G₂ hs₂
  have hreal_val : ∀ (G : ProbabilityMeasure (ℝ≥0 × ℝ≥0)) (s₁ : ℝ),
      laplaceHol G s₂ (s₁ : ℂ) =
        ((∫ ξ, Real.exp (-s₁ * (ξ.1 : ℝ) - s₂ * (ξ.2 : ℝ))
            ∂(G : Measure (ℝ≥0 × ℝ≥0)) : ℝ) : ℂ) := by
    intro G s₁
    rw [laplaceHol]
    have hfn : (fun ξ : ℝ≥0 × ℝ≥0 ↦ Complex.exp (-(s₁ : ℂ) * (ξ.1 : ℂ) - (s₂ : ℂ) * (ξ.2 : ℂ))) =
        fun ξ : ℝ≥0 × ℝ≥0 ↦ ((Real.exp (-s₁ * (ξ.1 : ℝ) - s₂ * (ξ.2 : ℝ)) : ℝ) : ℂ) := by
      funext ξ
      rw [Complex.ofReal_exp]
      push_cast
      ring_nf
    rw [hfn]
    exact integral_ofReal (𝕜 := ℂ)
  let z₀ : ℂ := ((1 / 2 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ U := by
    change 0 < z₀.re
    norm_num [z₀]
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, laplaceHol G₁ s₂ z = laplaceHol G₂ s₂ z := by
    let seq : ℕ → ℂ := fun n ↦ (((1 / 2 : ℝ) + ((n : ℝ) + 4)⁻¹ : ℝ) : ℂ)
    have hseq_ne : ∀ n, seq n ≠ z₀ := by
      intro n h
      have h' := Complex.ofReal_injective h
      have hpos : (0 : ℝ) < ((n : ℝ) + 4)⁻¹ := inv_pos.mpr (by positivity)
      linarith
    have hseq_tendsto : Tendsto seq atTop (𝓝[≠] z₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hseq_ne⟩
      have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + (4 : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hreal_lim :
          Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + ((n : ℝ) + 4)⁻¹) atTop (𝓝 (1 / 2 : ℝ)) := by
        simpa only [add_zero, Function.comp_apply] using
          (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (tendsto_inv_atTop_zero.comp hadd)
      exact (Complex.continuous_ofReal.tendsto (1 / 2 : ℝ)).comp hreal_lim
    refine hseq_tendsto.frequently (Eventually.frequently (Eventually.of_forall fun n ↦ ?_))
    have hmem : (1 / 2 : ℝ) + ((n : ℝ) + 4)⁻¹ ∈ Ioo (0 : ℝ) 1 := by
      have hpos : (0 : ℝ) < ((n : ℝ) + 4)⁻¹ := inv_pos.mpr (by positivity)
      have hle : ((n : ℝ) + 4)⁻¹ ≤ 1 / 4 := by
        rw [one_div]
        exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨by linarith, by linarith⟩
    rw [hreal_val G₁, hreal_val G₂, heq _ hmem]
  have heqU := h1.eqOn_of_preconnected_of_frequently_eq h2 hU_conv.isPreconnected hz₀ hfreq
  intro s₁ hs₁
  have hmem : (s₁ : ℂ) ∈ U := by
    change 0 < ((s₁ : ℂ)).re
    simpa using hs₁
  have hC := heqU hmem
  rw [hreal_val G₁, hreal_val G₂] at hC
  exact Complex.ofReal_injective hC

private lemma laplace_eq_all_nonneg {G₁ G₂ : ProbabilityMeasure (ℝ≥0 × ℝ≥0)}
    (hIcc : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
      ∫ ξ, Real.exp (-s₁ * (ξ.1 : ℝ) - s₂ * (ξ.2 : ℝ)) ∂(G₁ : Measure (ℝ≥0 × ℝ≥0)) =
      ∫ ξ, Real.exp (-s₁ * (ξ.1 : ℝ) - s₂ * (ξ.2 : ℝ)) ∂(G₂ : Measure (ℝ≥0 × ℝ≥0))) :
    ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → 0 ≤ s₂ →
      ∫ ξ, Real.exp (-s₁ * (ξ.1 : ℝ) - s₂ * (ξ.2 : ℝ)) ∂(G₁ : Measure (ℝ≥0 × ℝ≥0)) =
      ∫ ξ, Real.exp (-s₁ * (ξ.1 : ℝ) - s₂ * (ξ.2 : ℝ)) ∂(G₂ : Measure (ℝ≥0 × ℝ≥0)) := by
  have hstep1 : ∀ s₁ : ℝ, 0 ≤ s₁ → ∀ s₂ ∈ Icc (0 : ℝ) 1,
      ∫ ξ, Real.exp (-s₁ * (ξ.1 : ℝ) - s₂ * (ξ.2 : ℝ)) ∂(G₁ : Measure (ℝ≥0 × ℝ≥0)) =
      ∫ ξ, Real.exp (-s₁ * (ξ.1 : ℝ) - s₂ * (ξ.2 : ℝ)) ∂(G₂ : Measure (ℝ≥0 × ℝ≥0)) := by
    intro s₁ hs₁ s₂ hs₂
    by_cases h0 : s₁ = 0
    · subst h0
      exact hIcc 0 ⟨le_rfl, zero_le_one⟩ s₂ hs₂
    · exact laplace_eq_pos_of_eq_Ioo hs₂.1
        (fun r hr ↦ hIcc r ⟨le_of_lt hr.1, le_of_lt hr.2⟩ s₂ hs₂)
        s₁ (lt_of_le_of_ne hs₁ (Ne.symm h0))
  intro s₁ s₂ hs₁ hs₂
  by_cases h20 : s₂ = 0
  · subst h20
    exact hstep1 s₁ hs₁ 0 ⟨le_rfl, zero_le_one⟩
  · have hswap : ∀ (G : ProbabilityMeasure (ℝ≥0 × ℝ≥0)) (a b : ℝ),
        ∫ ξ, Real.exp (-b * (ξ.1 : ℝ) - a * (ξ.2 : ℝ))
          ∂((G.map Prod.swap) : Measure (ℝ≥0 × ℝ≥0)) =
        ∫ ξ, Real.exp (-a * (ξ.1 : ℝ) - b * (ξ.2 : ℝ)) ∂(G : Measure (ℝ≥0 × ℝ≥0)) := by
      intro G a b
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map continuous_swap.measurable.aemeasurable]
      · congr 1
        funext ξ
        simp only [Prod.fst_swap, Prod.snd_swap]
        congr 1
        ring
      · exact (Real.continuous_exp.comp
          ((continuous_const.mul (NNReal.continuous_coe.comp continuous_fst)).sub
            (continuous_const.mul
              (NNReal.continuous_coe.comp continuous_snd)))).aestronglyMeasurable
    have hswapped := laplace_eq_pos_of_eq_Ioo (G₁ := G₁.map Prod.swap) (G₂ := G₂.map Prod.swap)
      hs₁ (fun r hr ↦ by
        rw [hswap G₁, hswap G₂]
        exact hstep1 s₁ hs₁ r ⟨le_of_lt hr.1, le_of_lt hr.2⟩)
      s₂ (lt_of_le_of_ne hs₂ (Ne.symm h20))
    rw [hswap G₁, hswap G₂] at hswapped
    exact hswapped

private lemma probabilityMeasure_unitSquare_eq_of_moments_eq
    {μ₁ μ₂ : ProbabilityMeasure (I × I)}
    (hmom : ∀ n₁ n₂ : ℕ,
      ∫ u, (u.1 : ℝ) ^ n₁ * (u.2 : ℝ) ^ n₂ ∂(μ₁ : Measure (I × I)) =
      ∫ u, (u.1 : ℝ) ^ n₁ * (u.2 : ℝ) ^ n₂ ∂(μ₂ : Measure (I × I))) :
    μ₁ = μ₂ := by
  let p₁ : C(I × I, ℝ) := ⟨fun u ↦ (u.1 : ℝ), continuous_subtype_val.comp continuous_fst⟩
  let p₂ : C(I × I, ℝ) := ⟨fun u ↦ (u.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩
  let M : Set C(I × I, ℝ) := {f | ∃ n₁ n₂ : ℕ, f = p₁ ^ n₁ * p₂ ^ n₂}
  have hone_mem : (1 : C(I × I, ℝ)) ∈ Submodule.span ℝ M :=
    Submodule.subset_span ⟨0, 0, by simp⟩
  have hmul_mem : ∀ f ∈ Submodule.span ℝ M, ∀ g ∈ Submodule.span ℝ M,
      f * g ∈ Submodule.span ℝ M := by
    intro f hf g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · intro x hx
      rcases hx with ⟨a₁, a₂, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · intro y hy
        rcases hy with ⟨b₁, b₂, rfl⟩
        refine Submodule.subset_span ⟨a₁ + b₁, a₂ + b₂, ?_⟩
        ext u
        simp [p₁, p₂, pow_add]
        ring
      · simp
      · intro y₁ y₂ _ _ hy₁ hy₂
        rw [mul_add]
        exact Submodule.add_mem _ hy₁ hy₂
      · intro c y _ hy
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ c hy
    · simp
    · intro x₁ x₂ _ _ hx₁ hx₂
      rw [add_mul]
      exact Submodule.add_mem _ hx₁ hx₂
    · intro c x _ hx
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ c hx
  let A : Subalgebra ℝ C(I × I, ℝ) :=
    { carrier := (Submodule.span ℝ M : Set C(I × I, ℝ))
      add_mem' := fun {f g} hf hg ↦ Submodule.add_mem _ hf hg
      one_mem' := hone_mem
      mul_mem' := fun {f g} hf hg ↦ hmul_mem f hf g hg
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r hone_mem }
  have hsep : A.SeparatesPoints := by
    intro u v huv
    by_cases h1 : u.1 ≠ v.1
    · refine ⟨p₁, ⟨p₁, Submodule.subset_span ⟨1, 0, by simp⟩, rfl⟩, ?_⟩
      intro hval
      exact h1 (Subtype.ext hval)
    · push Not at h1
      have h2 : u.2 ≠ v.2 := fun h2 ↦ huv (Prod.ext h1 h2)
      refine ⟨p₂, ⟨p₂, Submodule.subset_span ⟨0, 1, by simp⟩, rfl⟩, ?_⟩
      intro hval
      exact h2 (Subtype.ext hval)
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let I₁ : C(I × I, ℝ) → ℝ := fun f ↦ ∫ u, f u ∂(μ₁ : Measure (I × I))
  let I₂ : C(I × I, ℝ) → ℝ := fun f ↦ ∫ u, f u ∂(μ₂ : Measure (I × I))
  have hcont : ∀ (μ : ProbabilityMeasure (I × I)),
      Continuous (fun f : C(I × I, ℝ) ↦ ∫ u, f u ∂(μ : Measure (I × I))) := by
    intro μ
    refine Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun g hfg ↦ ?_⟩
    have hf_int : Integrable (fun u ↦ f u) (μ : Measure (I × I)) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hg_int : Integrable (fun u ↦ g u) (μ : Measure (I × I)) :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [Real.dist_eq, ← integral_sub hg_int hf_int]
    calc |∫ u, (g u - f u) ∂(μ : Measure (I × I))|
        ≤ ∫ u, |g u - f u| ∂(μ : Measure (I × I)) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : I × I, dist g f ∂(μ : Measure (I × I)) := by
          refine integral_mono ((hg_int.sub hf_int).abs) (integrable_const _) fun u ↦ ?_
          rw [← Real.dist_eq]
          exact ContinuousMap.dist_apply_le_dist u
      _ = dist g f := by simp
      _ < ε := hfg
  have hclosed : IsClosed {f : C(I × I, ℝ) | I₁ f = I₂ f} :=
    isClosed_eq (hcont μ₁) (hcont μ₂)
  have hsub : (A : Set C(I × I, ℝ)) ⊆ {f : C(I × I, ℝ) | I₁ f = I₂ f} := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · intro g hg
      rcases hg with ⟨n₁, n₂, rfl⟩
      simpa [I₁, I₂, p₁, p₂] using hmom n₁ n₂
    · simp [I₁, I₂]
    · intro g₁ g₂ _ _ h₁ h₂
      have hg₁₁ : Integrable g₁ (μ₁ : Measure (I × I)) :=
        g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hg₂₁ : Integrable g₂ (μ₁ : Measure (I × I)) :=
        g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hg₁₂ : Integrable g₁ (μ₂ : Measure (I × I)) :=
        g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hg₂₂ : Integrable g₂ (μ₂ : Measure (I × I)) :=
        g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change ∫ u, (g₁ u + g₂ u) ∂(μ₁ : Measure (I × I)) =
        ∫ u, (g₁ u + g₂ u) ∂(μ₂ : Measure (I × I))
      rw [integral_add hg₁₁ hg₂₁, integral_add hg₁₂ hg₂₂]
      exact congrArg₂ (· + ·) h₁ h₂
    · intro c g _ hg
      change ∫ u, c * g u ∂(μ₁ : Measure (I × I)) = ∫ u, c * g u ∂(μ₂ : Measure (I × I))
      rw [integral_const_mul, integral_const_mul]
      exact congrArg (c * ·) hg
  have hall : ∀ f : C(I × I, ℝ), I₁ f = I₂ f := by
    intro f
    have hf_mem : f ∈ A.topologicalClosure := by
      rw [hdense]
      trivial
    exact (hclosed.closure_subset_iff.mpr hsub) hf_mem
  apply ProbabilityMeasure.toMeasure_injective
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  exact hall f.toContinuousMap

/-- Bivariate independent Poisson mixtures are identifiable (Karlis and Xekalaki 2005): if two
mixing probability distributions $G_1, G_2$ on $\mathbb{R}_{\ge 0}^2$ induce the same bivariate
Poisson mixture PMF, then $G_1 = G_2$. -/
theorem isMixtureIdentifiable_bivPoissonKernel :
    IsMixtureIdentifiable bivPoissonKernel := by
  rw [isMixtureIdentifiable_iff]
  intro G₁ G₂ hmix
  have hIcc : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
      ∫ ξ, Real.exp (-s₁ * (ξ.1 : ℝ) - s₂ * (ξ.2 : ℝ)) ∂(G₁ : Measure (ℝ≥0 × ℝ≥0)) =
      ∫ ξ, Real.exp (-s₁ * (ξ.1 : ℝ) - s₂ * (ξ.2 : ℝ)) ∂(G₂ : Measure (ℝ≥0 × ℝ≥0)) := by
    intro s₁ hs₁ s₂ hs₂
    have ht₁ : 1 - s₁ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs₁.2, sub_le_self 1 hs₁.1⟩
    have ht₂ : 1 - s₂ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs₂.2, sub_le_self 1 hs₂.1⟩
    have h1 := tsum_pgf_eq_laplace G₁ ht₁ ht₂
    have h2 := tsum_pgf_eq_laplace G₂ ht₁ ht₂
    simp only [sub_sub_cancel] at h1 h2
    rw [← h1, ← h2, hmix]
  have hlap := laplace_eq_all_nonneg hIcc
  let μ₁ : ProbabilityMeasure (I × I) := G₁.map expEmbed
  let μ₂ : ProbabilityMeasure (I × I) := G₂.map expEmbed
  have hmom : ∀ n₁ n₂ : ℕ,
      ∫ u, (u.1 : ℝ) ^ n₁ * (u.2 : ℝ) ^ n₂ ∂(μ₁ : Measure (I × I)) =
      ∫ u, (u.1 : ℝ) ^ n₁ * (u.2 : ℝ) ^ n₂ ∂(μ₂ : Measure (I × I)) := by
    intro n₁ n₂
    have hcont : Continuous (fun u : I × I ↦ (u.1 : ℝ) ^ n₁ * (u.2 : ℝ) ^ n₂) :=
      ((continuous_subtype_val.comp continuous_fst).pow n₁).mul
        ((continuous_subtype_val.comp continuous_snd).pow n₂)
    have hrew : ∀ G : ProbabilityMeasure (ℝ≥0 × ℝ≥0),
        ∫ u, (u.1 : ℝ) ^ n₁ * (u.2 : ℝ) ^ n₂ ∂((G.map expEmbed) : Measure (I × I)) =
        ∫ ξ, Real.exp (-(n₁ : ℝ) * (ξ.1 : ℝ) - (n₂ : ℝ) * (ξ.2 : ℝ))
          ∂(G : Measure (ℝ≥0 × ℝ≥0)) := by
      intro G
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map measurable_expEmbed.aemeasurable hcont.aestronglyMeasurable]
      congr 1
      funext ξ
      simp only [expEmbed_fst_coe, expEmbed_snd_coe, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [hrew G₁, hrew G₂]
    exact hlap (n₁ : ℝ) (n₂ : ℝ) (Nat.cast_nonneg n₁) (Nat.cast_nonneg n₂)
  have hμ : μ₁ = μ₂ := probabilityMeasure_unitSquare_eq_of_moments_eq hmom
  have hmeas : (μ₁ : Measure (I × I)) = (μ₂ : Measure (I × I)) :=
    congrArg (fun P : ProbabilityMeasure (I × I) ↦ (P : Measure (I × I))) hμ
  apply ProbabilityMeasure.toMeasure_injective
  have hpull : ∀ G : ProbabilityMeasure (ℝ≥0 × ℝ≥0),
      Measure.map negLogProj ((G.map expEmbed : ProbabilityMeasure (I × I)) : Measure (I × I)) =
        (G : Measure (ℝ≥0 × ℝ≥0)) := by
    intro G
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_negLogProj measurable_expEmbed]
    have hid : negLogProj ∘ expEmbed = id := funext negLogProj_expEmbed
    rw [hid, Measure.map_id]
  rw [← hpull G₁, ← hpull G₂]
  exact congrArg (Measure.map negLogProj) hmeas

/-! ### One-Dimensional Poisson Mixture Identifiability Corollary -/

/-- One-dimensional Poisson probability mass function
$P(W = k \mid \xi) = \mathrm{Po}(\xi)\{k\}$. -/
noncomputable def poissonKernel1D (k : ℕ) (ξ : ℝ≥0) : ℝ :=
  (poissonMeasure ξ).real {k}

lemma poissonKernel1D_def :
    poissonKernel1D = fun k ξ ↦ (poissonMeasure ξ).real {k} := by
  rfl

@[simp]
lemma poissonKernel1D_apply (k : ℕ) (ξ : ℝ≥0) :
    poissonKernel1D k ξ = (poissonMeasure ξ).real {k} := by
  rfl

/-- One-dimensional Poisson mixtures are identifiable, deduced from
`isMixtureIdentifiable_bivPoissonKernel` by embedding $\xi \mapsto (\xi, 0)$. -/
theorem isMixtureIdentifiable_poissonKernel1D :
    IsMixtureIdentifiable poissonKernel1D := by
  rw [isMixtureIdentifiable_iff]
  intro G₁ G₂ hmix
  let ι : ℝ≥0 → ℝ≥0 × ℝ≥0 := fun ξ ↦ (ξ, 0)
  have hι_meas : Measurable ι := measurable_id.prodMk measurable_const
  have hbiv : mixingDensity bivPoissonKernel (G₁.map ι) =
      mixingDensity bivPoissonKernel (G₂.map ι) := by
    funext w
    have hcalc : ∀ G : ProbabilityMeasure ℝ≥0,
        mixingDensity bivPoissonKernel (G.map ι) w =
          (poissonMeasure 0).real {w.2} * mixingDensity poissonKernel1D G w.1 := by
      intro G
      rw [mixingDensity_apply, ProbabilityMeasure.toMeasure_map,
        integral_map hι_meas.aemeasurable (continuous_bivPoissonKernel w).aestronglyMeasurable,
        mixingDensity_apply, ← integral_const_mul]
      congr 1
      funext ξ
      rw [bivPoissonKernel_apply, poissonKernel1D_apply, mul_comm]
    rw [hcalc G₁, hcalc G₂, hmix]
  have hmap : G₁.map ι = G₂.map ι :=
    (isMixtureIdentifiable_iff.mp isMixtureIdentifiable_bivPoissonKernel) _ _ hbiv
  apply ProbabilityMeasure.toMeasure_injective
  have hpull : ∀ G : ProbabilityMeasure ℝ≥0,
      Measure.map Prod.fst ((G.map ι : ProbabilityMeasure (ℝ≥0 × ℝ≥0)) : Measure (ℝ≥0 × ℝ≥0)) =
        (G : Measure ℝ≥0) := by
    intro G
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst hι_meas]
    have hid : Prod.fst ∘ ι = id := rfl
    rw [hid, Measure.map_id]
  rw [← hpull G₁, ← hpull G₂]
  have hmap_m : ((G₁.map ι : ProbabilityMeasure (ℝ≥0 × ℝ≥0)) : Measure (ℝ≥0 × ℝ≥0)) =
      ((G₂.map ι : ProbabilityMeasure (ℝ≥0 × ℝ≥0)) : Measure (ℝ≥0 × ℝ≥0)) :=
    congrArg (fun P : ProbabilityMeasure (ℝ≥0 × ℝ≥0) ↦ (P : Measure (ℝ≥0 × ℝ≥0))) hmap
  exact congrArg (Measure.map Prod.fst) hmap_m

end Papers.arxiv_2107_09296
