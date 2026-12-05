module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Hoi-To Wai, "State Dependent
   Performative Prediction with Stochastic Approximation", arXiv:2110.00800,
   https://arxiv.org/abs/2110.00800. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00800.NonConvex

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Genuine Non-Convex Positive-Bias Performative SA Witness

Non-vacuity and intended-domain joint satisfiability witness (`exists_cor_ncvx_witness`) for the
non-convex convergence analysis (§3 and Appendix B `\label{app:noncvx}`, Corollary 1
`\label{cor:ncvx}`) of Qiang Li and Hoi-To Wai, *"State Dependent Performative Prediction with
Stochastic Approximation"* (`arXiv:2110.00800v1`):

- Constructs a concrete state-dependent Markovian SA system on `E = ℝ`, `Z = Bool` whose
  performative risk `V(θ) = 2 - cos θ + (1/40) sin² θ` is genuinely non-convex
  (`¬ ConvexOn ℝ Set.univ V`), whose score bias is strictly positive (`0 < c₀`), whose controlled
  kernel is genuinely state-dependent (`P (0, true) ≠ P (0, false)`), and which jointly
  satisfies all hypotheses of `performativeRisk_grad_eq_add_score`,
  `isBiasedDrift_of_score_decomp`, `hasGradBiasUpperBound_of_score_decomp`, and
  `cor_nonconvex_inv_sqrt_rate_prod`.

All results rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2110_00800.witnessDensity`, `Papers.arxiv_2110_00800.witnessGradP`.
- `Papers.arxiv_2110_00800.exists_cor_ncvx_witness`.

## Source correspondence

- `main.tex`:
  - Lines 455–491, 719–760: joint satisfiability
    witness `exists_cor_ncvx_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_00800

open Filter Finset MeasureTheory ProbabilityTheory Performative Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

section NonConvexWitness

private def witnessBaseMeasure : Measure Bool :=
  Measure.dirac true + Measure.dirac false

/-- State-dependent Bernoulli density on `Bool` for the Appendix B non-convex witness:
`p_θ(true) = (1 + (1 / 10) sin θ) / 2` and `p_θ(false) = (1 - (1 / 10) sin θ) / 2`. -/
def witnessDensity (θ : ℝ) (b : Bool) : ℝ :=
  if b then (1 + (1 / 10) * Real.sin θ) / 2 else (1 - (1 / 10) * Real.sin θ) / 2

theorem witnessDensity_def :
    witnessDensity = fun (θ : ℝ) (b : Bool) ↦
      if b then (1 + (1 / 10) * Real.sin θ) / 2 else (1 - (1 / 10) * Real.sin θ) / 2 := by rfl

@[simp, grind =]
theorem witnessDensity_apply (θ : ℝ) (b : Bool) :
    witnessDensity θ b =
      if b then (1 + (1 / 10) * Real.sin θ) / 2 else (1 - (1 / 10) * Real.sin θ) / 2 := by rfl

/-- Spatial derivative `∂_θ p_θ(b)` of `witnessDensity`. -/
def witnessGradP (θ : ℝ) (b : Bool) : ℝ :=
  if b then (1 / 20) * Real.cos θ else -(1 / 20) * Real.cos θ

theorem witnessGradP_def :
    witnessGradP = fun (θ : ℝ) (b : Bool) ↦
      if b then (1 / 20) * Real.cos θ else -(1 / 20) * Real.cos θ := by rfl

@[simp, grind =]
theorem witnessGradP_apply (θ : ℝ) (b : Bool) :
    witnessGradP θ b = if b then (1 / 20) * Real.cos θ else -(1 / 20) * Real.cos θ := by rfl

private def witnessDist (θ : ℝ) : Measure Bool :=
  witnessBaseMeasure.withDensity (fun b ↦ ENNReal.ofReal (witnessDensity θ b))

private def witnessLoss (θ : ℝ) (b : Bool) : ℝ :=
  2 - Real.cos θ + if b then (1 / 4) * Real.sin θ else -(1 / 4) * Real.sin θ

private def witnessGradL (θ : ℝ) (b : Bool) : ℝ :=
  Real.sin θ + if b then (1 / 4) * Real.cos θ else -(1 / 4) * Real.cos θ

private theorem witnessDensity_pos (θ : ℝ) (b : Bool) : 0 < witnessDensity θ b := by
  have hs := Real.sin_le_one θ
  have hs' := Real.neg_one_le_sin θ
  cases b <;> dsimp [witnessDensity] <;> linarith

private theorem witnessDist_eq_sum (θ : ℝ) :
    witnessDist θ = ENNReal.ofReal (witnessDensity θ true) • Measure.dirac true +
      ENNReal.ofReal (witnessDensity θ false) • Measure.dirac false := by
  ext s hs
  rw [witnessDist, witnessBaseMeasure, withDensity_apply _ hs, Measure.restrict_add,
    lintegral_add_measure, ← lintegral_indicator hs, ← lintegral_indicator hs,
    lintegral_dirac' _ (measurable_of_countable _),
    lintegral_dirac' _ (measurable_of_countable _)]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
    simp [ht, hf, Measure.dirac_apply' _ hs]

private theorem isProbabilityMeasure_witnessDist (θ : ℝ) :
    IsProbabilityMeasure (witnessDist θ) := by
  refine ⟨?_⟩
  rw [witnessDist_eq_sum]
  simp only [add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add (witnessDensity_pos θ true).le (witnessDensity_pos θ false).le]
  have hsum : witnessDensity θ true + witnessDensity θ false = 1 := by
    dsimp [witnessDensity]; ring
  rw [hsum, ENNReal.ofReal_one]

private theorem integral_witnessDist (θ : ℝ) (g : Bool → ℝ) :
    ∫ b, g b ∂(witnessDist θ) = witnessDensity θ true * g true +
      witnessDensity θ false * g false := by
  have hi_t : Integrable g (ENNReal.ofReal (witnessDensity θ true) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi_f : Integrable g (ENNReal.ofReal (witnessDensity θ false) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [witnessDist_eq_sum, integral_add_measure hi_t hi_f,
    integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (witnessDensity_pos θ true).le,
    ENNReal.toReal_ofReal (witnessDensity_pos θ false).le, smul_eq_mul, smul_eq_mul]

private def witnessKernel : Kernel (ℝ × Bool) Bool where
  toFun q := (1 / 2 : ℝ≥0∞) • Measure.dirac q.2 + (1 / 2 : ℝ≥0∞) • witnessDist q.1
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_
    have hm_d : Measurable (fun q : ℝ × Bool ↦ Measure.dirac q.2 t) :=
      (measurable_of_countable (fun b : Bool ↦ Measure.dirac b t)).comp measurable_snd
    have hc_t : Continuous (fun θ : ℝ ↦ witnessDensity θ true) := by
      dsimp [witnessDensity]; fun_prop
    have hc_f : Continuous (fun θ : ℝ ↦ witnessDensity θ false) := by
      dsimp [witnessDensity]; fun_prop
    have hm_w : Measurable (fun q : ℝ × Bool ↦ witnessDist q.1 t) := by
      have heq : (fun q : ℝ × Bool ↦ witnessDist q.1 t) = fun q ↦
          ENNReal.ofReal (witnessDensity q.1 true) * Measure.dirac true t +
            ENNReal.ofReal (witnessDensity q.1 false) * Measure.dirac false t := by
        ext q; simp [witnessDist_eq_sum]
      rw [heq]
      exact (((hc_t.measurable.comp measurable_fst).ennreal_ofReal.mul measurable_const).add
        ((hc_f.measurable.comp measurable_fst).ennreal_ofReal.mul measurable_const))
    have hadd : (fun q : ℝ × Bool ↦
          ((1 / 2 : ℝ≥0∞) • Measure.dirac q.2 + (1 / 2 : ℝ≥0∞) • witnessDist q.1) t) =
        fun q ↦ (1 / 2 : ℝ≥0∞) * Measure.dirac q.2 t +
          (1 / 2 : ℝ≥0∞) * witnessDist q.1 t := by
      ext q; simp [smul_eq_mul]
    rw [hadd]
    exact (hm_d.const_mul (1 / 2 : ℝ≥0∞)).add (hm_w.const_mul (1 / 2 : ℝ≥0∞))

private theorem isMarkovKernel_witnessKernel : IsMarkovKernel witnessKernel := by
  refine ⟨fun q ↦ ⟨?_⟩⟩
  have hp := (isProbabilityMeasure_witnessDist q.1).measure_univ
  change ((1 / 2 : ℝ≥0∞) • Measure.dirac q.2 + (1 / 2 : ℝ≥0∞) • witnessDist q.1) Set.univ = 1
  simp only [add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), hp, smul_eq_mul, mul_one]
  rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

/-- **Non-vacuity and intended-domain witness for Appendix B and Corollary 1**: there exists a
state-dependent performative SA system on `E = ℝ`, `Z = Bool` whose performative risk `V` is
genuinely **non-convex** (`¬ ConvexOn ℝ Set.univ V`), whose score-bias constant is strictly
positive (`0 < c₀`), whose controlled Markov kernel is genuinely state-dependent, and which
jointly satisfies all hypotheses of `performativeRisk_grad_eq_add_score`,
`isBiasedDrift_of_score_decomp`, `hasGradBiasUpperBound_of_score_decomp`, and
`cor_nonconvex_inv_sqrt_rate_prod`. -/
theorem exists_cor_ncvx_witness :
    ∃ (D : ℝ → Measure Bool) (_ : ∀ θ, IsProbabilityMeasure (D θ))
      (P : Kernel (ℝ × Bool) Bool) (_ : IsMarkovKernel P)
      (ℓ gradL hatGradL : ℝ → Bool → ℝ) (gradV : ℝ → ℝ) (c₀ : ℝ)
      (P_Ω : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P_Ω)
      (θ : ℕ → (ℕ → Bool) → ℝ) (z : ℕ → (ℕ → Bool) → Bool),
      ¬ ConvexOn ℝ Set.univ (Performative.performativeRisk D ℓ) ∧
      0 < c₀ ∧
      P (0, true) ≠ P (0, false) ∧
      TauCeti.HasLipschitzGrad 2 (Performative.performativeRisk D ℓ) gradV ∧
      (∀ x : ℝ, 0 ≤ Performative.performativeRisk D ℓ x) ∧
      IsUniformlyBoundedGradNoise 1 D gradL ∧
      IsPoissonSolution D P gradL hatGradL ∧
      IsSmoothPoissonKernel 2 P hatGradL ∧
      HasUniformlyBoundedPoisson 2 P hatGradL ∧
      IsScoreBiasBounded D ℓ (scoreGrad witnessDensity witnessGradP) c₀ ∧
      IsBiasedDrift gradV (meanFieldGrad D gradL) c₀ ∧
      HasGradBiasUpperBound gradV (meanFieldGrad D gradL) c₀ ∧
      IsControlledMarkovSA P_Ω Filtration.piLE P gradL (fun k : ℕ ↦ 1 / Real.sqrt k) θ z ∧
      Integrable (fun ω ↦ ‖θ 0 ω‖ ^ 2) P_Ω := by
  have : ∀ θ, IsProbabilityMeasure (witnessDist θ) := isProbabilityMeasure_witnessDist
  have : IsMarkovKernel witnessKernel := isMarkovKernel_witnessKernel
  let gradV : ℝ → ℝ := fun θ ↦ Real.sin θ + (1 / 20) * Real.sin θ * Real.cos θ
  let hatGradL : ℝ → Bool → ℝ :=
    fun θ b ↦ 2 * (witnessGradL θ b - meanFieldGrad witnessDist witnessGradL θ)
  let c₀ : ℝ := scoreBiasSup witnessDist witnessLoss (scoreGrad witnessDensity witnessGradP)
  have hgradL_sm : StronglyMeasurable (Function.uncurry witnessGradL) := by
    refine Continuous.stronglyMeasurable ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨x, b⟩
    have hcont : Continuous (fun y : ℝ ↦
        Real.sin y + if b then (1 / 4) * Real.cos y else -(1 / 4) * Real.cos y) := by
      cases b <;> dsimp <;> fun_prop
    exact (hcont.continuousAt.comp continuous_fst.continuousAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (IsOpen.mem_nhds (isOpen_univ.prod (isOpen_discrete {b}))
        ⟨trivial, rfl⟩) fun ⟨y, b'⟩ ⟨_, hb'⟩ ↦ by subst hb'; rfl)
  obtain ⟨P_Ω, hPΩ, θ, z, hθ0_eq, _, hSA⟩ :=
    exists_isControlledMarkovSA witnessKernel hgradL_sm (fun k : ℕ ↦ 1 / Real.sqrt k) 0 true
  refine ⟨witnessDist, inferInstance, witnessKernel, inferInstance, witnessLoss, witnessGradL,
    hatGradL, gradV, c₀, P_Ω, hPΩ, θ, z, ?_⟩
  have hV_eq : ∀ x : ℝ, Performative.performativeRisk witnessDist witnessLoss x =
      2 - Real.cos x + (1 / 40) * Real.sin x ^ 2 := fun x ↦ by
    rw [Performative.performativeRisk_apply, integral_witnessDist]
    dsimp [witnessDensity, witnessLoss]; ring
  have hmf_eq : ∀ x : ℝ, meanFieldGrad witnessDist witnessGradL x =
      Real.sin x + (1 / 40) * Real.sin x * Real.cos x := fun x ↦ by
    rw [meanFieldGrad_eq_integral, integral_witnessDist]
    dsimp [witnessDensity, witnessGradL]; ring
  have hnot_conv :
      ¬ ConvexOn ℝ Set.univ (Performative.performativeRisk witnessDist witnessLoss) := by
    intro hc
    have hmid := hc.2 (mem_univ (0 : ℝ)) (mem_univ (2 * Real.pi))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hpt : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 * Real.pi) = Real.pi := by
      simp [smul_eq_mul]
    rw [hpt, hV_eq Real.pi, hV_eq 0, hV_eq (2 * Real.pi)] at hmid
    simp [Real.cos_pi, Real.sin_pi, Real.cos_two_pi, Real.sin_two_pi] at hmid
    linarith
  have hloss_bd : ∀ x b, |witnessLoss x b| ≤ 4 := fun x b ↦ by
    have hc1 := Real.neg_one_le_cos x; have hc2 := Real.cos_le_one x
    have hs1 := Real.neg_one_le_sin x; have hs2 := Real.sin_le_one x
    cases b <;> dsimp [witnessLoss] <;> rw [abs_le] <;> constructor <;> linarith
  have hgradL_bd : ∀ x b, |witnessGradL x b| ≤ 5 / 4 := fun x b ↦ by
    have hs1 := Real.neg_one_le_sin x; have hs2 := Real.sin_le_one x
    have hc1 := Real.neg_one_le_cos x; have hc2 := Real.cos_le_one x
    cases b <;> dsimp [witnessGradL] <;> rw [abs_le] <;> constructor <;> linarith
  have hdens_ge : ∀ x b, 9 / 20 ≤ witnessDensity x b := fun x b ↦ by
    have hs1 := Real.neg_one_le_sin x; have hs2 := Real.sin_le_one x
    cases b <;> dsimp [witnessDensity] <;> linarith
  have hdens_le : ∀ x b, |witnessDensity x b| ≤ 11 / 20 := fun x b ↦ by
    have hs1 := Real.neg_one_le_sin x; have hs2 := Real.sin_le_one x
    cases b <;> dsimp [witnessDensity] <;> rw [abs_le] <;> constructor <;> linarith
  have hgradP_bd : ∀ x b, |witnessGradP x b| ≤ 1 / 20 := fun x b ↦ by
    have hc1 := Real.neg_one_le_cos x; have hc2 := Real.cos_le_one x
    cases b <;> dsimp [witnessGradP] <;> rw [abs_le] <;> constructor <;> linarith
  have hscore_bd : IsScoreBiasBounded witnessDist witnessLoss
      (scoreGrad witnessDensity witnessGradP) ((1 / 2) * 4 ^ 2 * (1 / 9) ^ 2) := by
    refine isScoreBiasBounded_of_bounded_loss_score hloss_bd (fun x b ↦ ?_)
    have hp_ge := hdens_ge x b
    have hgp_le := hgradP_bd x b
    rw [scoreGrad_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (witnessDensity_pos x b)), ← div_eq_inv_mul,
      div_le_iff₀ (witnessDensity_pos x b)]
    linarith
  have hc₀_bdd := (isScoreBiasBounded_scoreBiasSup hscore_bd).1
  have hc₀_pos : 0 < c₀ := by
    have h0 : scoreBiasTerm witnessDist witnessLoss (scoreGrad witnessDensity witnessGradP) 0 =
        1 / 200 := by
      rw [scoreBiasTerm_apply, integral_witnessDist]
      simp [witnessDensity, witnessLoss, scoreGrad_apply, witnessGradP]
      norm_num
    linarith [(isScoreBiasBounded_iff.mp hc₀_bdd).2 0, h0]
  have hP_ne : witnessKernel (0, true) ≠ witnessKernel (0, false) := by
    intro heq
    have h1 : (2⁻¹ : ℝ≥0∞) + 2⁻¹ * 2⁻¹ = 2⁻¹ * 2⁻¹ := by
      simpa [witnessKernel, witnessDist_eq_sum, witnessDensity] using
        congrArg (fun μ : Measure Bool ↦ μ {true}) heq
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (by norm_num) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h2
    norm_num at h2
  have hdecomp : ∀ x : ℝ, HasFDerivAt (Performative.performativeRisk witnessDist witnessLoss)
      (innerSL ℝ (meanFieldGrad witnessDist witnessGradL x +
        ∫ b, witnessLoss x b • scoreGrad witnessDensity witnessGradP x b
          ∂(witnessDist x))) x := by
    intro x
    have hnu_fin : IsFiniteMeasure witnessBaseMeasure := by
      rw [witnessBaseMeasure]; infer_instance
    refine performativeRisk_grad_eq_add_score (s := Set.univ) (bound := fun _ ↦ 2)
      univ_mem (fun _ _ ↦ rfl) (witnessDensity_pos x)
      (fun y _ b ↦ (witnessDensity_pos y b).le)
      (fun _ _ ↦ measurable_of_countable _)
      (fun _ _ ↦ (measurable_of_countable _).aestronglyMeasurable)
      (Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 4
        (Filter.Eventually.of_forall fun b ↦ hloss_bd x b))
      (Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun b ↦
          (hgradL_bd x b).trans (by norm_num)))
      (Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun b ↦ by
          have hp_ge := hdens_ge x b
          have hgp_le := hgradP_bd x b
          have hℓ_le := hloss_bd x b
          rw [scoreGrad_apply, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos (inv_pos.mpr (witnessDensity_pos x b))]
          have hsc : (witnessDensity x b)⁻¹ * |witnessGradP x b| ≤ 1 / 9 := by
            rw [← div_eq_inv_mul, div_le_iff₀ (witnessDensity_pos x b)]; linarith
          nlinarith [abs_nonneg (witnessLoss x b)]))
      (fun b y _ ↦ by
        have hp_le := hdens_le y b
        have hgl_le := hgradL_bd y b
        have hℓ_le := hloss_bd y b
        have hgp_le := hgradP_bd y b
        rw [smul_eq_mul, smul_eq_mul, Real.norm_eq_abs]
        have := (abs_add_le (witnessDensity y b * witnessGradL y b)
          (witnessLoss y b * witnessGradP y b))
        rw [abs_mul, abs_mul] at this
        nlinarith [abs_nonneg (witnessDensity y b), abs_nonneg (witnessLoss y b)])
      (integrable_const 2)
      (fun b y _ ↦ by
        have hd : HasDerivAt (fun x' ↦ witnessLoss x' b) (witnessGradL y b) y := by
          cases b <;> dsimp [witnessLoss, witnessGradL]
          · have hd0 := ((hasDerivAt_const y (2 : ℝ)).sub (Real.hasDerivAt_cos y)).add
              ((Real.hasDerivAt_sin y).const_mul (-(1 / 4)))
            exact hd0.congr_deriv (by ring)
          · have hd0 := ((hasDerivAt_const y (2 : ℝ)).sub (Real.hasDerivAt_cos y)).add
              ((Real.hasDerivAt_sin y).const_mul (1 / 4))
            exact hd0.congr_deriv (by ring)
        refine hd.hasFDerivAt.congr_fderiv ?_
        exact ContinuousLinearMap.ext_ring (by simp))
      (fun b y _ ↦ by
        have hd : HasDerivAt (fun x' ↦ witnessDensity x' b) (witnessGradP y b) y := by
          cases b <;> dsimp [witnessDensity, witnessGradP]
          · have hd0 := (((hasDerivAt_const y (1 : ℝ)).sub
                ((Real.hasDerivAt_sin y).const_mul (1 / 10))).div_const 2)
            exact hd0.congr_deriv (by ring)
          · have hd0 := (((hasDerivAt_const y (1 : ℝ)).add
                ((Real.hasDerivAt_sin y).const_mul (1 / 10))).div_const 2)
            exact hd0.congr_deriv (by ring)
        refine hd.hasFDerivAt.congr_fderiv ?_
        exact ContinuousLinearMap.ext_ring (by simp))
  have hgradV_eq_decomp : ∀ x : ℝ, gradV x = meanFieldGrad witnessDist witnessGradL x +
      ∫ b, witnessLoss x b • scoreGrad witnessDensity witnessGradP x b ∂(witnessDist x) := by
    intro x
    rw [hmf_eq x, integral_witnessDist]
    dsimp [gradV, witnessLoss, witnessGradP]
    have hp_t : witnessDensity x true ≠ 0 := (witnessDensity_pos x true).ne'
    have hp_f : witnessDensity x false ≠ 0 := (witnessDensity_pos x false).ne'
    simp only [scoreGrad_apply, smul_eq_mul]
    have ht : witnessDensity x true * (witnessLoss x true *
        ((witnessDensity x true)⁻¹ * witnessGradP x true)) =
        witnessLoss x true * witnessGradP x true := by field_simp [hp_t]
    have hf : witnessDensity x false * (witnessLoss x false *
        ((witnessDensity x false)⁻¹ * witnessGradP x false)) =
        witnessLoss x false * witnessGradP x false := by field_simp [hp_f]
    change Real.sin x + 1 / 20 * Real.sin x * Real.cos x =
      Real.sin x + 1 / 40 * Real.sin x * Real.cos x +
        (witnessDensity x true * (witnessLoss x true *
            ((witnessDensity x true)⁻¹ * witnessGradP x true)) +
          witnessDensity x false * (witnessLoss x false *
            ((witnessDensity x false)⁻¹ * witnessGradP x false)))
    rw [ht, hf]
    dsimp [witnessLoss, witnessGradP]; ring
  have hsin_lip : ∀ x y : ℝ, |Real.sin x - Real.sin y| ≤ |x - y| := fun x y ↦ by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul x y
  have hcos_lip : ∀ x y : ℝ, |Real.cos x - Real.cos y| ≤ |x - y| := fun x y ↦ by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul x y
  have hsc_lip :
      ∀ x y : ℝ, |Real.sin x * Real.cos x - Real.sin y * Real.cos y| ≤ 2 * |x - y| := by
    intro x y
    have hsplit : Real.sin x * Real.cos x - Real.sin y * Real.cos y =
        (Real.sin x - Real.sin y) * Real.cos x + Real.sin y * (Real.cos x - Real.cos y) := by ring
    rw [hsplit]
    have h1 := abs_add_le ((Real.sin x - Real.sin y) * Real.cos x)
      (Real.sin y * (Real.cos x - Real.cos y))
    rw [abs_mul, abs_mul] at h1
    have hc : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
    have hs : |Real.sin y| ≤ 1 := Real.abs_sin_le_one y
    have hm1 := mul_le_mul (hsin_lip x y) hc (abs_nonneg _) (abs_nonneg _)
    have hm2 := mul_le_mul hs (hcos_lip x y) (abs_nonneg _) (by positivity)
    linarith
  have hV_lip : TauCeti.HasLipschitzGrad 2
      (Performative.performativeRisk witnessDist witnessLoss) gradV := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by positivity, fun x ↦ by rw [hgradV_eq_decomp x]; exact hdecomp x, fun x y ↦ ?_⟩
    dsimp [gradV]
    have hsp : Real.sin x + 1 / 20 * Real.sin x * Real.cos x -
        (Real.sin y + 1 / 20 * Real.sin y * Real.cos y) =
        (Real.sin x - Real.sin y) + (1 / 20) * (Real.sin x * Real.cos x -
          Real.sin y * Real.cos y) := by ring
    rw [hsp]
    have h1 := abs_add_le (Real.sin x - Real.sin y)
      ((1 / 20) * (Real.sin x * Real.cos x - Real.sin y * Real.cos y))
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 20)] at h1
    linarith [hsin_lip x y, hsc_lip x y, abs_nonneg (x - y)]
  have hPH_eq : ∀ x b, kernelExpect (sliceKernel witnessKernel x) (hatGradL x) b =
      witnessGradL x b - meanFieldGrad witnessDist witnessGradL x := fun x b ↦ by
    rw [kernelExpect_apply, sliceKernel_apply]
    have hi1 : Integrable (hatGradL x) ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    have hi2 : Integrable (hatGradL x) ((1 / 2 : ℝ≥0∞) • witnessDist x) :=
      (Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
        (max |hatGradL x true| |hatGradL x false|)
        (Filter.Eventually.of_forall fun b' ↦ by
          cases b' <;> simp [Real.norm_eq_abs])).smul_measure (by norm_num)
    change ∫ z', hatGradL x z' ∂((1 / 2 : ℝ≥0∞) • Measure.dirac b +
      (1 / 2 : ℝ≥0∞) • witnessDist x) = _
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_witnessDist]
    have hto : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
    rw [hto, smul_eq_mul, smul_eq_mul, hmf_eq x]
    dsimp [hatGradL]
    rw [hmf_eq x]
    dsimp [witnessDensity, witnessGradL]; ring
  have hhat_sm : StronglyMeasurable (Function.uncurry hatGradL) := by
    have hmf_cont : Continuous (meanFieldGrad witnessDist witnessGradL) := by
      have heq : meanFieldGrad witnessDist witnessGradL =
          fun x ↦ Real.sin x + (1 / 40) * Real.sin x * Real.cos x := funext hmf_eq
      rw [heq]; fun_prop
    have heq : Function.uncurry hatGradL = fun q : ℝ × Bool ↦
        2 * (Function.uncurry witnessGradL q - meanFieldGrad witnessDist witnessGradL q.1) := rfl
    rw [heq]
    exact (hgradL_sm.sub
      (hmf_cont.stronglyMeasurable.comp_measurable measurable_fst)).const_mul 2
  have hdiff_bd :
      ∀ x b, |witnessGradL x b - meanFieldGrad witnessDist witnessGradL x| ≤ 1 / 2 := by
    intro x b
    rw [hmf_eq x]
    have hs1 := Real.neg_one_le_sin x; have hs2 := Real.sin_le_one x
    have hc1 := Real.neg_one_le_cos x; have hc2 := Real.cos_le_one x
    have hsc : |Real.sin x * Real.cos x| ≤ 1 := by
      rw [abs_mul]
      have ha1 := Real.abs_sin_le_one x
      have ha2 := Real.abs_cos_le_one x
      nlinarith only [ha1, ha2, abs_nonneg (Real.sin x), abs_nonneg (Real.cos x)]
    cases b <;> dsimp [witnessGradL] <;> rw [abs_le] <;> constructor <;>
      linarith [abs_le.mp hsc]
  have hmeas_sc : ∀ x : ℝ, AEStronglyMeasurable
      (fun b ↦ |witnessLoss x b| * ‖scoreGrad witnessDensity witnessGradP x b‖)
      (witnessDist x) := fun _ ↦ (measurable_of_countable _).aestronglyMeasurable
  have hint_sc : ∀ x : ℝ, Integrable
      (fun b ↦ |witnessLoss x b| ^ 2 * ‖scoreGrad witnessDensity witnessGradP x b‖ ^ 2)
      (witnessDist x) := fun x ↦
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
      (max (|witnessLoss x true| ^ 2 * ‖scoreGrad witnessDensity witnessGradP x true‖ ^ 2)
        (|witnessLoss x false| ^ 2 * ‖scoreGrad witnessDensity witnessGradP x false‖ ^ 2))
      (Filter.Eventually.of_forall fun b ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        cases b <;> [exact le_max_right _ _; exact le_max_left _ _])
  refine ⟨hnot_conv, hc₀_pos, hP_ne, hV_lip, fun x ↦ ?_, ?_,
    isPoissonSolution_iff.mpr ⟨hhat_sm, fun x b ↦ ?_⟩,
    isSmoothPoissonKernel_iff.mpr ⟨by positivity, fun x y b ↦ ?_⟩,
    hasUniformlyBoundedPoisson_iff.mpr ⟨by positivity, fun x b ↦ ?_⟩, hc₀_bdd,
    isBiasedDrift_of_score_decomp hgradV_eq_decomp hc₀_bdd hmeas_sc hint_sc,
    hasGradBiasUpperBound_of_score_decomp hgradV_eq_decomp hc₀_bdd hmeas_sc hint_sc,
    hSA, ?_⟩
  · rw [hV_eq x]; linarith [Real.cos_le_one x, sq_nonneg (Real.sin x)]
  · rw [isUniformlyBoundedGradNoise_iff]
    refine ⟨by positivity, fun x b ↦ ?_⟩
    rw [← meanFieldGrad_apply, Real.norm_eq_abs]
    exact (hdiff_bd x b).trans (by norm_num)
  · rw [hPH_eq x b, ← meanFieldGrad_apply]
    dsimp [hatGradL]; ring
  · rw [hPH_eq x b, hPH_eq y b, hmf_eq x, hmf_eq y, Real.norm_eq_abs, Real.norm_eq_abs]
    cases b <;> dsimp [witnessGradL]
    · have hsp : (Real.sin x + -(1 / 4) * Real.cos x -
            (Real.sin x + 1 / 40 * Real.sin x * Real.cos x)) -
          (Real.sin y + -(1 / 4) * Real.cos y -
            (Real.sin y + 1 / 40 * Real.sin y * Real.cos y)) =
          -(1 / 4) * (Real.cos x - Real.cos y) -
            (1 / 40) * (Real.sin x * Real.cos x - Real.sin y * Real.cos y) := by ring
      rw [hsp]
      have h1 := abs_sub (-(1 / 4) * (Real.cos x - Real.cos y))
        ((1 / 40) * (Real.sin x * Real.cos x - Real.sin y * Real.cos y))
      rw [abs_mul, abs_mul, show |-(1 / 4 : ℝ)| = 1 / 4 by norm_num,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 40)] at h1
      linarith [hcos_lip x y, hsc_lip x y, abs_nonneg (x - y)]
    · have hsp : (Real.sin x + 1 / 4 * Real.cos x -
            (Real.sin x + 1 / 40 * Real.sin x * Real.cos x)) -
          (Real.sin y + 1 / 4 * Real.cos y -
            (Real.sin y + 1 / 40 * Real.sin y * Real.cos y)) =
          (1 / 4) * (Real.cos x - Real.cos y) -
            (1 / 40) * (Real.sin x * Real.cos x - Real.sin y * Real.cos y) := by ring
      rw [hsp]
      have h1 := abs_sub ((1 / 4) * (Real.cos x - Real.cos y))
        ((1 / 40) * (Real.sin x * Real.cos x - Real.sin y * Real.cos y))
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 40)] at h1
      linarith [hcos_lip x y, hsc_lip x y, abs_nonneg (x - y)]
  · rw [hPH_eq x b]
    refine max_le ?_ ((Real.norm_eq_abs _).trans_le ((hdiff_bd x b).trans (by norm_num)))
    dsimp [hatGradL]
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    linarith [hdiff_bd x b]
  · simp_rw [hθ0_eq, norm_zero, zero_pow two_ne_zero]
    exact integrable_const 0

end NonConvexWitness

end Papers.arxiv_2110_00800
end
