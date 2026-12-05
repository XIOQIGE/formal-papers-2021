module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis,
and Georgios Piliouras, "Solving Min-Max Optimization with Hidden Structure via
Gradient Descent Ascent", arXiv:2101.05248 (arXiv:2101.05248v1),
https://arxiv.org/abs/2101.05248. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.Optimization.GameTheory.ZeroSum
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FinCases
import Papers.arxiv_2101_05248.Background.ConvexMinimax
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Appendix D.1.1: Vanilla GAN Min-Max Structure and Non-Realizable Equilibrium

Complete formalization of the finite-support discrete probability measure bridge and all five
Vanilla GAN lemmas from Appendix D.1.1 (`appendix/gan_connections.tex`, lines 52–179) of Flokas,
Vlatakis-Gkaragkounis, and Piliouras (`arXiv:2101.05248v1`):

* **Simplex–Measure Bridge**: `divSimplexSet`, `divSimplexMeasure`,
  `isProbabilityMeasure_divSimplexMeasure`, and singleton evaluation lemmas bridging
  `Convexity.StdSimplex ℝ 𝒩` weight vectors with `MeasureTheory.Measure 𝒩`.
* **Vanilla GAN Game (Appendix D.1)**: `vanillaGANPayoff`, `vanillaDiscDomain`,
  `vanillaOptDisc`, `vanillaMaxDiscSet`.
* **Best-Response & Min-Max / Max-Min Lemmas**:
  `lemma_vanilla_opt_d` (Lemma 4),
  `lemma_vanilla_opt_g` (Lemma 5),
  `lemma_vanilla_opt_maxmin` (Lemma 6),
  `lemma_vanilla_opt_minmax` (Lemma 7),
  `lemma_vanilla_non_realizable` (Lemma 8).

## Source correspondence

Anchored to `arXiv:2101.05248v1` (`appendix/gan_connections.tex`, lines 52–179):

* Lemma 4: `lemma_vanilla_opt_d`.
* Lemma 5: `lemma_vanilla_opt_g`.
* Lemma 6: `lemma_vanilla_opt_maxmin`,
  `lemma_vanilla_opt_maxmin_realizable`.
* Lemma 7: `lemma_vanilla_opt_minmax`.
* Lemma 8: `lemma_vanilla_non_realizable`,
  `lemma_vanilla_non_realizable_full_support`.
-/

public section

open Convexity Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2101_05248

/-! ### 1. Finite Simplex & Measure Bridge -/

section SimplexMeasureBridge

/-- Standard probability simplex in `𝒩 → ℝ`, realized as the weight-vector range of
`Convexity.StdSimplex ℝ 𝒩`. -/
abbrev divSimplexSet (𝒩 : Type*) : Set (𝒩 → ℝ) :=
  Set.range fun s : StdSimplex ℝ 𝒩 ↦ ⇑s.weights

/-- Characterization of `divSimplexSet 𝒩` via nonnegativity and unit sum. -/
theorem mem_divSimplexSet_iff {𝒩 : Type*} [Fintype 𝒩] {p : 𝒩 → ℝ} :
    p ∈ divSimplexSet 𝒩 ↔ (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 :=
  StdSimplex.mem_range_toFun_comp_weights_iff

/-- `divSimplexSet 𝒩` is convex. -/
theorem convex_divSimplexSet (𝒩 : Type*) : Convex ℝ (divSimplexSet 𝒩) :=
  StdSimplex.convex_range_toFun_comp_weights ℝ 𝒩

/-- `divSimplexSet 𝒩` is compact for any finite `𝒩`. -/
theorem isCompact_divSimplexSet (𝒩 : Type*) [Finite 𝒩] : IsCompact (divSimplexSet 𝒩) :=
  isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ 𝒩).continuous

/-- Every coordinate basis vector `Pi.single x 1` belongs to `divSimplexSet 𝒩`. -/
theorem single_mem_divSimplexSet {𝒩 : Type*} [DecidableEq 𝒩] (x : 𝒩) :
    Pi.single x (1 : ℝ) ∈ divSimplexSet 𝒩 :=
  ⟨StdSimplex.single x, by
    ext y; by_cases hxy : y = x <;> simp [hxy]⟩

section FintypeMeasure

variable {𝒩 : Type*} [Fintype 𝒩]

/-- Discrete measure on a finite type `𝒩` associated to a weight vector `p : 𝒩 → ℝ`, defined as
`∑ x : 𝒩, ENNReal.ofReal (p x) • Measure.dirac x`. -/
noncomputable def divSimplexMeasure [MeasurableSpace 𝒩] (p : 𝒩 → ℝ) : Measure 𝒩 :=
  ∑ x : 𝒩, ENNReal.ofReal (p x) • Measure.dirac x

/-- Definitional unfolding of `divSimplexMeasure`. -/
theorem divSimplexMeasure_def [MeasurableSpace 𝒩] (p : 𝒩 → ℝ) :
    divSimplexMeasure p = ∑ x : 𝒩, ENNReal.ofReal (p x) • Measure.dirac x := by
  unfold divSimplexMeasure; rfl

/-- Evaluation of `divSimplexMeasure p` on a measurable singleton `{x}`. -/
@[simp, grind =]
theorem divSimplexMeasure_singleton [MeasurableSpace 𝒩] [MeasurableSingletonClass 𝒩]
    (p : 𝒩 → ℝ) (x : 𝒩) :
    divSimplexMeasure p {x} = ENNReal.ofReal (p x) := by
  classical
  rw [divSimplexMeasure_def, sum_apply]
  have hsum : ∀ y : 𝒩, (ENNReal.ofReal (p y) • Measure.dirac y) {x} =
      if y = x then ENNReal.ofReal (p x) else 0 := fun y ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' y (measurableSet_singleton x)]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [hyx]
  simp_rw [hsum]
  simp

/-- Real singleton mass `(divSimplexMeasure p).real {x}` for nonnegative weights `p`. -/
@[simp, grind =]
theorem divSimplexMeasure_real_singleton [MeasurableSpace 𝒩] [MeasurableSingletonClass 𝒩]
    {p : 𝒩 → ℝ} (hp : ∀ x, 0 ≤ p x) (x : 𝒩) :
    (divSimplexMeasure p).real {x} = p x := by
  rw [Measure.real, divSimplexMeasure_singleton, ENNReal.toReal_ofReal (hp x)]

/-- Total mass of `divSimplexMeasure p` for `p ∈ divSimplexSet 𝒩` is `1`. -/
theorem divSimplexMeasure_univ [MeasurableSpace 𝒩] {p : 𝒩 → ℝ} (hp : p ∈ divSimplexSet 𝒩) :
    divSimplexMeasure p Set.univ = 1 := by
  obtain ⟨hp0, hp1⟩ := mem_divSimplexSet_iff.mp hp
  rw [divSimplexMeasure_def, sum_apply]
  have hterm : ∀ x : 𝒩, (ENNReal.ofReal (p x) • Measure.dirac x) Set.univ =
      ENNReal.ofReal (p x) := fun x ↦ by simp [smul_apply]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hp0 x, hp1, ENNReal.ofReal_one]

/-- Every `p ∈ divSimplexSet 𝒩` induces a genuine `IsProbabilityMeasure` via `divSimplexMeasure`. -/
theorem isProbabilityMeasure_divSimplexMeasure [MeasurableSpace 𝒩] {p : 𝒩 → ℝ}
    (hp : p ∈ divSimplexSet 𝒩) :
    IsProbabilityMeasure (divSimplexMeasure p) :=
  ⟨divSimplexMeasure_univ hp⟩

/-- Finite-measure instance for `divSimplexMeasure p` on any finite type `𝒩`. -/
instance instIsFiniteMeasureDivSimplexMeasure [MeasurableSpace 𝒩] (p : 𝒩 → ℝ) :
    IsFiniteMeasure (divSimplexMeasure p) := by
  refine ⟨?_⟩
  rw [divSimplexMeasure_def, sum_apply]
  exact ENNReal.sum_lt_top.mpr fun x _ ↦ by simp [smul_apply]

/-- Injectivity of `divSimplexMeasure` on nonnegative weight vectors. -/
theorem divSimplexMeasure_eq_iff [MeasurableSpace 𝒩] [MeasurableSingletonClass 𝒩]
    {p q : 𝒩 → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    divSimplexMeasure p = divSimplexMeasure q ↔ p = q := by
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hx := congrArg (fun μ : Measure 𝒩 ↦ μ.real {x}) h
  simpa [divSimplexMeasure_real_singleton hp x, divSimplexMeasure_real_singleton hq x] using hx

end FintypeMeasure

end SimplexMeasureBridge

/-! ### 2. Vanilla GAN Definitions (`appendix/gan_connections.tex:52-59`) -/

section VanillaGANDefs

/-- Zero-sum payoff `V(G, D)` of the Vanilla GAN on a finite space `𝒩`
(`appendix/gan_connections.tex`, line 55). -/
noncomputable def vanillaGANPayoff {𝒩 : Type*} [Fintype 𝒩] (pData pG D : 𝒩 → ℝ) : ℝ :=
  ∑ x : 𝒩, (pData x * Real.log (D x) + pG x * Real.log (1 - D x))

/-- Definitional unfolding of `vanillaGANPayoff`. -/
theorem vanillaGANPayoff_def {𝒩 : Type*} [Fintype 𝒩] (pData pG D : 𝒩 → ℝ) :
    vanillaGANPayoff pData pG D =
      ∑ x : 𝒩, (pData x * Real.log (D x) + pG x * Real.log (1 - D x)) := by
  unfold vanillaGANPayoff; rfl

/-- Interior discriminator domain `(0, 1)^𝒩` for the Vanilla GAN. -/
def vanillaDiscDomain (𝒩 : Type*) : Set (𝒩 → ℝ) :=
  {D | ∀ x : 𝒩, D x ∈ Set.Ioo (0 : ℝ) 1}

/-- Definitional unfolding of `vanillaDiscDomain`. -/
theorem vanillaDiscDomain_def (𝒩 : Type*) :
    vanillaDiscDomain 𝒩 = {D | ∀ x : 𝒩, D x ∈ Set.Ioo (0 : ℝ) 1} := by
  unfold vanillaDiscDomain; rfl

@[simp, grind =]
theorem mem_vanillaDiscDomain_iff {𝒩 : Type*} {D : 𝒩 → ℝ} :
    D ∈ vanillaDiscDomain 𝒩 ↔ ∀ x : 𝒩, 0 < D x ∧ D x < 1 := by
  rw [vanillaDiscDomain_def]; rfl

/-- `vanillaDiscDomain 𝒩` is nonempty (witnessed by the constant `1 / 2` discriminator). -/
theorem vanillaDiscDomain_nonempty {𝒩 : Type*} : (vanillaDiscDomain 𝒩).Nonempty :=
  ⟨fun _ ↦ 1 / 2, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- `vanillaDiscDomain 𝒩` is convex. -/
theorem convex_vanillaDiscDomain {𝒩 : Type*} : Convex ℝ (vanillaDiscDomain 𝒩) :=
  fun _ hD₁ _ hD₂ _ _ ha hb hab x ↦ (convex_Ioo (0 : ℝ) 1) (hD₁ x) (hD₂ x) ha hb hab

/-- Pointwise best-response discriminator `D_G^*(x) = pData(x) / (pData(x) + pG(x))`
(`appendix/gan_connections.tex`, line 64). -/
noncomputable def vanillaOptDisc {𝒩 : Type*} (pData pG : 𝒩 → ℝ) (x : 𝒩) : ℝ :=
  pData x / (pData x + pG x)

/-- Definitional unfolding of `vanillaOptDisc`. -/
theorem vanillaOptDisc_def {𝒩 : Type*} (pData pG : 𝒩 → ℝ) :
    vanillaOptDisc pData pG = fun x ↦ pData x / (pData x + pG x) := by
  unfold vanillaOptDisc; rfl

@[simp, grind =]
theorem vanillaOptDisc_apply {𝒩 : Type*} (pData pG : 𝒩 → ℝ) (x : 𝒩) :
    vanillaOptDisc pData pG x = pData x / (pData x + pG x) := by
  unfold vanillaOptDisc; rfl

/-- When both `pData` and `pG` have full support, `vanillaOptDisc pData pG` lies in
`vanillaDiscDomain 𝒩`. -/
theorem vanillaOptDisc_mem_discDomain {𝒩 : Type*} {pData pG : 𝒩 → ℝ}
    (hpData_pos : ∀ x, 0 < pData x) (hpG_pos : ∀ x, 0 < pG x) :
    vanillaOptDisc pData pG ∈ vanillaDiscDomain 𝒩 := fun x ↦ by
  have hsum : 0 < pData x + pG x := add_pos (hpData_pos x) (hpG_pos x)
  exact ⟨div_pos (hpData_pos x) hsum, (div_lt_one hsum).mpr (lt_add_of_pos_right _ (hpG_pos x))⟩

/-- Set `S_{G_D^*}` of points maximizing the discriminator output `D` over `𝒩`
(`appendix/gan_connections.tex`, line 81). -/
def vanillaMaxDiscSet {𝒩 : Type*} (D : 𝒩 → ℝ) : Set 𝒩 :=
  {x : 𝒩 | ∀ x' : 𝒩, D x' ≤ D x}

/-- Definitional unfolding of `vanillaMaxDiscSet`. -/
theorem vanillaMaxDiscSet_def {𝒩 : Type*} (D : 𝒩 → ℝ) :
    vanillaMaxDiscSet D = {x : 𝒩 | ∀ x' : 𝒩, D x' ≤ D x} := by
  unfold vanillaMaxDiscSet; rfl

@[simp, grind =]
theorem mem_vanillaMaxDiscSet_iff {𝒩 : Type*} {D : 𝒩 → ℝ} {x : 𝒩} :
    x ∈ vanillaMaxDiscSet D ↔ ∀ x' : 𝒩, D x' ≤ D x := by
  rw [vanillaMaxDiscSet_def]; rfl

end VanillaGANDefs

/-! ### 3. Scalar Log-Concavity & JSD Coordinate Helpers -/

section VanillaScalarHelpers

private lemma scalar_vanilla_term_le {a b d : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hd0 : 0 < d) (hd1 : d < 1) :
    a * Real.log d + b * Real.log (1 - d) ≤
      a * Real.log (a / (a + b)) + b * Real.log (1 - a / (a + b)) := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp only [add_zero, div_self ha.ne', Real.log_one, mul_zero, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ha.le (Real.log_nonpos hd0.le hd1.le)
  · set dStar := a / (a + b)
    have hab : 0 < a + b := add_pos ha hb_pos
    have hdStar0 : 0 < dStar := div_pos ha hab
    have h1_sub : 1 - dStar = b / (a + b) := by dsimp [dStar]; field_simp [hab.ne']; ring
    have hdStar1 : 0 < 1 - dStar := h1_sub ▸ div_pos hb_pos hab
    have hlog1 : Real.log d - Real.log dStar ≤ d / dStar - 1 := by
      rw [← Real.log_div hd0.ne' hdStar0.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hd0 hdStar0)
    have hlog2 : Real.log (1 - d) - Real.log (1 - dStar) ≤ (1 - d) / (1 - dStar) - 1 := by
      rw [← Real.log_div (sub_pos.mpr hd1).ne' hdStar1.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hd1) hdStar1)
    have h1 := mul_le_mul_of_nonneg_left hlog1 ha.le
    have h2 := mul_le_mul_of_nonneg_left hlog2 hb_pos.le
    have hlin : a * (d / dStar - 1) + b * ((1 - d) / (1 - dStar) - 1) = 0 := by
      rw [h1_sub]; dsimp [dStar]
      have := ha.ne'; have := hb_pos.ne'; have := hab.ne'
      field_simp; ring
    linarith

private lemma scalar_vanilla_term_eq_iff {a b d : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hd0 : 0 < d) (hd1 : d < 1) :
    a * Real.log d + b * Real.log (1 - d) =
        a * Real.log (a / (a + b)) + b * Real.log (1 - a / (a + b)) ↔
      0 < b ∧ d = a / (a + b) := by
  refine ⟨fun heq ↦ ?_, fun ⟨_, hd⟩ ↦ hd ▸ rfl⟩
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp only [add_zero, div_self ha.ne', Real.log_one, mul_zero, zero_mul] at heq
    linarith [mul_neg_of_pos_of_neg ha (Real.log_neg hd0 hd1)]
  · refine ⟨hb_pos, ?_⟩
    by_contra hne
    set dStar := a / (a + b)
    have hab : 0 < a + b := add_pos ha hb_pos
    have hdStar0 : 0 < dStar := div_pos ha hab
    have h1_sub : 1 - dStar = b / (a + b) := by dsimp [dStar]; field_simp [hab.ne']; ring
    have hdStar1 : 0 < 1 - dStar := h1_sub ▸ div_pos hb_pos hab
    have hdiv_ne : d / dStar ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hdStar0.ne').mp h1)
    have hlog1 : Real.log d - Real.log dStar < d / dStar - 1 := by
      rw [← Real.log_div hd0.ne' hdStar0.ne']
      exact Real.log_lt_sub_one_of_pos (div_pos hd0 hdStar0) hdiv_ne
    have hlog2 : Real.log (1 - d) - Real.log (1 - dStar) ≤ (1 - d) / (1 - dStar) - 1 := by
      rw [← Real.log_div (sub_pos.mpr hd1).ne' hdStar1.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hd1) hdStar1)
    have h1 := mul_lt_mul_of_pos_left hlog1 ha
    have h2 := mul_le_mul_of_nonneg_left hlog2 hb_pos.le
    have hlin : a * (d / dStar - 1) + b * ((1 - d) / (1 - dStar) - 1) = 0 := by
      rw [h1_sub]; dsimp [dStar]
      have := ha.ne'; have := hb_pos.ne'; have := hab.ne'
      field_simp; ring
    linarith

private noncomputable def divSimplexJsdCoord (p u : ℝ) : ℝ :=
  p * Real.log p + u * Real.log u - (p + u) * Real.log (p + u)

private lemma divSimplexJsdCoord_eq_payoff_term {p u : ℝ} (hp : 0 < p) (hu : 0 ≤ u) :
    divSimplexJsdCoord p u =
      p * Real.log (p / (p + u)) + u * Real.log (1 - p / (p + u)) := by
  dsimp [divSimplexJsdCoord]
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp [div_self hp.ne']
  · have hpu : 0 < p + u := add_pos hp hu_pos
    have h1 : 1 - p / (p + u) = u / (p + u) := by field_simp [hpu.ne']; ring
    rw [h1, Real.log_div hp.ne' hpu.ne', Real.log_div hu_pos.ne' hpu.ne']
    ring

private lemma continuous_divSimplexJsdCoord (p : ℝ) : Continuous (divSimplexJsdCoord p) := by
  unfold divSimplexJsdCoord
  exact (continuous_const.add continuous_id.mul_log).sub
    ((continuous_const.add continuous_id).mul_log)

private lemma hasDerivAt_divSimplexJsdCoord {p u : ℝ} (hp : 0 < p) (hu : 0 < u) :
    HasDerivAt (divSimplexJsdCoord p) (Real.log (u / (p + u))) u := by
  have hpu : 0 < p + u := add_pos hp hu
  have h1 : HasDerivAt (fun w : ℝ ↦ w * Real.log w) (Real.log u + 1) u := by
    have h2 : (fun w : ℝ ↦ w * Real.log w) = fun w ↦ -Real.negMulLog w := by
      ext w; simp [Real.negMulLog]
    rw [h2]; exact (Real.hasDerivAt_negMulLog hu.ne').neg.congr_deriv (by ring)
  have h2 : HasDerivAt (fun w : ℝ ↦ (p + w) * Real.log (p + w)) (Real.log (p + u) + 1) u := by
    have hc := (Real.hasDerivAt_negMulLog hpu.ne').neg.comp u ((hasDerivAt_id u).const_add p)
    refine (hc.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ ?_)
    simp [Real.negMulLog]
    ring
  refine ((h1.const_add (p * Real.log p)).sub h2).congr_deriv ?_
  rw [Real.log_div hu.ne' hpu.ne']; ring

private lemma strictConvexOn_divSimplexJsdCoord {p : ℝ} (hp : 0 < p) :
    StrictConvexOn ℝ (Set.Ici 0) (divSimplexJsdCoord p) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0)
    (continuous_divSimplexJsdCoord p).continuousOn ?_
  rw [interior_Ici]
  intro u₁ hu₁ u₂ hu₂ hlt
  rw [(hasDerivAt_divSimplexJsdCoord hp hu₁).deriv,
    (hasDerivAt_divSimplexJsdCoord hp hu₂).deriv]
  have hpu₁ : 0 < p + u₁ := add_pos hp hu₁
  have hpu₂ : 0 < p + u₂ := add_pos hp hu₂
  exact Real.log_lt_log (div_pos hu₁ hpu₁) ((div_lt_div_iff₀ hpu₁ hpu₂).mpr (by nlinarith))

end VanillaScalarHelpers

/-! ### 4. Vanilla GAN Best-Response, Min-Max & Max-Min Lemmas -/

section VanillaGANBasicLemmas

variable {𝒩 : Type*} [Fintype 𝒩]

/-- **Optimal discriminator for Vanilla GAN** (Lemma 4,
`appendix/gan_connections.tex:61-76`): for `pG ∈ divSimplexSet 𝒩` and `pData` with
`∀ x, 0 < pData x`, `vanillaOptDisc pData pG` dominates every `D ∈ vanillaDiscDomain 𝒩` and
achieves the supremum over `vanillaDiscDomain 𝒩` (even when `pG` vanishes at some coordinates,
matching Footnote 3); when `∀ x, 0 < pG x`, `vanillaOptDisc pData pG ∈ vanillaDiscDomain 𝒩` is the
unique maximizer. -/
theorem lemma_vanilla_opt_d {pData pG : 𝒩 → ℝ}
    (hpData_pos : ∀ x, 0 < pData x) (hpG : pG ∈ divSimplexSet 𝒩) :
    (∀ D ∈ vanillaDiscDomain 𝒩,
      vanillaGANPayoff pData pG D ≤ vanillaGANPayoff pData pG (vanillaOptDisc pData pG)) ∧
    sSup ((vanillaGANPayoff pData pG) '' vanillaDiscDomain 𝒩) =
      vanillaGANPayoff pData pG (vanillaOptDisc pData pG) ∧
    ((∀ x, 0 < pG x) →
      vanillaOptDisc pData pG ∈ vanillaDiscDomain 𝒩 ∧
      ∀ D ∈ vanillaDiscDomain 𝒩,
        vanillaGANPayoff pData pG D = vanillaGANPayoff pData pG (vanillaOptDisc pData pG) ↔
          D = vanillaOptDisc pData pG) := by
  obtain ⟨hpG0, _⟩ := mem_divSimplexSet_iff.mp hpG
  have hle : ∀ D ∈ vanillaDiscDomain 𝒩,
      vanillaGANPayoff pData pG D ≤ vanillaGANPayoff pData pG (vanillaOptDisc pData pG) :=
    fun D hD ↦ Finset.sum_le_sum fun x _ ↦
      scalar_vanilla_term_le (hpData_pos x) (hpG0 x) (hD x).1 (hD x).2
  have hbdd : BddAbove ((vanillaGANPayoff pData pG) '' vanillaDiscDomain 𝒩) :=
    ⟨vanillaGANPayoff pData pG (vanillaOptDisc pData pG), by rintro _ ⟨D, hD, rfl⟩; exact hle D hD⟩
  refine ⟨hle, ?_, fun hpG_pos ↦ ⟨vanillaOptDisc_mem_discDomain hpData_pos hpG_pos, ?_⟩⟩
  · apply le_antisymm
    · exact csSup_le (vanillaDiscDomain_nonempty.image _) <|
        by rintro _ ⟨D, hD, rfl⟩; exact hle D hD
    · classical
      let Dn : ℕ → 𝒩 → ℝ := fun n x ↦
        if pG x = 0 then 1 - 1 / ((n : ℝ) + 2) else vanillaOptDisc pData pG x
      have hDn_mem : ∀ n : ℕ, Dn n ∈ vanillaDiscDomain 𝒩 := fun n x ↦ by
        dsimp [Dn]; split_ifs with hx0
        · have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hlt1_inv : 1 / ((n : ℝ) + 2) < 1 :=
            (div_lt_one hn2).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
          exact ⟨by linarith, by linarith [div_pos zero_lt_one hn2]⟩
        · have hx_pos : 0 < pG x := (hpG0 x).lt_of_ne' hx0
          have hsum : 0 < pData x + pG x := add_pos (hpData_pos x) hx_pos
          exact ⟨div_pos (hpData_pos x) hsum,
            (div_lt_one hsum).mpr (lt_add_of_pos_right _ hx_pos)⟩
      have htend : Tendsto (fun n : ℕ ↦ vanillaGANPayoff pData pG (Dn n)) atTop
          (𝓝 (vanillaGANPayoff pData pG (vanillaOptDisc pData pG))) := by
        simp_rw [vanillaGANPayoff_def]
        have hterm : ∀ x : 𝒩, Tendsto
            (fun n : ℕ ↦ pData x * Real.log (Dn n x) + pG x * Real.log (1 - Dn n x)) atTop
            (𝓝 (pData x * Real.log (vanillaOptDisc pData pG x) +
              pG x * Real.log (1 - vanillaOptDisc pData pG x))) := fun x ↦ by
          dsimp [Dn]
          by_cases hx0 : pG x = 0
          · simp only [hx0, ↓reduceIte, vanillaOptDisc_apply, add_zero, zero_mul,
              div_self (hpData_pos x).ne', Real.log_one, mul_zero]
            have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
              have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
                have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) + 1)) atTop (𝓝 (0 : ℝ)) :=
                  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                    (tendsto_add_atTop_nat 1)
                refine h0.congr fun n ↦ ?_
                simp only [Nat.cast_add, Nat.cast_one]
                ring_nf
              simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
            have hlog : Tendsto (fun n : ℕ ↦ Real.log (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
              have hc : ContinuousAt Real.log (1 : ℝ) := Real.continuousAt_log one_ne_zero
              have hcomp : Tendsto (fun n : ℕ ↦ Real.log (1 - 1 / ((n : ℝ) + 2))) atTop
                  (𝓝 (Real.log 1)) := hc.tendsto.comp h1
              simpa only [Real.log_one] using hcomp
            simpa only [mul_zero] using hlog.const_mul (pData x)
          · simp only [hx0, ↓reduceIte, vanillaOptDisc_apply]
            exact tendsto_const_nhds
        suffices ∀ s : Finset 𝒩, Tendsto
            (fun n : ℕ ↦ ∑ x ∈ s, (pData x * Real.log (Dn n x) + pG x * Real.log (1 - Dn n x)))
            atTop (𝓝 (∑ x ∈ s, (pData x * Real.log (vanillaOptDisc pData pG x) +
              pG x * Real.log (1 - vanillaOptDisc pData pG x)))) from this Finset.univ
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s has ih =>
            simp only [Finset.sum_insert has]
            exact (hterm a).add ih
      exact le_of_tendsto htend <| Eventually.of_forall fun n ↦
        le_csSup hbdd ⟨Dn n, hDn_mem n, rfl⟩
  · intro D hD
    refine ⟨fun heq ↦ funext fun x ↦ ?_, fun h ↦ h ▸ rfl⟩
    rw [vanillaGANPayoff_def, vanillaGANPayoff_def] at heq
    have hterm_le : ∀ y ∈ Finset.univ,
        pData y * Real.log (D y) + pG y * Real.log (1 - D y) ≤
          pData y * Real.log (vanillaOptDisc pData pG y) +
            pG y * Real.log (1 - vanillaOptDisc pData pG y) := fun y _ ↦
      scalar_vanilla_term_le (hpData_pos y) (hpG0 y) (hD y).1 (hD y).2
    have hterm_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).mp heq x (Finset.mem_univ x)
    exact ((scalar_vanilla_term_eq_iff (hpData_pos x) (hpG0 x) (hD x).1 (hD x).2).mp hterm_eq).2

/-- **Optimal generator for fixed discriminator in Vanilla GAN** (Lemma 5,
`appendix/gan_connections.tex:78-99`): for `D ∈ vanillaDiscDomain 𝒩` and `pG ∈ divSimplexSet 𝒩`,
`pG` minimizes `vanillaGANPayoff pData · D` over `divSimplexSet 𝒩` if and only if every point in
the support of `pG` maximizes `D` over `𝒩` (`x ∈ vanillaMaxDiscSet D`). -/
theorem lemma_vanilla_opt_g [Nonempty 𝒩] (pData : 𝒩 → ℝ) {D : 𝒩 → ℝ}
    (hD : D ∈ vanillaDiscDomain 𝒩) {pG : 𝒩 → ℝ} (hpG : pG ∈ divSimplexSet 𝒩) :
    (∀ pG' ∈ divSimplexSet 𝒩, vanillaGANPayoff pData pG D ≤ vanillaGANPayoff pData pG' D) ↔
      ∀ x : 𝒩, 0 < pG x → x ∈ vanillaMaxDiscSet D := by
  classical
  obtain ⟨hpG0, hpG1⟩ := mem_divSimplexSet_iff.mp hpG
  obtain ⟨xₘ, _, hxₘ_max⟩ := Finset.exists_max_image Finset.univ D Finset.univ_nonempty
  have hxₘ_mem : xₘ ∈ vanillaMaxDiscSet D := fun x' ↦ hxₘ_max x' (Finset.mem_univ x')
  have hlog_ge : ∀ x : 𝒩, Real.log (1 - D xₘ) ≤ Real.log (1 - D x) := fun x ↦
    Real.log_le_log (sub_pos.mpr (hD xₘ).2) (by linarith [hxₘ_mem x])
  have hsplit : ∀ q : 𝒩 → ℝ, vanillaGANPayoff pData q D =
      (∑ x : 𝒩, pData x * Real.log (D x)) + ∑ x : 𝒩, q x * Real.log (1 - D x) := fun q ↦ by
    rw [vanillaGANPayoff_def, Finset.sum_add_distrib]
  refine ⟨fun hmin x hx_pos ↦ ?_, fun hsupp pG' hpG' ↦ ?_⟩
  · have hle := hmin (Pi.single xₘ 1) (single_mem_divSimplexSet xₘ)
    rw [hsplit pG, hsplit (Pi.single xₘ 1)] at hle
    have hsingle_sum :
        (∑ y : 𝒩, (Pi.single xₘ (1 : ℝ) : 𝒩 → ℝ) y * Real.log (1 - D y)) =
          Real.log (1 - D xₘ) := by
      rw [Finset.sum_eq_single xₘ (fun _ _ hy ↦ by simp [Pi.single_eq_of_ne hy])
        (fun hm ↦ (hm (Finset.mem_univ xₘ)).elim)]
      simp
    have hpG_const : Real.log (1 - D xₘ) = ∑ y : 𝒩, pG y * Real.log (1 - D xₘ) := by
      rw [← Finset.sum_mul, hpG1, one_mul]
    rw [hsingle_sum, hpG_const] at hle
    have hdiff_nonpos : ∑ y : 𝒩, pG y * (Real.log (1 - D y) - Real.log (1 - D xₘ)) ≤ 0 := by
      have : (∑ y : 𝒩, pG y * (Real.log (1 - D y) - Real.log (1 - D xₘ))) =
          (∑ y : 𝒩, pG y * Real.log (1 - D y)) - ∑ y : 𝒩, pG y * Real.log (1 - D xₘ) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hterm_nn : ∀ y ∈ Finset.univ,
        0 ≤ pG y * (Real.log (1 - D y) - Real.log (1 - D xₘ)) := fun y _ ↦
      mul_nonneg (hpG0 y) (sub_nonneg.mpr (hlog_ge y))
    have hzero : ∑ y : 𝒩, pG y * (Real.log (1 - D y) - Real.log (1 - D xₘ)) = 0 :=
      le_antisymm hdiff_nonpos (Finset.sum_nonneg hterm_nn)
    have hx_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hzero x (Finset.mem_univ x)
    have hlog_eq : Real.log (1 - D x) = Real.log (1 - D xₘ) := by
      rcases mul_eq_zero.mp hx_zero with h0 | hsub <;> linarith
    have h1_eq := Real.log_injOn_pos (sub_pos.mpr (hD x).2) (sub_pos.mpr (hD xₘ).2) hlog_eq
    intro x'; linarith [hxₘ_mem x']
  · obtain ⟨hpG'0, hpG'1⟩ := mem_divSimplexSet_iff.mp hpG'
    rw [hsplit pG, hsplit pG']
    have hpG_eq : (∑ x : 𝒩, pG x * Real.log (1 - D x)) = Real.log (1 - D xₘ) := by
      have hcongr : ∀ x ∈ Finset.univ,
          pG x * Real.log (1 - D x) = pG x * Real.log (1 - D xₘ) := fun x _ ↦ by
        rcases (hpG0 x).eq_or_lt with hx0 | hx_pos
        · simp [← hx0]
        · rw [le_antisymm (hxₘ_mem x) (hsupp x hx_pos xₘ)]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, hpG1, one_mul]
    have hpG'_ge : Real.log (1 - D xₘ) ≤ ∑ x : 𝒩, pG' x * Real.log (1 - D x) := by
      have h1 : Real.log (1 - D xₘ) = ∑ x : 𝒩, pG' x * Real.log (1 - D xₘ) := by
        rw [← Finset.sum_mul, hpG'1, one_mul]
      rw [h1]
      exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hlog_ge x) (hpG'0 x)
    linarith

/-- **Exact Jensen–Shannon divergence identity for Vanilla GAN** (`appendix/gan_connections.tex`,
lines 114–118): for `pData, pG ∈ divSimplexSet 𝒩` with `∀ x, 0 < pData x`,
`vanillaGANPayoff pData pG (vanillaOptDisc pData pG) = -log 4 + 2 * JSD(pData ‖ pG)`. -/
theorem vanillaGANPayoff_optDisc_eq_jsd [MeasurableSpace 𝒩] [DiscreteMeasurableSpace 𝒩]
    {pData pG : 𝒩 → ℝ} (hpData : pData ∈ divSimplexSet 𝒩) (hpData_pos : ∀ x, 0 < pData x)
    (hpG : pG ∈ divSimplexSet 𝒩) :
    vanillaGANPayoff pData pG (vanillaOptDisc pData pG) =
      -Real.log 4 +
        2 * (InformationTheory.jensenShannonDiv
          (divSimplexMeasure pData) (divSimplexMeasure pG)).toReal := by
  obtain ⟨s₀, -⟩ := id hpData
  have : Nonempty 𝒩 := s₀.nonempty
  obtain ⟨hpData0, hpData1⟩ := mem_divSimplexSet_iff.mp hpData
  obtain ⟨hpG0, hpG1⟩ := mem_divSimplexSet_iff.mp hpG
  set μ := divSimplexMeasure pData
  set ν := divSimplexMeasure pG
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_divSimplexMeasure hpData
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_divSimplexMeasure hpG
  set m : Measure 𝒩 := (2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν
  have hm_sing : ∀ x : 𝒩, m {x} = ENNReal.ofReal ((pData x + pG x) / 2) := fun x ↦ by
    simp only [m, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
    rw [divSimplexMeasure_singleton, divSimplexMeasure_singleton,
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv, NNReal.coe_ofNat,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (hpData0 x))
        (mul_nonneg (by norm_num) (hpG0 x))]
    congr 1; ring
  have hm_pos : ∀ x : 𝒩, 0 < (pData x + pG x) / 2 := fun x ↦ by linarith [hpData_pos x, hpG0 x]
  have hm_ne_zero : ∀ x : 𝒩, m {x} ≠ 0 := fun x ↦ by
    rw [hm_sing x, ne_eq, ENNReal.ofReal_eq_zero]; exact not_le.mpr (hm_pos x)
  have hm_real : ∀ x : 𝒩, m.real {x} = (pData x + pG x) / 2 := fun x ↦ by
    rw [Measure.real, hm_sing x, ENNReal.toReal_ofReal (hm_pos x).le]
  have hm_univ : m.real Set.univ = 1 := by
    have hprob : m Set.univ = 1 := by
      simp only [m, add_apply, smul_apply, measure_univ, ENNReal.smul_def,
        smul_eq_mul, mul_one]
      rw [← ENNReal.coe_add, show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by ext; norm_num, ENNReal.coe_one]
    simp [Measure.real, hprob]
  have hμ_univ : μ.real Set.univ = 1 := by simp [Measure.real]
  have hν_univ : ν.real Set.univ = 1 := by simp [Measure.real]
  set S₁ : ℝ := ∑ x : 𝒩, pData x * Real.log (pData x / ((pData x + pG x) / 2))
  set S₂ : ℝ := ∑ x : 𝒩, pG x * Real.log (pG x / ((pData x + pG x) / 2))
  have hkl₁ : InformationTheory.klDiv μ m = ENNReal.ofReal S₁ := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hm_ne_zero, hm_univ, hμ_univ]
    congr 1
    have hsum : (∑ x : 𝒩, μ.real {x} * Real.log (μ.real {x} / m.real {x})) = S₁ :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [divSimplexMeasure_real_singleton hpData0 x, hm_real x]
    rw [hsum]; ring
  have hkl₂ : InformationTheory.klDiv ν m = ENNReal.ofReal S₂ := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hm_ne_zero, hm_univ, hν_univ]
    congr 1
    have hsum : (∑ x : 𝒩, ν.real {x} * Real.log (ν.real {x} / m.real {x})) = S₂ :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [divSimplexMeasure_real_singleton hpG0 x, hm_real x]
    rw [hsum]; ring
  have hsum_m : (∑ x : 𝒩, (pData x + pG x) / 2) = 1 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hpData1, hpG1]; norm_num
  have hS₁_nn : 0 ≤ S₁ := by
    simpa [S₁, hpData1, hsum_m] using InformationTheory.sum_mul_log_div_le Finset.univ_nonempty
      (fun x _ ↦ hpData0 x) (fun x _ ↦ hm_pos x)
  have hS₂_nn : 0 ≤ S₂ := by
    simpa [S₂, hpG1, hsum_m] using InformationTheory.sum_mul_log_div_le Finset.univ_nonempty
      (fun x _ ↦ hpG0 x) (fun x _ ↦ hm_pos x)
  have hjsd : InformationTheory.jensenShannonDiv μ ν = ENNReal.ofReal ((S₁ + S₂) / 2) := by
    rw [InformationTheory.jensenShannonDiv_def, hkl₁, hkl₂]
    have h2 : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv, NNReal.coe_ofNat]; norm_num
    rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [hjsd, ENNReal.toReal_ofReal (by positivity)]
  have hterm₁ : S₁ = Real.log 2 +
      ∑ x : 𝒩, pData x * Real.log (vanillaOptDisc pData pG x) := by
    have hpt : ∀ x ∈ Finset.univ,
        pData x * Real.log (pData x / ((pData x + pG x) / 2)) =
          pData x * Real.log 2 +
            pData x * Real.log (vanillaOptDisc pData pG x) := fun x _ ↦ by
      have hsum_pos : 0 < pData x + pG x := by linarith [hpData_pos x, hpG0 x]
      have hdiv : pData x / ((pData x + pG x) / 2) = 2 * (pData x / (pData x + pG x)) := by
        field_simp [hsum_pos.ne']
      rw [hdiv, Real.log_mul two_ne_zero (div_pos (hpData_pos x) hsum_pos).ne',
        vanillaOptDisc_apply]
      ring
    dsimp [S₁]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hpData1, one_mul]
  have hterm₂ : S₂ = Real.log 2 +
      ∑ x : 𝒩, pG x * Real.log (1 - vanillaOptDisc pData pG x) := by
    have hpt : ∀ x ∈ Finset.univ,
        pG x * Real.log (pG x / ((pData x + pG x) / 2)) =
          pG x * Real.log 2 + pG x * Real.log (1 - vanillaOptDisc pData pG x) := fun x _ ↦ by
      rcases (hpG0 x).eq_or_lt with hx0 | hx_pos
      · simp [← hx0]
      · have hsum_pos : 0 < pData x + pG x := add_pos (hpData_pos x) hx_pos
        have h1 : 1 - vanillaOptDisc pData pG x = pG x / (pData x + pG x) := by
          rw [vanillaOptDisc_apply]; field_simp [hsum_pos.ne']; ring
        have hdiv : pG x / ((pData x + pG x) / 2) = 2 * (pG x / (pData x + pG x)) := by
          field_simp [hsum_pos.ne']
        rw [h1, hdiv, Real.log_mul two_ne_zero (div_pos hx_pos hsum_pos).ne']
        ring
    dsimp [S₂]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hpG1, one_mul]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [vanillaGANPayoff_def, Finset.sum_add_distrib, hterm₁, hterm₂, hlog4]; ring

/-- **Min-max generator for Vanilla GAN** (Lemma 6,
`appendix/gan_connections.tex:101-120`): the inner discriminator supremum equals
`-log 4 + 2 * JSD(pData ‖ pG)`, so `pGStar ∈ 𝒢` minimizes the worst-case Vanilla GAN payoff over
`𝒢 ⊆ divSimplexSet 𝒩` if and only if `pGStar` minimizes `JSD(pData ‖ ·)` over `𝒢`. -/
theorem lemma_vanilla_opt_maxmin [MeasurableSpace 𝒩] [DiscreteMeasurableSpace 𝒩]
    {pData : 𝒩 → ℝ} (hpData : pData ∈ divSimplexSet 𝒩) (hpData_pos : ∀ x, 0 < pData x)
    {𝒢 : Set (𝒩 → ℝ)} (h𝒢 : 𝒢 ⊆ divSimplexSet 𝒩) {pGStar : 𝒩 → ℝ} (hpGStar : pGStar ∈ 𝒢) :
    (∀ pG ∈ divSimplexSet 𝒩,
      sSup ((vanillaGANPayoff pData pG) '' vanillaDiscDomain 𝒩) =
        -Real.log 4 +
          2 * (InformationTheory.jensenShannonDiv
            (divSimplexMeasure pData) (divSimplexMeasure pG)).toReal) ∧
    ((∀ pG ∈ 𝒢,
        sSup ((vanillaGANPayoff pData pGStar) '' vanillaDiscDomain 𝒩) ≤
          sSup ((vanillaGANPayoff pData pG) '' vanillaDiscDomain 𝒩)) ↔
      ∀ pG ∈ 𝒢,
        (InformationTheory.jensenShannonDiv
          (divSimplexMeasure pData) (divSimplexMeasure pGStar)).toReal ≤
        (InformationTheory.jensenShannonDiv
          (divSimplexMeasure pData) (divSimplexMeasure pG)).toReal) := by
  have hid : ∀ pG ∈ divSimplexSet 𝒩,
      sSup ((vanillaGANPayoff pData pG) '' vanillaDiscDomain 𝒩) =
        -Real.log 4 +
          2 * (InformationTheory.jensenShannonDiv
            (divSimplexMeasure pData) (divSimplexMeasure pG)).toReal := fun pG hpG ↦ by
    rw [(lemma_vanilla_opt_d hpData_pos hpG).2.1,
      vanillaGANPayoff_optDisc_eq_jsd hpData hpData_pos hpG]
  refine ⟨hid, forall₂_congr fun pG hpG ↦ ?_⟩
  rw [hid pGStar (h𝒢 hpGStar), hid pG (h𝒢 hpG)]
  constructor <;> intro h <;> linarith

/-- **Realizable corollary of `lemma_vanilla_opt_maxmin`**: when `pData ∈ 𝒢`
(`𝒢 ⊆ divSimplexSet 𝒩`), `pData` is the unique minimizer of
`sSup ((vanillaGANPayoff pData ·) '' vanillaDiscDomain 𝒩)` on `𝒢`, achieving `-Real.log 4`. -/
theorem lemma_vanilla_opt_maxmin_realizable [MeasurableSpace 𝒩] [DiscreteMeasurableSpace 𝒩]
    {pData : 𝒩 → ℝ} (hpData : pData ∈ divSimplexSet 𝒩) (hpData_pos : ∀ x, 0 < pData x)
    {𝒢 : Set (𝒩 → ℝ)} (h𝒢 : 𝒢 ⊆ divSimplexSet 𝒩) (hpData_mem : pData ∈ 𝒢)
    {pGStar : 𝒩 → ℝ} (hpGStar : pGStar ∈ 𝒢) :
    sSup ((vanillaGANPayoff pData pData) '' vanillaDiscDomain 𝒩) = -Real.log 4 ∧
    ((∀ pG ∈ 𝒢,
        sSup ((vanillaGANPayoff pData pGStar) '' vanillaDiscDomain 𝒩) ≤
          sSup ((vanillaGANPayoff pData pG) '' vanillaDiscDomain 𝒩)) ↔
      pGStar = pData) := by
  obtain ⟨hid, hiff⟩ := lemma_vanilla_opt_maxmin hpData hpData_pos h𝒢 hpGStar
  refine ⟨by rw [hid pData hpData]; simp [InformationTheory.jensenShannonDiv_self], ?_⟩
  rw [hiff]
  refine ⟨fun hmin ↦ ?_, fun h ↦ ?_⟩
  · have hle0 : (InformationTheory.jensenShannonDiv
        (divSimplexMeasure pData) (divSimplexMeasure pGStar)).toReal ≤ 0 := by
      simpa [InformationTheory.jensenShannonDiv_self] using hmin pData hpData_mem
    have h0 := le_antisymm hle0 ENNReal.toReal_nonneg
    have hjsd0 := (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right
      InformationTheory.jensenShannonDiv_ne_top
    have hmeq := InformationTheory.jensenShannonDiv_eq_zero_iff.mp hjsd0
    exact ((divSimplexMeasure_eq_iff (mem_divSimplexSet_iff.mp hpData).1
      (mem_divSimplexSet_iff.mp (h𝒢 hpGStar)).1).mp hmeq).symm
  · subst h; intro _ _; simp [InformationTheory.jensenShannonDiv_self]

/-- **Max-min discriminator for Vanilla GAN** (Lemma 7,
`appendix/gan_connections.tex:122-148`): when the generator ranges over `divSimplexSet 𝒩`, the
constant discriminator `fun _ ↦ 1 / 2` lies in `vanillaDiscDomain 𝒩` and is the unique maximizer
of `sInf ((fun pG ↦ vanillaGANPayoff pData pG D) '' divSimplexSet 𝒩)`, achieving `-Real.log 4`. -/
theorem lemma_vanilla_opt_minmax {pData : 𝒩 → ℝ} (hpData : pData ∈ divSimplexSet 𝒩)
    (hpData_pos : ∀ x, 0 < pData x) :
    (fun _ : 𝒩 ↦ (1 / 2 : ℝ)) ∈ vanillaDiscDomain 𝒩 ∧
    sInf ((fun pG ↦ vanillaGANPayoff pData pG (fun _ ↦ (1 / 2 : ℝ))) '' divSimplexSet 𝒩) =
      -Real.log 4 ∧
    (∀ D ∈ vanillaDiscDomain 𝒩,
      sInf ((fun pG ↦ vanillaGANPayoff pData pG D) '' divSimplexSet 𝒩) ≤ -Real.log 4) ∧
    (∀ D ∈ vanillaDiscDomain 𝒩,
      sInf ((fun pG ↦ vanillaGANPayoff pData pG D) '' divSimplexSet 𝒩) = -Real.log 4 ↔
        D = fun _ : 𝒩 ↦ (1 / 2 : ℝ)) := by
  obtain ⟨s₀, -⟩ := id hpData
  have : Nonempty 𝒩 := s₀.nonempty
  obtain ⟨hpData0, hpData1⟩ := mem_divSimplexSet_iff.mp hpData
  have hhalf_mem : (fun _ : 𝒩 ↦ (1 / 2 : ℝ)) ∈ vanillaDiscDomain 𝒩 :=
    fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hlog4 : Real.log (1 / 2 : ℝ) + Real.log (1 - (1 / 2 : ℝ)) = -Real.log 4 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.log_mul (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) * (1 / 2) = 4⁻¹ by norm_num, Real.log_inv]
  have hconst_payoff : ∀ pG ∈ divSimplexSet 𝒩,
      vanillaGANPayoff pData pG (fun _ ↦ (1 / 2 : ℝ)) = -Real.log 4 := fun pG hpG ↦ by
    rw [vanillaGANPayoff_def, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      hpData1, (mem_divSimplexSet_iff.mp hpG).2, one_mul, one_mul, hlog4]
  have hhalf_inf :
      sInf ((fun pG ↦ vanillaGANPayoff pData pG (fun _ ↦ (1 / 2 : ℝ))) '' divSimplexSet 𝒩) =
        -Real.log 4 := by
    have himg : (fun pG ↦ vanillaGANPayoff pData pG (fun _ ↦ (1 / 2 : ℝ))) '' divSimplexSet 𝒩 =
        {-Real.log 4} := by
      ext y; simp only [mem_image, mem_singleton_iff]
      exact ⟨by rintro ⟨pG, hpG, rfl⟩; exact hconst_payoff pG hpG,
        fun hy ↦ hy ▸ ⟨pData, hpData, hconst_payoff pData hpData⟩⟩
    rw [himg, csInf_singleton]
  have hD_bdd : ∀ D ∈ vanillaDiscDomain 𝒩,
      BddBelow ((fun pG ↦ vanillaGANPayoff pData pG D) '' divSimplexSet 𝒩) := fun D _ ↦ by
    have hcont : Continuous (fun pG : 𝒩 → ℝ ↦ vanillaGANPayoff pData pG D) := by
      unfold vanillaGANPayoff; fun_prop
    exact ((isCompact_divSimplexSet 𝒩).image hcont).bddBelow
  have hD_bound : ∀ D ∈ vanillaDiscDomain 𝒩,
      sInf ((fun pG ↦ vanillaGANPayoff pData pG D) '' divSimplexSet 𝒩) ≤ -Real.log 4 ∧
      (sInf ((fun pG ↦ vanillaGANPayoff pData pG D) '' divSimplexSet 𝒩) = -Real.log 4 →
        D = fun _ : 𝒩 ↦ (1 / 2 : ℝ)) := by
    classical
    intro D hD
    obtain ⟨xₘ, _, hxₘ_max⟩ := Finset.exists_max_image Finset.univ D Finset.univ_nonempty
    set c := D xₘ
    have hc0 : 0 < c := (hD xₘ).1
    have hc1 : c < 1 := (hD xₘ).2
    have hinf_le : sInf ((fun pG ↦ vanillaGANPayoff pData pG D) '' divSimplexSet 𝒩) ≤
        (∑ x : 𝒩, pData x * Real.log (D x)) + Real.log (1 - c) := by
      have hle := csInf_le (hD_bdd D hD) ⟨Pi.single xₘ 1, single_mem_divSimplexSet xₘ, rfl⟩
      refine hle.trans_eq ?_
      change vanillaGANPayoff pData (Pi.single xₘ 1) D = _
      rw [vanillaGANPayoff_def, Finset.sum_add_distrib]
      have hsum_single :
          (∑ x : 𝒩, (Pi.single xₘ (1 : ℝ) : 𝒩 → ℝ) x * Real.log (1 - D x)) =
            Real.log (1 - D xₘ) := by
        rw [Finset.sum_eq_single xₘ (fun _ _ hy ↦ by simp [Pi.single_eq_of_ne hy])
          (fun hm ↦ (hm (Finset.mem_univ xₘ)).elim)]
        simp
      rw [hsum_single]
    have hterm_le : ∀ x ∈ Finset.univ, pData x * Real.log (D x) ≤ pData x * Real.log c :=
      fun x _ ↦ mul_le_mul_of_nonneg_left
        (Real.log_le_log (hD x).1 (hxₘ_max x (Finset.mem_univ x))) (hpData0 x)
    have hrc : Real.log c = ∑ x : 𝒩, pData x * Real.log c := by
      rw [← Finset.sum_mul, hpData1, one_mul]
    have hsum_le : ∑ x : 𝒩, pData x * Real.log (D x) ≤ Real.log c := by
      rw [hrc]; exact Finset.sum_le_sum hterm_le
    have hprod_pos : 0 < c * (1 - c) := mul_pos hc0 (sub_pos.mpr hc1)
    have hlog14 : -Real.log 4 = Real.log (1 / 4 : ℝ) := by
      rw [show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv]
    have hc_le : Real.log c + Real.log (1 - c) ≤ -Real.log 4 := by
      rw [← Real.log_mul hc0.ne' (sub_pos.mpr hc1).ne', hlog14]
      exact Real.log_le_log hprod_pos (by nlinarith [sq_nonneg (c - 1 / 2)])
    refine ⟨by linarith, fun heq ↦ ?_⟩
    have hsum_eq : ∑ x : 𝒩, pData x * Real.log (D x) = Real.log c := by linarith
    have hc_eq_log : Real.log c + Real.log (1 - c) = -Real.log 4 := by linarith
    have hc_half : c = 1 / 2 := by
      rw [← Real.log_mul hc0.ne' (sub_pos.mpr hc1).ne', hlog14] at hc_eq_log
      have hmul_eq := Real.log_injOn_pos hprod_pos (by norm_num) hc_eq_log
      linarith [sq_eq_zero_iff.mp (by nlinarith : (c - 1 / 2) ^ 2 = 0)]
    rw [hrc] at hsum_eq
    have hall := (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq
    ext x
    have hlogx := mul_left_cancel₀ (hpData_pos x).ne' (hall x (Finset.mem_univ x))
    rw [Real.log_injOn_pos (hD x).1 hc0 hlogx, hc_half]
  exact ⟨hhalf_mem, hhalf_inf, fun D hD ↦ (hD_bound D hD).1,
    fun D hD ↦ ⟨(hD_bound D hD).2, fun h ↦ h ▸ hhalf_inf⟩⟩

/-! ### 5. Non-Realizable Vanilla GAN Equilibrium (Lemma 8) -/

private lemma vanilla_kneserFan_minimax {pData : 𝒩 → ℝ}
    (hpData_pos : ∀ x, 0 < pData x) {𝒢 : Set (𝒩 → ℝ)} (h𝒢_sub : 𝒢 ⊆ divSimplexSet 𝒩)
    (h𝒢_ne : 𝒢.Nonempty) (h𝒢_conv : Convex ℝ 𝒢) (h𝒢_comp : IsCompact 𝒢) :
    GameTheory.maximinValue 𝒢 (vanillaDiscDomain 𝒩) (vanillaGANPayoff pData) =
      GameTheory.minimaxValue 𝒢 (vanillaDiscDomain 𝒩) (vanillaGANPayoff pData) := by
  have hlsc : ∀ D ∈ vanillaDiscDomain 𝒩,
      LowerSemicontinuousOn (fun pG ↦ vanillaGANPayoff pData pG D) 𝒢 := fun D _ ↦ by
    have hcont : Continuous (fun pG : 𝒩 → ℝ ↦ vanillaGANPayoff pData pG D) := by
      unfold vanillaGANPayoff; fun_prop
    exact hcont.continuousOn.lowerSemicontinuousOn
  have hconv_G : ∀ D ∈ vanillaDiscDomain 𝒩,
      ConvexOn ℝ 𝒢 (fun pG ↦ vanillaGANPayoff pData pG D) := fun D _ ↦ by
    refine ⟨h𝒢_conv, fun q₁ _ q₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
    simp only [vanillaGANPayoff_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      Pi.add_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun x _ ↦ by linear_combination pData x * Real.log (D x) * hab.symm
  have hconc_D : ∀ pG ∈ 𝒢,
      ConcaveOn ℝ (vanillaDiscDomain 𝒩) (fun D ↦ vanillaGANPayoff pData pG D) := fun pG hpG ↦ by
    obtain ⟨hpG0, _⟩ := mem_divSimplexSet_iff.mp (h𝒢_sub hpG)
    refine ⟨convex_vanillaDiscDomain, fun D₁ hD₁ D₂ hD₂ a b ha hb hab ↦ ?_⟩
    simp only [vanillaGANPayoff_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      Pi.add_apply, Pi.smul_apply]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hlog_conc := strictConcaveOn_log_Ioi.concaveOn
    have h1 := hlog_conc.2 (hD₁ x).1 (hD₂ x).1 ha hb hab
    simp only [smul_eq_mul] at h1
    have h2 : a * Real.log (1 - D₁ x) + b * Real.log (1 - D₂ x) ≤
        Real.log (1 - (a * D₁ x + b * D₂ x)) := by
      have hc := hlog_conc.2 (sub_pos.mpr (hD₁ x).2) (sub_pos.mpr (hD₂ x).2) ha hb hab
      have hlin : a * (1 - D₁ x) + b * (1 - D₂ x) = 1 - (a * D₁ x + b * D₂ x) := by
        linear_combination hab
      simpa [smul_eq_mul, hlin] using hc
    linarith [mul_le_mul_of_nonneg_left h1 (hpData_pos x).le,
      mul_le_mul_of_nonneg_left h2 (hpG0 x)]
  have hbdd_above : ∀ pG ∈ 𝒢,
      BddAbove ((fun D ↦ vanillaGANPayoff pData pG D) '' vanillaDiscDomain 𝒩) := fun pG hpG ↦
    ⟨vanillaGANPayoff pData pG (vanillaOptDisc pData pG), by
      rintro _ ⟨D, hD, rfl⟩; exact (lemma_vanilla_opt_d hpData_pos (h𝒢_sub hpG)).1 D hD⟩
  exact kneserFan_minimax_real h𝒢_ne h𝒢_comp vanillaDiscDomain_nonempty convex_vanillaDiscDomain
    hlsc hconv_G hconc_D hbdd_above

private lemma vanilla_jsd_boundary_support_and_gen_opt {pData : 𝒩 → ℝ}
    (hpData_pos : ∀ x, 0 < pData x) {𝒢 : Set (𝒩 → ℝ)} (h𝒢_sub : 𝒢 ⊆ divSimplexSet 𝒩)
    (h𝒢_conv : Convex ℝ 𝒢) {pGStar : 𝒩 → ℝ} (hpGStar_mem : pGStar ∈ 𝒢)
    (hpGStar_min : ∀ q ∈ 𝒢,
      (∑ x : 𝒩, divSimplexJsdCoord (pData x) (pGStar x)) ≤
        ∑ x : 𝒩, divSimplexJsdCoord (pData x) (q x)) :
    (∀ x₀ : 𝒩, pGStar x₀ = 0 → ∀ pG ∈ 𝒢, pG x₀ = 0) ∧
    (∀ pG ∈ 𝒢,
      vanillaGANPayoff pData pGStar (vanillaOptDisc pData pGStar) ≤
        vanillaGANPayoff pData pG (vanillaOptDisc pData pGStar)) := by
  obtain ⟨hpGStar0, _⟩ := mem_divSimplexSet_iff.mp (h𝒢_sub hpGStar_mem)
  let φ : (𝒩 → ℝ) → ℝ := fun q ↦ ∑ x : 𝒩, divSimplexJsdCoord (pData x) (q x)
  have hsupp_zero : ∀ x₀ : 𝒩, pGStar x₀ = 0 → ∀ pG ∈ 𝒢, pG x₀ = 0 := by
    classical
    intro x₀ hx₀ pG hpG
    obtain ⟨hpG0, _⟩ := mem_divSimplexSet_iff.mp (h𝒢_sub hpG)
    by_contra hu₀_ne
    have hu₀ : 0 < pG x₀ := (hpG0 x₀).lt_of_ne' hu₀_ne
    set p₀ := pData x₀; have hp₀ : 0 < p₀ := hpData_pos x₀
    set u₀ := pG x₀
    let M : ℝ := ∑ x ∈ Finset.univ.erase x₀,
      (divSimplexJsdCoord (pData x) (pG x) - divSimplexJsdCoord (pData x) (pGStar x))
    let t : ℝ := min (1 / 2) ((p₀ / u₀) * Real.exp (-(|M| + 1) / u₀))
    have ht_pos : 0 < t := lt_min (by norm_num) (mul_pos (div_pos hp₀ hu₀) (Real.exp_pos _))
    have ht_le : t ≤ 1 / 2 := min_le_left _ _
    let qt : 𝒩 → ℝ := (1 - t) • pGStar + t • pG
    have hqt_mem : qt ∈ 𝒢 := h𝒢_conv hpGStar_mem hpG (by linarith) ht_pos.le (by ring)
    have hmin_qt : 0 ≤ (φ qt - φ pGStar) / t :=
      div_nonneg (sub_nonneg.mpr (hpGStar_min qt hqt_mem)) ht_pos.le
    have hother : ∀ x ∈ Finset.univ.erase x₀,
        (divSimplexJsdCoord (pData x) (qt x) - divSimplexJsdCoord (pData x) (pGStar x)) / t ≤
          divSimplexJsdCoord (pData x) (pG x) - divSimplexJsdCoord (pData x) (pGStar x) := by
      intro x _
      have hcvx := (strictConvexOn_divSimplexJsdCoord (hpData_pos x)).convexOn.2
        (hpGStar0 x) (hpG0 x) (by linarith : 0 ≤ 1 - t) ht_pos.le (by ring)
      simp only [smul_eq_mul] at hcvx
      rw [div_le_iff₀ ht_pos]
      change divSimplexJsdCoord (pData x) ((1 - t) * pGStar x + t * pG x) -
        divSimplexJsdCoord (pData x) (pGStar x) ≤ _
      linarith
    have hx₀_val : divSimplexJsdCoord p₀ (qt x₀) - divSimplexJsdCoord p₀ (pGStar x₀) =
        divSimplexJsdCoord p₀ (t * u₀) := by
      have h00 : divSimplexJsdCoord p₀ 0 = 0 := by simp [divSimplexJsdCoord]
      simp [qt, hx₀, u₀, h00]
    have hx₀_ub : divSimplexJsdCoord p₀ (t * u₀) / t ≤ -(|M| + 1) := by
      rw [divSimplexJsdCoord_eq_payoff_term hp₀ (mul_pos ht_pos hu₀).le]
      have hptu : 0 < p₀ + t * u₀ := add_pos hp₀ (mul_pos ht_pos hu₀)
      have hterm1 : p₀ * Real.log (p₀ / (p₀ + t * u₀)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hp₀.le
          (Real.log_nonpos (div_pos hp₀ hptu).le
            ((div_le_one hptu).mpr (le_add_of_nonneg_right (mul_pos ht_pos hu₀).le)))
      have h1_sub : 1 - p₀ / (p₀ + t * u₀) = t * u₀ / (p₀ + t * u₀) := by
        field_simp [hptu.ne']; ring
      have hrat_le : t * u₀ / (p₀ + t * u₀) ≤ Real.exp (-(|M| + 1) / u₀) := by
        have h1 : t * u₀ / (p₀ + t * u₀) ≤ t * u₀ / p₀ :=
          div_le_div_of_nonneg_left (mul_pos ht_pos hu₀).le hp₀ (by linarith [mul_pos ht_pos hu₀])
        have ht_exp : t ≤ (p₀ / u₀) * Real.exp (-(|M| + 1) / u₀) := min_le_right _ _
        have h2 : t * u₀ / p₀ ≤ Real.exp (-(|M| + 1) / u₀) := by
          have hd := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht_exp hu₀.le) hp₀.le
          refine hd.trans_eq ?_; field_simp [hu₀.ne', hp₀.ne']
        exact h1.trans h2
      have hlog_ub : Real.log (t * u₀ / (p₀ + t * u₀)) ≤ -(|M| + 1) / u₀ := by
        have hl := Real.log_le_log (div_pos (mul_pos ht_pos hu₀) hptu) hrat_le
        rwa [Real.log_exp] at hl
      rw [h1_sub, div_le_iff₀ ht_pos]
      have hm := mul_le_mul_of_nonneg_left hlog_ub (mul_pos ht_pos hu₀).le
      have hrhs : t * u₀ * (-(|M| + 1) / u₀) = -(|M| + 1) * t := by
        have := hu₀.ne'; field_simp
      linarith
    have hsum_split : (φ qt - φ pGStar) / t =
        divSimplexJsdCoord p₀ (t * u₀) / t +
          ∑ x ∈ Finset.univ.erase x₀,
            (divSimplexJsdCoord (pData x) (qt x) -
              divSimplexJsdCoord (pData x) (pGStar x)) / t := by
      dsimp [φ]
      rw [← Finset.sum_sub_distrib, Finset.sum_div,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hx₀_val]
    linarith [hsum_split ▸ add_le_add hx₀_ub (Finset.sum_le_sum hother), le_abs_self M]
  refine ⟨hsupp_zero, fun pG hpG ↦ ?_⟩
  set DStar := vanillaOptDisc pData pGStar
  let hdir : ℝ → ℝ := fun t ↦ φ ((1 - t) • pGStar + t • pG)
  have hderiv_coord : ∀ x : 𝒩,
      HasDerivAt (fun t : ℝ ↦ divSimplexJsdCoord (pData x) ((1 - t) * pGStar x + t * pG x))
        ((pG x - pGStar x) * Real.log (1 - DStar x)) 0 := fun x ↦ by
    rcases (hpGStar0 x).eq_or_lt with hx0 | hx_pos
    · have hpG0_x : pG x = 0 := hsupp_zero x hx0.symm pG hpG
      have hconst : (fun t : ℝ ↦ divSimplexJsdCoord (pData x) ((1 - t) * pGStar x + t * pG x)) =
          fun _ ↦ divSimplexJsdCoord (pData x) 0 := by ext t; simp [← hx0, hpG0_x]
      rw [hconst, ← hx0, hpG0_x, sub_self, zero_mul]
      exact hasDerivAt_const 0 _
    · have haff : HasDerivAt (fun t : ℝ ↦ (1 - t) * pGStar x + t * pG x) (pG x - pGStar x) 0 := by
        have h1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const (pGStar x)
        exact (h1.add ((hasDerivAt_id (0 : ℝ)).mul_const (pG x))).congr_deriv (by ring)
      have hd_jsd : HasDerivAt (divSimplexJsdCoord (pData x))
          (Real.log (1 - DStar x)) ((1 - (0 : ℝ)) * pGStar x + 0 * pG x) := by
        rw [show (1 - (0 : ℝ)) * pGStar x + 0 * pG x = pGStar x by ring]
        have hsum_pos : 0 < pData x + pGStar x := add_pos (hpData_pos x) hx_pos
        have h1_sub : 1 - DStar x = pGStar x / (pData x + pGStar x) := by
          dsimp [DStar]; rw [vanillaOptDisc_apply]; field_simp [hsum_pos.ne']; ring
        rw [h1_sub]; exact hasDerivAt_divSimplexJsdCoord (hpData_pos x) hx_pos
      exact (hd_jsd.comp 0 haff).congr_deriv (mul_comm _ _)
  have hderiv_sum : HasDerivAt hdir (∑ x : 𝒩, (pG x - pGStar x) * Real.log (1 - DStar x)) 0 := by
    simpa [hdir, φ] using HasDerivAt.fun_sum fun x _ ↦ hderiv_coord x
  have hslope_nn : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 ≤ c⁻¹ • (hdir (0 + c) - hdir 0) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with c hc
    rw [zero_add, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr hc.1.le) (sub_nonneg.mpr ?_)
    have hmem : (1 - c) • pGStar + c • pG ∈ 𝒢 :=
      h𝒢_conv hpGStar_mem hpG (sub_nonneg.mpr hc.2.le) hc.1.le (by ring)
    have hmin_c := hpGStar_min _ hmem
    simpa only [hdir, φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_zero, one_mul,
      zero_mul, add_zero] using hmin_c
  have hL_nn : 0 ≤ ∑ x : 𝒩, (pG x - pGStar x) * Real.log (1 - DStar x) :=
    ge_of_tendsto hderiv_sum.tendsto_slope_zero_right hslope_nn
  have hdiff : vanillaGANPayoff pData pG DStar - vanillaGANPayoff pData pGStar DStar =
      ∑ x : 𝒩, (pG x - pGStar x) * Real.log (1 - DStar x) := by
    rw [vanillaGANPayoff_def, vanillaGANPayoff_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- **Non-realizable Vanilla GAN minimax & equilibrium characterization**
(Lemma 8, `appendix/gan_connections.tex:152-178`): for
`pData ∈ divSimplexSet 𝒩` with full support and nonempty convex compact `𝒢 ⊆ divSimplexSet 𝒩`
with `pData ∉ 𝒢`:
1. Kneser–Fan minimax holds (`maximinValue = minimaxValue`) with value strictly exceeding `-log 4`.
2. There is a unique `pGStar ∈ 𝒢` minimizing `JSD(pData ‖ ·)` over `𝒢`, and whenever
   `pGStar x = 0`, every `pG ∈ 𝒢` also vanishes at `x`.
3. Setting `DStar := vanillaOptDisc pData pGStar`, `(pGStar, DStar)` satisfies the global
   equilibrium inequalities (A) across `vanillaDiscDomain 𝒩` (strict unless `pGStar` has full
   support and `D = DStar`) and (B) across `𝒢`, attaining the minimax game value. -/
theorem lemma_vanilla_non_realizable [MeasurableSpace 𝒩] [DiscreteMeasurableSpace 𝒩]
    {pData : 𝒩 → ℝ} (hpData : pData ∈ divSimplexSet 𝒩) (hpData_pos : ∀ x, 0 < pData x)
    {𝒢 : Set (𝒩 → ℝ)} (h𝒢_sub : 𝒢 ⊆ divSimplexSet 𝒩) (h𝒢_ne : 𝒢.Nonempty)
    (h𝒢_conv : Convex ℝ 𝒢) (h𝒢_comp : IsCompact 𝒢) (hp_not : pData ∉ 𝒢) :
    GameTheory.maximinValue 𝒢 (vanillaDiscDomain 𝒩) (vanillaGANPayoff pData) =
      GameTheory.minimaxValue 𝒢 (vanillaDiscDomain 𝒩) (vanillaGANPayoff pData) ∧
    -Real.log 4 < GameTheory.minimaxValue 𝒢 (vanillaDiscDomain 𝒩) (vanillaGANPayoff pData) ∧
    ∃! pGStar, pGStar ∈ 𝒢 ∧
      (∀ pG ∈ 𝒢,
        (InformationTheory.jensenShannonDiv
          (divSimplexMeasure pData) (divSimplexMeasure pGStar)).toReal ≤
        (InformationTheory.jensenShannonDiv
          (divSimplexMeasure pData) (divSimplexMeasure pG)).toReal) ∧
      (∀ x : 𝒩, pGStar x = 0 → ∀ pG ∈ 𝒢, pG x = 0) ∧
      vanillaGANPayoff pData pGStar (vanillaOptDisc pData pGStar) =
        GameTheory.minimaxValue 𝒢 (vanillaDiscDomain 𝒩) (vanillaGANPayoff pData) ∧
      (∀ D ∈ vanillaDiscDomain 𝒩,
        vanillaGANPayoff pData pGStar D ≤
          vanillaGANPayoff pData pGStar (vanillaOptDisc pData pGStar)) ∧
      (∀ D ∈ vanillaDiscDomain 𝒩,
        vanillaGANPayoff pData pGStar D =
          vanillaGANPayoff pData pGStar (vanillaOptDisc pData pGStar) ↔
            (∀ x, 0 < pGStar x) ∧ D = vanillaOptDisc pData pGStar) ∧
      (∀ pG ∈ 𝒢,
        vanillaGANPayoff pData pGStar (vanillaOptDisc pData pGStar) ≤
          vanillaGANPayoff pData pG (vanillaOptDisc pData pGStar)) := by
  let φ : (𝒩 → ℝ) → ℝ := fun q ↦ ∑ x : 𝒩, divSimplexJsdCoord (pData x) (q x)
  have hφ_eq : ∀ q ∈ divSimplexSet 𝒩,
      φ q = vanillaGANPayoff pData q (vanillaOptDisc pData q) := fun q hq ↦
    Finset.sum_congr rfl fun x _ ↦
      divSimplexJsdCoord_eq_payoff_term (hpData_pos x) ((mem_divSimplexSet_iff.mp hq).1 x)
  have hφ_sup : ∀ q ∈ divSimplexSet 𝒩,
      sSup ((vanillaGANPayoff pData q) '' vanillaDiscDomain 𝒩) = φ q := fun q hq ↦ by
    rw [(lemma_vanilla_opt_d hpData_pos hq).2.1, hφ_eq q hq]
  have hφ_cont : Continuous φ := by
    classical
    change Continuous fun q : 𝒩 → ℝ ↦ ∑ x ∈ Finset.univ, divSimplexJsdCoord (pData x) (q x)
    suffices ∀ s : Finset 𝒩,
        Continuous (fun q : 𝒩 → ℝ ↦ ∑ x ∈ s, divSimplexJsdCoord (pData x) (q x))
      from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s has ih =>
        simp only [Finset.sum_insert has]
        exact ((continuous_divSimplexJsdCoord (pData a)).comp (continuous_apply a)).add ih
  have hφ_sconv : StrictConvexOn ℝ {q : 𝒩 → ℝ | ∀ x, 0 ≤ q x} φ := by
    refine ⟨fun q₁ hq₁ q₂ hq₂ a b ha hb _ x ↦ add_nonneg (mul_nonneg ha (hq₁ x))
      (mul_nonneg hb (hq₂ x)), fun q₁ hq₁ q₂ hq₂ hne a b ha hb hab ↦ ?_⟩
    have hex : ∃ x₀ : 𝒩, q₁ x₀ ≠ q₂ x₀ := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨x₀, hx₀⟩ := hex
    dsimp [φ]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
    · exact (strictConvexOn_divSimplexJsdCoord (hpData_pos x)).convexOn.2
        (hq₁ x) (hq₂ x) ha.le hb.le hab
    · exact (strictConvexOn_divSimplexJsdCoord (hpData_pos x₀)).2
        (hq₁ x₀) (hq₂ x₀) hx₀ ha hb hab
  obtain ⟨pGStar, hpGStar_mem, hpGStar_min⟩ := h𝒢_comp.exists_isMinOn h𝒢_ne hφ_cont.continuousOn
  have hpGStar_simp : pGStar ∈ divSimplexSet 𝒩 := h𝒢_sub hpGStar_mem
  have hpGStar_uniq : ∀ q ∈ 𝒢, (∀ r ∈ 𝒢, φ q ≤ φ r) → q = pGStar := by
    intro q hq hq_min
    by_contra hne
    have hmid_mem : (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • pGStar ∈ 𝒢 :=
      h𝒢_conv hq hpGStar_mem (by norm_num) (by norm_num) (by norm_num)
    have hlt : φ ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • pGStar) <
        (1 / 2 : ℝ) * φ q + (1 / 2 : ℝ) * φ pGStar := by
      have h := hφ_sconv.2
        (mem_divSimplexSet_iff.mp (h𝒢_sub hq)).1 (mem_divSimplexSet_iff.mp hpGStar_simp).1
        hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simpa only [smul_eq_mul] using h
    have hle_q : φ pGStar ≤ φ q := hpGStar_min hq
    have hle_p : φ q ≤ φ pGStar := hq_min pGStar hpGStar_mem
    have hle_mid : φ pGStar ≤ φ ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • pGStar) := hpGStar_min hmid_mem
    linarith
  have hminimax_val :
      GameTheory.minimaxValue 𝒢 (vanillaDiscDomain 𝒩) (vanillaGANPayoff pData) = φ pGStar := by
    rw [GameTheory.minimaxValue_def,
      image_congr (fun q hq ↦ hφ_sup q (h𝒢_sub hq))]
    exact le_antisymm
      (csInf_le (h𝒢_comp.image hφ_cont).bddBelow ⟨pGStar, hpGStar_mem, rfl⟩)
      (le_csInf (h𝒢_ne.image φ) (by rintro _ ⟨q, hq, rfl⟩; exact hpGStar_min hq))
  have hv_gt : -Real.log 4 <
      GameTheory.minimaxValue 𝒢 (vanillaDiscDomain 𝒩) (vanillaGANPayoff pData) := by
    rw [hminimax_val, hφ_eq pGStar hpGStar_simp,
      vanillaGANPayoff_optDisc_eq_jsd hpData hpData_pos hpGStar_simp]
    have hne_data : pGStar ≠ pData := fun heq ↦ hp_not (heq ▸ hpGStar_mem)
    have hne_meas : divSimplexMeasure pData ≠ divSimplexMeasure pGStar := fun hm ↦
      hne_data ((divSimplexMeasure_eq_iff (mem_divSimplexSet_iff.mp hpData).1
        (mem_divSimplexSet_iff.mp hpGStar_simp).1).mp hm).symm
    have hjsd_pos : 0 < (InformationTheory.jensenShannonDiv
        (divSimplexMeasure pData) (divSimplexMeasure pGStar)).toReal :=
      ENNReal.toReal_pos (mt InformationTheory.jensenShannonDiv_eq_zero_iff.mp hne_meas)
        InformationTheory.jensenShannonDiv_ne_top
    linarith
  obtain ⟨hsupp_zero, hB⟩ := vanilla_jsd_boundary_support_and_gen_opt hpData_pos h𝒢_sub h𝒢_conv
    hpGStar_mem fun q hq ↦ hpGStar_min hq
  have hjsd_min_iff : ∀ q ∈ 𝒢,
      (∀ r ∈ 𝒢,
        (InformationTheory.jensenShannonDiv
          (divSimplexMeasure pData) (divSimplexMeasure q)).toReal ≤
        (InformationTheory.jensenShannonDiv
          (divSimplexMeasure pData) (divSimplexMeasure r)).toReal) ↔
      (∀ r ∈ 𝒢, φ q ≤ φ r) := fun q hq ↦ by
    obtain ⟨_, hiff⟩ := lemma_vanilla_opt_maxmin hpData hpData_pos h𝒢_sub hq
    exact hiff.symm.trans (forall₂_congr fun r hr ↦ by
      rw [hφ_sup q (h𝒢_sub hq), hφ_sup r (h𝒢_sub hr)])
  have hA_eq_iff : ∀ D ∈ vanillaDiscDomain 𝒩,
      vanillaGANPayoff pData pGStar D =
        vanillaGANPayoff pData pGStar (vanillaOptDisc pData pGStar) ↔
          (∀ x, 0 < pGStar x) ∧ D = vanillaOptDisc pData pGStar := by
    obtain ⟨hpGStar0, _⟩ := mem_divSimplexSet_iff.mp hpGStar_simp
    intro D hD
    refine ⟨fun heq ↦ ?_, fun ⟨_, h⟩ ↦ h ▸ rfl⟩
    rw [vanillaGANPayoff_def, vanillaGANPayoff_def] at heq
    have hterm_le : ∀ x ∈ Finset.univ,
        pData x * Real.log (D x) + pGStar x * Real.log (1 - D x) ≤
          pData x * Real.log (vanillaOptDisc pData pGStar x) +
            pGStar x * Real.log (1 - vanillaOptDisc pData pGStar x) := fun x _ ↦
      scalar_vanilla_term_le (hpData_pos x) (hpGStar0 x) (hD x).1 (hD x).2
    have hall := (Finset.sum_eq_sum_iff_of_le hterm_le).mp heq
    have heach : ∀ x : 𝒩, 0 < pGStar x ∧ D x = vanillaOptDisc pData pGStar x := fun x ↦
      (scalar_vanilla_term_eq_iff (hpData_pos x) (hpGStar0 x) (hD x).1 (hD x).2).mp
        (hall x (Finset.mem_univ x))
    exact ⟨fun x ↦ (heach x).1, funext fun x ↦ (heach x).2⟩
  refine ⟨vanilla_kneserFan_minimax hpData_pos h𝒢_sub h𝒢_ne h𝒢_conv h𝒢_comp, hv_gt,
    pGStar, ?_, fun q hq ↦ hpGStar_uniq q hq.1 ((hjsd_min_iff q hq.1).mp hq.2.1)⟩
  refine ⟨hpGStar_mem, (hjsd_min_iff pGStar hpGStar_mem).mpr fun r hr ↦ hpGStar_min hr,
    hsupp_zero, ?_, (lemma_vanilla_opt_d hpData_pos hpGStar_simp).1, hA_eq_iff, hB⟩
  rw [hminimax_val, hφ_eq pGStar hpGStar_simp]

/-- **Full-support saddle-point corollary of `lemma_vanilla_non_realizable`**: when the JSD
minimizer `pGStar ∈ 𝒢` has full support (`∀ x, 0 < pGStar x`), `vanillaOptDisc pData pGStar` lies
in `vanillaDiscDomain 𝒩` and `(pGStar, vanillaOptDisc pData pGStar)` is a genuine
`IsSaddlePointOn 𝒢 (vanillaDiscDomain 𝒩) (vanillaGANPayoff pData)`. -/
theorem lemma_vanilla_non_realizable_full_support [MeasurableSpace 𝒩] [DiscreteMeasurableSpace 𝒩]
    {pData : 𝒩 → ℝ} (hpData : pData ∈ divSimplexSet 𝒩) (hpData_pos : ∀ x, 0 < pData x)
    {𝒢 : Set (𝒩 → ℝ)} (h𝒢_sub : 𝒢 ⊆ divSimplexSet 𝒩) (h𝒢_conv : Convex ℝ 𝒢)
    {pGStar : 𝒩 → ℝ} (hpGStar : pGStar ∈ 𝒢)
    (hmin : ∀ pG ∈ 𝒢,
      (InformationTheory.jensenShannonDiv
        (divSimplexMeasure pData) (divSimplexMeasure pGStar)).toReal ≤
      (InformationTheory.jensenShannonDiv
        (divSimplexMeasure pData) (divSimplexMeasure pG)).toReal)
    (hpGStar_pos : ∀ x, 0 < pGStar x) :
    vanillaOptDisc pData pGStar ∈ vanillaDiscDomain 𝒩 ∧
      IsSaddlePointOn 𝒢 (vanillaDiscDomain 𝒩) (vanillaGANPayoff pData)
        pGStar (vanillaOptDisc pData pGStar) := by
  have hφ_eq : ∀ q ∈ divSimplexSet 𝒩,
      (∑ x : 𝒩, divSimplexJsdCoord (pData x) (q x)) =
        sSup ((vanillaGANPayoff pData q) '' vanillaDiscDomain 𝒩) := fun q hq ↦ by
    rw [(lemma_vanilla_opt_d hpData_pos hq).2.1, vanillaGANPayoff_def]
    exact Finset.sum_congr rfl fun x _ ↦
      divSimplexJsdCoord_eq_payoff_term (hpData_pos x) ((mem_divSimplexSet_iff.mp hq).1 x)
  have hφ_min : ∀ q ∈ 𝒢,
      (∑ x : 𝒩, divSimplexJsdCoord (pData x) (pGStar x)) ≤
        ∑ x : 𝒩, divSimplexJsdCoord (pData x) (q x) := fun q hq ↦ by
    rw [hφ_eq pGStar (h𝒢_sub hpGStar), hφ_eq q (h𝒢_sub hq)]
    exact ((lemma_vanilla_opt_maxmin hpData hpData_pos h𝒢_sub hpGStar).2.mpr hmin) q hq
  obtain ⟨_, hB⟩ :=
    vanilla_jsd_boundary_support_and_gen_opt hpData_pos h𝒢_sub h𝒢_conv hpGStar hφ_min
  have hA := (lemma_vanilla_opt_d hpData_pos (h𝒢_sub hpGStar)).1
  exact ⟨vanillaOptDisc_mem_discDomain hpData_pos hpGStar_pos,
    fun pG hpG D hD ↦ (hA D hD).trans (hB pG hpG)⟩

end VanillaGANBasicLemmas

/-! ### 6. Concrete Non-Vacuity Witness on `Fin 2` -/

section VanillaGANNonVacuity

private noncomputable def divSimplexTargetFin2 : Fin 2 → ℝ := ![1 / 4, 3 / 4]

private def divSimplexHalfSetFin2 : Set (Fin 2 → ℝ) :=
  {p : Fin 2 → ℝ | p ∈ divSimplexSet (Fin 2) ∧ 1 / 2 ≤ p 0}

/-- Non-vacuity check on `Fin 2` exercising `lemma_vanilla_opt_minmax` and
`lemma_vanilla_non_realizable` on a non-singleton closed sub-simplex excluding `pData`. -/
theorem exists_fin2_vanilla_non_realizable_witness :
    ∃ (pData : Fin 2 → ℝ) (𝒢 : Set (Fin 2 → ℝ)),
      pData ∈ divSimplexSet (Fin 2) ∧
      (∀ x : Fin 2, 0 < pData x) ∧
      𝒢 ⊆ divSimplexSet (Fin 2) ∧
      𝒢.Nonempty ∧
      Convex ℝ 𝒢 ∧
      IsCompact 𝒢 ∧
      pData ∉ 𝒢 ∧
      -Real.log 4 < GameTheory.minimaxValue 𝒢 (vanillaDiscDomain (Fin 2))
        (vanillaGANPayoff pData) := by
  have hpData : divSimplexTargetFin2 ∈ divSimplexSet (Fin 2) := by
    rw [mem_divSimplexSet_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [divSimplexTargetFin2]
    · simp [Fin.sum_univ_two, divSimplexTargetFin2]; norm_num
  have hpData_pos : ∀ i : Fin 2, 0 < divSimplexTargetFin2 i := fun i ↦ by
    fin_cases i <;> norm_num [divSimplexTargetFin2]
  have h𝒢_sub : divSimplexHalfSetFin2 ⊆ divSimplexSet (Fin 2) := fun _ hp ↦ hp.1
  have h𝒢_ne : divSimplexHalfSetFin2.Nonempty := by
    refine ⟨![1 / 2, 1 / 2], mem_divSimplexSet_iff.mpr ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_two]; norm_num
    · norm_num
  have h𝒢_conv : Convex ℝ divSimplexHalfSetFin2 := by
    rintro p₁ ⟨hp₁, h₁⟩ p₂ ⟨hp₂, h₂⟩ a b ha hb hab
    refine ⟨(convex_divSimplexSet (Fin 2)) hp₁ hp₂ ha hb hab, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith
  have h𝒢_comp : IsCompact divSimplexHalfSetFin2 :=
    (isCompact_divSimplexSet (Fin 2)).inter_right
      (isClosed_le continuous_const (continuous_apply 0))
  have hp_not : divSimplexTargetFin2 ∉ divSimplexHalfSetFin2 := by
    rintro ⟨_, hle⟩; norm_num [divSimplexTargetFin2] at hle
  have hnr := lemma_vanilla_non_realizable hpData hpData_pos h𝒢_sub h𝒢_ne h𝒢_conv h𝒢_comp hp_not
  exact ⟨divSimplexTargetFin2, divSimplexHalfSetFin2, hpData, hpData_pos, h𝒢_sub, h𝒢_ne, h𝒢_conv,
    h𝒢_comp, hp_not, hnr.2.1⟩

end VanillaGANNonVacuity

end Papers.arxiv_2101_05248
