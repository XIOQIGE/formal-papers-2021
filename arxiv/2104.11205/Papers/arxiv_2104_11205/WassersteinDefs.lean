module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Efe A. Ok, Nik Weaver, "Lipschitz Bernoulli
   utility functions", arXiv:2104.11205, https://arxiv.org/abs/2104.11205, DOI:
   https://doi.org/10.1287/moor.2022.1270. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.ArensEells
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FiniteSupport
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 2.1 (Part I): $L^1$-Wasserstein Probability Space, Moments, and Mixtures

Formalizes the foundational objects of Section 2.1 of Ok & Weaver,
*Lipschitz Bernoulli utility functions* (`arXiv:2104.11205`):

1. Canonical carrier `TauCeti.WassersteinSpace 1 X` for $\Delta_1(X)$, Dirac embedding
   `diracDeltaOne`, and the $1$-Wasserstein distance `w1Dist`.
2. Proposition 2.1 (`altdelta1`): equivalence of finite $\int_{X\times X} d\,d(\mu\times\mu)$,
   finite $\int_X d(\cdot, e)\,d\mu$, and $\mu$-integrability of every Lipschitz function on $X$.
3. Characterization `forall_hasFiniteMoment_iff_boundedSpace`: $\Delta_1(X) = \Delta(X)$ iff $X$
   is bounded.
4. Convex mixtures `mix p q ht0 ht1` ($p \oplus_\lambda q = (1 - \lambda)p + \lambda q$) on
   $\Delta_1(X)$ and their algebraic/integration API.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2104_11205

/-! ### 1. Carrier $\Delta_1(X)$, Dirac laws, and $W_1$ distance -/

section BasicCarrier

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The underlying measure `((μ : ProbabilityMeasure X) : Measure X)` of
`μ : TauCeti.WassersteinSpace 1 X`. -/
abbrev deltaOneMeasure (μ : TauCeti.WassersteinSpace 1 X) : Measure X :=
  ((μ : ProbabilityMeasure X) : Measure X)

/-- The $1$-Wasserstein distance $W_1(p, q)$ on `TauCeti.WassersteinSpace 1 X`, defined via
`TauCeti.wassersteinEDist 1` without requiring completeness or standard-Borel assumptions. -/
def w1Dist (p q : TauCeti.WassersteinSpace 1 X) : ℝ :=
  (TauCeti.wassersteinEDist 1 (deltaOneMeasure p) (deltaOneMeasure q)).toReal

theorem w1Dist_def (p q : TauCeti.WassersteinSpace 1 X) :
    w1Dist p q = (TauCeti.wassersteinEDist 1 (deltaOneMeasure p) (deltaOneMeasure q)).toReal := by
  rw [w1Dist]

theorem w1Dist_nonneg (p q : TauCeti.WassersteinSpace 1 X) : 0 ≤ w1Dist p q := by
  rw [w1Dist_def]
  exact ENNReal.toReal_nonneg

@[simp]
theorem w1Dist_self [SecondCountableTopology X] [BorelSpace X]
    (p : TauCeti.WassersteinSpace 1 X) : w1Dist p p = 0 := by
  rw [w1Dist_def, TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist,
    ENNReal.toReal_zero]

theorem wassersteinEDist_ne_top_separable [SecondCountableTopology X] [BorelSpace X]
    (p q : TauCeti.WassersteinSpace 1 X) :
    TauCeti.wassersteinEDist 1 (deltaOneMeasure p) (deltaOneMeasure q) ≠ ∞ :=
  TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist p q

theorem ofReal_w1Dist [SecondCountableTopology X] [BorelSpace X]
    (p q : TauCeti.WassersteinSpace 1 X) :
    ENNReal.ofReal (w1Dist p q) =
      TauCeti.wassersteinEDist 1 (deltaOneMeasure p) (deltaOneMeasure q) := by
  rw [w1Dist_def]
  exact ENNReal.ofReal_toReal (wassersteinEDist_ne_top_separable p q)

theorem w1Dist_comm [SecondCountableTopology X] [BorelSpace X]
    (p q : TauCeti.WassersteinSpace 1 X) : w1Dist p q = w1Dist q p := by
  rw [w1Dist_def, w1Dist_def, TauCeti.wassersteinEDist_comm measurable_edist]

variable [OpensMeasurableSpace X]

/-- Every `μ : TauCeti.WassersteinSpace 1 X` integrates any `K`-Lipschitz real function. -/
theorem integrable_of_lipschitzWith (μ : TauCeti.WassersteinSpace 1 X) {K : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith K f) : Integrable f (deltaOneMeasure μ) :=
  μ.hasFiniteMoment.integrable_of_lipschitzWith hf

/-- Every `μ : TauCeti.WassersteinSpace 1 X` integrates `fun x ↦ dist x e`. -/
theorem integrable_dist (μ : TauCeti.WassersteinSpace 1 X) (e : X) :
    Integrable (fun x ↦ dist x e) (deltaOneMeasure μ) :=
  integrable_of_lipschitzWith μ (LipschitzWith.dist_left e)

/-- The Dirac law concentrated at `x : X` as an element of `TauCeti.WassersteinSpace 1 X`. -/
def diracDeltaOne (x : X) : TauCeti.WassersteinSpace 1 X :=
  TauCeti.WassersteinSpace.mk (diracProba x)
    (by simpa [diracProba] using TauCeti.hasFiniteMoment_dirac 1 x)

theorem diracDeltaOne_def (x : X) :
    diracDeltaOne x =
      TauCeti.WassersteinSpace.mk (diracProba x)
        (by simpa [diracProba] using TauCeti.hasFiniteMoment_dirac 1 x) := by
  rw [diracDeltaOne]

@[simp]
theorem coe_diracDeltaOne (x : X) :
    (diracDeltaOne x : ProbabilityMeasure X) = diracProba x := by
  rw [diracDeltaOne, TauCeti.WassersteinSpace.coe_mk]

@[simp]
theorem deltaOneMeasure_dirac (x : X) :
    deltaOneMeasure (diracDeltaOne x) = Measure.dirac x := by
  rw [deltaOneMeasure, coe_diracDeltaOne]
  rfl

theorem integral_diracDeltaOne (x : X) (f : X → ℝ) :
    ∫ y, f y ∂(deltaOneMeasure (diracDeltaOne x)) = f x := by
  rw [deltaOneMeasure_dirac, integral_dirac]

theorem diracDeltaOne_injective [MeasurableSingletonClass X] :
    Function.Injective (diracDeltaOne (X := X)) := fun x y h ↦ by
  have hm : Measure.dirac x = Measure.dirac y := by
    rw [← deltaOneMeasure_dirac x, ← deltaOneMeasure_dirac y, h]
  by_contra hne
  have h1 := congrArg (fun m : Measure X ↦ m {x}) hm
  simp [Ne.symm hne] at h1

end BasicCarrier

section IntegralW1Bounds

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

theorem abs_integral_sub_le_w1Dist
    (p q : TauCeti.WassersteinSpace 1 X) {f : X → ℝ} (hf : LipschitzWith 1 f) :
    |∫ x, f x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure q)| ≤ w1Dist p q := by
  have hp := integrable_of_lipschitzWith p hf
  have hq := integrable_of_lipschitzWith q hf
  have hpos := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf hp hq
  have hneg1 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf hq hp
  have hneg2 : ENNReal.ofReal (-(∫ x, f x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure q))) ≤
      TauCeti.wassersteinEDist 1 (deltaOneMeasure p) (deltaOneMeasure q) := by
    rw [show -(∫ x, f x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure q)) =
        ∫ x, f x ∂(deltaOneMeasure q) - ∫ x, f x ∂(deltaOneMeasure p) by ring,
      TauCeti.wassersteinEDist_comm measurable_edist]
    exact hneg1
  rw [← ofReal_w1Dist p q] at hpos hneg2
  rw [abs_le]
  constructor
  · have h := (ENNReal.ofReal_le_ofReal_iff (w1Dist_nonneg p q)).1 hneg2
    linarith
  · exact (ENNReal.ofReal_le_ofReal_iff (w1Dist_nonneg p q)).1 hpos

theorem abs_integral_sub_le_mul_w1Dist
    (p q : TauCeti.WassersteinSpace 1 X) {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f) :
    |∫ x, f x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure q)| ≤ (K : ℝ) * w1Dist p q := by
  by_cases hK : K = 0
  · subst hK
    have hconst : ∀ x y, f x = f y := fun x y ↦ by
      have := hf.dist_le_mul x y
      simp only [NNReal.coe_zero, zero_mul, dist_le_zero] at this
      exact this
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (deltaOneMeasure p)
    have hfeq : f = fun _ ↦ f x₀ := funext fun x ↦ hconst x x₀
    rw [hfeq, integral_const, integral_const, probReal_univ, probReal_univ, one_smul, sub_self,
      abs_zero, NNReal.coe_zero, zero_mul]
  · have hKpos : (0 : ℝ) < K := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hK)
    let g : X → ℝ := fun x ↦ (K : ℝ)⁻¹ * f x
    have hg : LipschitzWith 1 g := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hKpos)]
      simpa [Real.dist_eq] using
        (mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (inv_pos.2 hKpos).le).trans_eq (by
          rw [← mul_assoc, inv_mul_cancel₀ hKpos.ne', one_mul])
    have hbound := abs_integral_sub_le_w1Dist p q hg
    have hint (r : TauCeti.WassersteinSpace 1 X) :
        ∫ x, g x ∂(deltaOneMeasure r) = (K : ℝ)⁻¹ * ∫ x, f x ∂(deltaOneMeasure r) :=
      integral_const_mul (K : ℝ)⁻¹ f
    rw [hint p, hint q, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hKpos),
      inv_mul_le_iff₀ hKpos] at hbound
    exact hbound

end IntegralW1Bounds

/-! ### 2. Proposition 2.1 (`altdelta1`) and $\Delta_1(X) = \Delta(X)$ -/

section Prop2_1

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

private theorem hasFiniteMoment_of_integrable_dist {μ : Measure X}
    {e : X} (h : Integrable (fun x ↦ dist x e) μ) : TauCeti.HasFiniteMoment 1 μ := by
  refine TauCeti.hasFiniteMoment_def.2 ⟨e, ?_⟩
  rw [← memLp_dist_iff_memLp_edist]
  exact memLp_one_iff_integrable.2 h

variable [OpensMeasurableSpace X]

/-- For a finite Borel measure `μ` on a nonempty metric space `X`, `d(·, e)` is `μ`-integrable
for every `e ∈ X` if and only if every Lipschitz real function on `X` is `μ`-integrable. -/
theorem integrable_dist_iff_forall_lipschitz_integrable {μ : Measure X} [IsFiniteMeasure μ]
    [Nonempty X] :
    (∀ e : X, Integrable (fun x ↦ dist x e) μ) ↔
      ∀ {K : ℝ≥0} (f : X → ℝ), LipschitzWith K f → Integrable f μ := by
  refine ⟨fun h K f hf ↦ (hasFiniteMoment_of_integrable_dist
    (h (Classical.arbitrary X))).integrable_of_lipschitzWith hf,
    fun h e ↦ h (fun x ↦ dist x e) (LipschitzWith.dist_left e)⟩

/-- Basepoint independence of distance integrability: for a finite Borel measure `μ` on a metric
space `X`, `d(·, e₀)` is integrable iff `d(·, e)` is integrable for every `e`. -/
theorem integrable_dist_iff_forall {μ : Measure X} [IsFiniteMeasure μ] (e₀ : X) :
    Integrable (fun x ↦ dist x e₀) μ ↔ ∀ e : X, Integrable (fun x ↦ dist x e) μ := by
  refine ⟨fun h e ↦ (hasFiniteMoment_of_integrable_dist h).integrable_of_lipschitzWith
    (LipschitzWith.dist_left e), fun h ↦ h e₀⟩

/-- For a finite Borel measure `μ` on a separable metric space `X`, `dist` is integrable against
`μ × μ` iff `dist · e` is `μ`-integrable. -/
theorem prop2_1_prod_iff_dist [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] (e : X) :
    Integrable (fun z : X × X ↦ dist z.1 z.2) (μ.prod μ) ↔
      Integrable (fun x ↦ dist x e) μ := by
  have hd : Measurable fun z : X × X ↦ dist z.1 z.2 := measurable_dist
  constructor
  · intro hprod
    rcases eq_or_ne μ 0 with rfl | hne0
    · simp
    · have : NeZero μ := ⟨hne0⟩
      have hae : ∀ᵐ x ∂μ, Integrable (fun y ↦ dist x y) μ := hprod.prod_right_ae
      obtain ⟨y₀, hy₀⟩ := hae.exists
      have hy₀' : Integrable (fun x ↦ dist x y₀) μ := by
        simpa [dist_comm] using hy₀
      exact (hasFiniteMoment_of_integrable_dist hy₀').integrable_of_lipschitzWith
        (LipschitzWith.dist_left e)
  · intro he
    have htri : ∀ z : X × X, ‖dist z.1 z.2‖ ≤ dist z.1 e + dist z.2 e := fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      simpa [dist_comm e z.2] using dist_triangle z.1 e z.2
    have hsum : Integrable (fun z : X × X ↦ dist z.1 e + dist z.2 e) (μ.prod μ) :=
      (he.comp_fst μ).add (he.comp_snd μ)
    exact hsum.mono' hd.aestronglyMeasurable (.of_forall htri)

/-- Dichotomy for a finite Borel measure `μ` on a nonempty separable metric space `X`: either
`dist` is `μ × μ`-integrable and `dist · e` is `μ`-integrable for all `e`, or neither holds. -/
theorem prop2_1_equiv [SecondCountableTopology X] [Nonempty X]
    {μ : Measure X} [IsFiniteMeasure μ] :
    (Integrable (fun z : X × X ↦ dist z.1 z.2) (μ.prod μ) ∧
      (∀ e : X, Integrable (fun x ↦ dist x e) μ)) ∨
    (¬ Integrable (fun z : X × X ↦ dist z.1 z.2) (μ.prod μ) ∧
      ¬ ∀ e : X, Integrable (fun x ↦ dist x e) μ) := by
  by_cases h : ∀ e : X, Integrable (fun x ↦ dist x e) μ
  · exact Or.inl ⟨(prop2_1_prod_iff_dist (Classical.arbitrary X)).2 (h _), h⟩
  · exact Or.inr ⟨fun hprod ↦ h fun e ↦ (prop2_1_prod_iff_dist e).1 hprod, h⟩

/-- Every Borel probability measure on `X` has finite first moment (`Δ₁(X) = Δ(X)`) if and only
if `X` is a bounded metric space. -/
theorem forall_hasFiniteMoment_iff_boundedSpace :
    (∀ μ : ProbabilityMeasure X, TauCeti.HasFiniteMoment 1 (μ : Measure X)) ↔
      Bornology.IsBounded (Set.univ : Set X) := by
  constructor
  · intro h_all
    by_contra h_unbdd
    obtain ⟨e⟩ : Nonempty X := by
      by_contra h_emp
      have : IsEmpty X := not_nonempty_iff.1 h_emp
      exact h_unbdd (by simp [Set.eq_empty_of_isEmpty Set.univ])
    have h_seq : ∀ n : ℕ, ∃ x : X, (2 : ℝ) ^ n ≤ dist x e := fun n ↦ by
      by_contra h_le
      push Not at h_le
      exact h_unbdd (Metric.isBounded_iff_subset_closedBall e |>.2 ⟨2 ^ n, fun x _ ↦
        Metric.mem_closedBall.2 (h_le x).le⟩)
    choose x hx using h_seq
    let w : ℕ → ℝ≥0∞ := fun n ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1)
    let ν : Measure X := Measure.sum fun n : ℕ ↦ w n • Measure.dirac (x n)
    have hw_sum : ∑' n : ℕ, w n = 1 := by
      have hgeom := ENNReal.tsum_geometric (2⁻¹ : ℝ≥0∞)
      have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
        calc (1 : ℝ≥0∞) - 2⁻¹ = (2⁻¹ + 2⁻¹) - 2⁻¹ := by rw [ENNReal.inv_two_add_inv_two]
          _ = 2⁻¹ := ENNReal.add_sub_cancel_right (by norm_num)
      rw [hsub, inv_inv] at hgeom
      calc ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1)
          = ∑' n : ℕ, 2⁻¹ * (2⁻¹ : ℝ≥0∞) ^ n := tsum_congr fun n ↦ by rw [pow_succ']
        _ = 2⁻¹ * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := ENNReal.tsum_mul_left
        _ = 2⁻¹ * 2 := by rw [hgeom]
        _ = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
    have hprob : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simp [hw_sum]
    have hmom : TauCeti.HasFiniteMoment 1 ν := h_all ⟨ν, hprob⟩
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top
      e ν] at hmom
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hmom
    rw [lintegral_sum_measure] at hmom
    have hterm (n : ℕ) :
        2⁻¹ ≤ ∫⁻ y, edist e y ∂(w n • Measure.dirac (x n)) := by
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, edist_comm, edist_dist]
      have h2n : (2 : ℝ≥0∞) ^ n ≤ ENNReal.ofReal (dist (x n) e) := by
        simpa [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)] using ENNReal.ofReal_le_ofReal (hx n)
      calc (2⁻¹ : ℝ≥0∞) = 2⁻¹ * 1 := (mul_one _).symm
        _ = 2⁻¹ * ((2⁻¹ : ℝ≥0∞) * 2) ^ n := by
            rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
        _ = 2⁻¹ * ((2⁻¹ : ℝ≥0∞) ^ n * (2 : ℝ≥0∞) ^ n) := by rw [mul_pow]
        _ = (2⁻¹ : ℝ≥0∞) ^ (n + 1) * (2 : ℝ≥0∞) ^ n := by rw [pow_succ', mul_assoc]
        _ ≤ w n * ENNReal.ofReal (dist (x n) e) := by gcongr
    have h_inf : (∑' n : ℕ, ∫⁻ y, edist e y ∂(w n • Measure.dirac (x n))) = ∞ :=
      eq_top_iff.2 <|
        (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (by norm_num : (2⁻¹ : ℝ≥0∞) ≠ 0)) ▸
          tsum_le_tsum hterm
    exact hmom h_inf
  · intro h_bdd μ
    rcases isEmpty_or_nonempty X with h_emp | _
    · exact False.elim ((nonempty_of_isProbabilityMeasure (μ : Measure X)).elim isEmptyElim)
    · have : BoundedSpace X := ⟨h_bdd⟩
      exact TauCeti.hasFiniteMoment_of_boundedSpace (μ : Measure X)

end Prop2_1

/-! ### 3. Convex mixtures `p ⊕_λ q` on $\Delta_1(X)$ -/

section Mixtures

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

private theorem hasFiniteMoment_convexComb [OpensMeasurableSpace X]
    (p q : TauCeti.WassersteinSpace 1 X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    TauCeti.HasFiniteMoment 1
      (((p : ProbabilityMeasure X).convexComb
        (a := ENNReal.ofReal (1 - t)) (b := ENNReal.ofReal t)
        (by rw [← ENNReal.ofReal_add (sub_nonneg.2 ht1) ht0, sub_add_cancel, ENNReal.ofReal_one])
        (q : ProbabilityMeasure X) : ProbabilityMeasure X) : Measure X) := by
  rw [ProbabilityMeasure.toMeasure_convexComb]
  have : IsFiniteMeasure (ENNReal.ofReal t • ((q : ProbabilityMeasure X) : Measure X)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  exact (p.hasFiniteMoment.smul_measure ENNReal.ofReal_ne_top).add_measure
    (q.hasFiniteMoment.smul_measure ENNReal.ofReal_ne_top)

variable [OpensMeasurableSpace X]

/-- Convex mixture $p \oplus_\lambda q = (1 - \lambda)p + \lambda q$ on
`TauCeti.WassersteinSpace 1 X` for $\lambda \in [0, 1]$. -/
def mix (p q : TauCeti.WassersteinSpace 1 X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    TauCeti.WassersteinSpace 1 X :=
  TauCeti.WassersteinSpace.mk
    ((p : ProbabilityMeasure X).convexComb
      (a := ENNReal.ofReal (1 - t)) (b := ENNReal.ofReal t)
      (by rw [← ENNReal.ofReal_add (sub_nonneg.2 ht1) ht0, sub_add_cancel, ENNReal.ofReal_one])
      (q : ProbabilityMeasure X))
    (hasFiniteMoment_convexComb p q ht0 ht1)

theorem mix_eq_mix_of_params (p q : TauCeti.WassersteinSpace 1 X) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hab : a = b) :
    mix p q ha0 ha1 = mix p q hb0 hb1 := by
  subst hab
  rfl

@[simp]
theorem coe_mix (p q : TauCeti.WassersteinSpace 1 X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (mix p q ht0 ht1 : ProbabilityMeasure X) =
      (p : ProbabilityMeasure X).convexComb
        (a := ENNReal.ofReal (1 - t)) (b := ENNReal.ofReal t)
        (by rw [← ENNReal.ofReal_add (sub_nonneg.2 ht1) ht0, sub_add_cancel, ENNReal.ofReal_one])
        (q : ProbabilityMeasure X) := by
  rw [mix, TauCeti.WassersteinSpace.coe_mk]

@[simp]
theorem deltaOneMeasure_mix (p q : TauCeti.WassersteinSpace 1 X) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    deltaOneMeasure (mix p q ht0 ht1) =
      ENNReal.ofReal (1 - t) • deltaOneMeasure p + ENNReal.ofReal t • deltaOneMeasure q := by
  rw [deltaOneMeasure, coe_mix, ProbabilityMeasure.toMeasure_convexComb]

theorem mix_def (p q : TauCeti.WassersteinSpace 1 X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    deltaOneMeasure (mix p q ht0 ht1) =
      ENNReal.ofReal (1 - t) • deltaOneMeasure p + ENNReal.ofReal t • deltaOneMeasure q :=
  deltaOneMeasure_mix p q ht0 ht1

@[simp]
theorem mix_zero (p q : TauCeti.WassersteinSpace 1 X) :
    mix p q le_rfl zero_le_one = p := by
  ext : 1
  apply ProbabilityMeasure.toMeasure_injective
  change deltaOneMeasure (mix p q le_rfl zero_le_one) = deltaOneMeasure p
  simp [deltaOneMeasure_mix]

@[simp]
theorem mix_one (p q : TauCeti.WassersteinSpace 1 X) :
    mix p q zero_le_one le_rfl = q := by
  ext : 1
  apply ProbabilityMeasure.toMeasure_injective
  change deltaOneMeasure (mix p q zero_le_one le_rfl) = deltaOneMeasure q
  simp [deltaOneMeasure_mix]

@[simp]
theorem mix_self (p : TauCeti.WassersteinSpace 1 X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    mix p p ht0 ht1 = p := by
  ext : 1
  rw [coe_mix]
  exact ProbabilityMeasure.convexComb_self _ _

theorem mix_comm (p q : TauCeti.WassersteinSpace 1 X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    mix p q ht0 ht1 = mix q p (sub_nonneg.2 ht1) (sub_le_self 1 ht0) := by
  ext : 1
  apply ProbabilityMeasure.toMeasure_injective
  change deltaOneMeasure (mix p q ht0 ht1) =
    deltaOneMeasure (mix q p (sub_nonneg.2 ht1) (sub_le_self 1 ht0))
  simp [deltaOneMeasure_mix, add_comm]

theorem integral_mix (p q : TauCeti.WassersteinSpace 1 X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {f : X → ℝ} (hfp : Integrable f (deltaOneMeasure p))
    (hfq : Integrable f (deltaOneMeasure q)) :
    ∫ x, f x ∂(deltaOneMeasure (mix p q ht0 ht1)) =
      (1 - t) * ∫ x, f x ∂(deltaOneMeasure p) + t * ∫ x, f x ∂(deltaOneMeasure q) := by
  rw [deltaOneMeasure_mix,
    integral_add_measure (hfp.smul_measure ENNReal.ofReal_ne_top)
      (hfq.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.2 ht1), ENNReal.toReal_ofReal ht0]
  simp only [smul_eq_mul]

/-- Associativity identity for probability mixtures:
`(p ⊕_λ r) ⊕_α s = p ⊕_β (r ⊕_{α/β} s)` when `β = α + (1 - α) * λ > 0`. -/
theorem mix_mix_right_assoc (p r s : TauCeti.WassersteinSpace 1 X) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hβ_pos : 0 < b + (1 - b) * a) :
    mix (mix p r ha0 ha1) s hb0 hb1 =
      mix p (mix r s (div_nonneg hb0 hβ_pos.le)
        (div_le_one_of_le₀ (by nlinarith) hβ_pos.le))
        hβ_pos.le (by nlinarith) := by
  ext : 1
  apply ProbabilityMeasure.toMeasure_injective
  set β : ℝ := b + (1 - b) * a
  have hβ0 : 0 ≤ β := hβ_pos.le
  have hβ1 : β ≤ 1 := by dsimp [β]; nlinarith
  have hd0 : 0 ≤ b / β := div_nonneg hb0 hβ0
  have hd1 : b / β ≤ 1 := div_le_one_of_le₀ (by dsimp [β]; nlinarith) hβ0
  change deltaOneMeasure (mix (mix p r ha0 ha1) s hb0 hb1) =
    deltaOneMeasure (mix p (mix r s hd0 hd1) hβ0 hβ1)
  simp only [deltaOneMeasure_mix, smul_add, smul_smul,
    ← ENNReal.ofReal_mul (sub_nonneg.2 hb1), ← ENNReal.ofReal_mul hβ0]
  have h1 : (1 - b) * (1 - a) = 1 - β := by dsimp [β]; ring
  have h2 : (1 - b) * a = β * (1 - b / β) := by
    dsimp [β] at hβ_pos ⊢
    field_simp [hβ_pos.ne']
    ring
  have h3 : b = β * (b / β) := by
    field_simp [hβ_pos.ne']
  rw [← h1, ← h2, ← h3, add_assoc]

/-- Cancellation identity for iterated mixtures:
`(p ⊕_α r) ⊕_β p = p ⊕_{α/(2 - α)} r` for `β = (1 - α) / (2 - α)` and `α ∈ [0, 1)`. -/
theorem mix_mix_left_half (p r : TauCeti.WassersteinSpace 1 X) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) :
    have h2a : 0 < 2 - a := by linarith
    have hb0 : 0 ≤ (1 - a) / (2 - a) := div_nonneg (sub_nonneg.2 ha1.le) h2a.le
    have hb1 : (1 - a) / (2 - a) ≤ 1 := div_le_one_of_le₀ (by linarith) h2a.le
    have hc0 : 0 ≤ a / (2 - a) := div_nonneg ha0 h2a.le
    have hc1 : a / (2 - a) ≤ 1 := div_le_one_of_le₀ (by linarith) h2a.le
    mix (mix p r ha0 ha1.le) p hb0 hb1 = mix p r hc0 hc1 := by
  intro h2a hb0 hb1 hc0 hc1
  ext : 1
  apply ProbabilityMeasure.toMeasure_injective
  change deltaOneMeasure (mix (mix p r ha0 ha1.le) p hb0 hb1) =
    deltaOneMeasure (mix p r hc0 hc1)
  simp only [deltaOneMeasure_mix, smul_add, smul_smul, ← ENNReal.ofReal_mul (sub_nonneg.2 hb1)]
  rw [add_right_comm, ← add_smul,
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 ha1.le)) hb0]
  have hp : (1 - (1 - a) / (2 - a)) * (1 - a) + (1 - a) / (2 - a) = 1 - a / (2 - a) := by
    field_simp [h2a.ne']
    ring
  have hr : (1 - (1 - a) / (2 - a)) * a = a / (2 - a) := by
    field_simp [h2a.ne']
    ring
  rw [hp, hr]

/-- Symmetric cross-mixture identity: `(q ⊕_α r) ⊕_β p = (p ⊕_α r) ⊕_β q` when
`β = (1 - α) / (2 - α)` and `α ∈ [0, 1)`. -/
theorem mix_mix_cross_eq (p q r : TauCeti.WassersteinSpace 1 X) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) :
    have h2a : 0 < 2 - a := by linarith
    have hb0 : 0 ≤ (1 - a) / (2 - a) := div_nonneg (sub_nonneg.2 ha1.le) h2a.le
    have hb1 : (1 - a) / (2 - a) ≤ 1 := div_le_one_of_le₀ (by linarith) h2a.le
    mix (mix q r ha0 ha1.le) p hb0 hb1 = mix (mix p r ha0 ha1.le) q hb0 hb1 := by
  intro h2a hb0 hb1
  ext : 1
  apply ProbabilityMeasure.toMeasure_injective
  change deltaOneMeasure (mix (mix q r ha0 ha1.le) p hb0 hb1) =
    deltaOneMeasure (mix (mix p r ha0 ha1.le) q hb0 hb1)
  simp only [deltaOneMeasure_mix, smul_add, smul_smul, ← ENNReal.ofReal_mul (sub_nonneg.2 hb1)]
  have hq : (1 - (1 - a) / (2 - a)) * (1 - a) = (1 - a) / (2 - a) := by
    field_simp [h2a.ne']
    ring
  rw [hq, add_right_comm]
  abel

end Mixtures

attribute [nolint defsWithUnderscore] deltaOneMeasure diracDeltaOne mix w1Dist

end Papers.arxiv_2104_11205
