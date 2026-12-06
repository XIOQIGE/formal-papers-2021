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

public import Papers.arxiv_2104_11205.AnscombeAumann
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Section 7.2: Local Probabilistic Sophistication and Single-Prior Multi-Utility

Formalizes Section 7.2 (`main.tex:1659-1768`) of Ok & Weaver,
*Lipschitz Bernoulli utility functions* (`arXiv:2104.11205`) under standard Lean axioms:

1. Act reduction `mixPMF`, constant-act reduction `actReduce`, `IsProbSophisticated`,
   `IsLocallyProbSophisticated`, `IsNontrivialPreorder`, and `IsSinglePriorMultiUtility`.
2. `isProbSophisticated_of_isSinglePriorMultiUtility`.
3. Theorem 7.2 (`single_prior_expected_multi_utility_iff`).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open OptimalTransport (LipZero)
open TauCeti (WassersteinSpace)
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2104_11205

/-! ### 1. Act reduction `f^α` and sophistication definitions (`main.tex:1659-1698`) -/

section MixPMF

variable {Ω X : Type*} [Fintype Ω] [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

omit [OpensMeasurableSpace X] in
private theorem isProbabilityMeasure_sum_pmf (α : PMF Ω) (f : Act Ω X) :
    IsProbabilityMeasure (∑ ω : Ω, α ω • deltaOneMeasure (f ω)) := by
  refine ⟨?_⟩
  rw [sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact (tsum_eq_sum (s := Finset.univ) fun ω h ↦ absurd (Finset.mem_univ ω) h).symm.trans
    α.tsum_coe

omit [OpensMeasurableSpace X] in
private def mixPMFProb (α : PMF Ω) (f : Act Ω X) : ProbabilityMeasure X :=
  ⟨∑ ω : Ω, α ω • deltaOneMeasure (f ω), isProbabilityMeasure_sum_pmf α f⟩

private theorem hasFiniteMoment_sum_pmf (α : PMF Ω) (f : Act Ω X) :
    TauCeti.HasFiniteMoment 1 ((mixPMFProb α f : ProbabilityMeasure X) : Measure X) := by
  obtain ⟨ω₀, -⟩ := α.support_nonempty
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (deltaOneMeasure (f ω₀))
  refine TauCeti.hasFiniteMoment_def.2 ⟨x₀, ?_⟩
  rw [← memLp_dist_iff_memLp_edist]
  refine memLp_one_iff_integrable.2 (integrable_finsetSum_measure.2 fun ω _ ↦ ?_)
  exact (integrable_dist (f ω) x₀).smul_measure (α.apply_ne_top ω)

/-- Reduction of an Anscombe–Aumann act `f` under a subjective prior `α : PMF Ω`: the lottery
`∑ ω : Ω, α(ω) f(ω)` in `TauCeti.WassersteinSpace 1 X`. -/
def mixPMF (α : PMF Ω) (f : Act Ω X) : TauCeti.WassersteinSpace 1 X :=
  TauCeti.WassersteinSpace.mk (mixPMFProb α f) (hasFiniteMoment_sum_pmf α f)

theorem mixPMF_def (α : PMF Ω) (f : Act Ω X) :
    deltaOneMeasure (mixPMF α f) = ∑ ω : Ω, α ω • deltaOneMeasure (f ω) := by
  change (((mixPMF α f : TauCeti.WassersteinSpace 1 X) : ProbabilityMeasure X) : Measure X) = _
  rw [mixPMF, TauCeti.WassersteinSpace.coe_mk]
  rfl

@[simp]
theorem deltaOneMeasure_mixPMF (α : PMF Ω) (f : Act Ω X) :
    deltaOneMeasure (mixPMF α f) = ∑ ω : Ω, α ω • deltaOneMeasure (f ω) :=
  mixPMF_def α f

theorem integral_mixPMF_of_integrable (α : PMF Ω) (f : Act Ω X) {u : X → ℝ}
    (hu : ∀ ω : Ω, Integrable u (deltaOneMeasure (f ω))) :
    ∫ x, u x ∂(deltaOneMeasure (mixPMF α f)) =
      ∑ ω : Ω, (α ω).toReal * ∫ x, u x ∂(deltaOneMeasure (f ω)) := by
  rw [deltaOneMeasure_mixPMF,
    integral_finsetSum_measure fun ω _ ↦ (hu ω).smul_measure (α.apply_ne_top ω)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul]

theorem integral_mixPMF_of_lipschitzWith (α : PMF Ω) (f : Act Ω X) {K : ℝ≥0} {u : X → ℝ}
    (hu : LipschitzWith K u) :
    ∫ x, u x ∂(deltaOneMeasure (mixPMF α f)) =
      ∑ ω : Ω, (α ω).toReal * ∫ x, u x ∂(deltaOneMeasure (f ω)) :=
  integral_mixPMF_of_integrable α f fun ω ↦ integrable_of_lipschitzWith (f ω) hu

/-- Constant act `f^α` obtained by reducing `f` via `α : PMF Ω`. -/
def actReduce (α : PMF Ω) (f : Act Ω X) : Act Ω X := fun _ ↦ mixPMF α f

theorem actReduce_def (α : PMF Ω) (f : Act Ω X) :
    actReduce α f = fun _ ↦ mixPMF α f := by
  ext1 ν
  rw [actReduce]

@[simp]
theorem actReduce_apply (α : PMF Ω) (f : Act Ω X) (ν : Ω) :
    actReduce α f ν = mixPMF α f := by rw [actReduce]

end MixPMF

section SophisticationDefs

/-- Probabilistic sophistication of a preorder `r` on `Act Ω X`: there exists a single `α : PMF Ω`
such that `f ~ f^α` for every act `f`. -/
def IsProbSophisticated {Ω X : Type*} [Fintype Ω] [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (r : Act Ω X → Act Ω X → Prop) : Prop :=
  ∃ α : PMF Ω, ∀ f : Act Ω X, EquivPart r f (actReduce α f)

theorem isProbSophisticated_def {Ω X : Type*} [Fintype Ω] [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (r : Act Ω X → Act Ω X → Prop) :
    IsProbSophisticated r = (∃ α : PMF Ω, ∀ f : Act Ω X, EquivPart r f (actReduce α f)) := by
  rw [IsProbSophisticated]

@[simp]
theorem isProbSophisticated_iff {Ω X : Type*} [Fintype Ω] [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (r : Act Ω X → Act Ω X → Prop) :
    IsProbSophisticated r ↔ ∃ α : PMF Ω, ∀ f : Act Ω X, EquivPart r f (actReduce α f) := by
  rw [IsProbSophisticated]

/-- Local probabilistic sophistication (the reduction axiom) of `r` on `Act Ω X`: for each act
`f`, there exists `α : PMF Ω` with `f ~ f^α`. -/
def IsLocallyProbSophisticated {Ω X : Type*} [Fintype Ω] [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (r : Act Ω X → Act Ω X → Prop) : Prop :=
  ∀ f : Act Ω X, ∃ α : PMF Ω, EquivPart r f (actReduce α f)

theorem isLocallyProbSophisticated_def {Ω X : Type*} [Fintype Ω] [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (r : Act Ω X → Act Ω X → Prop) :
    IsLocallyProbSophisticated r =
      (∀ f : Act Ω X, ∃ α : PMF Ω, EquivPart r f (actReduce α f)) := by
  rw [IsLocallyProbSophisticated]

@[simp]
theorem isLocallyProbSophisticated_iff {Ω X : Type*} [Fintype Ω] [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (r : Act Ω X → Act Ω X → Prop) :
    IsLocallyProbSophisticated r ↔ ∀ f : Act Ω X, ∃ α : PMF Ω, EquivPart r f (actReduce α f) := by
  rw [IsLocallyProbSophisticated]

theorem IsProbSophisticated.isLocallyProbSophisticated {Ω X : Type*} [Fintype Ω] [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {r : Act Ω X → Act Ω X → Prop}
    (h : IsProbSophisticated r) : IsLocallyProbSophisticated r :=
  let ⟨α, hα⟩ := h; fun f ↦ ⟨α, hα f⟩

/-- Nontriviality of a binary relation `r` on `α`: not all pairs are related. -/
def IsNontrivialPreorder {α : Type*} (r : α → α → Prop) : Prop := ∃ x y : α, ¬ r x y

theorem isNontrivialPreorder_def {α : Type*} (r : α → α → Prop) :
    IsNontrivialPreorder r = (∃ x y : α, ¬ r x y) := by rw [IsNontrivialPreorder]

@[simp]
theorem isNontrivialPreorder_iff {α : Type*} (r : α → α → Prop) :
    IsNontrivialPreorder r ↔ ∃ x y : α, ¬ r x y := by rw [IsNontrivialPreorder]

/-- Single-prior expected Lipschitz multi-utility representation with prior `μ : PMF Ω` and
state-independent `LipZero X e` utility set `𝒰`. -/
def IsSinglePriorMultiUtility {Ω X : Type*} [Fintype Ω] [MetricSpace X] [MeasurableSpace X]
    {e : X} (r : Act Ω X → Act Ω X → Prop) (μ : PMF Ω)
    (𝒰 : Set (OptimalTransport.LipZero X e)) : Prop :=
  ∀ f g : Act Ω X, r f g ↔
    ∀ u ∈ 𝒰, ∑ ω : Ω, (μ ω).toReal * ∫ x, u x ∂(deltaOneMeasure (f ω)) ≥
      ∑ ω : Ω, (μ ω).toReal * ∫ x, u x ∂(deltaOneMeasure (g ω))

theorem isSinglePriorMultiUtility_def {Ω X : Type*} [Fintype Ω] [MetricSpace X]
    [MeasurableSpace X] {e : X} (r : Act Ω X → Act Ω X → Prop) (μ : PMF Ω)
    (𝒰 : Set (OptimalTransport.LipZero X e)) :
    IsSinglePriorMultiUtility r μ 𝒰 =
      (∀ f g : Act Ω X, r f g ↔
        ∀ u ∈ 𝒰, ∑ ω : Ω, (μ ω).toReal * ∫ x, u x ∂(deltaOneMeasure (f ω)) ≥
          ∑ ω : Ω, (μ ω).toReal * ∫ x, u x ∂(deltaOneMeasure (g ω))) := by
  rw [IsSinglePriorMultiUtility]

@[simp]
theorem isSinglePriorMultiUtility_iff {Ω X : Type*} [Fintype Ω] [MetricSpace X]
    [MeasurableSpace X] {e : X} (r : Act Ω X → Act Ω X → Prop) (μ : PMF Ω)
    (𝒰 : Set (OptimalTransport.LipZero X e)) :
    IsSinglePriorMultiUtility r μ 𝒰 ↔
      ∀ f g : Act Ω X, r f g ↔
        ∀ u ∈ 𝒰, ∑ ω : Ω, (μ ω).toReal * ∫ x, u x ∂(deltaOneMeasure (f ω)) ≥
          ∑ ω : Ω, (μ ω).toReal * ∫ x, u x ∂(deltaOneMeasure (g ω)) := by
  rw [IsSinglePriorMultiUtility]

end SophisticationDefs

/-! ### 2. Theorem 7.2 (`main.tex:1688-1768`) -/

section Theorem7_2

private theorem sum_toReal_pmf {Ω : Type*} [Fintype Ω] (μ : PMF Ω) :
    ∑ ω : Ω, (μ ω).toReal = 1 := by
  have hsum : ∑ ω : Ω, μ ω = 1 :=
    (tsum_eq_sum (s := Finset.univ) fun ω h ↦ absurd (Finset.mem_univ ω) h).symm.trans μ.tsum_coe
  rw [← ENNReal.toReal_sum fun ω _ ↦ μ.apply_ne_top ω, hsum, ENNReal.toReal_one]

/-- Any preorder admitting a single-prior expected multi-utility representation is
probabilistically sophisticated. -/
theorem isProbSophisticated_of_isSinglePriorMultiUtility {Ω X : Type*} [Fintype Ω]
    [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {e : X}
    {r : Act Ω X → Act Ω X → Prop} {μ : PMF Ω} {𝒰 : Set (OptimalTransport.LipZero X e)}
    (h : IsSinglePriorMultiUtility r μ 𝒰) : IsProbSophisticated r := by
  refine ⟨μ, fun f ↦ ?_⟩
  have heval (u : OptimalTransport.LipZero X e) :
      ∑ ν : Ω, (μ ν).toReal * ∫ x, u x ∂(deltaOneMeasure (actReduce μ f ν)) =
        ∑ ω : Ω, (μ ω).toReal * ∫ x, u x ∂(deltaOneMeasure (f ω)) := by
    simp_rw [actReduce_apply]
    rw [← Finset.sum_mul, sum_toReal_pmf, one_mul]
    exact integral_mixPMF_of_lipschitzWith μ f u.lipschitzWith_lipschitzConst
  rw [equivPart_apply, (isSinglePriorMultiUtility_iff r μ 𝒰).1 h f (actReduce μ f),
    (isSinglePriorMultiUtility_iff r μ 𝒰).1 h (actReduce μ f) f]
  exact ⟨fun u _ ↦ (heval u).le, fun u _ ↦ (heval u).ge⟩

private theorem nonempty_of_isNontrivialPreorder {Ω X : Type*} [MetricSpace X]
    [MeasurableSpace X] {r : Act Ω X → Act Ω X → Prop}
    (hpre : IsPreorder (Act Ω X) r) (hnt : IsNontrivialPreorder r) : Nonempty Ω := by
  by_contra hEmp
  have : IsEmpty Ω := not_nonempty_iff.1 hEmp
  obtain ⟨f, g, hn⟩ := hnt
  exact hn ((Subsingleton.elim f g).symm ▸ hpre.refl f)

private theorem exists_kr_pos_neg_of_not_nonneg_smul {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {e : X}
    {u v : OptimalTransport.LipZero X e} (hu : u ≠ 0)
    (hn : ¬ ∃ a : ℝ, 0 ≤ a ∧ v = a • u) :
    ∃ μ : KRSpace X, 0 < krIntegral μ u ∧ krIntegral μ v < 0 := by
  have hx₁ : ∃ x₁ : X, u x₁ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hu (DFunLike.ext u 0 h0)
  obtain ⟨x₁, hx₁⟩ := hx₁
  let μ₁ : KRSpace X := (u x₁)⁻¹ • pDiffKR (diracDeltaOne x₁) (diracDeltaOne e)
  have hμ₁_u : krIntegral μ₁ u = 1 := by
    dsimp [μ₁]
    rw [krIntegral_smul_lipZero, krIntegral_pDiffKR_lipZero, integral_diracDeltaOne,
      integral_diracDeltaOne, OptimalTransport.LipZero.apply_basepoint, sub_zero,
      inv_mul_cancel₀ hx₁]
  set y₁ : ℝ := krIntegral μ₁ v
  by_cases hv_eq : v = y₁ • u
  · have hy₁_neg : y₁ < 0 := by
      by_contra h0
      exact hn ⟨y₁, not_lt.1 h0, hv_eq⟩
    exact ⟨μ₁, by linarith, by simpa [y₁] using hy₁_neg⟩
  · let w : OptimalTransport.LipZero X e := v - y₁ • u
    have hw_ne : w ≠ 0 := sub_ne_zero.2 hv_eq
    have hx₂ : ∃ x₂ : X, w x₂ ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hw_ne (DFunLike.ext w 0 h0)
    obtain ⟨x₂, hx₂⟩ := hx₂
    let μ₂ : KRSpace X := (w x₂)⁻¹ • pDiffKR (diracDeltaOne x₂) (diracDeltaOne e)
    have hμ₂_w : krIntegral μ₂ w = 1 := by
      dsimp [μ₂]
      rw [krIntegral_smul_lipZero, krIntegral_pDiffKR_lipZero, integral_diracDeltaOne,
        integral_diracDeltaOne, OptimalTransport.LipZero.apply_basepoint, sub_zero,
        inv_mul_cancel₀ hx₂]
    let c₂ : ℝ := krIntegral μ₂ u
    let μ₃ : KRSpace X := μ₂ - c₂ • μ₁
    have hμ₃_u : krIntegral μ₃ u = 0 := by
      have hsub := krIntegral_sub_lipZero μ₂ (c₂ • μ₁) u
      rw [krIntegral_smul_lipZero c₂ μ₁ u, hμ₁_u, mul_one] at hsub
      exact hsub.trans (sub_self c₂)
    have hμ₁_w : krIntegral μ₁ w = 0 := by
      dsimp [w]
      rw [krIntegral_lipZero_sub, krIntegral_lipZero_smul, hμ₁_u, mul_one]
      dsimp [y₁]; ring
    have hμ₃_w : krIntegral μ₃ w = 1 := by
      have hsub := krIntegral_sub_lipZero μ₂ (c₂ • μ₁) w
      rw [krIntegral_smul_lipZero c₂ μ₁ w, hμ₂_w, hμ₁_w, mul_zero, sub_zero] at hsub
      exact hsub
    have hμ₃_v : krIntegral μ₃ v = 1 := by
      have hv_decomp : v = w + y₁ • u := by dsimp [w]; abel
      rw [hv_decomp, krIntegral_lipZero_add, krIntegral_lipZero_smul, hμ₃_w, hμ₃_u, mul_zero,
        add_zero]
    refine ⟨μ₁ - (y₁ + 1) • μ₃, ?_, ?_⟩
    · rw [krIntegral_sub_lipZero μ₁ ((y₁ + 1) • μ₃) u,
        krIntegral_smul_lipZero (y₁ + 1) μ₃ u, hμ₁_u, hμ₃_u, mul_zero, sub_zero]
      exact zero_lt_one
    · rw [krIntegral_sub_lipZero μ₁ ((y₁ + 1) • μ₃) v,
        krIntegral_smul_lipZero (y₁ + 1) μ₃ v, hμ₃_v, mul_one]
      change y₁ - (y₁ + 1) < 0
      linarith

private theorem exists_lotteries_pos_neg_of_not_nonneg_smul {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {e : X}
    {u v : OptimalTransport.LipZero X e} (hu : u ≠ 0)
    (hn : ¬ ∃ a : ℝ, 0 ≤ a ∧ v = a • u) :
    ∃ p q : TauCeti.WassersteinSpace 1 X,
      (0 < ∫ x, u x ∂(deltaOneMeasure p) - ∫ x, u x ∂(deltaOneMeasure q)) ∧
        (0 < ∫ x, v x ∂(deltaOneMeasure q) - ∫ x, v x ∂(deltaOneMeasure p)) := by
  have : Nonempty X := ⟨e⟩
  obtain ⟨μ, hμ_u, hμ_v⟩ := exists_kr_pos_neg_of_not_nonneg_smul hu hn
  obtain ⟨α, p, q, hα_nn, hμ_eq⟩ := exists_nonneg_smul_pDiffKR μ
  rw [hμ_eq, krIntegral_smul_lipZero, krIntegral_pDiffKR_lipZero] at hμ_u hμ_v
  have h1 : 0 < ∫ x, u x ∂(deltaOneMeasure p) - ∫ x, u x ∂(deltaOneMeasure q) := by
    by_contra hle
    have hmul := mul_nonpos_of_nonneg_of_nonpos hα_nn (not_lt.1 hle)
    linarith
  have h2 : 0 < ∫ x, v x ∂(deltaOneMeasure q) - ∫ x, v x ∂(deltaOneMeasure p) := by
    by_contra hle
    have hmul : 0 ≤ α * (∫ x, v x ∂(deltaOneMeasure p) - ∫ x, v x ∂(deltaOneMeasure q)) :=
      mul_nonneg hα_nn (by linarith)
    linarith
  exact ⟨p, q, h1, h2⟩

private theorem coord_eq_nonneg_smul_of_locallyProbSoph {Ω X : Type*} [Fintype Ω]
    [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {e : X}
    {r : Act Ω X → Act Ω X → Prop} (hloc : IsLocallyProbSophisticated r)
    {u : Ω → OptimalTransport.LipZero X e}
    (hu_rep : ∀ f g : Act Ω X, r f g →
      ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (f ω)) ≥
        ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (g ω)))
    {ω_u : Ω} (huω : u ω_u ≠ 0) (ν : Ω) :
    ∃ a : ℝ, 0 ≤ a ∧ u ν = a • u ω_u := by
  classical
  by_contra hno
  obtain ⟨p, q, hpos_u, hpos_v⟩ := exists_lotteries_pos_neg_of_not_nonneg_smul huω hno
  let P : Ω → ℝ := fun ω ↦ ∫ x, u ω x ∂(deltaOneMeasure p)
  let Q : Ω → ℝ := fun ω ↦ ∫ x, u ω x ∂(deltaOneMeasure q)
  let f : Act Ω X := fun ω ↦ if 0 < P ω - Q ω then p else q
  obtain ⟨α, hα⟩ := hloc f
  have hα' := (equivPart_apply r f (actReduce α f)).1 hα
  have h_eq : ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (actReduce α f ω)) =
      ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (f ω)) :=
    le_antisymm (hu_rep f (actReduce α f) hα'.1) (hu_rep (actReduce α f) f hα'.2)
  let s : ℝ := ∑ ν' : Ω, if 0 < P ν' - Q ν' then (α ν').toReal else 0
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun ν' _ ↦ by
    split_ifs <;> simp [ENNReal.toReal_nonneg]
  have hs_compl :
      (∑ ν' : Ω, if 0 < P ν' - Q ν' then 0 else (α ν').toReal) = 1 - s := by
    have hadd :
        s + (∑ ν' : Ω, if 0 < P ν' - Q ν' then 0 else (α ν').toReal) =
          ∑ ν' : Ω, (α ν').toReal := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν' _ ↦ by split_ifs <;> ring
    rw [sum_toReal_pmf] at hadd
    linarith
  have hs1 : s ≤ 1 := by
    have hnn : 0 ≤ ∑ ν' : Ω, if 0 < P ν' - Q ν' then 0 else (α ν').toReal :=
      Finset.sum_nonneg fun ν' _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]
    linarith
  have hLHS (ω : Ω) :
      ∫ x, u ω x ∂(deltaOneMeasure (actReduce α f ω)) = s * P ω + (1 - s) * Q ω := by
    rw [actReduce_apply, integral_mixPMF_of_lipschitzWith α f (u ω).lipschitzWith_lipschitzConst]
    have hsplit (ν' : Ω) :
        (α ν').toReal * ∫ x, u ω x ∂(deltaOneMeasure (f ν')) =
          (if 0 < P ν' - Q ν' then (α ν').toReal else 0) * P ω +
            (if 0 < P ν' - Q ν' then 0 else (α ν').toReal) * Q ω := by
      dsimp [f, P, Q]; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hs_compl]
    dsimp [s]
  have hle (ω : Ω) :
      ∫ x, u ω x ∂(deltaOneMeasure (actReduce α f ω)) ≤
        ∫ x, u ω x ∂(deltaOneMeasure (f ω)) := by
    rw [hLHS]
    dsimp [f, P, Q]
    split_ifs with hω
    · nlinarith
    · nlinarith [not_lt.1 hω]
  have hlt : ∃ ω : Ω,
      ∫ x, u ω x ∂(deltaOneMeasure (actReduce α f ω)) <
        ∫ x, u ω x ∂(deltaOneMeasure (f ω)) := by
    rcases lt_or_eq_of_le hs1 with hs_lt | hs_eq
    · refine ⟨ω_u, ?_⟩
      rw [hLHS]
      have hPQ : 0 < P ω_u - Q ω_u := hpos_u
      dsimp [f, P, Q]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hPQ h]
      nlinarith
    · refine ⟨ν, ?_⟩
      rw [hLHS, hs_eq]
      have hPQ : ¬ 0 < P ν - Q ν := not_lt.2 (by dsimp [P, Q]; linarith)
      dsimp [f, P, Q]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hPQ]
      nlinarith
  obtain ⟨ω₀, hω₀⟩ := hlt
  have hsum_lt :
      ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (actReduce α f ω)) <
        ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (f ω)) :=
    Finset.sum_lt_sum (fun ω _ ↦ hle ω) ⟨ω₀, Finset.mem_univ ω₀, hω₀⟩
  exact hsum_lt.ne h_eq

private theorem eval_two_point_act {Ω X : Type*} [Fintype Ω] [DecidableEq Ω]
    [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {e : X}
    (u : OptimalTransport.LipZero X e) (ν : PMF Ω) (ω₀ : Ω) (x y : X) :
    ∑ ω : Ω, (ν ω).toReal *
        ∫ z, u z ∂(deltaOneMeasure (if ω = ω₀ then diracDeltaOne x else diracDeltaOne y)) =
      u y + (ν ω₀).toReal * (u x - u y) := by
  have hterm (ω : Ω) :
      (ν ω).toReal *
          ∫ z, u z ∂(deltaOneMeasure (if ω = ω₀ then diracDeltaOne x else diracDeltaOne y)) =
        (if ω = ω₀ then (ν ω).toReal * (u x - u y) else 0) + (ν ω).toReal * u y := by
    split_ifs with hω
    · simp; ring
    · simp
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.sum_mul, sum_toReal_pmf, one_mul]
  ring

private theorem exists_two_points_sub_ne_zero {X : Type*} [MetricSpace X] {e : X}
    {u v : OptimalTransport.LipZero X e} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ x y : X, u x - u y ≠ 0 ∧ v x - v y ≠ 0 := by
  by_cases hboth : ∃ x : X, u x ≠ 0 ∧ v x ≠ 0
  · obtain ⟨x, hux, hvx⟩ := hboth
    exact ⟨x, e, by simpa using hux, by simpa using hvx⟩
  · push Not at hboth
    have hx : ∃ x : X, u x ≠ 0 := by
      by_contra h0; push Not at h0; exact hu (DFunLike.ext u 0 h0)
    have hy : ∃ y : X, v y ≠ 0 := by
      by_contra h0; push Not at h0; exact hv (DFunLike.ext v 0 h0)
    obtain ⟨x, hux⟩ := hx
    obtain ⟨y, hvy⟩ := hy
    have hvx : v x = 0 := hboth x hux
    have huy : u y = 0 := by
      by_contra huy_ne
      exact hvy (hboth y huy_ne)
    exact ⟨x, y, by simp [huy, hux], by simp [hvx, hvy]⟩

private theorem pmf_eq_of_two_monos {Ω X : Type*} [Fintype Ω] [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {e : X}
    {r : Act Ω X → Act Ω X → Prop} (hloc : IsLocallyProbSophisticated r)
    {μ μ' : PMF Ω} {u u' : OptimalTransport.LipZero X e} (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h_mono : ∀ f g : Act Ω X, r f g →
      ∑ ω : Ω, (μ ω).toReal * ∫ z, u z ∂(deltaOneMeasure (f ω)) ≥
        ∑ ω : Ω, (μ ω).toReal * ∫ z, u z ∂(deltaOneMeasure (g ω)))
    (h_mono' : ∀ f g : Act Ω X, r f g →
      ∑ ω : Ω, (μ' ω).toReal * ∫ z, u' z ∂(deltaOneMeasure (f ω)) ≥
        ∑ ω : Ω, (μ' ω).toReal * ∫ z, u' z ∂(deltaOneMeasure (g ω))) :
    μ = μ' := by
  classical
  obtain ⟨x, y, huxy, hu'xy⟩ := exists_two_points_sub_ne_zero hu hu'
  ext ω₀
  let f : Act Ω X := fun ω ↦ if ω = ω₀ then diracDeltaOne x else diracDeltaOne y
  obtain ⟨α, hα⟩ := hloc f
  have hα' := (equivPart_apply r f (actReduce α f)).1 hα
  have h1 : (μ ω₀).toReal = (α ω₀).toReal := by
    have h_eq : ∑ ω : Ω, (μ ω).toReal * ∫ z, u z ∂(deltaOneMeasure (f ω)) =
        ∑ ω : Ω, (μ ω).toReal * ∫ z, u z ∂(deltaOneMeasure (actReduce α f ω)) :=
      le_antisymm (h_mono (actReduce α f) f hα'.2) (h_mono f (actReduce α f) hα'.1)
    have hLHS := eval_two_point_act u μ ω₀ x y
    have hRHS : ∑ ω : Ω, (μ ω).toReal * ∫ z, u z ∂(deltaOneMeasure (actReduce α f ω)) =
        u y + (α ω₀).toReal * (u x - u y) := by
      simp_rw [actReduce_apply]
      rw [← Finset.sum_mul, sum_toReal_pmf, one_mul,
        integral_mixPMF_of_lipschitzWith α f u.lipschitzWith_lipschitzConst]
      exact eval_two_point_act u α ω₀ x y
    rw [hLHS, hRHS] at h_eq
    exact mul_right_cancel₀ huxy (by linarith)
  have h2 : (μ' ω₀).toReal = (α ω₀).toReal := by
    have h_eq : ∑ ω : Ω, (μ' ω).toReal * ∫ z, u' z ∂(deltaOneMeasure (f ω)) =
        ∑ ω : Ω, (μ' ω).toReal * ∫ z, u' z ∂(deltaOneMeasure (actReduce α f ω)) :=
      le_antisymm (h_mono' (actReduce α f) f hα'.2) (h_mono' f (actReduce α f) hα'.1)
    have hLHS := eval_two_point_act u' μ' ω₀ x y
    have hRHS : ∑ ω : Ω, (μ' ω).toReal * ∫ z, u' z ∂(deltaOneMeasure (actReduce α f ω)) =
        u' y + (α ω₀).toReal * (u' x - u' y) := by
      simp_rw [actReduce_apply]
      rw [← Finset.sum_mul, sum_toReal_pmf, one_mul,
        integral_mixPMF_of_lipschitzWith α f u'.lipschitzWith_lipschitzConst]
      exact eval_two_point_act u' α ω₀ x y
    rw [hLHS, hRHS] at h_eq
    exact mul_right_cancel₀ hu'xy (by linarith)
  exact (ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top ω₀) (μ'.apply_ne_top ω₀)).1
    (h1.trans h2.symm)

/-- **Local probabilistic sophistication representation theorem**: for a finite state space `Ω`,
a pointed separable Borel metric space `(X, e)`, and a nontrivial preorder `r` on `Act Ω X`,
`r` is locally probabilistically sophisticated, Lipschitz, and affine if and only if there exists
a unique prior `μ : PMF Ω` and a family `𝒰 ⊆ OptimalTransport.LipZero X e` representing `r`
as a single-prior expected Lipschitz multi-utility. -/
theorem single_prior_expected_multi_utility_iff {Ω X : Type*} [Fintype Ω]
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (e : X) {r : Act Ω X → Act Ω X → Prop}
    (hpre : IsPreorder (Act Ω X) r) (hnt : IsNontrivialPreorder r) :
    (IsLocallyProbSophisticated r ∧ IsActLipschitz r ∧ IsActAffine r) ↔
      ∃! μ : PMF Ω, ∃ 𝒰 : Set (OptimalTransport.LipZero X e),
        IsSinglePriorMultiUtility r μ 𝒰 := by
  classical
  have : Nonempty Ω := nonempty_of_isNontrivialPreorder hpre hnt
  constructor
  · rintro ⟨hloc, hlip, haff⟩
    obtain ⟨𝕌₀, h𝕌₀⟩ := (act_expected_lipschitz_multi_utility_iff e hpre).1 ⟨hlip, haff⟩
    let 𝕌 : Set (Ω → OptimalTransport.LipZero X e) := {u ∈ 𝕌₀ | ∃ ω : Ω, u ω ≠ 0}
    have h𝕌 : IsActLipZeroMultiUtility r 𝕌 := by
      rw [isActLipZeroMultiUtility_iff] at h𝕌₀ ⊢
      intro f g
      rw [h𝕌₀ f g]
      refine ⟨fun h u hu ↦ h u hu.1, fun h u hu₀ ↦ ?_⟩
      by_cases hne : ∃ ω : Ω, u ω ≠ 0
      · exact h u ⟨hu₀, hne⟩
      · push Not at hne
        simp [hne]
    have h𝕌_ne : 𝕌.Nonempty := by
      obtain ⟨f₀, g₀, hn⟩ := hnt
      rw [(isActLipZeroMultiUtility_iff r 𝕌).1 h𝕌 f₀ g₀] at hn
      push Not at hn
      obtain ⟨u, hu, _⟩ := hn
      exact ⟨u, hu⟩
    have h_struct : ∀ u ∈ 𝕌,
        ∃ (ω_u : Ω) (a : Ω → ℝ) (μ_u : PMF Ω),
          u ω_u ≠ 0 ∧ (∀ ω, 0 ≤ a ω) ∧ a ω_u = 1 ∧
            (∀ ω, u ω = a ω • u ω_u) ∧
            (∀ ω, (μ_u ω).toReal = a ω / (∑ ν : Ω, a ν)) ∧
            (∀ f g : Act Ω X, r f g →
              ∑ ω : Ω, (μ_u ω).toReal * ∫ x, u ω_u x ∂(deltaOneMeasure (f ω)) ≥
                ∑ ω : Ω, (μ_u ω).toReal * ∫ x, u ω_u x ∂(deltaOneMeasure (g ω))) := by
      intro u hu
      obtain ⟨hu₀, ω_u, huω⟩ := hu
      have h_mono : ∀ f g : Act Ω X, r f g →
          ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (f ω)) ≥
            ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (g ω)) :=
        fun f g hfg ↦ ((isActLipZeroMultiUtility_iff r 𝕌).1 h𝕌 f g).1 hfg u ⟨hu₀, ω_u, huω⟩
      have h_col : ∀ ν : Ω, ∃ c : ℝ, 0 ≤ c ∧ u ν = c • u ω_u :=
        fun ν ↦ coord_eq_nonneg_smul_of_locallyProbSoph hloc h_mono huω ν
      choose a ha_nn ha_eq using h_col
      let a' : Ω → ℝ := fun ω ↦ if ω = ω_u then 1 else a ω
      have ha'_nn (ω : Ω) : 0 ≤ a' ω := by
        dsimp [a']; split_ifs <;> [exact zero_le_one; exact ha_nn ω]
      have ha'_self : a' ω_u = 1 := by simp [a']
      have ha'_eq (ω : Ω) : u ω = a' ω • u ω_u := by
        dsimp [a']; split_ifs with hω
        · subst hω; simp
        · exact ha_eq ω
      let θ : ℝ := ∑ ω : Ω, a' ω
      have hθ_ge : 1 ≤ θ := by
        have hle := Finset.single_le_sum (fun ω _ ↦ ha'_nn ω) (Finset.mem_univ ω_u)
        linarith
      have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ_ge
      have hpmf_sum : ∑ ω : Ω, ENNReal.ofReal (a' ω / θ) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ div_nonneg (ha'_nn ω) hθ_pos.le,
          ← Finset.sum_div, div_self hθ_pos.ne', ENNReal.ofReal_one]
      let μ_u : PMF Ω := PMF.ofFintype (fun ω ↦ ENNReal.ofReal (a' ω / θ)) hpmf_sum
      have hμ_apply (ω : Ω) : (μ_u ω).toReal = a' ω / θ := by
        simp [μ_u, ENNReal.toReal_ofReal (div_nonneg (ha'_nn ω) hθ_pos.le)]
      have hsum_scale (act : Act Ω X) :
          ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (act ω)) =
            θ * ∑ ω : Ω, (μ_u ω).toReal * ∫ x, u ω_u x ∂(deltaOneMeasure (act ω)) := by
        have hterm (ω : Ω) :
            ∫ x, u ω x ∂(deltaOneMeasure (act ω)) =
              θ * ((μ_u ω).toReal * ∫ x, u ω_u x ∂(deltaOneMeasure (act ω))) := by
          rw [ha'_eq ω, hμ_apply ω]
          have heq : (fun x ↦ (a' ω • u ω_u) x) = fun x ↦ a' ω * u ω_u x := rfl
          rw [heq, integral_const_mul]
          field_simp [hθ_pos.ne']
        simp_rw [hterm, ← Finset.mul_sum]
      refine ⟨ω_u, a', μ_u, huω, ha'_nn, ha'_self, ha'_eq, hμ_apply, fun f g hfg ↦ ?_⟩
      have hge := h_mono f g hfg
      rw [hsum_scale f, hsum_scale g] at hge
      exact le_of_mul_le_mul_left hge hθ_pos
    choose ω_of a_of μ_of huω_of ha_nn_of ha_self_of ha_eq_of hμ_eq_of hmono_of using
      fun (u : 𝕌) ↦ h_struct u.1 u.2
    have hμ_all_eq : ∀ u u' : 𝕌, μ_of u = μ_of u' := fun u u' ↦
      pmf_eq_of_two_monos hloc (huω_of u) (huω_of u') (hmono_of u) (hmono_of u')
    obtain ⟨u₀, hu₀⟩ := h𝕌_ne
    let μ : PMF Ω := μ_of ⟨u₀, hu₀⟩
    let 𝒰 : Set (OptimalTransport.LipZero X e) :=
      Set.range (fun u : 𝕌 ↦ u.1 (ω_of u))
    have h_rep : IsSinglePriorMultiUtility r μ 𝒰 := by
      rw [isSinglePriorMultiUtility_iff]
      intro f g
      constructor
      · intro hfg v hv
        rcases hv with ⟨u, rfl⟩
        rw [show μ = μ_of u from hμ_all_eq ⟨u₀, hu₀⟩ u]
        exact hmono_of u f g hfg
      · intro h_all
        rw [(isActLipZeroMultiUtility_iff r 𝕌).1 h𝕌 f g]
        intro u hu
        let u' : 𝕌 := ⟨u, hu⟩
        have hge := h_all (u'.1 (ω_of u')) ⟨u', rfl⟩
        have hθ_pos : 0 < ∑ ω : Ω, a_of u' ω := by
          have hle := Finset.single_le_sum (fun ω _ ↦ ha_nn_of u' ω)
            (Finset.mem_univ (ω_of u'))
          linarith [ha_self_of u']
        have hsum_scale (act : Act Ω X) :
            ∑ ω : Ω, ∫ x, u ω x ∂(deltaOneMeasure (act ω)) =
              (∑ ν : Ω, a_of u' ν) *
                ∑ ω : Ω, (μ ω).toReal * ∫ x, u'.1 (ω_of u') x ∂(deltaOneMeasure (act ω)) := by
          rw [show μ = μ_of u' from hμ_all_eq ⟨u₀, hu₀⟩ u']
          have hterm (ω : Ω) :
              ∫ x, u ω x ∂(deltaOneMeasure (act ω)) =
                (∑ ν : Ω, a_of u' ν) *
                  ((μ_of u' ω).toReal * ∫ x, u'.1 (ω_of u') x ∂(deltaOneMeasure (act ω))) := by
            have ha := ha_eq_of u' ω
            have hμa := hμ_eq_of u' ω
            have hfun : (fun x ↦ u ω x) = fun x ↦ a_of u' ω * u'.1 (ω_of u') x := by
              ext x; exact congrArg (fun f : OptimalTransport.LipZero X e ↦ f x) ha
            rw [hfun, integral_const_mul, hμa]
            field_simp [hθ_pos.ne']
          simp_rw [hterm, ← Finset.mul_sum]
        rw [hsum_scale f, hsum_scale g]
        exact mul_le_mul_of_nonneg_left hge hθ_pos.le
    refine ⟨μ, ⟨𝒰, h_rep⟩, ?_⟩
    rintro μ' ⟨𝒰', h_rep'⟩
    have h𝒰_ne : ∃ u ∈ 𝒰, u ≠ 0 := by
      obtain ⟨f₀, g₀, hn⟩ := hnt
      rw [(isSinglePriorMultiUtility_iff r μ 𝒰).1 h_rep f₀ g₀] at hn
      push Not at hn
      obtain ⟨u, hu, hlt⟩ := hn
      refine ⟨u, hu, fun h0 ↦ ?_⟩
      simp [h0] at hlt
    obtain ⟨u, hu𝒰, hu_ne⟩ := h𝒰_ne
    have hx : ∃ x : X, u x ≠ 0 := by
      by_contra h0; push Not at h0; exact hu_ne (DFunLike.ext u 0 h0)
    obtain ⟨x, hux⟩ := hx
    let fx : Act Ω X := fun _ ↦ diracDeltaOne x
    let fe : Act Ω X := fun _ ↦ diracDeltaOne e
    have hnot_equiv : ¬ EquivPart r fx fe := by
      intro hfxfe
      have hfxfe' := (equivPart_apply r fx fe).1 hfxfe
      have h_eq : ∑ ω : Ω, (μ ω).toReal * ∫ z, u z ∂(deltaOneMeasure (fx ω)) =
          ∑ ω : Ω, (μ ω).toReal * ∫ z, u z ∂(deltaOneMeasure (fe ω)) :=
        le_antisymm
          (((isSinglePriorMultiUtility_iff r μ 𝒰).1 h_rep fe fx).1 hfxfe'.2 u hu𝒰)
          (((isSinglePriorMultiUtility_iff r μ 𝒰).1 h_rep fx fe).1 hfxfe'.1 u hu𝒰)
      simp only [fx, fe, integral_diracDeltaOne, OptimalTransport.LipZero.apply_basepoint,
        mul_zero, Finset.sum_const_zero, ← Finset.sum_mul, sum_toReal_pmf, one_mul] at h_eq
      exact hux h_eq
    have hu'_ex : ∃ u' ∈ 𝒰', u' x ≠ 0 := by
      by_contra h0
      push Not at h0
      have h1 : r fx fe := ((isSinglePriorMultiUtility_iff r μ' 𝒰').1 h_rep' fx fe).2
        fun u' hu' ↦ by simp [fx, fe, h0 u' hu']
      have h2 : r fe fx := ((isSinglePriorMultiUtility_iff r μ' 𝒰').1 h_rep' fe fx).2
        fun u' hu' ↦ by simp [fx, fe, h0 u' hu']
      exact hnot_equiv ((equivPart_apply r fx fe).2 ⟨h1, h2⟩)
    obtain ⟨u', hu'𝒰', hu'x⟩ := hu'_ex
    have hu'_ne : u' ≠ 0 := fun h0 ↦ hu'x (by simp [h0])
    have hloc' : IsLocallyProbSophisticated r :=
      (isProbSophisticated_of_isSinglePriorMultiUtility h_rep).isLocallyProbSophisticated
    exact (pmf_eq_of_two_monos hloc' hu_ne hu'_ne
      (fun f g hfg ↦ ((isSinglePriorMultiUtility_iff r μ 𝒰).1 h_rep f g).1 hfg u hu𝒰)
      (fun f g hfg ↦ ((isSinglePriorMultiUtility_iff r μ' 𝒰').1 h_rep' f g).1 hfg u' hu'𝒰')).symm
  · rintro ⟨μ, ⟨𝒰, h_rep⟩, -⟩
    have hloc : IsLocallyProbSophisticated r :=
      (isProbSophisticated_of_isSinglePriorMultiUtility h_rep).isLocallyProbSophisticated
    let 𝕌 : Set (Ω → OptimalTransport.LipZero X e) :=
      {v | ∃ u ∈ 𝒰, v = fun ω ↦ (μ ω).toReal • u}
    have h𝕌 : IsActLipZeroMultiUtility r 𝕌 := by
      rw [isActLipZeroMultiUtility_iff]
      intro f g
      rw [(isSinglePriorMultiUtility_iff r μ 𝒰).1 h_rep f g]
      constructor
      · rintro h v ⟨u, hu𝒰, rfl⟩
        have hterm (a : Act Ω X) (ω : Ω) :
            ∫ x, ((μ ω).toReal • u) x ∂(deltaOneMeasure (a ω)) =
              (μ ω).toReal * ∫ x, u x ∂(deltaOneMeasure (a ω)) := by
          have heq : (fun x ↦ ((μ ω).toReal • u) x) = fun x ↦ (μ ω).toReal * u x := rfl
          rw [heq, integral_const_mul]
        simp_rw [hterm]
        exact h u hu𝒰
      · intro h u hu𝒰
        have hmem : (fun ω : Ω ↦ (μ ω).toReal • u) ∈ 𝕌 := ⟨u, hu𝒰, rfl⟩
        have hge := h _ hmem
        have hterm (a : Act Ω X) (ω : Ω) :
            ∫ x, ((μ ω).toReal • u) x ∂(deltaOneMeasure (a ω)) =
              (μ ω).toReal * ∫ x, u x ∂(deltaOneMeasure (a ω)) := by
          have heq : (fun x ↦ ((μ ω).toReal • u) x) = fun x ↦ (μ ω).toReal * u x := rfl
          rw [heq, integral_const_mul]
        rw [← funext (hterm f), ← funext (hterm g)]
        exact hge
    exact ⟨hloc, (act_expected_lipschitz_multi_utility_iff e hpre).2 ⟨𝕌, h𝕌⟩⟩

end Theorem7_2

attribute [nolint defsWithUnderscore]
  IsLocallyProbSophisticated IsNontrivialPreorder IsProbSophisticated IsSinglePriorMultiUtility
  actReduce mixPMF

end Papers.arxiv_2104_11205
