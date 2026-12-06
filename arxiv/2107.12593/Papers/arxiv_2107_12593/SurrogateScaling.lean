module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichang He, Zheng Zhang, "PoBO: A
   Polynomial Bounding Method for Chance-Constrained Yield-Aware Optimization of Photonic ICs",
   arXiv:2107.12593v2, https://arxiv.org/abs/2107.12593. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12593.Kinship
public import Papers.arxiv_2107_12593.UncertaintyModel
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Polynomial Surrogates, gPC Expansions, and Yield-Metric Lower-Bound Scaling

This module formalizes the polynomial surrogate modeling, generalized polynomial chaos (gPC)
expansion, lower-bound yield-metric scaling, and polynomial kinship composition from Sections
4.1–4.4 (`implementation.tex`) of He and Zhang (*PoBO*,
`arXiv:2107.12593v2`):

1. **Multivariate polynomial surrogates and gPC expansions (§4.1–§4.2, `eq:gPC_approx`)**:
   `surrogateEval`, continuity, measurability, integrability on compactly supported laws and
   `truncNormalMixture`, and `gpcExpansion` with degree bound `totalDegree_gpcExpansion_le` and
   expectation reduction `chanceConstrainedObj_gpcExpansion_of_meanZero`.
2. **Yield metrics and lower-bound scaling (§4.3, `eq:lower_bound`)**: `yieldMetric`,
   `yieldMetricMin` (`exists_yieldMetricMin_eq`, `yieldMetricMin_lt_zero_of_riskIntegral_lt_one`),
   `scaledYieldMetric`, and `scaledYieldEval` (`neg_one_le_scaledYieldEval_on_box`,
   `scaledYieldEval_pos_iff`, `scaledYieldEval_le_zero_iff`).
3. **Kinship composition and fixed-design slicing (§4.4)**: `kinshipComposite` (degree `≤ ρ * p`),
   `restrictXi` (`totalDegree_restrictXi_le`), and `riskIntegrandPoly`.

## Main declarations

- `Papers.arxiv_2107_12593.surrogateEval`, `Papers.arxiv_2107_12593.gpcExpansion`,
  `Papers.arxiv_2107_12593.totalDegree_gpcExpansion_le`,
  `Papers.arxiv_2107_12593.chanceConstrainedObj_gpcExpansion_of_meanZero`,
  `Papers.arxiv_2107_12593.chanceConstrainedObj_gpcExpansion_of_orthogonal`.
- `Papers.arxiv_2107_12593.yieldMetric`, `Papers.arxiv_2107_12593.yieldMetricMin`,
  `Papers.arxiv_2107_12593.scaledYieldMetric`, `Papers.arxiv_2107_12593.scaledYieldEval`,
  `Papers.arxiv_2107_12593.neg_one_le_scaledYieldEval_on_box`.
- `Papers.arxiv_2107_12593.kinshipComposite`, `Papers.arxiv_2107_12593.restrictXi`,
  `Papers.arxiv_2107_12593.riskIntegrandPoly`.

## Source correspondence

- `implementation.tex`:
  - Eq. (11) (§4.2): `surrogateEval`, `gpcExpansion`, `totalDegree_gpcExpansion_le`,
    `chanceConstrainedObj_gpcExpansion_of_meanZero`,
    `chanceConstrainedObj_gpcExpansion_of_orthogonal`.
  - Eq. (12) (§4.3): `yieldMetric`, `yieldMetricMin`,
    `yieldMetricMin_lt_zero_of_riskIntegral_lt_one`, `scaledYieldMetric`, `scaledYieldEval`,
    `neg_one_le_scaledYieldEval_on_box`.
  - §4.4 integrand polynomial degree `ρ * p`: `kinshipComposite`, `restrictXi`,
    `riskIntegrandPoly`, `totalDegree_riskIntegrandPoly_le_of_isPolyKinship`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Polynomial

namespace Papers.arxiv_2107_12593

/-! ### Multivariate polynomial surrogates and gPC expansions -/

section Surrogates

/-- Evaluation of a joint polynomial surrogate `P : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ` at design
vector `x` and uncertainty vector `ξ`. -/
noncomputable def surrogateEval {d₁ d₂ : ℕ} (P : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (ξ : EuclideanSpace ℝ (Fin d₂)) : ℝ :=
  MvPolynomial.eval (Sum.elim (⇑x) (⇑ξ)) P

/-- Definitional formula for `surrogateEval`. -/
theorem surrogateEval_def {d₁ d₂ : ℕ} (P : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (ξ : EuclideanSpace ℝ (Fin d₂)) :
    surrogateEval P x ξ = MvPolynomial.eval (Sum.elim (⇑x) (⇑ξ)) P := rfl

@[simp] theorem surrogateEval_zero {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁))
    (ξ : EuclideanSpace ℝ (Fin d₂)) :
    surrogateEval (0 : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) x ξ = 0 := by simp [surrogateEval_def]

@[simp] theorem surrogateEval_one {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁))
    (ξ : EuclideanSpace ℝ (Fin d₂)) :
    surrogateEval (1 : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) x ξ = 1 := by simp [surrogateEval_def]

@[simp] theorem surrogateEval_C {d₁ d₂ : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d₁))
    (ξ : EuclideanSpace ℝ (Fin d₂)) :
    surrogateEval (MvPolynomial.C c : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) x ξ = c := by
  simp [surrogateEval_def]

@[simp] theorem surrogateEval_X_inl {d₁ d₂ : ℕ} (i : Fin d₁) (x : EuclideanSpace ℝ (Fin d₁))
    (ξ : EuclideanSpace ℝ (Fin d₂)) : surrogateEval
      (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) x ξ = x i := by
  simp [surrogateEval_def]

@[simp] theorem surrogateEval_X_inr {d₁ d₂ : ℕ} (j : Fin d₂) (x : EuclideanSpace ℝ (Fin d₁))
    (ξ : EuclideanSpace ℝ (Fin d₂)) : surrogateEval
      (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) x ξ = ξ j := by
  simp [surrogateEval_def]

@[simp] theorem surrogateEval_add {d₁ d₂ : ℕ} (P Q : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (ξ : EuclideanSpace ℝ (Fin d₂)) : surrogateEval
      (P + Q) x ξ = surrogateEval P x ξ + surrogateEval Q x ξ := by simp [surrogateEval_def]

@[simp] theorem surrogateEval_sub {d₁ d₂ : ℕ} (P Q : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (ξ : EuclideanSpace ℝ (Fin d₂)) : surrogateEval
      (P - Q) x ξ = surrogateEval P x ξ - surrogateEval Q x ξ := by simp [surrogateEval_def]

@[simp] theorem surrogateEval_neg {d₁ d₂ : ℕ} (P : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (ξ : EuclideanSpace ℝ (Fin d₂)) :
    surrogateEval (-P) x ξ = -surrogateEval P x ξ := by simp [surrogateEval_def]

@[simp] theorem surrogateEval_mul {d₁ d₂ : ℕ} (P Q : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (ξ : EuclideanSpace ℝ (Fin d₂)) : surrogateEval
      (P * Q) x ξ = surrogateEval P x ξ * surrogateEval Q x ξ := by simp [surrogateEval_def]

@[simp] theorem surrogateEval_pow {d₁ d₂ : ℕ} (P : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d₁)) (ξ : EuclideanSpace ℝ (Fin d₂)) :
    surrogateEval (P ^ k) x ξ = surrogateEval P x ξ ^ k := by simp [surrogateEval_def]

@[simp] theorem surrogateEval_smul {d₁ d₂ : ℕ} (r : ℝ) (P : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (ξ : EuclideanSpace ℝ (Fin d₂)) :
    surrogateEval (r • P) x ξ = r * surrogateEval P x ξ := by simp [surrogateEval_def]

@[simp] theorem surrogateEval_sum {d₁ d₂ : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (x : EuclideanSpace ℝ (Fin d₁))
    (ξ : EuclideanSpace ℝ (Fin d₂)) : surrogateEval
      (∑ i ∈ s, f i) x ξ = ∑ i ∈ s, surrogateEval (f i) x ξ := by simp [surrogateEval_def]

@[simp] theorem surrogateEval_rename_inl {d₁ d₂ : ℕ} (Φ : MvPolynomial (Fin d₁) ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (ξ : EuclideanSpace ℝ (Fin d₂)) :
    surrogateEval (MvPolynomial.rename Sum.inl Φ) x ξ = MvPolynomial.eval (⇑x) Φ := by
  simp [surrogateEval_def, MvPolynomial.eval_rename, Function.comp_def]

@[simp] theorem surrogateEval_rename_inr {d₁ d₂ : ℕ} (Ψ : MvPolynomial (Fin d₂) ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (ξ : EuclideanSpace ℝ (Fin d₂)) :
    surrogateEval (MvPolynomial.rename Sum.inr Ψ) x ξ = MvPolynomial.eval (⇑ξ) Ψ := by
  simp [surrogateEval_def, MvPolynomial.eval_rename, Function.comp_def]

/-- Joint continuity of `surrogateEval P` on
`EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)`. -/
@[continuity, fun_prop]
theorem continuous_surrogateEval {d₁ d₂ : ℕ} (P : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
      surrogateEval P z.1 z.2) := by
  change Continuous fun z : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
    MvPolynomial.eval (Sum.elim (⇑z.1) (⇑z.2)) P
  refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun s ↦ ?_)
  cases s with
  | inl i => exact (PiLp.continuous_apply 2 (fun _ : Fin d₁ ↦ ℝ) i).comp continuous_fst
  | inr j => exact (PiLp.continuous_apply 2 (fun _ : Fin d₂ ↦ ℝ) j).comp continuous_snd

/-- Continuity of `surrogateEval P x` in the uncertainty variable `ξ`. -/
@[continuity, fun_prop]
theorem continuous_surrogateEval_right {d₁ d₂ : ℕ} (P : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) : Continuous (surrogateEval P x) := by
  change Continuous fun ξ : EuclideanSpace ℝ (Fin d₂) ↦ MvPolynomial.eval (Sum.elim (⇑x) (⇑ξ)) P
  refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun s ↦ ?_)
  cases s with
  | inl _ => exact continuous_const
  | inr j => exact PiLp.continuous_apply 2 (fun _ : Fin d₂ ↦ ℝ) j

/-- Continuity of `surrogateEval P · ξ` in the design variable `x`. -/
@[continuity, fun_prop]
theorem continuous_surrogateEval_left {d₁ d₂ : ℕ} (P : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d₂)) : Continuous (fun x ↦ surrogateEval P x ξ) := by
  change Continuous fun x : EuclideanSpace ℝ (Fin d₁) ↦ MvPolynomial.eval (Sum.elim (⇑x) (⇑ξ)) P
  refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun s ↦ ?_)
  cases s with
  | inl i => exact PiLp.continuous_apply 2 (fun _ : Fin d₁ ↦ ℝ) i
  | inr _ => exact continuous_const

/-- Measurability of `surrogateEval P x` in the uncertainty variable `ξ`. -/
theorem measurable_surrogateEval_right {d₁ d₂ : ℕ} (P : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) : Measurable (surrogateEval P x) :=
  (continuous_surrogateEval_right P x).measurable

private lemma continuous_eval_euclideanSpace (d₂ : ℕ) (g : MvPolynomial (Fin d₂) ℝ) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin d₂) ↦ MvPolynomial.eval (⇑ξ) g) :=
  (MvPolynomial.continuous_eval g).comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin d₂ ↦ ℝ) i)

private lemma integrable_of_continuous_ae_mem_compact {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {K : Set E} (hK : IsCompact K) (hK_ae : ∀ᵐ ξ ∂μ, ξ ∈ K) {f : E → ℝ}
    (hf : Continuous f) : Integrable f μ := by
  by_cases hKne : K.Nonempty
  · obtain ⟨C, hC⟩ := (hK.image hf.norm).bddAbove
    refine Integrable.of_bound hf.aestronglyMeasurable C ?_
    filter_upwards [hK_ae] with ξ hξ
    exact hC ⟨ξ, hξ, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    have hzero : μ Set.univ = 0 := by
      have hae : ∀ᵐ _ : E ∂μ, False := by
        filter_upwards [hK_ae] with ξ hξ; rw [hKne] at hξ; exact hξ
      rwa [ae_iff, not_false_eq_true] at hae
    rw [Measure.measure_univ_eq_zero.mp hzero]
    exact integrable_zero_measure

/-- Any multivariate polynomial on `EuclideanSpace ℝ (Fin d₂)` is Bochner integrable whenever `μ`
is finite and almost surely supported on a compact set `K`. -/
theorem integrable_eval_euclideanSpace_of_ae_mem_compact {d₂ : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₂))} [IsFiniteMeasure μ]
    {K : Set (EuclideanSpace ℝ (Fin d₂))} (hK : IsCompact K) (hK_ae : ∀ᵐ ξ ∂μ, ξ ∈ K)
    (g : MvPolynomial (Fin d₂) ℝ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d₂) ↦ MvPolynomial.eval (⇑ξ) g) μ :=
  integrable_of_continuous_ae_mem_compact hK hK_ae (continuous_eval_euclideanSpace d₂ g)

/-- Any continuous function composed with `surrogateEval P x` is Bochner integrable whenever `μ`
is finite and almost surely supported on a compact set `K`. -/
theorem integrable_comp_surrogateEval_of_ae_mem_compact {d₁ d₂ : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₂))} [IsFiniteMeasure μ]
    {K : Set (EuclideanSpace ℝ (Fin d₂))} (hK : IsCompact K) (hK_ae : ∀ᵐ ξ ∂μ, ξ ∈ K)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (P : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) : Integrable (fun ξ ↦ φ (surrogateEval P x ξ)) μ :=
  integrable_of_continuous_ae_mem_compact hK hK_ae (hφ.comp (continuous_surrogateEval_right P x))

/-- `surrogateEval P x` is Bochner integrable whenever `μ` is finite and almost surely supported on
a compact set `K`. -/
theorem integrable_surrogateEval_of_ae_mem_compact {d₁ d₂ : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₂))} [IsFiniteMeasure μ]
    {K : Set (EuclideanSpace ℝ (Fin d₂))} (hK : IsCompact K) (hK_ae : ∀ᵐ ξ ∂μ, ξ ∈ K)
    (P : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (x : EuclideanSpace ℝ (Fin d₁)) :
    Integrable (surrogateEval P x) μ :=
  integrable_comp_surrogateEval_of_ae_mem_compact hK hK_ae continuous_id P x

/-- Under any `truncNormalMixture`, `surrogateEval P x` belongs to `L^k` for every `k : ℝ≥0∞`. -/
theorem memLp_surrogateEval_truncNormalMixture {κ : Type*} [Fintype κ] {d₁ d₂ : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ (Fin d₂))
    (S : κ → Matrix (Fin d₂) (Fin d₂) ℝ) (a b : κ → Fin d₂ → ℝ)
    (P : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (x : EuclideanSpace ℝ (Fin d₁)) (k : ℝ≥0∞) :
    MemLp (surrogateEval P x) k (truncNormalMixture w m S a b) :=
  memLp_truncNormalMixture_of_continuous w m S a b (continuous_surrogateEval_right P x) k

/-- Under any `truncNormalMixture`, `surrogateEval P x` is Bochner integrable. -/
theorem integrable_surrogateEval_truncNormalMixture {κ : Type*} [Fintype κ] {d₁ d₂ : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ (Fin d₂))
    (S : κ → Matrix (Fin d₂) (Fin d₂) ℝ) (a b : κ → Fin d₂ → ℝ)
    (P : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (x : EuclideanSpace ℝ (Fin d₁)) :
    Integrable (surrogateEval P x) (truncNormalMixture w m S a b) :=
  integrable_truncNormalMixture_of_continuous w m S a b (continuous_surrogateEval_right P x)

/-- Finite set of `d`-dimensional multi-indices `α` with total order `α.degree ≤ p`. -/
def boundedExponents (d p : ℕ) : Finset (Fin d →₀ ℕ) :=
  (Finset.range (p + 1)).biUnion ((Finset.univ : Finset (Fin d)).finsuppAntidiag ·)

/-- Membership characterization for `boundedExponents`. -/
@[simp, grind =]
theorem mem_boundedExponents_iff {d p : ℕ} {α : Fin d →₀ ℕ} :
    α ∈ boundedExponents d p ↔ α.degree ≤ p := by
  classical
  simp only [boundedExponents, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨k, hk, hsum, _⟩
    have hdeg : ∑ i : Fin d, α i = k := by simpa using hsum
    omega
  · intro hdeg
    refine ⟨α.degree, ?_, ?_, fun i _ ↦ Finset.mem_univ i⟩
    · have hsum : α.degree = ∑ i : Fin d, α i := by simp [Finsupp.degree_eq_sum]
      omega
    · simp [Finsupp.degree_eq_sum]

/-- Finite set of multi-index pairs `(α, β)` with combined degree `α.degree + β.degree ≤ p`. -/
def gpcPairs (d₁ d₂ p : ℕ) : Finset ((Fin d₁ →₀ ℕ) × (Fin d₂ →₀ ℕ)) :=
  (boundedExponents d₁ p ×ˢ boundedExponents d₂ p).filter fun ab ↦
    ab.1.degree + ab.2.degree ≤ p

/-- Membership characterization for `gpcPairs`. -/
@[simp, grind =]
theorem mem_gpcPairs_iff {d₁ d₂ p : ℕ} {α : Fin d₁ →₀ ℕ} {β : Fin d₂ →₀ ℕ} :
    (α, β) ∈ gpcPairs d₁ d₂ p ↔ α.degree + β.degree ≤ p := by
  simp only [gpcPairs, Finset.mem_filter, Finset.mem_product, mem_boundedExponents_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega⟩, h⟩⟩

/-- Product-basis generalized polynomial-chaos surrogate expansion of total order at most `p`:
`∑_{α.degree + β.degree ≤ p} c α β * Φ α(x) * Ψ β(ξ)`. -/
noncomputable def gpcExpansion {d₁ d₂ : ℕ}
    (Φ : (Fin d₁ →₀ ℕ) → MvPolynomial (Fin d₁) ℝ)
    (Ψ : (Fin d₂ →₀ ℕ) → MvPolynomial (Fin d₂) ℝ)
    (c : (Fin d₁ →₀ ℕ) → (Fin d₂ →₀ ℕ) → ℝ) (p : ℕ) :
    MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ :=
  ∑ ab ∈ gpcPairs d₁ d₂ p,
    MvPolynomial.C (c ab.1 ab.2) *
      MvPolynomial.rename Sum.inl (Φ ab.1) *
      MvPolynomial.rename Sum.inr (Ψ ab.2)

/-- Definitional formula for `gpcExpansion`. -/
theorem gpcExpansion_def {d₁ d₂ : ℕ}
    (Φ : (Fin d₁ →₀ ℕ) → MvPolynomial (Fin d₁) ℝ)
    (Ψ : (Fin d₂ →₀ ℕ) → MvPolynomial (Fin d₂) ℝ)
    (c : (Fin d₁ →₀ ℕ) → (Fin d₂ →₀ ℕ) → ℝ) (p : ℕ) :
    gpcExpansion Φ Ψ c p =
      ∑ ab ∈ gpcPairs d₁ d₂ p,
        MvPolynomial.C (c ab.1 ab.2) *
          MvPolynomial.rename Sum.inl (Φ ab.1) *
          MvPolynomial.rename Sum.inr (Ψ ab.2) := rfl

/-- Evaluation formula for `gpcExpansion`. -/
theorem surrogateEval_gpcExpansion {d₁ d₂ : ℕ}
    (Φ : (Fin d₁ →₀ ℕ) → MvPolynomial (Fin d₁) ℝ)
    (Ψ : (Fin d₂ →₀ ℕ) → MvPolynomial (Fin d₂) ℝ)
    (c : (Fin d₁ →₀ ℕ) → (Fin d₂ →₀ ℕ) → ℝ) (p : ℕ)
    (x : EuclideanSpace ℝ (Fin d₁)) (ξ : EuclideanSpace ℝ (Fin d₂)) :
    surrogateEval (gpcExpansion Φ Ψ c p) x ξ =
      ∑ ab ∈ gpcPairs d₁ d₂ p,
        c ab.1 ab.2 * MvPolynomial.eval (⇑x) (Φ ab.1) * MvPolynomial.eval (⇑ξ) (Ψ ab.2) := by
  simp only [gpcExpansion_def, surrogateEval_sum, surrogateEval_mul, surrogateEval_C,
    surrogateEval_rename_inl, surrogateEval_rename_inr]

/-- Total-degree bound `(gpcExpansion Φ Ψ c p).totalDegree ≤ p` when basis elements satisfy
`(Φ α).totalDegree ≤ α.degree` and `(Ψ β).totalDegree ≤ β.degree`. -/
theorem totalDegree_gpcExpansion_le {d₁ d₂ : ℕ}
    {Φ : (Fin d₁ →₀ ℕ) → MvPolynomial (Fin d₁) ℝ}
    {Ψ : (Fin d₂ →₀ ℕ) → MvPolynomial (Fin d₂) ℝ}
    (c : (Fin d₁ →₀ ℕ) → (Fin d₂ →₀ ℕ) → ℝ) {p : ℕ}
    (hΦ : ∀ α : Fin d₁ →₀ ℕ, α.degree ≤ p → (Φ α).totalDegree ≤ α.degree)
    (hΨ : ∀ β : Fin d₂ →₀ ℕ, β.degree ≤ p → (Ψ β).totalDegree ≤ β.degree) :
    (gpcExpansion Φ Ψ c p).totalDegree ≤ p := by
  rw [gpcExpansion_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun ab hab ↦ ?_
  have hsum : ab.1.degree + ab.2.degree ≤ p := mem_gpcPairs_iff.mp hab
  refine ((MvPolynomial.totalDegree_mul
    (MvPolynomial.C (c ab.1 ab.2) * MvPolynomial.rename Sum.inl (Φ ab.1))
    (MvPolynomial.rename Sum.inr (Ψ ab.2))).trans ?_).trans hsum
  refine Nat.add_le_add ((MvPolynomial.totalDegree_mul (MvPolynomial.C (c ab.1 ab.2))
    (MvPolynomial.rename Sum.inl (Φ ab.1))).trans ?_) ?_
  · rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_rename_le Sum.inl (Φ ab.1)).trans (hΦ ab.1 (by omega))
  · exact (MvPolynomial.totalDegree_rename_le Sum.inr (Ψ ab.2)).trans (hΨ ab.2 (by omega))

/-- Linearity expansion of the chance-constrained objective `chanceConstrainedObj` for a gPC
surrogate `gpcExpansion Φ Ψ c p`. -/
theorem chanceConstrainedObj_gpcExpansion {d₁ d₂ : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₂))}
    (Φ : (Fin d₁ →₀ ℕ) → MvPolynomial (Fin d₁) ℝ)
    (Ψ : (Fin d₂ →₀ ℕ) → MvPolynomial (Fin d₂) ℝ)
    (c : (Fin d₁ →₀ ℕ) → (Fin d₂ →₀ ℕ) → ℝ) (p : ℕ)
    (hint : ∀ β : Fin d₂ →₀ ℕ, β.degree ≤ p →
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d₂) ↦ MvPolynomial.eval (⇑ξ) (Ψ β)) μ)
    (x : EuclideanSpace ℝ (Fin d₁)) :
    chanceConstrainedObj μ (surrogateEval (gpcExpansion Φ Ψ c p)) x =
      ∑ ab ∈ gpcPairs d₁ d₂ p, c ab.1 ab.2 * MvPolynomial.eval (⇑x) (Φ ab.1) *
        ∫ ξ, MvPolynomial.eval (⇑ξ) (Ψ ab.2) ∂μ := by
  rw [chanceConstrainedObj_def]
  have hfun : surrogateEval (gpcExpansion Φ Ψ c p) x =
      fun ξ : EuclideanSpace ℝ (Fin d₂) ↦ ∑ ab ∈ gpcPairs d₁ d₂ p,
        (c ab.1 ab.2 * MvPolynomial.eval (⇑x) (Φ ab.1)) * MvPolynomial.eval (⇑ξ) (Ψ ab.2) := by
    ext ξ; exact surrogateEval_gpcExpansion Φ Ψ c p x ξ
  rw [hfun, integral_finsetSum]
  · refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [integral_const_mul]
  · intro ab hab
    have hdeg : ab.2.degree ≤ p := by have := mem_gpcPairs_iff.mp hab; omega
    exact (hint ab.2 hdeg).const_mul _

/-- When `Ψ 0 = 1` and higher-order uncertainty basis functions have zero expectation
(`∫ Ψ_β dμ = 0` for `β ≠ 0`), the expected objective of `gpcExpansion` reduces to the `β = 0`
expansion in `x`. -/
theorem chanceConstrainedObj_gpcExpansion_of_meanZero {d₁ d₂ : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₂))} [IsProbabilityMeasure μ]
    (Φ : (Fin d₁ →₀ ℕ) → MvPolynomial (Fin d₁) ℝ)
    (Ψ : (Fin d₂ →₀ ℕ) → MvPolynomial (Fin d₂) ℝ)
    (c : (Fin d₁ →₀ ℕ) → (Fin d₂ →₀ ℕ) → ℝ) (p : ℕ)
    (hΨ0 : Ψ 0 = 1)
    (hmean : ∀ β : Fin d₂ →₀ ℕ, β.degree ≤ p → β ≠ 0 →
      ∫ ξ : EuclideanSpace ℝ (Fin d₂), MvPolynomial.eval (⇑ξ) (Ψ β) ∂μ = 0)
    (hint : ∀ β : Fin d₂ →₀ ℕ, β.degree ≤ p →
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d₂) ↦ MvPolynomial.eval (⇑ξ) (Ψ β)) μ)
    (x : EuclideanSpace ℝ (Fin d₁)) :
    chanceConstrainedObj μ (surrogateEval (gpcExpansion Φ Ψ c p)) x =
      ∑ α ∈ boundedExponents d₁ p, c α 0 * MvPolynomial.eval (⇑x) (Φ α) := by
  classical
  rw [chanceConstrainedObj_gpcExpansion Φ Ψ c p hint x]
  have hterm : ∀ ab ∈ gpcPairs d₁ d₂ p,
      c ab.1 ab.2 * MvPolynomial.eval (⇑x) (Φ ab.1) *
        ∫ ξ, MvPolynomial.eval (⇑ξ) (Ψ ab.2) ∂μ =
        if ab.2 = 0 then c ab.1 0 * MvPolynomial.eval (⇑x) (Φ ab.1) else 0 := by
    intro ab hab
    have hdeg : ab.2.degree ≤ p := by have := mem_gpcPairs_iff.mp hab; omega
    split_ifs with h0
    · rw [h0, hΨ0]; simp
    · rw [hmean ab.2 hdeg h0, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : (gpcPairs d₁ d₂ p).filter (fun ab ↦ ab.2 = 0) =
      (boundedExponents d₁ p).image (fun α ↦ (α, (0 : Fin d₂ →₀ ℕ))) := by
    ext ⟨α, β⟩
    simp only [Finset.mem_filter, mem_gpcPairs_iff, Finset.mem_image, mem_boundedExponents_iff,
      Prod.ext_iff]
    constructor
    · rintro ⟨hdeg, rfl⟩; exact ⟨α, by simpa using hdeg, rfl, rfl⟩
    · rintro ⟨α', hα', rfl, rfl⟩; simpa using hα'
  rw [hfilt, Finset.sum_image]
  intro α₁ _ α₂ _ h
  exact (Prod.ext_iff.mp h).1

/-- Orthogonal-basis corollary of `chanceConstrainedObj_gpcExpansion_of_meanZero`: if `Ψ 0 = 1`
and `Ψ β` is `L^2(μ)`-orthogonal to `Ψ 0` for `β ≠ 0`, the expected objective reduces to the
`β = 0` sum. -/
theorem chanceConstrainedObj_gpcExpansion_of_orthogonal {d₁ d₂ : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₂))} [IsProbabilityMeasure μ]
    (Φ : (Fin d₁ →₀ ℕ) → MvPolynomial (Fin d₁) ℝ)
    (Ψ : (Fin d₂ →₀ ℕ) → MvPolynomial (Fin d₂) ℝ)
    (c : (Fin d₁ →₀ ℕ) → (Fin d₂ →₀ ℕ) → ℝ) (p : ℕ) (hΨ0 : Ψ 0 = 1)
    (horth : ∀ β : Fin d₂ →₀ ℕ, β.degree ≤ p → β ≠ 0 →
      ∫ ξ : EuclideanSpace ℝ (Fin d₂),
        MvPolynomial.eval (⇑ξ) (Ψ β) * MvPolynomial.eval (⇑ξ) (Ψ 0) ∂μ = 0)
    (hint : ∀ β : Fin d₂ →₀ ℕ, β.degree ≤ p →
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d₂) ↦ MvPolynomial.eval (⇑ξ) (Ψ β)) μ)
    (x : EuclideanSpace ℝ (Fin d₁)) :
    chanceConstrainedObj μ (surrogateEval (gpcExpansion Φ Ψ c p)) x =
      ∑ α ∈ boundedExponents d₁ p, c α 0 * MvPolynomial.eval (⇑x) (Φ α) :=
  chanceConstrainedObj_gpcExpansion_of_meanZero Φ Ψ c p hΨ0
    (fun β hβ hne ↦ by simpa [hΨ0] using horth β hβ hne) hint x

end Surrogates

/-! ### Yield metrics and lower-bound scaling -/

section YieldMetricScaling

/-- Unscaled yield metric `υ(x, ξ) = y_hat(x, ξ) - u` for a polynomial surrogate `y_hat`. -/
noncomputable def yieldMetric {d₁ d₂ : ℕ} (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (ξ : EuclideanSpace ℝ (Fin d₂)) : ℝ :=
  surrogateEval y_hat x ξ - u

/-- Definitional formula for `yieldMetric`. -/
theorem yieldMetric_def {d₁ d₂ : ℕ} (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (ξ : EuclideanSpace ℝ (Fin d₂)) :
    yieldMetric y_hat u x ξ = surrogateEval y_hat x ξ - u := rfl

/-- Polynomial representation `y_hat - C u` of the unscaled yield metric. -/
noncomputable def yieldMetricPoly {d₁ d₂ : ℕ} (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (u : ℝ) : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ := y_hat - MvPolynomial.C u

/-- Definitional formula for `yieldMetricPoly`. -/
theorem yieldMetricPoly_def {d₁ d₂ : ℕ} (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ) :
    yieldMetricPoly y_hat u = y_hat - MvPolynomial.C u := rfl

@[simp] theorem surrogateEval_yieldMetricPoly {d₁ d₂ : ℕ}
    (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ) (x : EuclideanSpace ℝ (Fin d₁))
    (ξ : EuclideanSpace ℝ (Fin d₂)) :
    surrogateEval (yieldMetricPoly y_hat u) x ξ = yieldMetric y_hat u x ξ := by
  simp [yieldMetricPoly_def, yieldMetric_def]

/-- Subtracting a constant does not increase total degree. -/
theorem totalDegree_yieldMetricPoly_le {d₁ d₂ : ℕ} (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (u : ℝ) : (yieldMetricPoly y_hat u).totalDegree ≤ y_hat.totalDegree := by
  rw [yieldMetricPoly_def, sub_eq_add_neg, ← MvPolynomial.C_neg]
  simpa using MvPolynomial.totalDegree_add y_hat (MvPolynomial.C (-u))

/-- Joint continuity of `yieldMetric`. -/
@[continuity, fun_prop] theorem continuous_yieldMetric {d₁ d₂ : ℕ}
    (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ) : Continuous
      (fun z : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
        yieldMetric y_hat u z.1 z.2) :=
  (continuous_surrogateEval y_hat).sub continuous_const

/-- Continuity of `yieldMetric y_hat u x` in `ξ`. -/
@[continuity, fun_prop] theorem continuous_yieldMetric_right {d₁ d₂ : ℕ}
    (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ) (x : EuclideanSpace ℝ (Fin d₁)) :
    Continuous (yieldMetric y_hat u x) :=
  (continuous_surrogateEval_right y_hat x).sub continuous_const

/-- Minimum value `υ⁻ = inf_{(x, ξ) ∈ Xbox × Ξbox} (y_hat(x, ξ) - u)` of the yield metric over the
product domain `Xbox ×ˢ Ξbox`. -/
noncomputable def yieldMetricMin {d₁ d₂ : ℕ} (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ)
    (Xbox : Set (EuclideanSpace ℝ (Fin d₁))) (Ξbox : Set (EuclideanSpace ℝ (Fin d₂))) : ℝ :=
  sInf ((fun z : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
    yieldMetric y_hat u z.1 z.2) '' (Xbox ×ˢ Ξbox))

/-- Definitional formula for `yieldMetricMin`. -/
theorem yieldMetricMin_def {d₁ d₂ : ℕ} (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ)
    (Xbox : Set (EuclideanSpace ℝ (Fin d₁))) (Ξbox : Set (EuclideanSpace ℝ (Fin d₂))) :
    yieldMetricMin y_hat u Xbox Ξbox =
      sInf ((fun z : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
        yieldMetric y_hat u z.1 z.2) '' (Xbox ×ˢ Ξbox)) := rfl

/-- Attainment of `yieldMetricMin` on compact nonempty sets `Xbox` and `Ξbox`. -/
theorem exists_yieldMetricMin_eq {d₁ d₂ : ℕ} (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ)
    {Xbox : Set (EuclideanSpace ℝ (Fin d₁))} {Ξbox : Set (EuclideanSpace ℝ (Fin d₂))}
    (hX_comp : IsCompact Xbox) (hΞ_comp : IsCompact Ξbox)
    (hX_ne : Xbox.Nonempty) (hΞ_ne : Ξbox.Nonempty) :
    ∃ x₀ ∈ Xbox, ∃ ξ₀ ∈ Ξbox,
      yieldMetricMin y_hat u Xbox Ξbox = yieldMetric y_hat u x₀ ξ₀ := by
  obtain ⟨⟨x₀, ξ₀⟩, hz_mem, hz_min⟩ := (hX_comp.prod hΞ_comp).exists_isMinOn (hX_ne.prod hΞ_ne)
    (continuous_yieldMetric y_hat u).continuousOn
  have hleast : IsLeast ((fun z : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
      yieldMetric y_hat u z.1 z.2) '' (Xbox ×ˢ Ξbox)) (yieldMetric y_hat u x₀ ξ₀) :=
    ⟨⟨(x₀, ξ₀), hz_mem, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hz_min hz⟩
  exact ⟨x₀, hz_mem.1, ξ₀, hz_mem.2, hleast.csInf_eq⟩

/-- Lower-bound property: `yieldMetricMin` lies below every value of `yieldMetric` on
`Xbox ×ˢ Ξbox`. -/
theorem yieldMetricMin_le {d₁ d₂ : ℕ} (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ)
    {Xbox : Set (EuclideanSpace ℝ (Fin d₁))} {Ξbox : Set (EuclideanSpace ℝ (Fin d₂))}
    (hX_comp : IsCompact Xbox) (hΞ_comp : IsCompact Ξbox)
    {x : EuclideanSpace ℝ (Fin d₁)} {ξ : EuclideanSpace ℝ (Fin d₂)}
    (hx : x ∈ Xbox) (hξ : ξ ∈ Ξbox) :
    yieldMetricMin y_hat u Xbox Ξbox ≤ yieldMetric y_hat u x ξ :=
  csInf_le ((hX_comp.prod hΞ_comp).image (continuous_yieldMetric y_hat u)).bddBelow
    ⟨(x, ξ), ⟨hx, hξ⟩, rfl⟩

/-- Equivalence characterizing lower bounds on `yieldMetricMin` over compact nonempty sets. -/
theorem le_yieldMetricMin_iff {d₁ d₂ : ℕ} (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ)
    {Xbox : Set (EuclideanSpace ℝ (Fin d₁))} {Ξbox : Set (EuclideanSpace ℝ (Fin d₂))}
    (hX_comp : IsCompact Xbox) (hΞ_comp : IsCompact Ξbox)
    (hX_ne : Xbox.Nonempty) (hΞ_ne : Ξbox.Nonempty) (c : ℝ) :
    c ≤ yieldMetricMin y_hat u Xbox Ξbox ↔
      ∀ x ∈ Xbox, ∀ ξ ∈ Ξbox, c ≤ yieldMetric y_hat u x ξ := by
  refine ⟨fun hc x hx ξ hξ ↦ hc.trans (yieldMetricMin_le y_hat u hX_comp hΞ_comp hx hξ), fun h ↦ ?_⟩
  obtain ⟨x₀, hx₀, ξ₀, hξ₀, heq⟩ := exists_yieldMetricMin_eq y_hat u hX_comp hΞ_comp hX_ne hΞ_ne
  rw [heq]; exact h x₀ hx₀ ξ₀ hξ₀

/-- Existence of a negative point `(x, ξ) ∈ Xbox ×ˢ Ξbox` guarantees `yieldMetricMin < 0`. -/
theorem yieldMetricMin_lt_zero_of_exists {d₁ d₂ : ℕ} (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (u : ℝ) {Xbox : Set (EuclideanSpace ℝ (Fin d₁))} {Ξbox : Set (EuclideanSpace ℝ (Fin d₂))}
    (hX_comp : IsCompact Xbox) (hΞ_comp : IsCompact Ξbox)
    (hneg : ∃ x ∈ Xbox, ∃ ξ ∈ Ξbox, yieldMetric y_hat u x ξ < 0) :
    yieldMetricMin y_hat u Xbox Ξbox < 0 := by
  obtain ⟨x, hx, ξ, hξ, hlt⟩ := hneg
  exact (yieldMetricMin_le y_hat u hX_comp hΞ_comp hx hξ).trans_lt hlt

/-- If a kinship risk integral at `x ∈ Xbox` is strictly below `1` under a probability measure
almost surely supported on compact `Ξbox`, then `yieldMetricMin < 0`. -/
theorem yieldMetricMin_lt_zero_of_riskIntegral_lt_one {d₁ d₂ : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d₂))} [IsProbabilityMeasure μ]
    (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ)
    {Xbox : Set (EuclideanSpace ℝ (Fin d₁))} {Ξbox : Set (EuclideanSpace ℝ (Fin d₂))}
    (hX_comp : IsCompact Xbox) (hΞ_comp : IsCompact Ξbox)
    (hΞ_ae : ∀ᵐ ξ ∂μ, ξ ∈ Ξbox) {κ : ℝ → ℝ} (hκ : IsKinshipFunction κ)
    {x : EuclideanSpace ℝ (Fin d₁)} (hx : x ∈ Xbox)
    (hint : Integrable (fun ξ ↦ κ (yieldMetric y_hat u x ξ)) μ)
    (hrisk : riskIntegral μ κ (yieldMetric y_hat u) x < 1) :
    yieldMetricMin y_hat u Xbox Ξbox < 0 := by
  by_contra hge; push Not at hge
  have hae_one : ∀ᵐ ξ ∂μ, (1 : ℝ) ≤ κ (yieldMetric y_hat u x ξ) := by
    filter_upwards [hΞ_ae] with ξ hξ
    exact hκ.one_le_of_nonneg (hge.trans (yieldMetricMin_le y_hat u hX_comp hΞ_comp hx hξ))
  have h1 : (1 : ℝ) ≤ riskIntegral μ κ (yieldMetric y_hat u) x := by
    rw [riskIntegral_def]
    calc (1 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d₂), (1 : ℝ) ∂μ := by simp
      _ ≤ ∫ ξ, κ (yieldMetric y_hat u x ξ) ∂μ := integral_mono_ae (integrable_const _) hint hae_one
  linarith

private lemma neg_one_le_neg_inv_mul {υmin v : ℝ} (hmin : υmin < 0) (hle : υmin ≤ v) :
    -1 ≤ -(1 / υmin) * v := by
  have hpos : 0 < -(1 / υmin) := neg_pos.mpr (one_div_neg.mpr hmin)
  have hmul := mul_le_mul_of_nonneg_left hle hpos.le
  have heq : -(1 / υmin) * υmin = -1 := by rw [neg_mul, one_div, inv_mul_cancel₀ hmin.ne]
  linarith

private lemma neg_inv_mul_pos_iff {υmin v : ℝ} (hmin : υmin < 0) : 0 < -(1 / υmin) * v ↔ 0 < v :=
  mul_pos_iff_of_pos_left (neg_pos.mpr (one_div_neg.mpr hmin))

private lemma neg_inv_mul_le_zero_iff {υmin v : ℝ} (hmin : υmin < 0) :
    -(1 / υmin) * v ≤ 0 ↔ v ≤ 0 := by
  have hpos : 0 < -(1 / υmin) := neg_pos.mpr (one_div_neg.mpr hmin)
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hpos.le h⟩

/-- Polynomial scaled yield metric `-(1 / υmin) * (y_hat - C u)`. -/
noncomputable def scaledYieldMetric {d₁ d₂ : ℕ} (υmin : ℝ)
    (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ) : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ :=
  MvPolynomial.C (-(1 / υmin)) * (y_hat - MvPolynomial.C u)

/-- Definitional formula for `scaledYieldMetric`. -/
theorem scaledYieldMetric_def {d₁ d₂ : ℕ} (υmin : ℝ)
    (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ) :
    scaledYieldMetric υmin y_hat u =
      MvPolynomial.C (-(1 / υmin)) * (y_hat - MvPolynomial.C u) := rfl

/-- Real evaluation `-(1 / υmin) * (y_hat(x, ξ) - u)` of the scaled yield metric. -/
noncomputable def scaledYieldEval {d₁ d₂ : ℕ} (υmin : ℝ)
    (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (ξ : EuclideanSpace ℝ (Fin d₂)) : ℝ :=
  -(1 / υmin) * (surrogateEval y_hat x ξ - u)

/-- Definitional formula for `scaledYieldEval`. -/
theorem scaledYieldEval_def {d₁ d₂ : ℕ} (υmin : ℝ)
    (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (ξ : EuclideanSpace ℝ (Fin d₂)) :
    scaledYieldEval υmin y_hat u x ξ = -(1 / υmin) * (surrogateEval y_hat x ξ - u) := rfl

/-- Pointwise agreement between `scaledYieldEval` and `surrogateEval (scaledYieldMetric ...)`. -/
theorem scaledYieldEval_eq_surrogateEval {d₁ d₂ : ℕ} (υmin : ℝ)
    (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (ξ : EuclideanSpace ℝ (Fin d₂)) :
    scaledYieldEval υmin y_hat u x ξ = surrogateEval (scaledYieldMetric υmin y_hat u) x ξ := by
  simp [scaledYieldEval_def, scaledYieldMetric_def]

/-- Scaling and shifting do not raise the total degree of `y_hat`. -/
theorem totalDegree_scaledYieldMetric_le {d₁ d₂ : ℕ} (υmin : ℝ)
    (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ) :
    (scaledYieldMetric υmin y_hat u).totalDegree ≤ y_hat.totalDegree := by
  rw [scaledYieldMetric_def]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact totalDegree_yieldMetricPoly_le y_hat u

/-- Joint continuity of `scaledYieldEval`. -/
@[continuity, fun_prop] theorem continuous_scaledYieldEval {d₁ d₂ : ℕ} (υmin : ℝ)
    (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ) : Continuous
      (fun z : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
        scaledYieldEval υmin y_hat u z.1 z.2) :=
  continuous_const.mul (continuous_yieldMetric y_hat u)

/-- Continuity of `scaledYieldEval υmin y_hat u x` in `ξ`. -/
@[continuity, fun_prop] theorem continuous_scaledYieldEval_right {d₁ d₂ : ℕ} (υmin : ℝ)
    (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ) (x : EuclideanSpace ℝ (Fin d₁)) :
    Continuous (scaledYieldEval υmin y_hat u x) :=
  continuous_const.mul (continuous_yieldMetric_right y_hat u x)

/-- Measurability of `scaledYieldEval υmin y_hat u x` in `ξ`. -/
theorem measurable_scaledYieldEval_right {d₁ d₂ : ℕ} (υmin : ℝ)
    (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ) (x : EuclideanSpace ℝ (Fin d₁)) :
    Measurable (scaledYieldEval υmin y_hat u x) :=
  (continuous_scaledYieldEval_right υmin y_hat u x).measurable

/-- Pointwise `-1` lower bound for `scaledYieldEval` when `υmin < 0` and
`υmin ≤ yieldMetric y_hat u x ξ`. -/
theorem neg_one_le_scaledYieldEval_of_le {d₁ d₂ : ℕ} {υmin : ℝ}
    {y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ} {u : ℝ}
    {x : EuclideanSpace ℝ (Fin d₁)} {ξ : EuclideanSpace ℝ (Fin d₂)}
    (hmin : υmin < 0) (hle : υmin ≤ yieldMetric y_hat u x ξ) :
    -1 ≤ scaledYieldEval υmin y_hat u x ξ := neg_one_le_neg_inv_mul hmin hle

/-- On compact boxes `Xbox` and `Ξbox` with `yieldMetricMin y_hat u Xbox Ξbox < 0`, scaling by
`υmin = yieldMetricMin y_hat u Xbox Ξbox` ensures `-1 ≤ scaledYieldEval υmin y_hat u x ξ`
everywhere on `Xbox ×ˢ Ξbox`. -/
theorem neg_one_le_scaledYieldEval_on_box {d₁ d₂ : ℕ} (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (u : ℝ) {Xbox : Set (EuclideanSpace ℝ (Fin d₁))} {Ξbox : Set (EuclideanSpace ℝ (Fin d₂))}
    (hX_comp : IsCompact Xbox) (hΞ_comp : IsCompact Ξbox)
    (hmin : yieldMetricMin y_hat u Xbox Ξbox < 0)
    {x : EuclideanSpace ℝ (Fin d₁)} {ξ : EuclideanSpace ℝ (Fin d₂)}
    (hx : x ∈ Xbox) (hξ : ξ ∈ Ξbox) :
    -1 ≤ scaledYieldEval (yieldMetricMin y_hat u Xbox Ξbox) y_hat u x ξ :=
  neg_one_le_scaledYieldEval_of_le hmin (yieldMetricMin_le y_hat u hX_comp hΞ_comp hx hξ)

/-- Equivalence of positive failure events under scaling when `υmin < 0`. -/
theorem scaledYieldEval_pos_iff {d₁ d₂ : ℕ} {υmin : ℝ}
    {y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ} {u : ℝ}
    {x : EuclideanSpace ℝ (Fin d₁)} {ξ : EuclideanSpace ℝ (Fin d₂)} (hmin : υmin < 0) :
    0 < scaledYieldEval υmin y_hat u x ξ ↔ u < surrogateEval y_hat x ξ := by
  rw [scaledYieldEval_def, neg_inv_mul_pos_iff hmin, sub_pos]

/-- Equivalence of feasibility events under scaling when `υmin < 0`. -/
theorem scaledYieldEval_le_zero_iff {d₁ d₂ : ℕ} {υmin : ℝ}
    {y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ} {u : ℝ}
    {x : EuclideanSpace ℝ (Fin d₁)} {ξ : EuclideanSpace ℝ (Fin d₂)} (hmin : υmin < 0) :
    scaledYieldEval υmin y_hat u x ξ ≤ 0 ↔ surrogateEval y_hat x ξ ≤ u := by
  rw [scaledYieldEval_def, neg_inv_mul_le_zero_iff hmin, sub_nonpos]

/-- Exact equality of failure events `{ξ | 0 < scaledYieldEval ...} = {ξ | u < surrogateEval ...}`
when `υmin < 0`. -/
theorem set_scaledYieldEval_pos_eq {d₁ d₂ : ℕ} {υmin : ℝ}
    (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ) (x : EuclideanSpace ℝ (Fin d₁))
    (hmin : υmin < 0) :
    {ξ : EuclideanSpace ℝ (Fin d₂) | 0 < scaledYieldEval υmin y_hat u x ξ} =
      {ξ : EuclideanSpace ℝ (Fin d₂) | u < surrogateEval y_hat x ξ} := by
  ext ξ; exact scaledYieldEval_pos_iff hmin

/-- Exact equality of feasibility events
`{ξ | scaledYieldEval ... ≤ 0} = {ξ | surrogateEval ... ≤ u}` when `υmin < 0`. -/
theorem set_scaledYieldEval_le_zero_eq {d₁ d₂ : ℕ} {υmin : ℝ}
    (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ) (x : EuclideanSpace ℝ (Fin d₁))
    (hmin : υmin < 0) :
    {ξ : EuclideanSpace ℝ (Fin d₂) | scaledYieldEval υmin y_hat u x ξ ≤ 0} =
      {ξ : EuclideanSpace ℝ (Fin d₂) | surrogateEval y_hat x ξ ≤ u} := by
  ext ξ; exact scaledYieldEval_le_zero_iff hmin

end YieldMetricScaling

/-! ### Kinship composition, fixed-design slicing, and degree `ρ * p` -/

section KinshipComposite

/-- Composition of a univariate polynomial kinship function `κ : ℝ[X]` with a joint multivariate
polynomial `Q : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ`. -/
noncomputable def kinshipComposite {d₁ d₂ : ℕ} (κ : ℝ[X])
    (Q : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ :=
  Polynomial.aeval Q κ

/-- Definitional formula for `kinshipComposite`. -/
theorem kinshipComposite_def {d₁ d₂ : ℕ} (κ : ℝ[X])
    (Q : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) :
    kinshipComposite κ Q = Polynomial.aeval Q κ := rfl

/-- Evaluation formula for `kinshipComposite`:
`surrogateEval (kinshipComposite κ Q) x ξ = κ.eval (surrogateEval Q x ξ)`. -/
@[simp]
theorem surrogateEval_kinshipComposite {d₁ d₂ : ℕ} (κ : ℝ[X])
    (Q : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (ξ : EuclideanSpace ℝ (Fin d₂)) :
    surrogateEval (kinshipComposite κ Q) x ξ = κ.eval (surrogateEval Q x ξ) := by
  conv_lhs => rw [kinshipComposite_def, κ.as_sum_range_C_mul_X_pow]
  conv_rhs => rw [κ.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
    Polynomial.aeval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, surrogateEval_sum, surrogateEval_mul, surrogateEval_C,
    surrogateEval_pow]

/-- Degree bound for polynomial kinship composition:
`(kinshipComposite κ Q).totalDegree ≤ κ.natDegree * Q.totalDegree`. -/
theorem totalDegree_kinshipComposite_le {d₁ d₂ : ℕ} (κ : ℝ[X])
    (Q : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) :
    (kinshipComposite κ Q).totalDegree ≤ κ.natDegree * Q.totalDegree := by
  rw [kinshipComposite_def]
  conv_lhs => rw [κ.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
    Polynomial.aeval_X]
  refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
  have hk_le : k ≤ κ.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine (MvPolynomial.totalDegree_mul (MvPolynomial.C (κ.coeff k)) (Q ^ k)).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_pow Q k).trans (Nat.mul_le_mul_right Q.totalDegree hk_le)

/-- Degree bound `ρ * p` when `IsPolyKinship ρ κ` and `Q.totalDegree ≤ p`. -/
theorem totalDegree_kinshipComposite_le_of_isPolyKinship {d₁ d₂ ρ p : ℕ} {κ : ℝ[X]}
    (hκ : IsPolyKinship ρ κ) {Q : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ} (hQ : Q.totalDegree ≤ p) :
    (kinshipComposite κ Q).totalDegree ≤ ρ * p :=
  (totalDegree_kinshipComposite_le κ Q).trans (Nat.mul_le_mul hκ.natDegree_le hQ)

/-- Fixing the design parameter `x : EuclideanSpace ℝ (Fin d₁)` maps a joint surrogate polynomial
`P : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ` to a polynomial in the uncertainty variables `Fin d₂`. -/
noncomputable def restrictXi {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁)) :
    MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ →ₐ[ℝ] MvPolynomial (Fin d₂) ℝ :=
  MvPolynomial.aeval (Sum.elim (fun i ↦ MvPolynomial.C (x i)) MvPolynomial.X)

/-- Definitional formula for `restrictXi`. -/
theorem restrictXi_def {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁))
    (P : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) :
    restrictXi x P =
      MvPolynomial.aeval (Sum.elim (fun i ↦ MvPolynomial.C (x i)) MvPolynomial.X) P := rfl

/-- Evaluating `restrictXi x P` at `ξ` agrees with `surrogateEval P x ξ`. -/
@[simp]
theorem eval_restrictXi {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁))
    (P : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (ξ : EuclideanSpace ℝ (Fin d₂)) :
    MvPolynomial.eval (⇑ξ) (restrictXi x P) = surrogateEval P x ξ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, surrogateEval_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, hp, surrogateEval_mul]
    congr 1
    cases s <;> simp [restrictXi_def, surrogateEval_X_inl, surrogateEval_X_inr]

/-- Fixing `x` does not raise the total degree: `(restrictXi x P).totalDegree ≤ P.totalDegree`. -/
theorem totalDegree_restrictXi_le {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁))
    (P : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) :
    (restrictXi x P).totalDegree ≤ P.totalDegree := by
  have hf : ∀ s : Fin d₁ ⊕ Fin d₂,
      (Sum.elim (fun i ↦ MvPolynomial.C (x i)) MvPolynomial.X s :
        MvPolynomial (Fin d₂) ℝ).totalDegree ≤ 1 := by
    intro s; cases s <;> simp
  have hmem : P ∈ MvPolynomial.restrictTotalDegree (Fin d₁ ⊕ Fin d₂) ℝ P.totalDegree :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl
  exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
    (MvPolynomial.aeval_mem_restrictTotalDegree hf hmem)

/-- For fixed `x`, the kinship risk integrand `ξ ↦ κ.eval (scaledYieldEval υmin y_hat u x ξ)` as
a polynomial in `MvPolynomial (Fin d₂) ℝ`. -/
noncomputable def riskIntegrandPoly {d₁ d₂ : ℕ} (κ : ℝ[X]) (υmin : ℝ)
    (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) : MvPolynomial (Fin d₂) ℝ :=
  restrictXi x (kinshipComposite κ (scaledYieldMetric υmin y_hat u))

/-- Definitional formula for `riskIntegrandPoly`. -/
theorem riskIntegrandPoly_def {d₁ d₂ : ℕ} (κ : ℝ[X]) (υmin : ℝ)
    (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) :
    riskIntegrandPoly κ υmin y_hat u x =
      restrictXi x (kinshipComposite κ (scaledYieldMetric υmin y_hat u)) := rfl

/-- Pointwise evaluation of `riskIntegrandPoly`. -/
@[simp]
theorem eval_riskIntegrandPoly {d₁ d₂ : ℕ} (κ : ℝ[X]) (υmin : ℝ)
    (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (ξ : EuclideanSpace ℝ (Fin d₂)) :
    MvPolynomial.eval (⇑ξ) (riskIntegrandPoly κ υmin y_hat u x) =
      κ.eval (scaledYieldEval υmin y_hat u x ξ) := by
  rw [riskIntegrandPoly_def, eval_restrictXi, surrogateEval_kinshipComposite,
    scaledYieldEval_eq_surrogateEval]

/-- Degree bound
`(riskIntegrandPoly κ υmin y_hat u x).totalDegree ≤ κ.natDegree * y_hat.totalDegree`. -/
theorem totalDegree_riskIntegrandPoly_le {d₁ d₂ : ℕ} (κ : ℝ[X]) (υmin : ℝ)
    (y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ) (u : ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) :
    (riskIntegrandPoly κ υmin y_hat u x).totalDegree ≤ κ.natDegree * y_hat.totalDegree := by
  rw [riskIntegrandPoly_def]
  exact (totalDegree_restrictXi_le x _).trans ((totalDegree_kinshipComposite_le κ _).trans
    (Nat.mul_le_mul_left κ.natDegree (totalDegree_scaledYieldMetric_le υmin y_hat u)))

/-- When `IsPolyKinship ρ κ` and `y_hat.totalDegree ≤ p`, the risk integrand polynomial in `ξ`
has total degree at most `ρ * p`. -/
theorem totalDegree_riskIntegrandPoly_le_of_isPolyKinship {d₁ d₂ ρ p : ℕ} {κ : ℝ[X]}
    (hκ : IsPolyKinship ρ κ) (υmin : ℝ)
    {y_hat : MvPolynomial (Fin d₁ ⊕ Fin d₂) ℝ} (hy : y_hat.totalDegree ≤ p) (u : ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) :
    (riskIntegrandPoly κ υmin y_hat u x).totalDegree ≤ ρ * p :=
  (totalDegree_riskIntegrandPoly_le κ υmin y_hat u x).trans (Nat.mul_le_mul hκ.natDegree_le hy)

end KinshipComposite

end Papers.arxiv_2107_12593
