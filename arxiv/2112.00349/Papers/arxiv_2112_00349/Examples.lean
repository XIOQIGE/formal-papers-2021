module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Ciesielski, Grzegorz Lewicki,
   "Admissibility of Frechet spaces", arXiv:2112.00349, https://arxiv.org/abs/2112.00349.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00349.ModularFixedPoints
public import Papers.arxiv_2112_00349.MetricApproximationCorollaries
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Order-Continuous Banach Function Spaces and Köthe–Bochner Spaces (Examples 3.7–3.8)

This module formalizes Section 3, Examples 3.7 and 3.8 (lines 692–699) of Maciej Ciesielski and
Grzegorz Lewicki, *"Admissibility of Frechet spaces"* (`arXiv:2112.00349v1`), together with concrete
$L^p$ instantiations (`1 ≤ p < ∞`), under standard Lean axioms:

1. **Banach Function Spaces on General Measure Spaces (`MeasurableBanachFunctionSpace`)**:
   We formalize Banach function spaces over arbitrary measure spaces `(T, μ)` (including lattice
   monotonicity, Riesz–Fischer pointwise summability of norm-summable nonnegative series, and
   compatibility with symmetric Banach function spaces on $I = [0, \alpha)$).
2. **Köthe–Bochner Spaces and Repaired Examples 3.7–3.8 (`kotheBochnerSubmodule`,
   `isFrechetFSpace_kotheBochner`, `isFAdmissible_kotheBochner`, `isFAdmissible_measurableBFS`)**:
   For any order-continuous Banach function space `E` over `(T, μ)` and any Banach space `W` over
   `𝕜`, `E(W)` is a complete $F$-space (`IsFrechetFSpace`) and satisfies Definition 3.2
   (`IsFAdmissible`) — hence is Klee admissible by Theorem 3.4 whenever `μ` is $\sigma$-finite —
   provided either `μ Set.univ < ⊤` or indicator norms in `E` detect measure convergence to zero
   (in particular for all symmetric spaces on $I = [0, \alpha)$ and all unweighted $L^p(T, \mu; W)$
   spaces with `1 ≤ p < ∞`).

## Main declarations

* `Papers.arxiv_2112_00349.MeasurableBanachFunctionSpace`,
  `Papers.arxiv_2112_00349.IsOrderContinuousBFS`,
  `Papers.arxiv_2112_00349.instMeasurableBFSOfSymmetric`,
  `Papers.arxiv_2112_00349.tendsto_measure_of_tendsto_indicator_symmetric`: Banach function spaces
  over general measure spaces and symmetric-space specialization.
* `Papers.arxiv_2112_00349.kotheBochnerSubmodule`,
  `Papers.arxiv_2112_00349.kotheBochnerFNorm`,
  `Papers.arxiv_2112_00349.isFrechetFSpace_kotheBochner`,
  `Papers.arxiv_2112_00349.isFAdmissible_kotheBochner`,
  `Papers.arxiv_2112_00349.isAdmissibleSpace_kotheBochner`,
  `Papers.arxiv_2112_00349.isFAdmissible_measurableBFS`: repaired Examples 3.7 and 3.8.
* `Papers.arxiv_2112_00349.instMeasurableBFSLp`,
  `Papers.arxiv_2112_00349.isOrderContinuousBFS_lp`,
  `Papers.arxiv_2112_00349.isFAdmissible_bochnerLp`,
  `Papers.arxiv_2112_00349.isAdmissibleSpace_bochnerLp`,
  `Papers.arxiv_2112_00349.isAdmissibleSpace_scalarLp`: unconditional Bochner and scalar
  $L^p(T, \mu; W)$ admissibility for `1 ≤ p < ∞`.

## Source correspondence

* Section 3, Example 3.7 (lines 693–695) -> `MeasurableBanachFunctionSpace`,
  `isFAdmissible_measurableBFS`, `isAdmissibleSpace_scalarLp`
* Section 3, Example 3.8 (lines 697–699) -> `kotheBochnerSubmodule`, `kotheBochnerFNorm`,
  `isFrechetFSpace_kotheBochner`, `isFAdmissible_kotheBochner`, `isAdmissibleSpace_bochnerLp`

## Formalization notes

In `arXiv:2112.00349v1`, Section 3, Examples 3.7 and 3.8 (lines 693–699) claim over an arbitrary
$\sigma$-finite measure space $(T, \Sigma, \mu)$ that if $E \subset L^0(T, \Sigma, \mu)$ is an
order-continuous Banach function space, then for $t \in \mathbb{R} \setminus \{0\}$ (or
$x \in X \setminus \{0\}$) and measurable sets $(A_n)$, $\mu(A_n) \to 0$ if and only if
$\|t \chi_{A_n}\|_E \to 0$. When $\mu(T) = \infty$, the reverse implication can fail even when $E$
satisfies all five Bennett–Sharpley axioms `(P1)–(P5)` and order continuity: on
$(\mathbb{N}, \mathrm{count})$, $E = \ell^1(\mathbb{N}, 2^{-n})$ (`weightedL1Count`) has
$\|\chi_{\{n\}}\|_E = 2^{-n} \to 0$ while $\mathrm{count}(\{n\}) = 1 \not\to 0$
(`weightedL1Count_counterexample`, `weightedL1Count_not_isFAdmissible`). Both examples hold whenever
$\mu(T) < \infty$ or indicator norms in $E$ detect measure convergence to zero
(`isFAdmissible_measurableBFS`, `isFAdmissible_kotheBochner`).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2112_00349

/-! ### Banach Function Spaces on General Measure Spaces -/

/-- A Banach function space over a general measure space `(T, μ)`: a complete real normed space
linearly and injectively embedded into `T →ₘ[μ] ℝ`, satisfying the lattice ideal property,
possessing a $\mu$-almost everywhere strictly positive element, and containing all finite-measure
simple functions (`simpleFiniteSupport ℝ μ ℝ`). -/
class MeasurableBanachFunctionSpace {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] where
  /-- Linear embedding into equivalence classes of measurable real functions. -/
  toL0 : E →ₗ[ℝ] (T →ₘ[μ] ℝ)
  /-- Injectivity of `toL0`. -/
  toL0_injective : Injective toL0
  /-- Lattice ideal property and norm monotonicity. -/
  ideal : ∀ (f : T →ₘ[μ] ℝ) (y : E),
    (∀ᵐ t ∂μ, |f t| ≤ |toL0 y t|) → ∃ x : E, toL0 x = f ∧ ‖x‖ ≤ ‖y‖
  /-- Almost everywhere strictly positive element. -/
  exists_strictly_pos : ∃ u : E, ∀ᵐ t ∂μ, 0 < toL0 u t
  /-- Containment of finite-support simple functions (Bennett–Sharpley axiom `(P4)`). -/
  simple_le : simpleFiniteSupport ℝ μ ℝ ≤ LinearMap.range toL0

namespace MeasurableBanachFunctionSpace

/-- Indicator element $\chi_A \in E$ of a measurable set $A$ of finite measure. -/
noncomputable def indicator {T : Type*} [MeasurableSpace T] (μ : Measure T) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableBanachFunctionSpace μ E]
    (A : Set T) (hA : MeasurableSet A) (hμA : μ A < ⊤) : E :=
  (simple_le (aeIndicator_mem_simpleFiniteSupport ℝ μ ℝ hA hμA 1)).choose

section GeneralAPI

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableBanachFunctionSpace μ E]

theorem norm_le_of_abs_le_ae {x y : E}
    (h : ∀ᵐ t ∂μ, |toL0 (μ := μ) x t| ≤ |toL0 (μ := μ) y t|) : ‖x‖ ≤ ‖y‖ := by
  obtain ⟨x', hx', hle⟩ := ideal (toL0 (μ := μ) x) y h
  rwa [toL0_injective (μ := μ) hx'] at hle

/-- Unique element of `E` representing a function in `LinearMap.range (toL0 (μ := μ))`. -/
noncomputable def ofMemRange {f : T →ₘ[μ] ℝ}
    (hf : f ∈ LinearMap.range (toL0 (μ := μ) (E := E))) : E :=
  hf.choose

@[simp, grind =]
theorem toL0_ofMemRange {f : T →ₘ[μ] ℝ}
    (hf : f ∈ LinearMap.range (toL0 (μ := μ) (E := E))) :
    toL0 (μ := μ) (ofMemRange hf) = f :=
  hf.choose_spec

@[simp, grind =]
theorem ofMemRange_toL0 (x : E) :
    ofMemRange (LinearMap.mem_range_self (toL0 (μ := μ) (E := E)) x) = x :=
  toL0_injective (μ := μ) (toL0_ofMemRange _)

@[simp, grind =]
theorem toL0_indicator (A : Set T) (hA : MeasurableSet A) (hμA : μ A < ⊤) :
    toL0 (μ := μ) (indicator μ E A hA hμA) = aeIndicator μ A hA (1 : ℝ) :=
  (simple_le (aeIndicator_mem_simpleFiniteSupport ℝ μ ℝ hA hμA 1)).choose_spec

/-- Riesz–Fischer pointwise summability in a Banach function space: any norm-summable sequence of
$\mu$-a.e. nonnegative elements in `E` has $\mu$-a.e. finite sum bounded by
`|toL0 (∑' n, gn n)|`. -/
theorem ae_tsum_le_of_summable_norm {gn : ℕ → E}
    (hnn : ∀ n, ∀ᵐ t ∂μ, 0 ≤ toL0 (μ := μ) (gn n) t)
    (hsum : Summable (fun n ↦ ‖gn n‖)) :
    let v : E := ∑' n, gn n
    (∀ᵐ t ∂μ, Summable (fun n ↦ toL0 (μ := μ) (gn n) t)) ∧
      ∀ᵐ t ∂μ, (∑' n, toL0 (μ := μ) (gn n) t) ≤ |toL0 (μ := μ) v t| := by
  intro v
  let S : ℕ → E := fun N ↦ ∑ k ∈ Finset.range N, gn k
  have hS_lim : Tendsto S atTop (𝓝 v) := hsum.of_norm.hasSum.tendsto_sum_nat
  have hS_ae : ∀ N, (toL0 (μ := μ) (S N) : T → ℝ) =ᵐ[μ]
      fun t ↦ ∑ k ∈ Finset.range N, toL0 (μ := μ) (gn k) t := by
    intro N; induction N with
    | zero =>
      dsimp [S]; rw [map_zero]
      filter_upwards [AEEqFun.coeFn_zero (α := T) (β := ℝ) (μ := μ)] with t ht
      simp [ht]
    | succ N ih =>
      dsimp [S] at ih ⊢
      rw [Finset.sum_range_succ, map_add]
      filter_upwards [AEEqFun.coeFn_add (toL0 (μ := μ) (∑ k ∈ Finset.range N, gn k))
        (toL0 (μ := μ) (gn N)), ih] with t hadd hi
      rw [hadd, Pi.add_apply, hi, Finset.sum_range_succ]
  have hS_le_v : ∀ N, ∀ᵐ t ∂μ, toL0 (μ := μ) (S N) t ≤ |toL0 (μ := μ) v t| := by
    intro N
    change μ {t : T | ¬ toL0 (μ := μ) (S N) t ≤ |toL0 (μ := μ) v t|} = 0
    simp only [not_le]
    by_contra hpos_bad
    obtain ⟨u, hu⟩ := exists_strictly_pos (μ := μ) (E := E)
    let F : ℕ × ℕ → Set T := fun p ↦
      {t : T | |toL0 (μ := μ) v t| + 1 / ((p.1 : ℝ) + 1) ≤ toL0 (μ := μ) (S N) t} ∩
        {t : T | 1 / ((p.2 : ℝ) + 1) ≤ toL0 (μ := μ) u t}
    have hFm : ∀ p, MeasurableSet (F p) := fun p ↦
      (measurableSet_le ((continuous_abs.measurable.comp (toL0 (μ := μ) v).measurable).add
        measurable_const) (toL0 (μ := μ) (S N)).measurable).inter
        (measurableSet_le measurable_const (toL0 (μ := μ) u).measurable)
    have hsub : ({t : T | |toL0 (μ := μ) v t| < toL0 (μ := μ) (S N) t} ∩
        {t : T | 0 < toL0 (μ := μ) u t}) ⊆ ⋃ p : ℕ × ℕ, F p := by
      rintro t ⟨ht1, ht2⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr ht1)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < toL0 (μ := μ) u t from ht2)
      exact Set.mem_iUnion.mpr ⟨(m, k), ⟨by dsimp; linarith, hk.le⟩⟩
    have hmu_inter : μ ({t : T | |toL0 (μ := μ) v t| < toL0 (μ := μ) (S N) t} ∩
        {t : T | 0 < toL0 (μ := μ) u t}) ≠ 0 := by
      have hae_eq : ({t : T | |toL0 (μ := μ) v t| < toL0 (μ := μ) (S N) t} ∩
          {t : T | 0 < toL0 (μ := μ) u t} : Set T) =ᵐ[μ]
          {t : T | |toL0 (μ := μ) v t| < toL0 (μ := μ) (S N) t} := by
        filter_upwards [hu] with t htu
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, htu⟩⟩
      rwa [measure_congr hae_eq]
    obtain ⟨p, hp_pos⟩ : ∃ p : ℕ × ℕ, 0 < μ (F p) := by
      by_contra! h0
      exact hmu_inter (measure_mono_null hsub
        (measure_iUnion_null_iff.mpr fun p ↦ le_antisymm (h0 p) zero_le))
    obtain ⟨ep, hep, -⟩ := ideal (aeIndicator μ (F p) (hFm p) (1 : ℝ))
      (((p.2 : ℝ) + 1) • u) (by
        rw [map_smul]
        filter_upwards [aeIndicator_coeFn μ (F p) (hFm p) (1 : ℝ),
          AEEqFun.coeFn_smul ((p.2 : ℝ) + 1) (toL0 (μ := μ) u)] with t hind hsm
        rw [hind, hsm, Pi.smul_apply, smul_eq_mul]
        by_cases ht : t ∈ F p
        · rw [Set.indicator_of_mem ht, abs_one, abs_mul, abs_of_pos (by positivity)]
          have h2 : 1 ≤ ((p.2 : ℝ) + 1) * toL0 (μ := μ) u t :=
            (div_le_iff₀' (by positivity)).mp ht.2
          exact h2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
        · rw [Set.indicator_of_notMem ht, abs_zero]; positivity)
    have hep_pos : 0 < ‖ep‖ := by
      rw [norm_pos_iff]
      intro hep0
      have h0 : aeIndicator μ (F p) (hFm p) (1 : ℝ) = 0 := by
        rw [← hep, hep0, map_zero]
      rcases (aeIndicator_eq_zero_iff μ (hFm p) (1 : ℝ)).mp h0 with hmu0 | h10
      · exact hp_pos.ne' hmu0
      · exact one_ne_zero h10
    let δ : ℝ := 1 / ((p.1 : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    have hle_M : ∀ M ≥ N, δ * ‖ep‖ ≤ ‖S M - v‖ := by
      intro M hMN
      rw [show δ * ‖ep‖ = ‖δ • ep‖ by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]]
      refine norm_le_of_abs_le_ae (μ := μ) ?_
      rw [map_smul, map_sub, hep]
      filter_upwards [AEEqFun.coeFn_smul δ (aeIndicator μ (F p) (hFm p) (1 : ℝ)),
        aeIndicator_coeFn μ (F p) (hFm p) (1 : ℝ),
        AEEqFun.coeFn_sub (toL0 (μ := μ) (S M)) (toL0 (μ := μ) v),
        hS_ae M, hS_ae N, ae_all_iff.mpr hnn] with t hsm hind hsub_mv hSM hSN hnnt
      rw [hsm, Pi.smul_apply, smul_eq_mul, hind, hsub_mv, Pi.sub_apply]
      by_cases ht : t ∈ F p
      · rw [Set.indicator_of_mem ht, mul_one, abs_of_pos hδ]
        have hmono_sum : toL0 (μ := μ) (S N) t ≤ toL0 (μ := μ) (S M) t := by
          rw [hSN, hSM]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun k _ _ ↦ hnnt k
        have hvt : |toL0 (μ := μ) v t| + δ ≤ toL0 (μ := μ) (S M) t := ht.1.trans hmono_sum
        linarith [le_abs_self (toL0 (μ := μ) v t), le_abs_self (toL0 (μ := μ) (S M) t -
          toL0 (μ := μ) v t)]
      · rw [Set.indicator_of_notMem ht, mul_zero, abs_zero]; exact abs_nonneg _
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hS_lim (δ * ‖ep‖) (mul_pos hδ hep_pos)
    have hlt := hM₀ (max N M₀) (le_max_right N M₀)
    rw [dist_eq_norm] at hlt
    linarith [hle_M (max N M₀) (le_max_left N M₀)]
  have hae_all : ∀ᵐ t ∂μ, (∀ n, 0 ≤ toL0 (μ := μ) (gn n) t) ∧
      ∀ N, ∑ k ∈ Finset.range N, toL0 (μ := μ) (gn k) t ≤ |toL0 (μ := μ) v t| := by
    filter_upwards [ae_all_iff.mpr hnn, ae_all_iff.mpr hS_ae, ae_all_iff.mpr hS_le_v]
      with t h1 h2 h3
    exact ⟨h1, fun N ↦ (h2 N) ▸ (h3 N)⟩
  refine ⟨hae_all.mono fun t ⟨h1, h2⟩ ↦ summable_of_sum_range_le h1 h2,
    hae_all.mono fun t ⟨h1, h2⟩ ↦ (summable_of_sum_range_le h1 h2).tsum_le_of_sum_range_le h2⟩

end GeneralAPI

end MeasurableBanachFunctionSpace

/-- Order continuity (`E ∈ (OC)`) of a `MeasurableBanachFunctionSpace μ E`. -/
@[expose]
def IsOrderContinuousBFS {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableBanachFunctionSpace μ E] : Prop :=
  ∀ (x : E) (xn : ℕ → E),
    (∀ n, ∀ᵐ t ∂μ, 0 ≤ MeasurableBanachFunctionSpace.toL0 (μ := μ) (xn n) t ∧
      MeasurableBanachFunctionSpace.toL0 (μ := μ) (xn n) t ≤
        |MeasurableBanachFunctionSpace.toL0 (μ := μ) x t|) →
    (∀ᵐ t ∂μ, Tendsto (fun n ↦ MeasurableBanachFunctionSpace.toL0 (μ := μ) (xn n) t)
      atTop (𝓝 0)) →
    Tendsto (fun n ↦ ‖xn n‖) atTop (𝓝 0)

theorem isOrderContinuousBFS_def {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableBanachFunctionSpace μ E] :
    IsOrderContinuousBFS μ E =
      ∀ (x : E) (xn : ℕ → E),
        (∀ n, ∀ᵐ t ∂μ, 0 ≤ MeasurableBanachFunctionSpace.toL0 (μ := μ) (xn n) t ∧
          MeasurableBanachFunctionSpace.toL0 (μ := μ) (xn n) t ≤
            |MeasurableBanachFunctionSpace.toL0 (μ := μ) x t|) →
        (∀ᵐ t ∂μ, Tendsto (fun n ↦ MeasurableBanachFunctionSpace.toL0 (μ := μ) (xn n) t)
          atTop (𝓝 0)) →
        Tendsto (fun n ↦ ‖xn n‖) atTop (𝓝 0) := by
  rfl

@[simp, grind =]
theorem isOrderContinuousBFS_iff {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableBanachFunctionSpace μ E] :
    IsOrderContinuousBFS μ E ↔
      ∀ (x : E) (xn : ℕ → E),
        (∀ n, ∀ᵐ t ∂μ, 0 ≤ MeasurableBanachFunctionSpace.toL0 (μ := μ) (xn n) t ∧
          MeasurableBanachFunctionSpace.toL0 (μ := μ) (xn n) t ≤
            |MeasurableBanachFunctionSpace.toL0 (μ := μ) x t|) →
        (∀ᵐ t ∂μ, Tendsto (fun n ↦ MeasurableBanachFunctionSpace.toL0 (μ := μ) (xn n) t)
          atTop (𝓝 0)) →
        Tendsto (fun n ↦ ‖xn n‖) atTop (𝓝 0) := by
  exact Iff.rfl

/-- Every symmetric Banach function space `E` on $I = [0, \alpha)$ (`MetricApproximation.lean`)
induces a `MeasurableBanachFunctionSpace α.measure E`. -/
noncomputable instance instMeasurableBFSOfSymmetric (α : IntervalEndpoint) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [BanachFunctionSpace α E] [IsSymmetricSpace α E] :
    MeasurableBanachFunctionSpace α.measure E where
  toL0 := BanachFunctionSpace.toL0 (α := α)
  toL0_injective := BanachFunctionSpace.toL0_injective (α := α)
  ideal := BanachFunctionSpace.ideal (α := α)
  exists_strictly_pos := BanachFunctionSpace.exists_strictly_pos (α := α)
  simple_le := by
    rw [simpleFiniteSupport_def, Submodule.span_le]
    rintro f ⟨A, hA, hμA, c, rfl⟩
    refine ⟨c • indicatorElem α E A hA hμA, ?_⟩
    rw [map_smul, toL0_indicatorElem]
    apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_smul c (AEEqFun.mk (A.indicator fun _ ↦ (1 : ℝ))
        (aestronglyMeasurable_const.indicator hA)),
      AEEqFun.coeFn_mk (A.indicator fun _ ↦ (1 : ℝ)) (aestronglyMeasurable_const.indicator hA),
      aeIndicator_coeFn α.measure A hA c] with t hsm hmk hind
    rw [hsm, Pi.smul_apply, smul_eq_mul, hmk, hind]
    by_cases ht : t ∈ A <;> simp [ht]

/-- In any symmetric Banach function space on $I = [0, \alpha)$ (including $\alpha = \infty$),
$\|\chi_{A_n}\|_E \to 0$ implies $\mu(A_n) \to 0$. -/
theorem tendsto_measure_of_tendsto_indicator_symmetric (α : IntervalEndpoint) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [BanachFunctionSpace α E] [IsSymmetricSpace α E]
    (A : ℕ → Set α.Elem) (hA : ∀ n, MeasurableSet (A n)) (hμA : ∀ n, α.measure (A n) < ⊤)
    (htend : Tendsto (fun n ↦ ‖MeasurableBanachFunctionSpace.indicator α.measure E
      (A n) (hA n) (hμA n)‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ α.measure (A n)) atTop (𝓝 0) := by
  by_contra hnot
  rw [ENNReal.tendsto_nhds_zero, not_forall] at hnot
  obtain ⟨ε, hε_raw⟩ := hnot
  rw [not_imp, Filter.not_eventually] at hε_raw
  obtain ⟨hε, hfreq⟩ := hε_raw
  let δ : ℝ≥0∞ := min ε (ENNReal.ofReal (1 / 2))
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_fin : δ < ⊤ := (min_le_right _ _).trans_lt ENNReal.ofReal_lt_top
  let B₀ : Set α.Elem := Subtype.val ⁻¹' Set.Ico (0 : ℝ) (1 / 2)
  have hB₀m : MeasurableSet B₀ := measurable_subtype_coe measurableSet_Ico
  have hB₀_eq : α.measure B₀ = ENNReal.ofReal (1 / 2) := α.measure_preimage_Ico_half
  obtain ⟨D, _, hDm, hD_meas⟩ := α.exists_subset_measure_eq (a := δ) hB₀m
    (hB₀_eq ▸ ENNReal.ofReal_ne_top) (by rw [hB₀_eq]; exact min_le_right ε _)
  have hD_fin : α.measure D < ⊤ := hD_meas ▸ hδ_fin
  let eD : E := indicatorElem α E D hDm hD_fin
  have heD_pos : 0 < ‖eD‖ := norm_indicatorElem_pos hDm (hD_meas ▸ hδ_pos) hD_fin
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend ‖eD‖ heD_pos
  obtain ⟨n, hn_gt, hn_ge⟩ := (hfreq.and_eventually (eventually_ge_atTop N₀)).exists
  have hδ_le_An : δ ≤ α.measure (A n) := (min_le_left _ _).trans (not_le.mp hn_gt).le
  obtain ⟨C, hCAn, hCm, hC_meas⟩ := α.exists_subset_measure_eq (hA n) (hμA n).ne hδ_le_An
  have hC_fin : α.measure C < ⊤ := hC_meas ▸ hδ_fin
  obtain ⟨eC, heC_L0, heC_norm⟩ := IsSymmetricSpace.mem_and_norm_eq_of_equimeasurable (α := α)
    (BanachFunctionSpace.toL0 (indicatorElem α E C hCm hC_fin)) eD
    ((areEquimeasurable_iff_distFunc α _ _).mpr fun lam hlam ↦ by
      have hdist_ind : ∀ (S : Set α.Elem) (hSm : MeasurableSet S) (hSf : α.measure S < ⊤),
          distFunc α (BanachFunctionSpace.toL0 (indicatorElem α E S hSm hSf)) lam =
            if lam < 1 then α.measure S else 0 := by
        intro S hSm hSf
        rw [toL0_indicatorElem, distFunc_def]
        have hae : ({t : α.Elem | lam < |(AEEqFun.mk (S.indicator fun _ ↦ (1 : ℝ))
            (aestronglyMeasurable_const.indicator hSm) : α.Elem →ₘ[α.measure] ℝ) t|} :
            Set α.Elem) =ᵐ[α.measure] if lam < 1 then S else ∅ := by
          filter_upwards [AEEqFun.coeFn_mk (S.indicator fun _ ↦ (1 : ℝ))
            (aestronglyMeasurable_const.indicator hSm)] with t ht
          by_cases htS : t ∈ S <;> split_ifs with h1 <;> simp [ht, htS, h1, hlam]
        rw [measure_congr hae]; split_ifs <;> simp
      rw [hdist_ind C hCm hC_fin, hdist_ind D hDm hD_fin, hC_meas, hD_meas])
  have heD_le :
      ‖eD‖ ≤ ‖MeasurableBanachFunctionSpace.indicator α.measure E (A n) (hA n) (hμA n)‖ := by
    rw [← heC_norm]
    refine BanachFunctionSpace.norm_le_of_abs_le_ae (α := α) ?_
    have h1 : BanachFunctionSpace.toL0 (MeasurableBanachFunctionSpace.indicator α.measure E
        (A n) (hA n) (hμA n)) = aeIndicator α.measure (A n) (hA n) 1 :=
      MeasurableBanachFunctionSpace.toL0_indicator (A n) (hA n) (hμA n)
    rw [heC_L0, toL0_indicatorElem, h1]
    filter_upwards [AEEqFun.coeFn_mk (C.indicator fun _ ↦ (1 : ℝ))
        (aestronglyMeasurable_const.indicator hCm),
      aeIndicator_coeFn α.measure (A n) (hA n) (1 : ℝ)] with t hC_fn hAn_fn
    rw [hC_fn, hAn_fn]
    by_cases htC : t ∈ C <;> [simp [htC, hCAn htC]; simp [htC]]
  have hlt := hN₀ n hn_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
  linarith

/-! ### Köthe–Bochner Spaces and Repaired Examples 3.7–3.8 -/

/-- Köthe–Bochner submodule $E(W) \subseteq L^0(T, \mu; W)$ of measurable $W$-valued functions
whose pointwise norm belongs to the Banach function space $E$ (Section 3, Example 3.8). -/
noncomputable def kotheBochnerSubmodule {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableBanachFunctionSpace μ E]
    (𝕜 : Type*) [RCLike 𝕜] (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W] :
    Submodule 𝕜 (T →ₘ[μ] W) where
  carrier := {f : T →ₘ[μ] W |
    AEEqFun.mk (fun t ↦ ‖f t‖) f.aestronglyMeasurable.norm ∈
      LinearMap.range (MeasurableBanachFunctionSpace.toL0 (μ := μ) (E := E))}
  zero_mem' := by
    refine ⟨0, ?_⟩
    rw [map_zero]; apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_zero (α := T) (β := ℝ) (μ := μ),
      AEEqFun.coeFn_mk (fun t ↦ ‖(0 : T →ₘ[μ] W) t‖) (0 : T →ₘ[μ] W).aestronglyMeasurable.norm,
      AEEqFun.coeFn_zero (α := T) (β := W) (μ := μ)] with t h0r hmk h0w
    rw [h0r, hmk, h0w, Pi.zero_apply, Pi.zero_apply, norm_zero]
  add_mem' {f g} hf hg := by
    obtain ⟨xf, hxf⟩ := hf
    obtain ⟨xg, hxg⟩ := hg
    obtain ⟨yf, hyf, -⟩ := MeasurableBanachFunctionSpace.ideal (μ := μ)
      |MeasurableBanachFunctionSpace.toL0 (μ := μ) xf| xf (by
        filter_upwards [AEEqFun.coeFn_abs (MeasurableBanachFunctionSpace.toL0 (μ := μ) xf)]
          with t ht
        rw [ht, abs_abs])
    obtain ⟨yg, hyg, -⟩ := MeasurableBanachFunctionSpace.ideal (μ := μ)
      |MeasurableBanachFunctionSpace.toL0 (μ := μ) xg| xg (by
        filter_upwards [AEEqFun.coeFn_abs (MeasurableBanachFunctionSpace.toL0 (μ := μ) xg)]
          with t ht
        rw [ht, abs_abs])
    obtain ⟨z, hz, -⟩ := MeasurableBanachFunctionSpace.ideal (μ := μ)
      (AEEqFun.mk (fun t ↦ ‖(f + g : T →ₘ[μ] W) t‖) (f + g).aestronglyMeasurable.norm)
      (yf + yg) (by
        rw [map_add, hyf, hyg, hxf, hxg]
        filter_upwards [AEEqFun.coeFn_mk (fun t ↦ ‖(f + g : T →ₘ[μ] W) t‖)
            (f + g).aestronglyMeasurable.norm,
          AEEqFun.coeFn_add f g,
          AEEqFun.coeFn_add
            |AEEqFun.mk (fun t ↦ ‖f t‖) f.aestronglyMeasurable.norm|
            |AEEqFun.mk (fun t ↦ ‖g t‖) g.aestronglyMeasurable.norm|,
          AEEqFun.coeFn_abs (AEEqFun.mk (fun t ↦ ‖f t‖) f.aestronglyMeasurable.norm),
          AEEqFun.coeFn_abs (AEEqFun.mk (fun t ↦ ‖g t‖) g.aestronglyMeasurable.norm),
          AEEqFun.coeFn_mk (fun t ↦ ‖f t‖) f.aestronglyMeasurable.norm,
          AEEqFun.coeFn_mk (fun t ↦ ‖g t‖) g.aestronglyMeasurable.norm]
          with t hmk hfg hadd habsf habsg hmkf hmkg
        rw [hmk, hfg, Pi.add_apply, abs_of_nonneg (norm_nonneg _), hadd, Pi.add_apply,
          habsf, habsg, hmkf, hmkg, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact norm_add_le _ _)
    exact ⟨z, hz⟩
  smul_mem' c {f} hf := by
    obtain ⟨xf, hxf⟩ := hf
    refine ⟨‖c‖ • xf, ?_⟩
    rw [map_smul, hxf]; apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_smul ‖c‖
        (AEEqFun.mk (fun t ↦ ‖f t‖) f.aestronglyMeasurable.norm),
      AEEqFun.coeFn_mk (fun t ↦ ‖f t‖) f.aestronglyMeasurable.norm,
      AEEqFun.coeFn_mk (fun t ↦ ‖(c • f : T →ₘ[μ] W) t‖) (c • f).aestronglyMeasurable.norm,
      AEEqFun.coeFn_smul c f] with t hsm hmkf hmkcf hsmw
    rw [hsm, Pi.smul_apply, smul_eq_mul, hmkf, hmkcf, hsmw, Pi.smul_apply, norm_smul]

@[simp]
theorem mem_kotheBochnerSubmodule_iff {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableBanachFunctionSpace μ E]
    (𝕜 : Type*) [RCLike 𝕜] (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (f : T →ₘ[μ] W) :
    f ∈ kotheBochnerSubmodule μ E 𝕜 W ↔
      AEEqFun.mk (fun t ↦ ‖f t‖) f.aestronglyMeasurable.norm ∈
        LinearMap.range (MeasurableBanachFunctionSpace.toL0 (μ := μ) (E := E)) := by
  exact Iff.rfl

/-- The Köthe–Bochner norm functional $\|f\|_{E(W)} = \|\|f(\cdot)\|_W\|_E$ viewed as an `FNorm`
on `kotheBochnerSubmodule μ E 𝕜 W`. -/
noncomputable def kotheBochnerFNorm {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableBanachFunctionSpace μ E]
    (𝕜 : Type*) [RCLike 𝕜] (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W] :
    FNorm 𝕜 (kotheBochnerSubmodule μ E 𝕜 W) :=
  let memRange (f : kotheBochnerSubmodule μ E 𝕜 W) :
      AEEqFun.mk (fun t ↦ ‖f.1 t‖) f.1.aestronglyMeasurable.norm ∈
        LinearMap.range (MeasurableBanachFunctionSpace.toL0 (μ := μ) (E := E)) :=
    (mem_kotheBochnerSubmodule_iff μ E 𝕜 W f.1).mp f.2
  let normElem (f : kotheBochnerSubmodule μ E 𝕜 W) : E :=
    MeasurableBanachFunctionSpace.ofMemRange (memRange f)
  have hnorm_smul : ∀ (c : 𝕜) (f : kotheBochnerSubmodule μ E 𝕜 W),
      ‖normElem (c • f)‖ = ‖c‖ * ‖normElem f‖ := by
    intro c f
    have heq : normElem (c • f) = ‖c‖ • normElem f := by
      apply MeasurableBanachFunctionSpace.toL0_injective (μ := μ)
      dsimp [normElem]
      rw [MeasurableBanachFunctionSpace.toL0_ofMemRange (memRange (c • f)), map_smul,
        MeasurableBanachFunctionSpace.toL0_ofMemRange (memRange f)]
      apply AEEqFun.ext
      filter_upwards [AEEqFun.coeFn_mk (fun t ↦ ‖((c • f).1 : T →ₘ[μ] W) t‖) _,
        AEEqFun.coeFn_smul c f.1,
        AEEqFun.coeFn_smul ‖c‖ (AEEqFun.mk (fun t ↦ ‖f.1 t‖) _),
        AEEqFun.coeFn_mk (fun t ↦ ‖f.1 t‖) _] with t hmk1 hsmc hsmn hmk2
      rw [hmk1, Submodule.coe_smul, hsmc, Pi.smul_apply, norm_smul, hsmn, Pi.smul_apply,
        smul_eq_mul, hmk2]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg c)]
  have hnorm_add : ∀ f g : kotheBochnerSubmodule μ E 𝕜 W,
      ‖normElem (f + g)‖ ≤ ‖normElem f‖ + ‖normElem g‖ := by
    intro f g
    refine (MeasurableBanachFunctionSpace.norm_le_of_abs_le_ae (μ := μ)
      (y := normElem f + normElem g) ?_).trans (norm_add_le _ _)
    dsimp [normElem]
    rw [MeasurableBanachFunctionSpace.toL0_ofMemRange (memRange (f + g)), map_add,
      MeasurableBanachFunctionSpace.toL0_ofMemRange (memRange f),
      MeasurableBanachFunctionSpace.toL0_ofMemRange (memRange g)]
    filter_upwards [AEEqFun.coeFn_mk (fun t ↦ ‖((f + g).1 : T →ₘ[μ] W) t‖) _,
      AEEqFun.coeFn_add f.1 g.1,
      AEEqFun.coeFn_add (AEEqFun.mk (fun t ↦ ‖f.1 t‖) _) (AEEqFun.mk (fun t ↦ ‖g.1 t‖) _),
      AEEqFun.coeFn_mk (fun t ↦ ‖f.1 t‖) _,
      AEEqFun.coeFn_mk (fun t ↦ ‖g.1 t‖) _] with t hmkfg hfg hadd hmkf hmkg
    rw [hmkfg, Submodule.coe_add, hfg, Pi.add_apply, hadd, Pi.add_apply, hmkf, hmkg,
      abs_of_nonneg (norm_nonneg _), abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact norm_add_le _ _
  (SNorm.mk (s := 1) (𝕜 := 𝕜) (X := kotheBochnerSubmodule μ E 𝕜 W)
    (fun f ↦ ‖normElem f‖)
    (fun _ ↦ norm_nonneg _)
    (fun f ↦ by
      rw [norm_eq_zero]
      constructor
      · intro hf0
        have hL0 := congrArg (MeasurableBanachFunctionSpace.toL0 (μ := μ)) hf0
        dsimp [normElem] at hL0
        rw [MeasurableBanachFunctionSpace.toL0_ofMemRange (memRange f), map_zero] at hL0
        ext1; apply AEEqFun.ext
        filter_upwards [(AEEqFun.coeFn_mk (fun t ↦ ‖f.1 t‖) _).symm.trans
          (hL0 ▸ AEEqFun.coeFn_zero), AEEqFun.coeFn_zero (α := T) (β := W) (μ := μ)]
          with t ht h0w
        change (f.1 : T → W) t = ((0 : T →ₘ[μ] W) : T → W) t
        rw [h0w, Pi.zero_apply]
        exact norm_eq_zero.mp ht
      · rintro rfl
        apply MeasurableBanachFunctionSpace.toL0_injective (μ := μ)
        dsimp [normElem]
        rw [MeasurableBanachFunctionSpace.toL0_ofMemRange (memRange 0), map_zero]
        apply AEEqFun.ext
        filter_upwards [AEEqFun.coeFn_mk
            (fun t ↦ ‖((0 : kotheBochnerSubmodule μ E 𝕜 W) : T →ₘ[μ] W) t‖)
            (0 : T →ₘ[μ] W).aestronglyMeasurable.norm,
          AEEqFun.coeFn_zero (α := T) (β := W) (μ := μ),
          AEEqFun.coeFn_zero (α := T) (β := ℝ) (μ := μ)] with t hmk h0w h0r
        rw [hmk, Submodule.coe_zero, h0w, h0r, Pi.zero_apply, Pi.zero_apply, norm_zero])
    (fun c f ↦ by simp [Real.rpow_one, hnorm_smul c f])
    hnorm_add).toFNorm zero_lt_one

@[simp, grind =]
theorem kotheBochnerFNorm_apply {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableBanachFunctionSpace μ E]
    (𝕜 : Type*) [RCLike 𝕜] (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (f : kotheBochnerSubmodule μ E 𝕜 W) :
    kotheBochnerFNorm μ E 𝕜 W f =
      ‖MeasurableBanachFunctionSpace.ofMemRange (μ := μ) (E := E)
        ((mem_kotheBochnerSubmodule_iff μ E 𝕜 W f.1).mp f.2)‖ := by
  rfl

/-- Riesz–Fischer completeness (`IsFrechetFSpace`) of any Köthe–Bochner space $E(W)$ for a
`MeasurableBanachFunctionSpace μ E` and a Banach space `W`. -/
theorem isFrechetFSpace_kotheBochner {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableBanachFunctionSpace μ E]
    (𝕜 : Type*) [RCLike 𝕜] (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W] :
    IsFrechetFSpace (kotheBochnerFNorm μ E 𝕜 W) := by
  let N := kotheBochnerFNorm μ E 𝕜 W
  rw [isFrechetFSpace_iff]
  refine Metric.complete_of_cauchySeq_tendsto fun xseq hcauchy ↦ ?_
  have hex_M : ∀ k : ℕ, ∃ M : ℕ, ∀ p ≥ M, ∀ q ≥ M, dist (xseq p) (xseq q) < (1 / 2 : ℝ) ^ k :=
    fun k ↦ Metric.cauchySeq_iff.mp hcauchy ((1 / 2 : ℝ) ^ k) (by positivity)
  choose M hM using hex_M
  let φ : ℕ → ℕ := Nat.rec (M 0) (fun k prev ↦ max (M (k + 1)) (prev + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_right _ _)
  have hφ_ge : ∀ k, M k ≤ φ k := fun k ↦ by cases k <;> [exact le_rfl; exact le_max_left _ _]
  let dk (k : ℕ) : kotheBochnerSubmodule μ E 𝕜 W := (xseq (φ (k + 1))).val - (xseq (φ k)).val
  have hdk_mem (k : ℕ) :
      AEEqFun.mk (fun t ↦ ‖(dk k).1 t‖) (dk k).1.aestronglyMeasurable.norm ∈
        LinearMap.range (MeasurableBanachFunctionSpace.toL0 (μ := μ) (E := E)) :=
    (mem_kotheBochnerSubmodule_iff μ E 𝕜 W (dk k).1).mp (dk k).2
  let gk (k : ℕ) : E := MeasurableBanachFunctionSpace.ofMemRange (hdk_mem k)
  have hgk_le : ∀ k, ‖gk k‖ ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hd := hM k (φ (k + 1)) ((hφ_ge k).trans (hφ_strict (Nat.lt_succ_self k)).le)
      (φ k) (hφ_ge k)
    rw [WithFNorm.dist_eq, kotheBochnerFNorm_apply] at hd
    exact hd.le
  have hgk_nn : ∀ k, ∀ᵐ t ∂μ, 0 ≤ MeasurableBanachFunctionSpace.toL0 (μ := μ) (gk k) t := by
    intro k
    rw [MeasurableBanachFunctionSpace.toL0_ofMemRange]
    filter_upwards [AEEqFun.coeFn_mk (fun t ↦ ‖(dk k).1 t‖) _] with t ht
    rw [ht]; exact norm_nonneg _
  have hgk_sum : Summable (fun k ↦ ‖gk k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hgk_le summable_geometric_two
  obtain ⟨hae_sum, _⟩ := MeasurableBanachFunctionSpace.ae_tsum_le_of_summable_norm hgk_nn hgk_sum
  have hae_dk_eq : ∀ k, ∀ᵐ t ∂μ,
      MeasurableBanachFunctionSpace.toL0 (μ := μ) (gk k) t =
        ‖((xseq (φ (k + 1))).val : T →ₘ[μ] W) t - ((xseq (φ k)).val : T →ₘ[μ] W) t‖ := by
    intro k
    rw [MeasurableBanachFunctionSpace.toL0_ofMemRange]
    filter_upwards [AEEqFun.coeFn_mk (fun t ↦ ‖(dk k).1 t‖) _,
      AEEqFun.coeFn_sub ((xseq (φ (k + 1))).val : T →ₘ[μ] W) ((xseq (φ k)).val : T →ₘ[μ] W)]
      with t hmk hsub
    rw [hmk, Submodule.coe_sub, hsub, Pi.sub_apply]
  have hae_cauchy : ∀ᵐ t ∂μ, CauchySeq (fun k ↦ ((xseq (φ k)).val : T →ₘ[μ] W) t) := by
    filter_upwards [hae_sum, ae_all_iff.mpr hae_dk_eq] with t hsumt heqt
    refine cauchySeq_of_dist_le_of_summable (fun k ↦
        MeasurableBanachFunctionSpace.toL0 (μ := μ) (gk k) t)
      (fun k ↦ by rw [heqt k, dist_comm, dist_eq_norm]) hsumt
  have hae_conv : ∀ᵐ t ∂μ, ∃ y : W,
      Tendsto (fun k ↦ ((xseq (φ k)).val : T →ₘ[μ] W) t) atTop (𝓝 y) :=
    hae_cauchy.mono fun _ hc ↦ cauchySeq_tendsto_of_complete hc
  classical
  let f_raw : T → W := fun t ↦
    if h : ∃ y : W, Tendsto (fun k ↦ ((xseq (φ k)).val : T →ₘ[μ] W) t) atTop (𝓝 y)
    then h.choose else 0
  have hf_lim : ∀ᵐ t ∂μ,
      Tendsto (fun k ↦ ((xseq (φ k)).val : T →ₘ[μ] W) t) atTop (𝓝 (f_raw t)) := by
    filter_upwards [hae_conv] with t ht
    dsimp [f_raw]
    rw [dite_eq_left ht]
    exact ht.choose_spec
  have hf_meas : AEStronglyMeasurable f_raw μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ ((xseq (φ k)).val : T →ₘ[μ] W).aestronglyMeasurable) hf_lim
  let f : T →ₘ[μ] W := AEEqFun.mk f_raw hf_meas
  have htail : ∀ K : ℕ, ∃ vK : E, ‖vK‖ ≤ 2 * (1 / 2 : ℝ) ^ K ∧
      ∀ᵐ t ∂μ, ‖((xseq (φ K)).val : T →ₘ[μ] W) t - f t‖ ≤
        |MeasurableBanachFunctionSpace.toL0 (μ := μ) vK t| := by
    intro K
    have hsum_K : Summable (fun j ↦ ‖gk (K + j)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun j ↦ hgk_le (K + j)) (summable_geometric_two.comp_injective (add_right_injective K))
    let vK : E := ∑' j, gk (K + j)
    have hvK_norm : ‖vK‖ ≤ 2 * (1 / 2 : ℝ) ^ K := by
      refine (norm_tsum_le_tsum_norm hsum_K).trans ?_
      have h1 : (∑' j, ‖gk (K + j)‖) ≤ ∑' j, (1 / 2 : ℝ) ^ (K + j) :=
        Summable.tsum_le_tsum (fun j ↦ hgk_le (K + j)) hsum_K
          (summable_geometric_two.comp_injective (add_right_injective K))
      refine h1.trans_eq ?_
      simp_rw [pow_add, tsum_mul_left, tsum_geometric_two, mul_comm]
    obtain ⟨hae_sK, hae_leK⟩ := MeasurableBanachFunctionSpace.ae_tsum_le_of_summable_norm
      (fun j ↦ hgk_nn (K + j)) hsum_K
    refine ⟨vK, hvK_norm, ?_⟩
    filter_upwards [hf_lim, AEEqFun.coeFn_mk f_raw hf_meas, ae_all_iff.mpr hae_dk_eq,
      hae_sK, hae_leK] with t htlim hmk heqt hsumt hlet
    rw [hmk]
    have hpartial : ∀ m : ℕ, ‖((xseq (φ K)).val : T →ₘ[μ] W) t -
        ((xseq (φ (K + m))).val : T →ₘ[μ] W) t‖ ≤
        ∑ j ∈ Finset.range m, MeasurableBanachFunctionSpace.toL0 (μ := μ) (gk (K + j)) t := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, heqt (K + m), ← Nat.add_assoc]
        calc
          ‖((xseq (φ K)).val : T →ₘ[μ] W) t - ((xseq (φ (K + m + 1))).val : T →ₘ[μ] W) t‖ ≤
              ‖((xseq (φ K)).val : T →ₘ[μ] W) t - ((xseq (φ (K + m))).val : T →ₘ[μ] W) t‖ +
                ‖((xseq (φ (K + m))).val : T →ₘ[μ] W) t -
                  ((xseq (φ (K + m + 1))).val : T →ₘ[μ] W) t‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ (∑ j ∈ Finset.range m,
                MeasurableBanachFunctionSpace.toL0 (μ := μ) (gk (K + j)) t) +
              ‖((xseq (φ (K + m + 1))).val : T →ₘ[μ] W) t -
                ((xseq (φ (K + m))).val : T →ₘ[μ] W) t‖ := by
            rw [norm_sub_rev (((xseq (φ (K + m))).val : T →ₘ[μ] W) t)]
            exact add_le_add ih le_rfl
    have hlim_sub : Tendsto (fun m ↦ ‖((xseq (φ K)).val : T →ₘ[μ] W) t -
        ((xseq (φ (K + m))).val : T →ₘ[μ] W) t‖) atTop
        (𝓝 ‖((xseq (φ K)).val : T →ₘ[μ] W) t - f_raw t‖) :=
      ((tendsto_const_nhds (x := ((xseq (φ K)).val : T →ₘ[μ] W) t)).sub
        (htlim.comp (tendsto_add_atTop_nat K))).norm.congr fun m ↦ by simp [Nat.add_comm]
    exact (le_of_tendsto_of_tendsto' hlim_sub hsumt.hasSum.tendsto_sum_nat hpartial).trans hlet
  obtain ⟨v₀, _, hv₀_dom⟩ := htail 0
  have hdiff0_mem : (xseq (φ 0)).val.1 - f ∈ kotheBochnerSubmodule μ E 𝕜 W := by
    obtain ⟨w, hw, -⟩ := MeasurableBanachFunctionSpace.ideal (μ := μ)
      (AEEqFun.mk (fun t ↦ ‖((xseq (φ 0)).val.1 - f : T →ₘ[μ] W) t‖) _) v₀ (by
        filter_upwards [AEEqFun.coeFn_mk (fun t ↦ ‖((xseq (φ 0)).val.1 - f : T →ₘ[μ] W) t‖) _,
          AEEqFun.coeFn_sub (xseq (φ 0)).val.1 f, hv₀_dom] with t hmk hsub hle
        rw [hmk, hsub, Pi.sub_apply, abs_of_nonneg (norm_nonneg _)]; exact hle)
    exact (mem_kotheBochnerSubmodule_iff μ E 𝕜 W _).mpr ⟨w, hw⟩
  have hf_mem : f ∈ kotheBochnerSubmodule μ E 𝕜 W := by
    simpa [sub_sub_cancel] using
      (kotheBochnerSubmodule μ E 𝕜 W).sub_mem (xseq (φ 0)).val.2 hdiff0_mem
  let x_lim : WithFNorm N := WithFNorm.ofVal ⟨f, hf_mem⟩
  have hsubseq_lim : Tendsto (fun K ↦ xseq (φ K)) atTop (𝓝 x_lim) := by
    rw [WithFNorm.tendsto_iff_fNorm]
    refine squeeze_zero (fun _ ↦ N.apply_nonneg _) (fun K ↦ ?_)
      (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)))
    obtain ⟨vK, hvK_norm, hvK_dom⟩ := htail K
    rw [kotheBochnerFNorm_apply]
    refine (MeasurableBanachFunctionSpace.norm_le_of_abs_le_ae (μ := μ) (y := vK) ?_).trans
      (by simpa only [one_div, inv_pow] using hvK_norm)
    rw [MeasurableBanachFunctionSpace.toL0_ofMemRange]
    filter_upwards [AEEqFun.coeFn_mk
        (fun t ↦ ‖(((xseq (φ K)).val - x_lim.val : kotheBochnerSubmodule μ E 𝕜 W).1 : T → W) t‖) _,
      AEEqFun.coeFn_sub (xseq (φ K)).val.1 f, hvK_dom] with t hmk hsub hle
    rw [hmk, Submodule.coe_sub, hsub, Pi.sub_apply, abs_of_nonneg (norm_nonneg _)]
    exact hle
  exact ⟨x_lim, tendsto_nhds_of_cauchySeq_of_subseq hcauchy hφ_strict.tendsto_atTop hsubseq_lim⟩

/-- Example 3.8 (repaired, general Köthe–Bochner $F$-admissibility): Given an order-continuous
`MeasurableBanachFunctionSpace μ E` over `(T, μ)` and a Banach space `W` over `𝕜`, if either
`μ Set.univ < ⊤` or indicator norms in `E` detect measure convergence to zero, then
`kotheBochnerSubmodule μ E 𝕜 W` equipped with `kotheBochnerFNorm μ E 𝕜 W` is $F$-admissible. -/
theorem isFAdmissible_kotheBochner {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableBanachFunctionSpace μ E] (hOC : IsOrderContinuousBFS μ E)
    (h_meas : μ Set.univ < ⊤ ∨
      ∀ (A : ℕ → Set T) (hA : ∀ n, MeasurableSet (A n)) (hμA : ∀ n, μ (A n) < ⊤),
        Tendsto (fun n ↦ ‖MeasurableBanachFunctionSpace.indicator μ E (A n) (hA n) (hμA n)‖)
          atTop (𝓝 0) →
        Tendsto (fun n ↦ μ (A n)) atTop (𝓝 0))
    (𝕜 : Type*) [RCLike 𝕜] (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W] :
    IsFAdmissible 𝕜 μ W (kotheBochnerSubmodule μ E 𝕜 W) (kotheBochnerFNorm μ E 𝕜 W) := by
  have hind_norm : ∀ {A : Set T} (hA : MeasurableSet A) (hμA : μ A < ⊤) (w : W),
      ∃ hmem : aeIndicator μ A hA w ∈ kotheBochnerSubmodule μ E 𝕜 W,
        kotheBochnerFNorm μ E 𝕜 W ⟨aeIndicator μ A hA w, hmem⟩ =
          ‖w‖ * ‖MeasurableBanachFunctionSpace.indicator μ E A hA hμA‖ := by
    intro A hA hμA w
    let eA : E := MeasurableBanachFunctionSpace.indicator μ E A hA hμA
    have hmem : AEEqFun.mk (fun t ↦ ‖(aeIndicator μ A hA w : T → W) t‖)
        (aeIndicator μ A hA w).aestronglyMeasurable.norm ∈
        LinearMap.range (MeasurableBanachFunctionSpace.toL0 (μ := μ) (E := E)) := by
      refine ⟨‖w‖ • eA, ?_⟩
      rw [map_smul, MeasurableBanachFunctionSpace.toL0_indicator]; apply AEEqFun.ext
      filter_upwards [AEEqFun.coeFn_smul ‖w‖ (aeIndicator μ A hA (1 : ℝ)),
        aeIndicator_coeFn μ A hA (1 : ℝ),
        AEEqFun.coeFn_mk (fun t ↦ ‖(aeIndicator μ A hA w : T → W) t‖) _,
        aeIndicator_norm_ae μ A hA w] with t hsm hind1 hmk hindw
      rw [hsm, Pi.smul_apply, smul_eq_mul, hind1, hmk, hindw]
      by_cases ht : t ∈ A <;> simp [ht]
    refine ⟨(mem_kotheBochnerSubmodule_iff μ E 𝕜 W _).mpr hmem, ?_⟩
    rw [kotheBochnerFNorm_apply]
    have heq : MeasurableBanachFunctionSpace.ofMemRange hmem = ‖w‖ • eA := by
      apply MeasurableBanachFunctionSpace.toL0_injective (μ := μ)
      rw [MeasurableBanachFunctionSpace.toL0_ofMemRange, map_smul,
        MeasurableBanachFunctionSpace.toL0_indicator]
      apply AEEqFun.ext
      filter_upwards [AEEqFun.coeFn_mk (fun t ↦ ‖(aeIndicator μ A hA w : T → W) t‖) _,
        aeIndicator_norm_ae μ A hA w,
        AEEqFun.coeFn_smul ‖w‖ (aeIndicator μ A hA (1 : ℝ)),
        aeIndicator_coeFn μ A hA (1 : ℝ)] with t hmk hindw hsm hind1
      rw [hmk, hindw, hsm, Pi.smul_apply, smul_eq_mul, hind1]
      by_cases ht : t ∈ A <;> simp [ht]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w)]
  refine
    { simple_le := by
        rw [simpleFiniteSupport_def, Submodule.span_le]
        rintro f ⟨A, hA, hμA, w, rfl⟩
        exact (hind_norm hA hμA w).1
      solid := fun {f g} hle ↦ by
        have hg_mem : AEEqFun.mk (fun t ↦ ‖g.1 t‖) g.1.aestronglyMeasurable.norm ∈
            LinearMap.range (MeasurableBanachFunctionSpace.toL0 (μ := μ) (E := E)) :=
          (mem_kotheBochnerSubmodule_iff μ E 𝕜 W g.1).mp g.2
        let yg : E := MeasurableBanachFunctionSpace.ofMemRange hg_mem
        obtain ⟨xf, hxf, hxf_le⟩ := MeasurableBanachFunctionSpace.ideal (μ := μ)
          (AEEqFun.mk (fun t ↦ ‖f t‖) f.aestronglyMeasurable.norm) yg (by
            rw [MeasurableBanachFunctionSpace.toL0_ofMemRange]
            filter_upwards [hle, AEEqFun.coeFn_mk (fun t ↦ ‖f t‖) _,
              AEEqFun.coeFn_mk (fun t ↦ ‖g.1 t‖) _] with t ht hmkf hmkg
            rw [hmkf, hmkg, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
            exact ht)
        have hf_mem : AEEqFun.mk (fun t ↦ ‖f t‖) f.aestronglyMeasurable.norm ∈
            LinearMap.range (MeasurableBanachFunctionSpace.toL0 (μ := μ) (E := E)) := ⟨xf, hxf⟩
        refine ⟨(mem_kotheBochnerSubmodule_iff μ E 𝕜 W f).mpr hf_mem, ?_⟩
        rw [kotheBochnerFNorm_apply]
        have heq : MeasurableBanachFunctionSpace.ofMemRange hf_mem = xf :=
          MeasurableBanachFunctionSpace.toL0_injective (μ := μ)
            ((MeasurableBanachFunctionSpace.toL0_ofMemRange hf_mem).trans hxf.symm)
        rwa [heq]
      tendsto_indicator_of_norm := fun {A} hA hμA w hw ↦ by
        have heq : (fun n ↦ kotheBochnerFNorm μ E 𝕜 W ⟨aeIndicator μ A hA (w n), _⟩) =
            fun n ↦ ‖w n‖ * ‖MeasurableBanachFunctionSpace.indicator μ E A hA hμA‖ :=
          funext fun n ↦ (hind_norm hA hμA (w n)).2
        rw [heq]
        simpa using hw.mul_const _
      tendsto_indicator_iff_measure := fun A hA hμA {w} hw ↦ by
        have heq : (fun n ↦ kotheBochnerFNorm μ E 𝕜 W ⟨aeIndicator μ (A n) (hA n) w, _⟩) =
            fun n ↦ ‖w‖ * ‖MeasurableBanachFunctionSpace.indicator μ E (A n) (hA n) (hμA n)‖ :=
          funext fun n ↦ (hind_norm (hA n) (hμA n) w).2
        rw [heq]
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        constructor
        · intro h_tend
          have hind_tend : Tendsto (fun n ↦
              ‖MeasurableBanachFunctionSpace.indicator μ E (A n) (hA n) (hμA n)‖) atTop (𝓝 0) := by
            have hm := h_tend.const_mul ‖w‖⁻¹
            simpa [← mul_assoc, inv_mul_cancel₀ hw_pos.ne'] using hm
          rcases h_meas with hfin_univ | h_ind
          · by_contra hnot
            rw [ENNReal.tendsto_nhds_zero, not_forall] at hnot
            obtain ⟨ε, hε_raw⟩ := hnot
            rw [not_imp, Filter.not_eventually] at hε_raw
            obtain ⟨hε, hfreq⟩ := hε_raw
            obtain ⟨φ, hφ, hφ_gt⟩ := extraction_of_frequently_atTop hfreq
            have hsub_ev : ∀ k : ℕ, ∀ᶠ m in atTop,
                ‖MeasurableBanachFunctionSpace.indicator μ E (A (φ m)) (hA (φ m)) (hμA (φ m))‖ <
                  (1 / 2 : ℝ) ^ k := fun k ↦
              (hind_tend.comp hφ.tendsto_atTop).eventually (Iio_mem_nhds (by positivity))
            obtain ⟨ψ, _, hψ_lt⟩ := Filter.extraction_forall_of_eventually hsub_ev
            let gn (k : ℕ) : E := MeasurableBanachFunctionSpace.indicator μ E
              (A (φ (ψ k))) (hA (φ (ψ k))) (hμA (φ (ψ k)))
            have hgn_nn : ∀ k, ∀ᵐ t ∂μ, 0 ≤ MeasurableBanachFunctionSpace.toL0 (μ := μ) (gn k) t :=
              fun k ↦ by
                dsimp [gn]; rw [MeasurableBanachFunctionSpace.toL0_indicator]
                filter_upwards [aeIndicator_coeFn μ (A (φ (ψ k))) (hA (φ (ψ k))) (1 : ℝ)]
                  with t ht
                rw [ht]; by_cases htA : t ∈ A (φ (ψ k)) <;> simp [htA]
            have hgn_sum : Summable (fun k ↦ ‖gn k‖) :=
              Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
                (fun k ↦ (hψ_lt k).le) summable_geometric_two
            obtain ⟨hae_sum, _⟩ :=
              MeasurableBanachFunctionSpace.ae_tsum_le_of_summable_norm hgn_nn hgn_sum
            have hae_ind : ∀ k, ∀ᵐ t ∂μ,
                MeasurableBanachFunctionSpace.toL0 (μ := μ) (gn k) t =
                  (A (φ (ψ k))).indicator (fun _ ↦ (1 : ℝ)) t := fun k ↦ by
              dsimp [gn]; rw [MeasurableBanachFunctionSpace.toL0_indicator]
              exact aeIndicator_coeFn μ (A (φ (ψ k))) (hA (φ (ψ k))) (1 : ℝ)
            have hae_zero : ∀ᵐ t ∂μ, Tendsto (fun k ↦
                (A (φ (ψ k))).indicator (fun _ ↦ (1 : ℝ≥0∞)) t) atTop (𝓝 0) := by
              filter_upwards [hae_sum, ae_all_iff.mpr hae_ind] with t hsumt heqt
              have hlim_r : Tendsto (fun k ↦ (A (φ (ψ k))).indicator (fun _ ↦ (1 : ℝ)) t)
                  atTop (𝓝 0) := hsumt.tendsto_atTop_zero.congr fun k ↦ heqt k
              obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hlim_r (1 / 2) (by norm_num)
              refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩)
              have hnot_in : t ∉ A (φ (ψ k)) := by
                intro htin
                have hd := hK₀ k hk
                rw [Set.indicator_of_mem htin, Real.dist_eq, sub_zero, abs_one] at hd
                linarith
              simp [hnot_in]
            have h_meas_fn : ∀ k, AEMeasurable
                (fun t ↦ (A (φ (ψ k))).indicator (fun _ ↦ (1 : ℝ≥0∞)) t) μ :=
              fun k ↦ (measurable_const.indicator (hA (φ (ψ k)))).aemeasurable
            have h_bound_ne : (∫⁻ _ : T, (1 : ℝ≥0∞) ∂μ) ≠ ⊤ := by
              rw [lintegral_const, one_mul]; exact hfin_univ.ne
            have h_dom : ∀ k, ∀ᵐ t ∂μ,
                (A (φ (ψ k))).indicator (fun _ ↦ (1 : ℝ≥0∞)) t ≤ 1 :=
              fun k ↦ Eventually.of_forall fun t ↦ by
                by_cases ht : t ∈ A (φ (ψ k)) <;> simp [ht]
            have h_lint := tendsto_lintegral_of_dominated_convergence'
              (fun _ ↦ (1 : ℝ≥0∞)) h_meas_fn h_dom h_bound_ne hae_zero
            have h_mu_eq : (fun k ↦ ∫⁻ t, (A (φ (ψ k))).indicator (fun _ ↦ (1 : ℝ≥0∞)) t ∂μ) =
                fun k ↦ μ (A (φ (ψ k))) := by
              funext k
              rw [lintegral_indicator (hA (φ (ψ k))), setLIntegral_const, one_mul]
            rw [h_mu_eq, lintegral_zero] at h_lint
            obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp h_lint) ε hε)
            exact hφ_gt (ψ K₁) (hK₁ K₁ le_rfl)
          · exact h_ind A hA hμA hind_tend
        · intro hμ_tend
          have hind_zero : Tendsto (fun n ↦
              ‖MeasurableBanachFunctionSpace.indicator μ E (A n) (hA n) (hμA n)‖) atTop (𝓝 0) := by
            by_contra hnot
            rw [Metric.tendsto_nhds, not_forall] at hnot
            obtain ⟨ε, hε_raw⟩ := hnot
            rw [not_imp, Filter.not_eventually] at hε_raw
            obtain ⟨hε, hfreq⟩ := hε_raw
            obtain ⟨φ, hφ, hφ_gt⟩ := extraction_of_frequently_atTop hfreq
            have hsub_ev : ∀ k : ℕ, ∀ᶠ m in atTop, μ (A (φ m)) < (1 / 2 : ℝ≥0∞) ^ k := fun k ↦
              (tendsto_order.mp (hμ_tend.comp hφ.tendsto_atTop)).2 _
                (ENNReal.pow_pos (by norm_num) k)
            obtain ⟨ψ, _, hψ_lt⟩ := Filter.extraction_forall_of_eventually hsub_ev
            let C : ℕ → Set T := fun k ↦ A (φ (ψ k))
            have hCm : ∀ k, MeasurableSet (C k) := fun k ↦ hA (φ (ψ k))
            have hC_le : ∀ k, μ (C k) ≤ (1 / 2 : ℝ≥0∞) ^ k := fun k ↦ (hψ_lt k).le
            have hsum_C : (∑' k, μ (C k)) ≠ ⊤ := by
              refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun k ↦ hC_le k)
              rw [ENNReal.tsum_geometric]; norm_num
            let B : ℕ → Set T := fun m ↦ ⋃ k ≥ m, C k
            have hBm : ∀ m, MeasurableSet (B m) :=
              fun m ↦ MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hCm k
            have hB0_fin : μ (B 0) < ⊤ := by
              have hle : μ (B 0) ≤ ∑' k, μ (C k) := by
                have heq : B 0 = ⋃ k, C k := by ext t; simp [B]
                rw [heq]; exact measure_iUnion_le C
              exact hle.trans_lt hsum_C.lt_top
            have hBf : ∀ m, μ (B m) < ⊤ := fun m ↦
              (measure_mono (Set.iUnion₂_subset fun k _ ↦
                Set.subset_iUnion₂ (s := fun k (_ : k ≥ 0) ↦ C k) k (Nat.zero_le k))).trans_lt
                hB0_fin
            let eB (m : ℕ) : E := MeasurableBanachFunctionSpace.indicator μ E (B m) (hBm m) (hBf m)
            have hlim0 : μ (atTop.limsup C) = 0 := measure_limsup_atTop_eq_zero hsum_C
            have hae_B_zero : ∀ᵐ t ∂μ,
                Tendsto (fun m ↦ MeasurableBanachFunctionSpace.toL0 (μ := μ) (eB m) t)
                  atTop (𝓝 0) := by
              have hall : ∀ᵐ t ∂μ, ∀ m,
                  MeasurableBanachFunctionSpace.toL0 (μ := μ) (eB m) t =
                    (B m).indicator (fun _ ↦ (1 : ℝ)) t := by
                rw [ae_all_iff]; intro m; dsimp [eB]
                rw [MeasurableBanachFunctionSpace.toL0_indicator]
                exact aeIndicator_coeFn μ (B m) (hBm m) (1 : ℝ)
              filter_upwards [compl_mem_ae_iff.mpr hlim0, hall] with t ht heqt
              rw [limsup_eq_iInf_iSup_of_nat] at ht
              simp only [Set.iSup_eq_iUnion, Set.iInf_eq_iInter, Set.mem_iInter, Set.mem_iUnion,
                Set.mem_compl_iff, not_forall, not_exists] at ht
              obtain ⟨M₀, hM₀⟩ := ht
              refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M₀, fun m hm ↦ ?_⟩)
              dsimp only
              rw [heqt m]
              have hnotB : t ∉ B m := by
                intro htB
                obtain ⟨k, hkm, htk⟩ := Set.mem_iUnion₂.mp htB
                exact hM₀ k (hm.trans hkm) htk
              simp [hnotB]
            have hdom_B : ∀ m, ∀ᵐ t ∂μ,
                0 ≤ MeasurableBanachFunctionSpace.toL0 (μ := μ) (eB m) t ∧
                  MeasurableBanachFunctionSpace.toL0 (μ := μ) (eB m) t ≤
                    |MeasurableBanachFunctionSpace.toL0 (μ := μ) (eB 0) t| := by
              intro m
              dsimp [eB]
              rw [MeasurableBanachFunctionSpace.toL0_indicator,
                MeasurableBanachFunctionSpace.toL0_indicator]
              filter_upwards [aeIndicator_coeFn μ (B m) (hBm m) (1 : ℝ),
                aeIndicator_coeFn μ (B 0) (hBm 0) (1 : ℝ)] with t htm ht0
              rw [htm, ht0]
              by_cases ht : t ∈ B m
              · have ht0_in : t ∈ B 0 := by
                  obtain ⟨k, _, htk⟩ := Set.mem_iUnion₂.mp ht
                  exact Set.mem_iUnion₂.mpr ⟨k, Nat.zero_le k, htk⟩
                simp [ht, ht0_in]
              · by_cases ht0_in : t ∈ B 0 <;> simp [ht, ht0_in]
            have hnorm_B := hOC (eB 0) eB hdom_B hae_B_zero
            obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hnorm_B ε hε
            have hle_ind : ‖MeasurableBanachFunctionSpace.indicator μ E (C M₁) (hCm M₁)
                (hμA (φ (ψ M₁)))‖ ≤ ‖eB M₁‖ := by
              refine MeasurableBanachFunctionSpace.norm_le_of_abs_le_ae (μ := μ) ?_
              dsimp [eB]
              rw [MeasurableBanachFunctionSpace.toL0_indicator,
                MeasurableBanachFunctionSpace.toL0_indicator]
              filter_upwards [aeIndicator_coeFn μ (C M₁) (hCm M₁) (1 : ℝ),
                aeIndicator_coeFn μ (B M₁) (hBm M₁) (1 : ℝ)] with t htC htB
              rw [htC, htB]
              by_cases ht : t ∈ C M₁
              · have ht_inB : t ∈ B M₁ := Set.mem_iUnion₂.mpr ⟨M₁, le_rfl, ht⟩
                simp [ht, ht_inB]
              · by_cases ht_inB : t ∈ B M₁ <;> simp [ht, ht_inB]
            have hbad_M₁ := hφ_gt (ψ M₁)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), not_lt] at hbad_M₁
            have hlt_M₁ := hM₁ M₁ le_rfl
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt_M₁
            linarith
          simpa using hind_zero.const_mul ‖w‖
      tendsto_of_ae_tendsto := fun f fn hae hdom ↦ by
        have hf_mem : AEEqFun.mk (fun t ↦ ‖f.1 t‖) f.1.aestronglyMeasurable.norm ∈
            LinearMap.range (MeasurableBanachFunctionSpace.toL0 (μ := μ) (E := E)) :=
          (mem_kotheBochnerSubmodule_iff μ E 𝕜 W f.1).mp f.2
        let xf : E := MeasurableBanachFunctionSpace.ofMemRange hf_mem
        obtain ⟨b, hb_L0, -⟩ := MeasurableBanachFunctionSpace.ideal (μ := μ)
          ((2 : ℝ) • MeasurableBanachFunctionSpace.toL0 (μ := μ) xf) ((2 : ℝ) • xf) (by
            rw [map_smul]; exact Eventually.of_forall fun _ ↦ le_rfl)
        let dn (n : ℕ) : E := MeasurableBanachFunctionSpace.ofMemRange
          ((mem_kotheBochnerSubmodule_iff μ E 𝕜 W (fn n - f).1).mp (fn n - f).2)
        refine hOC b dn (fun n ↦ ?_) ?_
        · rw [MeasurableBanachFunctionSpace.toL0_ofMemRange, hb_L0,
            MeasurableBanachFunctionSpace.toL0_ofMemRange]
          filter_upwards [hdom n,
            AEEqFun.coeFn_mk (fun t ↦ ‖((fn n - f).1 : T →ₘ[μ] W) t‖) _,
            AEEqFun.coeFn_sub (fn n).1 f.1,
            AEEqFun.coeFn_smul (2 : ℝ) (AEEqFun.mk (fun t ↦ ‖f.1 t‖) _),
            AEEqFun.coeFn_mk (fun t ↦ ‖f.1 t‖) _] with t hdt hmkd hsub hsm hmkf
          rw [hmkd, Submodule.coe_sub, hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hmkf]
          refine ⟨norm_nonneg _, ?_⟩
          exact ((norm_sub_le _ _).trans (add_le_add hdt le_rfl)).trans
            ((by ring : ‖f.1 t‖ + ‖f.1 t‖ = 2 * ‖f.1 t‖).trans_le (le_abs_self _))
        · have hall : ∀ᵐ t ∂μ, ∀ n : ℕ,
              MeasurableBanachFunctionSpace.toL0 (μ := μ) (dn n) t =
                ‖(fn n : T →ₘ[μ] W) t - (f : T →ₘ[μ] W) t‖ := by
            rw [ae_all_iff]; intro n
            rw [MeasurableBanachFunctionSpace.toL0_ofMemRange]
            filter_upwards [AEEqFun.coeFn_mk (fun t ↦ ‖((fn n - f).1 : T →ₘ[μ] W) t‖) _,
              AEEqFun.coeFn_sub (fn n).1 f.1] with t hmk hsub
            rw [hmk, Submodule.coe_sub, hsub, Pi.sub_apply]
          filter_upwards [hae, hall] with t ht heq
          simpa using (ht.sub_const ((f : T →ₘ[μ] W) t)).norm.congr fun n ↦ (heq n).symm }

/-- Klee admissibility of any order-continuous Köthe–Bochner space $E(W)$ via Theorem 3.4
(Example 3.8 + Theorem 3.4). -/
theorem isAdmissibleSpace_kotheBochner {T : Type*} [MeasurableSpace T] (μ : Measure T)
    [SigmaFinite μ] (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableBanachFunctionSpace μ E] (hOC : IsOrderContinuousBFS μ E)
    (h_meas : μ Set.univ < ⊤ ∨
      ∀ (A : ℕ → Set T) (hA : ∀ n, MeasurableSet (A n)) (hμA : ∀ n, μ (A n) < ⊤),
        Tendsto (fun n ↦ ‖MeasurableBanachFunctionSpace.indicator μ E (A n) (hA n) (hμA n)‖)
          atTop (𝓝 0) →
        Tendsto (fun n ↦ μ (A n)) atTop (𝓝 0))
    (𝕜 : Type*) [RCLike 𝕜] (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W] :
    IsAdmissibleSpace 𝕜 (WithFNorm (kotheBochnerFNorm μ E 𝕜 W)) := by
  let _ : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
  exact isAdmissibleSpace_of_isFAdmissible (isFAdmissible_kotheBochner μ E hOC h_meas 𝕜 W)

/-- Example 3.7 (repaired): Every order-continuous `MeasurableBanachFunctionSpace μ E` satisfying
either `μ Set.univ < ⊤` or indicator-to-measure convergence is $F$-admissible (as the scalar case
$E(\mathbb{R})$ of `kotheBochnerSubmodule`). -/
theorem isFAdmissible_measurableBFS {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableBanachFunctionSpace μ E] (hOC : IsOrderContinuousBFS μ E)
    (h_meas : μ Set.univ < ⊤ ∨
      ∀ (A : ℕ → Set T) (hA : ∀ n, MeasurableSet (A n)) (hμA : ∀ n, μ (A n) < ⊤),
        Tendsto (fun n ↦ ‖MeasurableBanachFunctionSpace.indicator μ E (A n) (hA n) (hμA n)‖)
          atTop (𝓝 0) →
        Tendsto (fun n ↦ μ (A n)) atTop (𝓝 0)) :
    IsFAdmissible ℝ μ ℝ (kotheBochnerSubmodule μ E ℝ ℝ) (kotheBochnerFNorm μ E ℝ ℝ) :=
  isFAdmissible_kotheBochner μ E hOC h_meas ℝ ℝ

/-! ### Concrete Instantiation: Bochner $L^p(T, \mu; W)$ for $1 \le p < \infty$ -/

theorem exists_strictly_pos_lp_aux {T : Type*} [MeasurableSpace T] (μ : Measure T)
    [SigmaFinite μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p ≠ ⊤)] :
    ∃ u : Lp ℝ p μ, ∀ᵐ t ∂μ, 0 < (u : T →ₘ[μ] ℝ) t := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hptop : p ≠ ⊤ := Fact.out
  let A : ℕ → Set T := disjointed (spanningSets μ)
  have hAm : ∀ n, MeasurableSet (A n) := MeasurableSet.disjointed (measurableSet_spanningSets μ)
  have hAfin : ∀ n, μ (A n) < ⊤ :=
    fun n ↦ (measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top μ n)
  have hAdisj : Pairwise (Disjoint on A) := disjoint_disjointed (spanningSets μ)
  have hAunion : ⋃ n, A n = Set.univ := by rw [iUnion_disjointed, iUnion_spanningSets]
  let c (n : ℕ) : ℝ := ((1 / 2 : ℝ) ^ n) * (max 1 ((μ.real (A n)) ^ (p.toReal)⁻¹))⁻¹
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by positivity
  let un (n : ℕ) : Lp ℝ p μ := indicatorConstLp p (hAm n) (hAfin n).ne (c n)
  have hun_norm : ∀ n, ‖un n‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    dsimp [un]
    rw [norm_indicatorConstLp hp0 hptop, Real.norm_eq_abs, abs_of_pos (hc_pos n)]
    dsimp [c]
    have hinv : (1 / p.toReal) ≠ 0 := one_div_ne_zero (ENNReal.toReal_pos hp0 hptop).ne'
    by_cases h0 : μ.real (A n) = 0
    · rw [h0, Real.zero_rpow hinv, mul_zero]
      positivity
    · rw [show p.toReal⁻¹ = 1 / p.toReal from (one_div p.toReal).symm]
      have hpos_m : 0 < (μ.real (A n)) ^ (1 / p.toReal) :=
        Real.rpow_pos_of_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)) _
      calc
        (1 / 2 : ℝ) ^ n * (max 1 (μ.real (A n) ^ (1 / p.toReal)))⁻¹ *
            μ.real (A n) ^ (1 / p.toReal) ≤
            (1 / 2 : ℝ) ^ n * ((μ.real (A n) ^ (1 / p.toReal))⁻¹ *
              μ.real (A n) ^ (1 / p.toReal)) := by
          rw [mul_assoc]
          gcongr
          exact le_max_right 1 _
        _ = (1 / 2 : ℝ) ^ n := by rw [inv_mul_cancel₀ hpos_m.ne', mul_one]
  have hsum : Summable (fun n ↦ ‖un n‖) :=
    Summable.of_nonneg_of_le (fun n ↦ norm_nonneg (un n)) hun_norm summable_geometric_two
  let u : Lp ℝ p μ := ∑' n, un n
  refine ⟨u, ?_⟩
  have hpart_lim : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, un k) atTop (𝓝 u) :=
    hsum.of_norm.hasSum.tendsto_sum_nat
  obtain ⟨ns, hns, hae_lim⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hpart_lim).exists_seq_tendsto_ae
  have hae_part : ∀ N, ∀ᵐ t ∂μ,
      ((∑ k ∈ Finset.range N, un k : Lp ℝ p μ) : T → ℝ) t =
        ∑ k ∈ Finset.range N, (A k).indicator (fun _ ↦ c k) t := by
    intro N; induction N with
    | zero =>
      rw [Finset.sum_range_zero]
      filter_upwards [Lp.coeFn_zero ℝ p μ,
        AEEqFun.coeFn_zero (α := T) (β := ℝ) (μ := μ)] with t _ h0
      simp [h0]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range N, un k) (un N), ih,
        indicatorConstLp_coeFn (p := p) (hs := hAm N) (hμs := (hAfin N).ne) (c := c N)]
        with t hadd hi hind
      rw [hadd, Pi.add_apply, hi, hind, Finset.sum_range_succ]
  filter_upwards [hae_lim, ae_all_iff.mpr hae_part] with t htlim hpt
  obtain ⟨m, htm⟩ := Set.mem_iUnion.mp (hAunion ▸ Set.mem_univ t)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hns.tendsto_atTop.eventually_gt_atTop m)
  have hev_eq : ∀ k ≥ K₀,
      ((∑ j ∈ Finset.range (ns k), un j : Lp ℝ p μ) : T → ℝ) t = c m := by
    intro k hk
    rw [hpt (ns k), Finset.sum_eq_single m]
    · exact Set.indicator_of_mem htm _
    · intro j _ hjm
      exact Set.indicator_of_notMem (Set.disjoint_left.mp (hAdisj hjm) · htm) _
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (hK₀ k hk))).elim
  have hu_eq : (u : T →ₘ[μ] ℝ) t = c m :=
    tendsto_nhds_unique htlim
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K₀, fun k hk ↦ (hev_eq k hk).symm⟩))
  rw [hu_eq]
  exact hc_pos m

/-- Unweighted $L^p(T, \mu)$ ($1 \le p < \infty$) over any $\sigma$-finite measure space `(T, μ)`
is a `MeasurableBanachFunctionSpace`. -/
noncomputable instance instMeasurableBFSLp {T : Type*} [MeasurableSpace T] (μ : Measure T)
    [SigmaFinite μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p ≠ ⊤)] :
    MeasurableBanachFunctionSpace μ (Lp ℝ p μ) where
  toL0 := (Lp.LpSubmodule ℝ ℝ p μ).subtype
  toL0_injective := Subtype.val_injective
  ideal f y hdom := by
    have hmem : MemLp f p μ := (Lp.memLp y).of_le f.aestronglyMeasurable
      (hdom.mono fun t ht ↦ by
        change |f t| ≤ |(y : T →ₘ[μ] ℝ) t| at ht
        simpa [Real.norm_eq_abs] using ht)
    refine ⟨(hmem.toLp f : Lp ℝ p μ), AEEqFun.ext (MemLp.coeFn_toLp hmem), ?_⟩
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top y)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [MemLp.coeFn_toLp hmem, hdom] with t ht hdt
    change |f t| ≤ |(y : T →ₘ[μ] ℝ) t| at hdt
    simpa [Real.norm_eq_abs, ht] using hdt
  exists_strictly_pos := exists_strictly_pos_lp_aux μ p
  simple_le := by
    rw [simpleFiniteSupport_def, Submodule.span_le]
    rintro f ⟨A, hA, hμA, c, rfl⟩
    refine ⟨(indicatorConstLp p hA hμA.ne c : Lp ℝ p μ), AEEqFun.ext ?_⟩
    change ((indicatorConstLp p hA hμA.ne c : Lp ℝ p μ) : T → ℝ) =ᵐ[μ]
      (aeIndicator μ A hA c : T → ℝ)
    exact (indicatorConstLp_coeFn (p := p) (hs := hA) (hμs := hμA.ne) (c := c)).trans
      (aeIndicator_coeFn μ A hA c).symm

/-- Order continuity of $L^p(T, \mu)$ ($1 \le p < \infty$) over any $\sigma$-finite `(T, μ)`. -/
theorem isOrderContinuousBFS_lp {T : Type*} [MeasurableSpace T] (μ : Measure T) [SigmaFinite μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p ≠ ⊤)] :
    IsOrderContinuousBFS μ (Lp ℝ p μ) := by
  intro x xn hdom hlim
  have heLp : Tendsto (fun n ↦ eLpNorm (fun t ↦ (xn n : T → ℝ) t - 0) p μ) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) (Fact.out : p ≠ ⊤)
      (f := fun n t ↦ (xn n : T →ₘ[μ] ℝ) t) (g := fun _ ↦ (0 : ℝ))
      (Eventually.of_forall fun n ↦ (Lp.memLp (xn n)).aestronglyMeasurable) (Lp.memLp x)
      (Eventually.of_forall fun n ↦ (hdom n).mono fun t ht ↦ by
        change 0 ≤ (xn n : T →ₘ[μ] ℝ) t ∧ (xn n : T →ₘ[μ] ℝ) t ≤ |(x : T →ₘ[μ] ℝ) t| at ht
        change ‖(xn n : T →ₘ[μ] ℝ) t - 0‖ₑ ≤ 1 * ‖(x : T →ₘ[μ] ℝ) t‖ₑ
        rw [sub_zero, one_mul, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg ht.1]
        exact ENNReal.ofReal_le_ofReal ht.2)
      hlim
  simp_rw [Lp.norm_def]
  exact ENNReal.toReal_zero ▸
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (by simpa only [sub_zero] using heLp)

/-- Unconditional $F$-admissibility of Bochner $L^p(T, \mu; W)$ ($1 \le p < \infty$) on **every**
$\sigma$-finite measure space `(T, μ)` (Example 3.8). -/
theorem isFAdmissible_bochnerLp {T : Type*} [MeasurableSpace T] (μ : Measure T) [SigmaFinite μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p ≠ ⊤)]
    (𝕜 : Type*) [RCLike 𝕜] (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W] :
    IsFAdmissible 𝕜 μ W (kotheBochnerSubmodule μ (Lp ℝ p μ) 𝕜 W)
      (kotheBochnerFNorm μ (Lp ℝ p μ) 𝕜 W) := by
  refine isFAdmissible_kotheBochner μ (Lp ℝ p μ) (isOrderContinuousBFS_lp μ p) (Or.inr ?_) 𝕜 W
  intro A hA hμA h_tend
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hptop : p ≠ ⊤ := Fact.out
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have heq : ∀ n, ‖MeasurableBanachFunctionSpace.indicator μ (Lp ℝ p μ) (A n) (hA n) (hμA n)‖ =
      (μ.real (A n)) ^ (p.toReal)⁻¹ := by
    intro n
    have hind_eq : MeasurableBanachFunctionSpace.indicator μ (Lp ℝ p μ) (A n) (hA n) (hμA n) =
        indicatorConstLp p (hA n) (hμA n).ne (1 : ℝ) := by
      apply MeasurableBanachFunctionSpace.toL0_injective (μ := μ)
      rw [MeasurableBanachFunctionSpace.toL0_indicator]
      apply AEEqFun.ext
      change (aeIndicator μ (A n) (hA n) (1 : ℝ) : T → ℝ) =ᵐ[μ]
        ((indicatorConstLp p (hA n) (hμA n).ne (1 : ℝ) : Lp ℝ p μ) : T → ℝ)
      exact (aeIndicator_coeFn μ (A n) (hA n) (1 : ℝ)).trans
        (indicatorConstLp_coeFn (p := p) (hs := hA n) (hμs := (hμA n).ne) (c := (1 : ℝ))).symm
    rw [hind_eq, norm_indicatorConstLp hp0 hptop, norm_one, one_mul, one_div]
  simp_rw [heq] at h_tend
  have hreal_tend : Tendsto (fun n ↦ μ.real (A n)) atTop (𝓝 0) := by
    have hpow := (Real.continuousAt_rpow_const 0 p.toReal (Or.inr hr.le)).tendsto
    rw [Real.zero_rpow hr.ne'] at hpow
    exact (hpow.comp h_tend).congr fun n ↦
      Real.rpow_inv_rpow measureReal_nonneg hr.ne'
  have hofReal := (ENNReal.continuous_ofReal.tendsto 0).comp hreal_tend
  rw [ENNReal.ofReal_zero] at hofReal
  exact hofReal.congr fun n ↦ ofReal_measureReal (hμA n).ne

/-- Unconditional Klee admissibility of Bochner $L^p(T, \mu; W)$ ($1 \le p < \infty$) via
Theorem 3.4 (complementing `isAdmissibleSpace_orliczPow` for $0 < p \le 1$). -/
theorem isAdmissibleSpace_bochnerLp {T : Type*} [MeasurableSpace T] (μ : Measure T) [SigmaFinite μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p ≠ ⊤)]
    (𝕜 : Type*) [RCLike 𝕜] (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W] :
    IsAdmissibleSpace 𝕜 (WithFNorm (kotheBochnerFNorm μ (Lp ℝ p μ) 𝕜 W)) := by
  let _ : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
  exact isAdmissibleSpace_of_isFAdmissible (isFAdmissible_bochnerLp μ p 𝕜 W)

/-- Scalar $L^p(T, \mu; \mathbb{R})$ ($1 \le p < \infty$) specialization (Example 3.7). -/
theorem isAdmissibleSpace_scalarLp {T : Type*} [MeasurableSpace T] (μ : Measure T) [SigmaFinite μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p ≠ ⊤)] :
    IsAdmissibleSpace ℝ (WithFNorm (kotheBochnerFNorm μ (Lp ℝ p μ) ℝ ℝ)) :=
  isAdmissibleSpace_bochnerLp μ p ℝ ℝ

end Papers.arxiv_2112_00349
