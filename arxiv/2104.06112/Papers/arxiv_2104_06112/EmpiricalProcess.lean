module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Bahadur efficiency of the maximum likelihood estimator and one-step estimator for
   quasi-arithmetic means of the Cauchy distribution", arXiv:2104.06112 (v2),
   https://arxiv.org/abs/2104.06112, DOI: https://doi.org/10.1007/s10463-021-00818-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.Cramer
public import PaperLib.Probability.LargeDeviations.SanovPolish
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2104_06112.Defs
public import TauCeti.Probability.LargeDeviations.Contraction
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Order.Compact
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Orlicz Duality and Empirical-Process Large Deviations for the Cayley Kernel

This module formalizes the exponential Orlicz space, dual rate functional, and empirical-process
large deviation principle on `K →ᵇ ℝ` (`ℓ_∞(K)` for compact `K ⊆ ℍ`) from Section 6 of
`arXiv:2104.06112v2` under standard Lean axioms:

* The repaired exponential Orlicz subspace `expIntegrableSubspace θ` requiring `∃ λ > 0` with
  `E^θ[exp(λ |g(X₁)|)] < ∞`, together with its Fenchel–Legendre dual functional `dualRateJ θ`.
* Compiling counterexample (`literalExpSpace`, `literalDualRateJ_eq_top`) proving that the
  literal space `{g | ∃ λ < +∞, E^θ[exp(λ |g(X₁)|)] < +∞}` (where `λ = 0` admits every measurable
  function) forces `literalDualRateJ θ l = ⊤` for every algebraic dual functional `l`.
* Continuity of the expectation map `ProbabilityMeasure ℝ → (K →ᵇ ℝ)` for compact `K : Set ℍ`,
  exact Daniell–Stone / Orlicz variational duality identifying the Sanov contracted rate with
  the `dualRateJ` infimum, and Lemma 6.3 (`HasLDP` and `IsGoodRateFunction` in `K →ᵇ ℝ`, plus the
  `liminf` closed-set upper-bound corollary).
* Zero-set rate reductions on nonempty compact `L : Set ℍ` identifying the infimum rate over
  `{z : L →ᵇ ℝ | ⨅ t : L, |z t| = 0}` with the pointwise MGF rate
  `⨅ t : L, ⨆ λ : ℝ, ENNReal.ofReal (-log E^θ[exp(λ h_i(X₁, t))])`.

## Main declarations

* `Papers.«arxiv-2104.06112».expIntegrableSubspace`
* `Papers.«arxiv-2104.06112».dualRateJ`
* `Papers.«arxiv-2104.06112».literalExpSpace`
* `Papers.«arxiv-2104.06112».literalDualRateJ_eq_top`
* `Papers.«arxiv-2104.06112».hasLDP_cayleyReEmpiricalProcess`
* `Papers.«arxiv-2104.06112».hasLDP_cayleyImEmpiricalProcess`
* `Papers.«arxiv-2104.06112».iInf_zeroInfSet_cayleyReDualRate`
* `Papers.«arxiv-2104.06112».iInf_zeroInfSet_cayleyImDualRate`

## Source correspondence

* Section 6 (`2-LDP-GM-revision.tex`, lines 582–625): `expIntegrableSubspace`, `dualRateJ`,
  `literalExpSpace`, `literalDualRateJ_eq_top`, `cayleyReEmpiricalProcess`,
  `cayleyImEmpiricalProcess`, `hasLDP_cayleyReEmpiricalProcess`,
  `hasLDP_cayleyImEmpiricalProcess`, `liminf_cayleyReEmpiricalProcess_isClosed_le`,
  `liminf_cayleyImEmpiricalProcess_isClosed_le`.
* Section 6 (`2-LDP-GM-revision.tex`, lines 659–676): `zeroInfSet`,
  `iInf_dualRateJ_cayleyKernelRe_eq_zero`, `iInf_dualRateJ_cayleyKernelIm_eq_zero`,
  `iInf_zeroInfSet_cayleyReDualRate_eq_dual`, `iInf_zeroInfSet_cayleyImDualRate_eq_dual`,
  `iInf_zeroInfSet_cayleyReDualRate`, `iInf_zeroInfSet_cayleyImDualRate`.
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory InformationTheory Complex UpperHalfPlane Filter Topology Set
  Function
open scoped ENNReal NNReal Real BoundedContinuousFunction

/-! ### 1. Shared helpers and bounded-measurable Daniell–Stone representation -/

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem integral_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {μ : Measure α} (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, Integrable (f j) μ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s)) (integrable_finset_sum_real s hs), ih hs]

private theorem nullSingleton_cauchyUHP (θ : ℍ) : NullSingletonClass (cauchyUHP θ) := by
  refine ⟨fun x ↦ ?_⟩; rw [cauchyUHP_eq_withDensity]
  exact withDensity_absolutelyContinuous volume (cauchyUHPPDF θ) (measure_singleton x)

private noncomputable def bddMeasSubspace : Submodule ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ | Measurable f ∧ ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C}
  zero_mem' := ⟨measurable_const, 0, fun _ ↦ by simp⟩
  add_mem' := fun {_ _} ⟨hf, Cf, hCf⟩ ⟨hg, Cg, hCg⟩ ↦
    ⟨hf.add hg, Cf + Cg, fun x ↦ (abs_add_le _ _).trans (add_le_add (hCf x) (hCg x))⟩
  smul_mem' := fun c {_} ⟨hf, C, hC⟩ ↦ ⟨hf.const_smul c, |c| * max C 0, fun x ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left C 0)) (abs_nonneg c)⟩

private theorem integrable_exp_bddMeas (θ : ℍ) (f : bddMeasSubspace) :
    Integrable (fun x : ℝ ↦ Real.exp (f.1 x)) (cauchyUHP θ) := by
  rcases f.2 with ⟨hf, C, hC⟩
  refine (integrable_const (Real.exp C)).mono'
    (Real.continuous_exp.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr ((le_abs_self (f.1 x)).trans (hC x))

private theorem log_integral_exp_neg_mul_nonpos (θ : ℍ) {f : ℝ → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : ℝ ↦ Real.exp ((-t) * f x)) (cauchyUHP θ) ∧
      Real.log (∫ x : ℝ, Real.exp ((-t) * f x) ∂cauchyUHP θ) ≤ 0 := by
  have hle1 : ∀ x : ℝ, Real.exp ((-t) * f x) ≤ 1 := fun x ↦
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (hf0 x))
  have hint : Integrable (fun x : ℝ ↦ Real.exp ((-t) * f x)) (cauchyUHP θ) :=
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hf.const_mul (-t)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle1 x)
  have hint_pos : 0 < ∫ x : ℝ, Real.exp ((-t) * f x) ∂cauchyUHP θ := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint]
    have hsupp : Function.support (fun x : ℝ ↦ Real.exp ((-t) * f x)) = univ := by
      ext x; simp [(Real.exp_pos _).ne']
    rw [hsupp, measure_univ]; exact zero_lt_one
  have hint_le : ∫ x : ℝ, Real.exp ((-t) * f x) ∂cauchyUHP θ ≤ 1 :=
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (integrable_const 1) (Filter.Eventually.of_forall hle1)).trans_eq (by simp)
  exact ⟨hint, Real.log_nonpos hint_pos.le hint_le⟩

private theorem indicator_iUnion_eq_sum_add_diff {A : ℕ → Set ℝ}
    (hdisj : Pairwise (Disjoint on A)) (N : ℕ) :
    (⋃ k : ℕ, A k).indicator (1 : ℝ → ℝ) =
      (∑ k ∈ Finset.range N, (A k).indicator (1 : ℝ → ℝ)) +
        ((⋃ k : ℕ, A k) \ ⋃ k ∈ Finset.range N, A k).indicator (1 : ℝ → ℝ) := by
  let S : Set ℝ := ⋃ k : ℕ, A k
  let R : Set ℝ := S \ ⋃ k ∈ Finset.range N, A k
  change S.indicator (1 : ℝ → ℝ) =
    (∑ k ∈ Finset.range N, (A k).indicator (1 : ℝ → ℝ)) + R.indicator (1 : ℝ → ℝ)
  ext x; simp only [Pi.add_apply, Finset.sum_apply]
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    by_cases hxN : x ∈ ⋃ k ∈ Finset.range N, A k
    · have hnotR : x ∉ R := fun h ↦ h.2 hxN
      rw [Set.indicator_of_notMem hnotR, add_zero]
      rcases Set.mem_iUnion₂.mp hxN with ⟨k₀, hk₀N, hk₀⟩
      rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by
        simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hk.symm) hk₀)])
        (fun hnot ↦ False.elim (hnot hk₀N))]
      simp [Set.indicator_of_mem hk₀]
    · have hmemR : x ∈ R := ⟨hx, hxN⟩
      rw [Set.indicator_of_mem hmemR, Pi.one_apply, Finset.sum_eq_zero, zero_add]
      intro k hk
      simp [Set.indicator_of_notMem (fun hxk ↦ hxN (Set.mem_iUnion₂.mpr ⟨k, hk, hxk⟩))]
  · have hnotR : x ∉ R := fun h ↦ hx h.1
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnotR, add_zero, Finset.sum_eq_zero]
    intro k _
    simp [Set.indicator_of_notMem (fun hxk ↦ hx (Set.mem_iUnion.mpr ⟨k, hxk⟩))]

private theorem exists_probMeasure_of_bddMeas_dual (θ : ℍ)
    (l₀ : Module.Dual ℝ bddMeasSubspace) (M : ℝ) (hM0 : 0 ≤ M)
    (hbound : ∀ f : bddMeasSubspace,
      l₀ f - Real.log (∫ x : ℝ, Real.exp (f.1 x) ∂cauchyUHP θ) ≤ M) :
    ∃ Q : ProbabilityMeasure ℝ,
      ((Q : Measure ℝ) ≪ cauchyUHP θ) ∧
      (∀ f : bddMeasSubspace, l₀ f = ∫ x : ℝ, f.1 x ∂(Q : Measure ℝ)) ∧
      klDiv (Q : Measure ℝ) (cauchyUHP θ) ≤
        ⨆ f : bddMeasSubspace,
          ENNReal.ofReal (l₀ f - Real.log (∫ x : ℝ, Real.exp (f.1 x) ∂cauchyUHP θ)) := by
  have hnonneg : ∀ f : bddMeasSubspace, (∀ x, 0 ≤ f.1 x) → 0 ≤ l₀ f := by
    intro f hf0; by_contra hlt
    have hlt' : l₀ f < 0 := lt_of_not_ge hlt
    let t : ℝ := (M + 1) / (-l₀ f)
    have ht : 0 < t := div_pos (by linarith) (neg_pos.mpr hlt')
    have hlog := (log_integral_exp_neg_mul_nonpos θ f.2.1 hf0 ht.le).2
    have hb := hbound ((-t) • f); rw [map_smul, smul_eq_mul] at hb
    have hval : (-t) * l₀ f = M + 1 := by dsimp [t]; field_simp [hlt'.ne]
    change (-t) * l₀ f - Real.log (∫ x : ℝ, Real.exp ((-t) * f.1 x) ∂cauchyUHP θ) ≤ M at hb
    linarith
  let oneElem : bddMeasSubspace := ⟨1, measurable_const, 1, fun _ ↦ by simp⟩
  have hone : l₀ oneElem = 1 := by
    by_contra h1
    let d : ℝ := l₀ oneElem - 1
    have hd : d ≠ 0 := sub_ne_zero.mpr h1
    let c : ℝ := (M + 1) / d
    have hb := hbound (c • oneElem)
    have hint_c : ∫ x : ℝ, Real.exp ((c • oneElem).1 x) ∂cauchyUHP θ = Real.exp c := by
      simp [oneElem]
    rw [map_smul, smul_eq_mul, hint_c, Real.log_exp] at hb
    have hval : c * l₀ oneElem - c = M + 1 := by
      rw [show c * l₀ oneElem - c = c * d by dsimp [d]; ring]; dsimp [c]; field_simp [hd]
    linarith
  let indElem (E : Set ℝ) (hE : MeasurableSet E) : bddMeasSubspace :=
    ⟨E.indicator 1, measurable_const.indicator hE, 1, fun x ↦ by by_cases hx : x ∈ E <;> simp [hx]⟩
  have hind_nonneg : ∀ E hE, 0 ≤ l₀ (indElem E hE) := fun E hE ↦
    hnonneg (indElem E hE) fun x ↦ by by_cases hx : x ∈ E <;> simp [indElem, hx]
  have hind_bound : ∀ (E : Set ℝ) (hE : MeasurableSet E) {t : ℝ}, 0 < t →
      l₀ (indElem E hE) ≤ M / t + ((Real.exp t - 1) / t) * (cauchyUHP θ).real E := by
    intro E hE t ht
    have hb := hbound (t • indElem E hE); rw [map_smul, smul_eq_mul] at hb
    have hexp_eq : (fun x : ℝ ↦ Real.exp ((t • indElem E hE).1 x)) =
        fun x : ℝ ↦ 1 + (Real.exp t - 1) * E.indicator (fun _ : ℝ ↦ (1 : ℝ)) x := by
      ext x; by_cases hx : x ∈ E <;> simp [indElem, hx]
    have hint_eq : ∫ x : ℝ, Real.exp ((t • indElem E hE).1 x) ∂cauchyUHP θ =
        1 + (Real.exp t - 1) * (cauchyUHP θ).real E := by
      rw [hexp_eq, integral_add (integrable_const 1)
        (((integrable_const (1 : ℝ)).indicator hE).const_mul _),
        integral_const_mul, integral_indicator_const _ hE]; simp
    have hu0 : 0 ≤ (Real.exp t - 1) * (cauchyUHP θ).real E :=
      mul_nonneg (sub_nonneg.mpr (Real.one_le_exp ht.le)) measureReal_nonneg
    have hlog := Real.log_le_sub_one_of_pos
      (by linarith : 0 < 1 + (Real.exp t - 1) * (cauchyUHP θ).real E)
    rw [hint_eq] at hb
    have htle : t * l₀ (indElem E hE) ≤ M + (Real.exp t - 1) * (cauchyUHP θ).real E := by linarith
    exact (by field_simp [ht.ne'] : l₀ (indElem E hE) = (t * l₀ (indElem E hE)) / t).trans_le
      ((div_le_div_of_nonneg_right htle ht.le).trans_eq (by ring))
  let μ_Q : Measure ℝ := Measure.ofMeasurable
    (fun E hE ↦ ENNReal.ofReal (l₀ (indElem E hE)))
    (by have heq : indElem ∅ .empty = 0 := by ext x; simp [indElem]
        simp [heq])
    (by
      intro A hA hdisj
      let S : Set ℝ := ⋃ k : ℕ, A k
      have hS : MeasurableSet S := MeasurableSet.iUnion hA
      let R : ℕ → Set ℝ := fun N ↦ S \ ⋃ k ∈ Finset.range N, A k
      have hR : ∀ N, MeasurableSet (R N) := fun N ↦
        hS.diff ((Finset.range N).measurableSet_biUnion fun k _ ↦ hA k)
      have hR_anti : Antitone R := fun m n hmn x hx ↦
        ⟨hx.1, fun hxn ↦ hx.2 (Set.mem_iUnion₂.mpr <| by
          rcases Set.mem_iUnion₂.mp hxn with ⟨k, hk, hxk⟩
          exact ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hmn), hxk⟩)⟩
      have hR_inter : (⋂ N : ℕ, R N) = ∅ := by
        ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
        by_cases hxS : x ∈ S
        · rcases Set.mem_iUnion.mp hxS with ⟨k₀, hk₀⟩
          exact ⟨k₀ + 1, fun hm ↦ hm.2 (Set.mem_iUnion₂.mpr
            ⟨k₀, Finset.mem_range.mpr (Nat.lt_succ_self k₀), hk₀⟩)⟩
        · exact ⟨0, fun hm ↦ hxS hm.1⟩
      have hμR : Tendsto (fun N ↦ cauchyUHP θ (R N)) atTop (𝓝 0) := by
        have ht := tendsto_measure_iInter_atTop (μ := cauchyUHP θ)
          (fun N ↦ (hR N).nullMeasurableSet) hR_anti ⟨0, measure_ne_top _ _⟩
        rwa [hR_inter, measure_empty] at ht
      have hrealR : Tendsto (fun N ↦ (cauchyUHP θ).real (R N)) atTop (𝓝 0) := by
        change Tendsto (ENNReal.toReal ∘ fun N ↦ cauchyUHP θ (R N)) atTop (𝓝 (0 : ℝ≥0∞).toReal)
        exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hμR
      have hlR : Tendsto (fun N ↦ l₀ (indElem (R N) (hR N))) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        let t : ℝ := 2 * (M + 1) / ε
        have ht : 0 < t := div_pos (by linarith) hε
        have hMt : M / t < ε / 2 := by
          have h1 : M / t = ε * M / (2 * (M + 1)) := by dsimp [t]; field_simp [hε.ne']
          rw [h1, div_lt_div_iff₀ (by linarith) two_pos]; nlinarith
        let C_t : ℝ := (Real.exp t - 1) / t
        have hCt : 0 < C_t := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)) ht
        rcases (Metric.tendsto_atTop.mp hrealR) ((ε / 2) / C_t)
            (div_pos (half_pos hε) hCt) with ⟨N₀, hN₀⟩
        refine ⟨N₀, fun N hN ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hind_nonneg (R N) (hR N))]
        have h1 := hN₀ N hN
        rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1
        have h2 : C_t * (cauchyUHP θ).real (R N) < ε / 2 := by
          have := (lt_div_iff₀' hCt).mp h1; linarith
        linarith [hind_bound (R N) (hR N) ht]
      have hhasSum : HasSum (fun k : ℕ ↦ l₀ (indElem (A k) (hA k))) (l₀ (indElem S hS)) := by
        rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ hind_nonneg (A k) (hA k))]
        have hsum_eq : ∀ N : ℕ, (∑ k ∈ Finset.range N, l₀ (indElem (A k) (hA k))) =
            l₀ (indElem S hS) - l₀ (indElem (R N) (hR N)) := fun N ↦ by
          have helem : indElem S hS =
              (∑ k ∈ Finset.range N, indElem (A k) (hA k)) + indElem (R N) (hR N) := by
            ext x
            simpa [S, R, indElem, Submodule.coe_sum] using
              congrFun (indicator_iUnion_eq_sum_add_diff hdisj N) x
          rw [helem, map_add, map_sum]; ring
        simp_rw [hsum_eq]; simpa using tendsto_const_nhds.sub hlR
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hind_nonneg (A k) (hA k)) hhasSum.summable,
        hhasSum.tsum_eq])
  have hμQ_apply : ∀ E (hE : MeasurableSet E), μ_Q E = ENNReal.ofReal (l₀ (indElem E hE)) :=
    fun E hE ↦ Measure.ofMeasurable_apply E hE
  have : IsProbabilityMeasure μ_Q := ⟨by
    rw [hμQ_apply univ .univ]
    have heq : indElem univ .univ = oneElem := by ext x; simp [indElem, oneElem]
    rw [heq, hone, ENNReal.ofReal_one]⟩
  let Q : ProbabilityMeasure ℝ := ⟨μ_Q, inferInstance⟩
  have hQ_real : ∀ E (hE : MeasurableSet E), (Q : Measure ℝ).real E = l₀ (indElem E hE) := by
    intro E hE; change (μ_Q E).toReal = l₀ (indElem E hE)
    rw [hμQ_apply E hE, ENNReal.toReal_ofReal (hind_nonneg E hE)]
  have hQ_ac : (Q : Measure ℝ) ≪ cauchyUHP θ := by
    refine Measure.AbsolutelyContinuous.mk fun E hE hE0 ↦ ?_
    change μ_Q E = 0; rw [hμQ_apply E hE, ENNReal.ofReal_eq_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let t : ℝ := (M + 1) / ε
    have hb := hind_bound E hE (div_pos (by linarith) hε : 0 < t)
    have hreal0 : (cauchyUHP θ).real E = 0 := by simp [Measure.real, hE0]
    rw [hreal0, mul_zero, add_zero] at hb
    refine hb.trans ?_
    have h1 : M / t = ε * M / (M + 1) := by dsimp [t]; field_simp [hε.ne']
    rw [h1]
    exact (div_le_div_of_nonneg_right (by nlinarith) (by linarith)).trans_eq
      (mul_div_cancel_right₀ ε (by linarith))
  have hrep_nonneg : ∀ f : bddMeasSubspace, (∀ x, 0 ≤ f.1 x) →
      l₀ f = ∫ x : ℝ, f.1 x ∂(Q : Measure ℝ) := by
    intro f hf0; rcases f.2 with ⟨hf_meas, C₀, hC₀⟩
    let C : ℝ := max C₀ 0
    have hCf : ∀ x, f.1 x ≤ C := fun x ↦
      (le_abs_self (f.1 x)).trans ((hC₀ x).trans (le_max_left C₀ 0))
    apply eq_of_forall_dist_le; intro ε hε
    let N : ℕ := Nat.floor (C / ε) + 1
    let E : ℕ → Set ℝ := fun k ↦ {x : ℝ | (k : ℝ) * ε ≤ f.1 x ∧ f.1 x < ((k : ℝ) + 1) * ε}
    have hE : ∀ k, MeasurableSet (E k) := fun k ↦
      (measurableSet_le measurable_const hf_meas).inter (measurableSet_lt hf_meas measurable_const)
    let stepElem : bddMeasSubspace :=
      ∑ k ∈ Finset.range N, ((k : ℝ) * ε) • indElem (E k) (hE k)
    have hstep_bounds : ∀ x : ℝ, stepElem.1 x ≤ f.1 x ∧ f.1 x - stepElem.1 x ≤ ε := by
      intro x
      let k₀ : ℕ := Nat.floor (f.1 x / ε)
      have hk₀_mem : k₀ ∈ Finset.range N := Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (hCf x) hε.le)))
      have hxk₀ : x ∈ E k₀ :=
        ⟨(le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg (hf0 x) hε.le)),
         (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one (f.1 x / ε))⟩
      have hstep_val : stepElem.1 x = (k₀ : ℝ) * ε := by
        simp only [stepElem, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single k₀]
        · simp [indElem, Set.indicator_of_mem hxk₀]
        · intro k _ hk
          have hnot : x ∉ E k := fun hxk ↦ by
            rcases lt_trichotomy k k₀ with hlt | rfl | hgt
            · have hk1 : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              nlinarith [hxk.2, hxk₀.1]
            · exact hk rfl
            · have hk1 : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
              nlinarith [hxk₀.2, hxk.1]
          change ((k : ℝ) * ε) * (E k).indicator (1 : ℝ → ℝ) x = 0
          rw [Set.indicator_of_notMem hnot, mul_zero]
        · intro hnot; exact False.elim (hnot hk₀_mem)
      rw [hstep_val]; exact ⟨hxk₀.1, by linarith [hxk₀.2]⟩
    have hl_step : l₀ stepElem = ∫ x : ℝ, stepElem.1 x ∂(Q : Measure ℝ) := by
      simp only [stepElem, map_sum, map_smul, smul_eq_mul, Submodule.coe_sum,
        Submodule.coe_smul_of_tower]
      have heq_fn : (fun x : ℝ ↦ (∑ k ∈ Finset.range N,
          ((k : ℝ) * ε) • (indElem (E k) (hE k)).1) x) =
          fun x ↦ ∑ k ∈ Finset.range N, ((k : ℝ) * ε) * (E k).indicator (1 : ℝ → ℝ) x := by
        ext x; simp [indElem]
      rw [heq_fn, integral_finset_sum_real (Finset.range N)
        (fun k x ↦ ((k : ℝ) * ε) * (E k).indicator (1 : ℝ → ℝ) x)
        (fun k _ ↦ ((integrable_const (1 : ℝ)).indicator (hE k)).const_mul _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, integral_indicator_one (hE k), hQ_real (E k) (hE k)]
    have hl_ge : 0 ≤ l₀ f - l₀ stepElem := by
      rw [← map_sub]; exact hnonneg _ fun x ↦ sub_nonneg.mpr (hstep_bounds x).1
    have hl_le : l₀ f - l₀ stepElem ≤ ε := by
      have hdiff : 0 ≤ l₀ (ε • oneElem - (f - stepElem)) := hnonneg _ fun x ↦ by
        simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, Pi.sub_apply, Pi.smul_apply,
          oneElem, Pi.one_apply, smul_eq_mul, mul_one]; linarith [(hstep_bounds x).2]
      rw [map_sub, map_sub, map_smul, smul_eq_mul, hone, mul_one] at hdiff; linarith
    have hint_f : Integrable f.1 (Q : Measure ℝ) :=
      (integrable_const C).mono' hf_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hf0 x)]; exact hCf x)
    have hint_step : Integrable stepElem.1 (Q : Measure ℝ) := by
      rcases stepElem.2 with ⟨hs_meas, Cs, hCs⟩
      exact (integrable_const Cs).mono' hs_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hCs x)
    have hQ_ge : 0 ≤ (∫ x : ℝ, f.1 x ∂(Q : Measure ℝ)) -
        ∫ x : ℝ, stepElem.1 x ∂(Q : Measure ℝ) := by
      rw [← integral_sub hint_f hint_step]
      exact integral_nonneg fun x ↦ sub_nonneg.mpr (hstep_bounds x).1
    have hQ_le : (∫ x : ℝ, f.1 x ∂(Q : Measure ℝ)) -
        ∫ x : ℝ, stepElem.1 x ∂(Q : Measure ℝ) ≤ ε := by
      rw [← integral_sub hint_f hint_step]
      exact (integral_mono (hint_f.sub hint_step) (integrable_const ε)
        fun x ↦ (hstep_bounds x).2).trans_eq (by simp)
    rw [Real.dist_eq, abs_le]; constructor <;> linarith
  have hrep : ∀ f : bddMeasSubspace, l₀ f = ∫ x : ℝ, f.1 x ∂(Q : Measure ℝ) := by
    intro f; rcases f.2 with ⟨hf_meas, C₀, hC₀⟩
    let C : ℝ := max C₀ 0
    have hfC_nonneg : ∀ x : ℝ, 0 ≤ (f + C • oneElem).1 x := fun x ↦ by
      have habs : -C ≤ f.1 x := by linarith [neg_abs_le (f.1 x), (hC₀ x).trans (le_max_left C₀ 0)]
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
        oneElem, Pi.one_apply, smul_eq_mul, mul_one]; linarith
    have h1 := hrep_nonneg (f + C • oneElem) hfC_nonneg
    have hint_f : Integrable f.1 (Q : Measure ℝ) :=
      (integrable_const C).mono' hf_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact (hC₀ x).trans (le_max_left C₀ 0))
    have hadd_int : ∫ x : ℝ, (f + C • oneElem).1 x ∂(Q : Measure ℝ) =
        (∫ x : ℝ, f.1 x ∂(Q : Measure ℝ)) + C := by
      have heq_fn : (fun x : ℝ ↦ (f + C • oneElem).1 x) = fun x : ℝ ↦ f.1 x + C := by
        ext x; simp [oneElem]
      rw [heq_fn, integral_add hint_f (integrable_const C)]; simp
    rw [map_add, map_smul, smul_eq_mul, hone, mul_one, hadd_int] at h1; linarith
  refine ⟨Q, hQ_ac, hrep, ?_⟩
  rw [TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp]
  refine iSup₂_le fun f hf_meas ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
  let fElem : bddMeasSubspace := ⟨f, hf_meas, C, hC⟩
  rw [← hrep fElem]
  exact le_iSup (fun g : bddMeasSubspace ↦
    ENNReal.ofReal (l₀ g - Real.log (∫ x : ℝ, Real.exp (g.1 x) ∂cauchyUHP θ))) fElem

/-! ### 2. Orlicz subspace `expIntegrableSubspace`, `dualRateJ`, and Erratum 3 -/

/-- Exponentially integrable function space `ℒ_θ` over `cauchyUHP θ`, consisting of a.e.-strongly
measurable functions `g : ℝ → ℝ` satisfying `E^θ[exp(λ |g(X)|)] < ∞` for some `λ > 0`. -/
noncomputable def expIntegrableSubspace (θ : ℍ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {g : ℝ → ℝ |
    AEStronglyMeasurable g (cauchyUHP θ) ∧
      ∃ lam : ℝ, 0 < lam ∧ Integrable (fun x : ℝ ↦ Real.exp (lam * |g x|)) (cauchyUHP θ)}
  zero_mem' := ⟨aestronglyMeasurable_zero, 1, zero_lt_one, by simp⟩
  add_mem' := by
    rintro g₁ g₂ ⟨hm₁, lam₁, hlam₁, hint₁⟩ ⟨hm₂, lam₂, hlam₂, hint₂⟩
    let lam : ℝ := min lam₁ lam₂ / 2
    have hlam : 0 < lam := half_pos (lt_min hlam₁ hlam₂)
    refine ⟨hm₁.add hm₂, lam, hlam, ?_⟩
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ ↦ Real.exp (lam * |(g₁ + g₂) x|)) (cauchyUHP θ) :=
      Real.continuous_exp.comp_aestronglyMeasurable (((hm₁.add hm₂).norm).const_mul lam)
    refine (hint₁.add hint₂).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply, Pi.add_apply]
    have htri : lam * |g₁ x + g₂ x| ≤ (lam₁ / 2) * |g₁ x| + (lam₂ / 2) * |g₂ x| := by
      have hle1 : lam ≤ lam₁ / 2 := by dsimp [lam]; linarith [min_le_left lam₁ lam₂]
      have hle2 : lam ≤ lam₂ / 2 := by dsimp [lam]; linarith [min_le_right lam₁ lam₂]
      calc lam * |g₁ x + g₂ x|
        _ ≤ lam * (|g₁ x| + |g₂ x|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hlam.le
        _ = lam * |g₁ x| + lam * |g₂ x| := mul_add _ _ _
        _ ≤ (lam₁ / 2) * |g₁ x| + (lam₂ / 2) * |g₂ x| :=
          add_le_add (mul_le_mul_of_nonneg_right hle1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hle2 (abs_nonneg _))
    rcases le_total (lam₁ * |g₁ x|) (lam₂ * |g₂ x|) with hle | hle
    · linarith [Real.exp_le_exp.mpr (show lam * |g₁ x + g₂ x| ≤ lam₂ * |g₂ x| by linarith),
        Real.exp_pos (lam₁ * |g₁ x|)]
    · linarith [Real.exp_le_exp.mpr (show lam * |g₁ x + g₂ x| ≤ lam₁ * |g₁ x| by linarith),
        Real.exp_pos (lam₂ * |g₂ x|)]
  smul_mem' := by
    rintro c g ⟨hm, lam, hlam, hint⟩
    by_cases hc : c = 0
    · subst hc; simp only [zero_smul]
      exact ⟨aestronglyMeasurable_zero, 1, zero_lt_one, by simp⟩
    · have hpos : 0 < |c| := abs_pos.mpr hc
      refine ⟨hm.const_smul c, lam / |c|, div_pos hlam hpos, ?_⟩
      have heq : (fun x : ℝ ↦ Real.exp ((lam / |c|) * |(c • g) x|)) =
          fun x : ℝ ↦ Real.exp (lam * |g x|) := by
        ext x; simp only [Pi.smul_apply, smul_eq_mul, abs_mul]; congr 1; field_simp [hpos.ne']
      rwa [heq]

@[simp]
theorem mem_expIntegrableSubspace_iff {θ : ℍ} {g : ℝ → ℝ} :
    g ∈ expIntegrableSubspace θ ↔
      AEStronglyMeasurable g (cauchyUHP θ) ∧
        ∃ lam : ℝ, 0 < lam ∧
          Integrable (fun x : ℝ ↦ Real.exp (lam * |g x|)) (cauchyUHP θ) := by rfl

/-- Every bounded measurable function `ℝ → ℝ` belongs to `expIntegrableSubspace θ`. -/
theorem bounded_mem_expIntegrableSubspace (θ : ℍ) {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) : g ∈ expIntegrableSubspace θ := by
  rw [mem_expIntegrableSubspace_iff]; refine ⟨hg.aestronglyMeasurable, 1, zero_lt_one, ?_⟩
  refine (integrable_const (Real.exp C)).mono'
    (Real.continuous_exp.comp_aestronglyMeasurable (hg.aestronglyMeasurable.norm.const_mul 1))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]; exact Real.exp_le_exp.mpr (hC x)

/-- Every bounded measurable function `g : ℝ → ℝ` has `exp ∘ g` integrable under `cauchyUHP θ`. -/
theorem integrable_exp_of_bounded (θ : ℍ) {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable (fun x : ℝ ↦ Real.exp (g x)) (cauchyUHP θ) :=
  integrable_exp_bddMeas θ ⟨g, hg, C, hC⟩

private structure CayleyPartSpec (part : ℝ → ℍ → ℝ) : Prop where
  cont : Continuous (fun p : ℝ × ℍ ↦ part p.1 p.2)
  bdd : ∀ x t, |part x t| ≤ 1
  lip : ∀ x s t, |part x s - part x t| ≤ 2 * ‖(s : ℂ) - (t : ℂ)‖ / t.im

private theorem CayleyPartSpec.measurable {part : ℝ → ℍ → ℝ} (hp : CayleyPartSpec part) (t : ℍ) :
    Measurable (fun x : ℝ ↦ part x t) :=
  (hp.cont.comp (continuous_id.prodMk continuous_const)).measurable

private theorem CayleyPartSpec.mem_exp {part : ℝ → ℍ → ℝ} (hp : CayleyPartSpec part) (θ t : ℍ) :
    (fun x : ℝ ↦ part x t) ∈ expIntegrableSubspace θ :=
  bounded_mem_expIntegrableSubspace θ (hp.measurable t) (fun x ↦ hp.bdd x t)

private theorem CayleyPartSpec.integrable {part : ℝ → ℍ → ℝ} (hp : CayleyPartSpec part)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℍ) :
    Integrable (fun x : ℝ ↦ part x t) μ :=
  (integrable_const (1 : ℝ)).mono' (hp.measurable t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hp.bdd x t)

private theorem continuous_cayleyKernel_prod :
    Continuous (fun p : ℝ × ℍ ↦ cayleyKernel (p.1 : ℂ) p.2) := by
  rw [show (fun p : ℝ × ℍ ↦ cayleyKernel (p.1 : ℂ) p.2) =
      fun p : ℝ × ℍ ↦ ((p.1 : ℂ) - (p.2 : ℂ)) / ((p.1 : ℂ) - starRingEnd ℂ (p.2 : ℂ)) from
    funext fun p ↦ cayleyKernel_apply (p.1 : ℂ) p.2]
  have h1 : Continuous (fun p : ℝ × ℍ ↦ (p.1 : ℂ)) := Complex.continuous_ofReal.comp continuous_fst
  have h2 : Continuous (fun p : ℝ × ℍ ↦ (p.2 : ℂ)) :=
    UpperHalfPlane.continuous_coe.comp continuous_snd
  exact (h1.sub h2).div (h1.sub (Complex.continuous_conj.comp h2))
    fun p ↦ ofReal_sub_conj_ne_zero p.1 p.2

private theorem spec_cayleyKernelRe : CayleyPartSpec cayleyKernelRe where
  cont := by
    rw [show (fun p : ℝ × ℍ ↦ cayleyKernelRe p.1 p.2) =
      fun p : ℝ × ℍ ↦ (cayleyKernel (p.1 : ℂ) p.2).re from
      funext fun p ↦ cayleyKernelRe_apply p.1 p.2]
    exact Complex.continuous_re.comp continuous_cayleyKernel_prod
  bdd := abs_cayleyKernelRe_le_one
  lip := fun x s t ↦ by
    rw [cayleyKernelRe_apply, cayleyKernelRe_apply, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (norm_cayleyKernel_sub_le x s t)

private theorem spec_cayleyKernelIm : CayleyPartSpec cayleyKernelIm where
  cont := by
    rw [show (fun p : ℝ × ℍ ↦ cayleyKernelIm p.1 p.2) =
      fun p : ℝ × ℍ ↦ (cayleyKernel (p.1 : ℂ) p.2).im from
      funext fun p ↦ cayleyKernelIm_apply p.1 p.2]
    exact Complex.continuous_im.comp continuous_cayleyKernel_prod
  bdd := abs_cayleyKernelIm_le_one
  lip := fun x s t ↦ by
    rw [cayleyKernelIm_apply, cayleyKernelIm_apply, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (norm_cayleyKernel_sub_le x s t)

/-- `x ↦ cayleyKernelRe x t` belongs to `expIntegrableSubspace θ` for every `θ, t : ℍ`. -/
theorem cayleyKernelRe_mem_expIntegrableSubspace (θ t : ℍ) :
    (fun x : ℝ ↦ cayleyKernelRe x t) ∈ expIntegrableSubspace θ :=
  spec_cayleyKernelRe.mem_exp θ t

/-- `x ↦ cayleyKernelIm x t` belongs to `expIntegrableSubspace θ` for every `θ, t : ℍ`. -/
theorem cayleyKernelIm_mem_expIntegrableSubspace (θ t : ℍ) :
    (fun x : ℝ ↦ cayleyKernelIm x t) ∈ expIntegrableSubspace θ :=
  spec_cayleyKernelIm.mem_exp θ t

/-- Fenchel–Legendre dual rate functional `J_θ(l) = sup_{g ∈ ℒ_θ} (l(g) - log E^θ[exp(g(X₁))])`
over functions `g ∈ expIntegrableSubspace θ` with integrable exponential. -/
noncomputable def dualRateJ (θ : ℍ) (l : Module.Dual ℝ (expIntegrableSubspace θ)) : ℝ≥0∞ :=
  ⨆ (g : expIntegrableSubspace θ)
    (_ : Integrable (fun x : ℝ ↦ Real.exp (g.1 x)) (cauchyUHP θ)),
    ENNReal.ofReal (l g - Real.log (∫ x : ℝ, Real.exp (g.1 x) ∂cauchyUHP θ))

theorem dualRateJ_def (θ : ℍ) :
    dualRateJ θ = fun l : Module.Dual ℝ (expIntegrableSubspace θ) ↦
      ⨆ (g : expIntegrableSubspace θ)
        (_ : Integrable (fun x : ℝ ↦ Real.exp (g.1 x)) (cauchyUHP θ)),
        ENNReal.ofReal (l g - Real.log (∫ x : ℝ, Real.exp (g.1 x) ∂cauchyUHP θ)) := by rfl

@[simp]
theorem dualRateJ_apply (θ : ℍ) (l : Module.Dual ℝ (expIntegrableSubspace θ)) :
    dualRateJ θ l =
      ⨆ (g : expIntegrableSubspace θ)
        (_ : Integrable (fun x : ℝ ↦ Real.exp (g.1 x)) (cauchyUHP θ)),
        ENNReal.ofReal (l g - Real.log (∫ x : ℝ, Real.exp (g.1 x) ∂cauchyUHP θ)) := by rfl

/-- Literal display space `{g : ℝ → ℝ | ∃ λ ∈ ℝ, E^θ[exp(λ |g(X₁)|)] < ∞}` omitting `0 < λ`,
which collapses via `λ = 0` to all a.e.-strongly measurable functions `ℝ → ℝ`. -/
noncomputable def literalExpSpace (θ : ℍ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {g : ℝ → ℝ |
    AEStronglyMeasurable g (cauchyUHP θ) ∧
      ∃ lam : ℝ, Integrable (fun x : ℝ ↦ Real.exp (lam * |g x|)) (cauchyUHP θ)}
  zero_mem' := ⟨aestronglyMeasurable_zero, 0, by simp⟩
  add_mem' := by rintro g₁ g₂ ⟨hm₁, _⟩ ⟨hm₂, _⟩; exact ⟨hm₁.add hm₂, 0, by simp⟩
  smul_mem' := by rintro c g ⟨hm, _⟩; exact ⟨hm.const_smul c, 0, by simp⟩

@[simp]
theorem mem_literalExpSpace_iff {θ : ℍ} {g : ℝ → ℝ} :
    g ∈ literalExpSpace θ ↔ AEStronglyMeasurable g (cauchyUHP θ) :=
  ⟨fun h ↦ h.1, fun hm ↦ ⟨hm, 0, by simp⟩⟩

/-- Dual rate functional defined over the literal unguarded space `literalExpSpace θ`. -/
noncomputable def literalDualRateJ (θ : ℍ) (l : Module.Dual ℝ (literalExpSpace θ)) : ℝ≥0∞ :=
  ⨆ (g : literalExpSpace θ)
    (_ : Integrable (fun x : ℝ ↦ Real.exp (g.1 x)) (cauchyUHP θ)),
    ENNReal.ofReal (l g - Real.log (∫ x : ℝ, Real.exp (g.1 x) ∂cauchyUHP θ))

theorem literalDualRateJ_def (θ : ℍ) :
    literalDualRateJ θ = fun l : Module.Dual ℝ (literalExpSpace θ) ↦
      ⨆ (g : literalExpSpace θ)
        (_ : Integrable (fun x : ℝ ↦ Real.exp (g.1 x)) (cauchyUHP θ)),
        ENNReal.ofReal (l g - Real.log (∫ x : ℝ, Real.exp (g.1 x) ∂cauchyUHP θ)) := by rfl

@[simp]
theorem literalDualRateJ_apply (θ : ℍ) (l : Module.Dual ℝ (literalExpSpace θ)) :
    literalDualRateJ θ l =
      ⨆ (g : literalExpSpace θ)
        (_ : Integrable (fun x : ℝ ↦ Real.exp (g.1 x)) (cauchyUHP θ)),
        ENNReal.ofReal (l g - Real.log (∫ x : ℝ, Real.exp (g.1 x) ∂cauchyUHP θ)) := by rfl

private theorem disjoint_indicator_series_measurable {A : ℕ → Set ℝ}
    (hA : ∀ k, MeasurableSet (A k)) (hdisj : Pairwise (Disjoint on A)) (c : ℕ → ℝ) :
    Measurable (fun x : ℝ ↦ ∑' k : ℕ, c k * (A k).indicator (1 : ℝ → ℝ) x) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N x ↦ ∑ k ∈ Finset.range N, c k * (A k).indicator (1 : ℝ → ℝ) x)
    (fun N ↦ Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (measurable_const.indicator (hA k)))
    (tendsto_pi_nhds.mpr fun x ↦ ?_)
  by_cases hx : ∃ k, x ∈ A k
  · rcases hx with ⟨k₀, hk₀⟩
    have hzero : ∀ k, k ≠ k₀ → c k * (A k).indicator (1 : ℝ → ℝ) x = 0 := fun k hk ↦ by
      simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hk.symm) hk₀)]
    rw [tsum_eq_single k₀ hzero]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop k₀] with N hN
    exact (Finset.sum_eq_single k₀ (fun k _ hk ↦ hzero k hk)
      (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr hN)))).symm
  · have hzero : ∀ k, c k * (A k).indicator (1 : ℝ → ℝ) x = 0 := fun k ↦ by
      simp [Set.indicator_of_notMem (fun hxk ↦ hx ⟨k, hxk⟩)]
    simp [hzero]

private theorem sum_le_disjoint_indicator_series {A : ℕ → Set ℝ}
    (hdisj : Pairwise (Disjoint on A)) {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) (N : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range N, c k * (A k).indicator (1 : ℝ → ℝ) x) ≤
      ∑' k : ℕ, c k * (A k).indicator (1 : ℝ → ℝ) x := by
  by_cases hx : ∃ k, x ∈ A k
  · rcases hx with ⟨k₀, hk₀⟩
    have hzero : ∀ k, k ≠ k₀ → c k * (A k).indicator (1 : ℝ → ℝ) x = 0 := fun k hk ↦ by
      simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hk.symm) hk₀)]
    rw [tsum_eq_single k₀ hzero]
    by_cases hkN : k₀ < N
    · rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ hzero k hk)
        (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr hkN)))]
    · rw [Finset.sum_eq_zero fun k hk ↦ hzero k (ne_of_lt (lt_of_lt_of_le
        (Finset.mem_range.mp hk) (not_lt.mp hkN)))]
      simp [Set.indicator_of_mem hk₀, hc k₀]
  · have hzero : ∀ k, c k * (A k).indicator (1 : ℝ → ℝ) x = 0 := fun k ↦ by
      simp [Set.indicator_of_notMem (fun hxk ↦ hx ⟨k, hxk⟩)]
    simp [hzero]

/-- **Counterexample to the unguarded `λ < +∞` space**: when `0 < λ` is omitted so
`literalExpSpace θ` contains every a.e.-measurable function `ℝ → ℝ`, the dual functional
`literalDualRateJ θ l` equals `⊤` for every `l : Module.Dual ℝ (literalExpSpace θ)`. -/
theorem literalDualRateJ_eq_top (θ : ℍ) (l : Module.Dual ℝ (literalExpSpace θ)) :
    literalDualRateJ θ l = ⊤ := by
  classical
  by_contra hne
  let M : ℝ := (literalDualRateJ θ l).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  let mkLit (f : ℝ → ℝ) (hf : Measurable f) : literalExpSpace θ :=
    ⟨f, mem_literalExpSpace_iff.mpr hf.aestronglyMeasurable⟩
  have hbound_all : ∀ (f : ℝ → ℝ) (hf : Measurable f)
      (hint : Integrable (fun x : ℝ ↦ Real.exp (f x)) (cauchyUHP θ)),
      l (mkLit f hf) - Real.log (∫ x : ℝ, Real.exp (f x) ∂cauchyUHP θ) ≤ M := by
    intro f hf hint
    have hle : ENNReal.ofReal
        (l (mkLit f hf) - Real.log (∫ x : ℝ, Real.exp (f x) ∂cauchyUHP θ)) ≤
        literalDualRateJ θ l := by
      rw [literalDualRateJ_apply]; exact le_iSup_of_le (mkLit f hf) (le_iSup_of_le hint le_rfl)
    by_cases hpos : 0 ≤ l (mkLit f hf) - Real.log (∫ x : ℝ, Real.exp (f x) ∂cauchyUHP θ)
    · exact (ENNReal.ofReal_le_iff_le_toReal hne).mp hle
    · linarith
  have hnonneg_all : ∀ (f : ℝ → ℝ) (hf : Measurable f), (∀ x, 0 ≤ f x) →
      0 ≤ l (mkLit f hf) := by
    intro f hf hf0; by_contra hlt
    have hlt' : l (mkLit f hf) < 0 := lt_of_not_ge hlt
    let t : ℝ := (M + 1) / (-l (mkLit f hf))
    have ht : 0 < t := div_pos (by linarith) (neg_pos.mpr hlt')
    rcases log_integral_exp_neg_mul_nonpos θ hf hf0 ht.le with ⟨hint, hlog⟩
    have hb := hbound_all (fun x ↦ (-t) * f x) (hf.const_mul (-t)) hint
    have hlin : l (mkLit (fun x ↦ (-t) * f x) (hf.const_mul (-t))) = (-t) * l (mkLit f hf) := by
      rw [show mkLit (fun x ↦ (-t) * f x) (hf.const_mul (-t)) = (-t) • mkLit f hf by ext x; rfl,
        map_smul, smul_eq_mul]
    rw [hlin] at hb
    have hval : (-t) * l (mkLit f hf) = M + 1 := by dsimp [t]; field_simp [hlt'.ne]
    linarith
  let incl : bddMeasSubspace →ₗ[ℝ] literalExpSpace θ :=
    { toFun := fun f ↦ mkLit f.1 f.2.1
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
  rcases exists_probMeasure_of_bddMeas_dual θ (l.comp incl) M hM0
      (fun f ↦ hbound_all f.1 f.2.1 (integrable_exp_bddMeas θ f)) with
    ⟨Q, hQ_ac, hQ_rep, _⟩
  have : NullSingletonClass (Q : Measure ℝ) :=
    ⟨fun x ↦ hQ_ac ((nullSingleton_cauchyUHP θ).measure_singleton x)⟩
  let halving : ∀ k : ℕ, {R : Set ℝ // MeasurableSet R ∧ (Q : Measure ℝ) R = (2 : ℝ≥0∞)⁻¹ ^ k} :=
    Nat.rec ⟨univ, .univ, by simp⟩ fun k ih ↦ by
      have hle : (2 : ℝ≥0∞)⁻¹ ^ (k + 1) ≤ (Q : Measure ℝ) ih.1 := by
        rw [ih.2.2, pow_succ]; exact mul_le_of_le_one_right zero_le (by norm_num)
      have hex := Measure.exists_subset_measure_eq_of_nullSingleton (Q : Measure ℝ)
        ih.2.1 (measure_ne_top _ _) hle
      exact ⟨hex.choose, hex.choose_spec.2.1, hex.choose_spec.2.2⟩
  have hhalv_sub : ∀ k : ℕ, (halving (k + 1)).1 ⊆ (halving k).1 := fun k ↦ by
    have hle : (2 : ℝ≥0∞)⁻¹ ^ (k + 1) ≤ (Q : Measure ℝ) (halving k).1 := by
      rw [(halving k).2.2, pow_succ]; exact mul_le_of_le_one_right zero_le (by norm_num)
    exact (Measure.exists_subset_measure_eq_of_nullSingleton (Q : Measure ℝ)
      (halving k).2.1 (measure_ne_top _ _) hle).choose_spec.1
  have hhalv_anti : Antitone (fun k ↦ (halving k).1) := antitone_nat_of_succ_le hhalv_sub
  let S : ℕ → Set ℝ := fun k ↦ (halving k).1 \ (halving (k + 1)).1
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦ (halving k).2.1.diff (halving (k + 1)).2.1
  have hS_disj : Pairwise (Disjoint on S) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun x hxi hxj ↦ hxi.2 (hhalv_anti (Nat.succ_le_of_lt hlt) hxj.1)
    · exact Set.disjoint_left.mpr fun x hxi hxj ↦ hxj.2 (hhalv_anti (Nat.succ_le_of_lt hgt) hxi.1)
  have hS_real : ∀ k : ℕ, (Q : Measure ℝ).real (S k) = (2 : ℝ)⁻¹ ^ (k + 1) := fun k ↦ by
    have hmeas_eq : (Q : Measure ℝ) (S k) = (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
      rw [measure_sdiff (hhalv_sub k) (halving (k + 1)).2.1.nullMeasurableSet
        (measure_ne_top _ _), (halving k).2.2, (halving (k + 1)).2.2, pow_succ]
      have hfin : (2 : ℝ≥0∞)⁻¹ ^ k ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
      refine ENNReal.sub_eq_of_eq_add (ENNReal.mul_ne_top hfin (by norm_num)) ?_
      calc (2 : ℝ≥0∞)⁻¹ ^ k
        _ = (2 : ℝ≥0∞)⁻¹ ^ k * (2⁻¹ + 2⁻¹) := by rw [ENNReal.inv_two_add_inv_two, mul_one]
        _ = (2 : ℝ≥0∞)⁻¹ ^ k * 2⁻¹ + (2 : ℝ≥0∞)⁻¹ ^ k * 2⁻¹ := mul_add _ _ _
    simp [Measure.real, hmeas_eq]
  let c : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (k + 1)
  let G : ℝ → ℝ := fun x ↦ ∑' k : ℕ, c k * (S k).indicator (1 : ℝ → ℝ) x
  have hG_meas : Measurable G := disjoint_indicator_series_measurable hS_meas hS_disj c
  let K : ℕ := Nat.floor (max (l (mkLit G hG_meas)) 0) + 1
  let G_K : bddMeasSubspace :=
    ⟨fun x ↦ ∑ k ∈ Finset.range K, c k * (S k).indicator (1 : ℝ → ℝ) x,
      Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul (measurable_const.indicator (hS_meas k)),
      ∑ k ∈ Finset.range K, c k, fun x ↦ by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul, abs_of_pos (by positivity : 0 < c k)]
        by_cases hx : x ∈ S k <;> simp [hx, le_of_lt (by positivity : 0 < c k)]⟩
  have hGK_le : l (incl G_K) ≤ l (mkLit G hG_meas) := by
    have hdiff : 0 ≤ l (mkLit G hG_meas - incl G_K) := by
      rw [show mkLit G hG_meas - incl G_K =
        mkLit (fun x ↦ G x - G_K.1 x) (hG_meas.sub G_K.2.1) by ext x; rfl]
      exact hnonneg_all _ (hG_meas.sub G_K.2.1) fun x ↦
        sub_nonneg.mpr (sum_le_disjoint_indicator_series hS_disj (fun k ↦ by positivity) K x)
    rwa [map_sub, sub_nonneg] at hdiff
  have hGK_val : l (incl G_K) = (K : ℝ) := by
    change (l.comp incl) G_K = (K : ℝ)
    rw [hQ_rep G_K]; simp only [G_K]
    rw [integral_finset_sum_real (Finset.range K)
      (fun k x ↦ c k * (S k).indicator (1 : ℝ → ℝ) x)
      (fun k _ ↦ ((integrable_const (1 : ℝ)).indicator (hS_meas k)).const_mul (c k))]
    have hterm : ∀ k : ℕ, ∫ x : ℝ, c k * (S k).indicator (1 : ℝ → ℝ) x ∂(Q : Measure ℝ) = 1 := by
      intro k; rw [integral_const_mul, integral_indicator_one (hS_meas k), hS_real k]
      dsimp [c]; rw [inv_pow, mul_inv_cancel₀ (by positivity)]
    simp [hterm]
  rw [hGK_val] at hGK_le
  have hK_gt : l (mkLit G hG_meas) < (K : ℝ) := by
    push_cast [K]; exact (le_max_left _ 0).trans_lt (Nat.lt_floor_add_one _)
  linarith

/-! ### 3. Scoped Borel space on `α →ᵇ ℝ`, empirical processes, and expectation maps -/

/-- Scoped Borel measurable space on `α →ᵇ ℝ`, providing the standard Borel measurable structure
generated by the uniform norm topology so `HasLDP.map` applies directly on `K →ᵇ ℝ`. -/
noncomputable scoped instance instMeasurableSpaceBoundedContinuousFunction {α : Type*}
    [TopologicalSpace α] : MeasurableSpace (α →ᵇ ℝ) :=
  borel (α →ᵇ ℝ)

/-- `α →ᵇ ℝ` is a Borel space with respect to `instMeasurableSpaceBoundedContinuousFunction`. -/
scoped instance instBorelSpaceBoundedContinuousFunction {α : Type*}
    [TopologicalSpace α] : BorelSpace (α →ᵇ ℝ) :=
  ⟨rfl⟩

private noncomputable def partEmpiricalProcess {part : ℝ → ℍ → ℝ} (hp : CayleyPartSpec part)
    {Ω : Type*} (K : Set ℍ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : K →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : K ↦ ((n + 1 : ℝ))⁻¹ * ∑ j : Fin (n + 1), part (X j ω) t.1)
    (continuous_const.mul <| continuous_finset_sum_real _ fun j _ ↦
      hp.cont.comp (continuous_const.prodMk continuous_subtype_val))
    1
    (fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < ((n + 1 : ℝ))⁻¹)]
      calc ((n + 1 : ℝ))⁻¹ * |∑ j : Fin (n + 1), part (X j ω) t.1|
        _ ≤ ((n + 1 : ℝ))⁻¹ * ∑ j : Fin (n + 1), |part (X j ω) t.1| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ ((n + 1 : ℝ))⁻¹ * ∑ _ : Fin (n + 1), (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hp.bdd (X j ω) t.1)
            (by positivity)
        _ = ((n + 1 : ℝ))⁻¹ * (n + 1 : ℝ) := by simp
        _ = 1 := inv_mul_cancel₀ (by positivity : (n + 1 : ℝ) ≠ 0))

private noncomputable def partExpectationMap {part : ℝ → ℍ → ℝ} (hp : CayleyPartSpec part)
    (K : Set ℍ) (Q : ProbabilityMeasure ℝ) : K →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : K ↦ ∫ x : ℝ, part x t.1 ∂(Q : Measure ℝ))
    (by
      rw [continuous_iff_continuousAt]; intro t₀
      rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
      have him_pos : 0 < t₀.1.im := t₀.1.im_pos
      have hopen : IsOpen {t : K | ‖(t.1 : ℂ) - (t₀.1 : ℂ)‖ < (ε / 3) * t₀.1.im} :=
        isOpen_lt (((UpperHalfPlane.continuous_coe.comp continuous_subtype_val).sub
          continuous_const).norm) continuous_const
      filter_upwards [hopen.mem_nhds (by simp [mul_pos (by linarith : 0 < ε / 3) him_pos])]
        with t ht
      have hdist : ‖(t.1 : ℂ) - (t₀.1 : ℂ)‖ < (ε / 3) * t₀.1.im := ht
      have hint_t := hp.integrable (Q : Measure ℝ) t.1
      have hint_t0 := hp.integrable (Q : Measure ℝ) t₀.1
      rw [Real.dist_eq, ← integral_sub hint_t hint_t0]
      calc |∫ x : ℝ, (part x t.1 - part x t₀.1) ∂(Q : Measure ℝ)|
        _ ≤ ∫ x : ℝ, |part x t.1 - part x t₀.1| ∂(Q : Measure ℝ) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : ℝ, (2 * ‖(t.1 : ℂ) - (t₀.1 : ℂ)‖ / t₀.1.im) ∂(Q : Measure ℝ) :=
          integral_mono (hint_t.sub hint_t0).abs (integrable_const _) fun x ↦ hp.lip x t.1 t₀.1
        _ = 2 * ‖(t.1 : ℂ) - (t₀.1 : ℂ)‖ / t₀.1.im := by simp
        _ < ε := by
          have h1 : 2 * ‖(t.1 : ℂ) - (t₀.1 : ℂ)‖ / t₀.1.im <
              2 * ((ε / 3) * t₀.1.im) / t₀.1.im :=
            div_lt_div_of_pos_right (by linarith) him_pos
          have h2 : 2 * ((ε / 3) * t₀.1.im) / t₀.1.im = 2 * ε / 3 := by field_simp [him_pos.ne']
          linarith)
    1
    (fun t ↦ by
      rw [Real.norm_eq_abs]
      exact abs_integral_le_integral_abs.trans
        ((integral_mono (hp.integrable (Q : Measure ℝ) t.1).abs (integrable_const 1)
          fun x ↦ hp.bdd x t.1).trans_eq (by simp)))

@[simp]
private theorem partEmpiricalProcess_apply {part : ℝ → ℍ → ℝ} (hp : CayleyPartSpec part)
    {Ω : Type*} (K : Set ℍ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (t : K) :
    partEmpiricalProcess hp K X n ω t =
      ((n + 1 : ℝ))⁻¹ * ∑ j : Fin (n + 1), part (X j ω) t.1 := by rfl

@[simp]
private theorem partExpectationMap_apply {part : ℝ → ℍ → ℝ} (hp : CayleyPartSpec part)
    (K : Set ℍ) (Q : ProbabilityMeasure ℝ) (t : K) :
    partExpectationMap hp K Q t = ∫ x : ℝ, part x t.1 ∂(Q : Measure ℝ) := by rfl

private theorem partEmpiricalProcess_eq_expectationMap {part : ℝ → ℍ → ℝ}
    (hp : CayleyPartSpec part) {Ω : Type*} (K : Set ℍ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partEmpiricalProcess hp K X n ω =
      partExpectationMap hp K (TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n) := by
  ext t; simp only [partEmpiricalProcess_apply, partExpectationMap_apply]
  have hsm : StronglyMeasurable (fun x : ℝ ↦ part x t.1) :=
    (hp.cont.comp (continuous_id.prodMk continuous_const)).stronglyMeasurable
  rw [TauCeti.Probability.integral_empiricalMeasure hsm, smul_eq_mul, Nat.cast_add, Nat.cast_one,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ part (X k ω) t.1) (n + 1)]

private theorem continuous_partExpectationMap {part : ℝ → ℍ → ℝ} (hp : CayleyPartSpec part)
    {K : Set ℍ} (hK : IsCompact K) :
    Continuous (partExpectationMap hp K) := by
  rw [continuous_iff_continuousAt]; intro Q₀
  rw [Metric.continuousAt_iff']; intro ε hε
  let U : ℍ → Set ℍ := fun s ↦ {t : ℍ | ‖(t : ℂ) - (s : ℂ)‖ < (ε / 8) * s.im}
  have hU_open : ∀ s : ℍ, IsOpen (U s) := fun s ↦
    isOpen_lt ((UpperHalfPlane.continuous_coe.sub continuous_const).norm) continuous_const
  have hcover : K ⊆ ⋃ s ∈ K, U s := fun s hs ↦
    Set.mem_iUnion₂.mpr ⟨s, hs, by simp [U, mul_pos (by linarith : 0 < ε / 8) s.im_pos]⟩
  rcases hK.elim_finite_subcover_image (fun s _ ↦ hU_open s) hcover with ⟨F, _, hF_fin, hF_cover⟩
  let ψ : ℍ → (ℝ →ᵇ ℝ) := fun s ↦
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ ↦ part x s)
      (hp.cont.comp (continuous_id.prodMk continuous_const)) 1
      (fun x ↦ by rw [Real.norm_eq_abs]; exact hp.bdd x s)
  have hV_mem : ∀ s ∈ F,
      {Q : ProbabilityMeasure ℝ |
        |∫ x : ℝ, ψ s x ∂(Q : Measure ℝ) - ∫ x : ℝ, ψ s x ∂(Q₀ : Measure ℝ)| < ε / 4} ∈ 𝓝 Q₀ := by
    intro s _
    have hc := ProbabilityMeasure.continuous_integral_boundedContinuousFunction (ψ s)
    exact (isOpen_lt ((hc.sub continuous_const).abs) continuous_const).mem_nhds
      (by simp [div_pos hε (by norm_num : (0 : ℝ) < 4)])
  filter_upwards [(Filter.biInter_mem hF_fin).mpr hV_mem] with Q hQ
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (by linarith : 0 ≤ 3 * ε / 4)).mpr ?_)
    (by linarith)
  intro t
  rcases Set.mem_iUnion₂.mp (hF_cover t.2) with ⟨s, hsF, hts⟩
  have hts_lt : 2 * ‖(t.1 : ℂ) - (s : ℂ)‖ / s.im < ε / 4 := by
    have him : 0 < s.im := s.im_pos
    have h1 : 2 * ‖(t.1 : ℂ) - (s : ℂ)‖ / s.im < 2 * ((ε / 8) * s.im) / s.im :=
      div_lt_div_of_pos_right (by linarith [show ‖(t.1 : ℂ) - (s : ℂ)‖ < (ε / 8) * s.im from hts])
        him
    have h2 : 2 * ((ε / 8) * s.im) / s.im = ε / 4 := by field_simp [him.ne']; ring
    linarith
  have hint_diff : ∀ P : ProbabilityMeasure ℝ,
      |∫ x : ℝ, part x t.1 ∂(P : Measure ℝ) - ∫ x : ℝ, part x s ∂(P : Measure ℝ)| ≤ ε / 4 := by
    intro P
    rw [← integral_sub (hp.integrable (P : Measure ℝ) t.1) (hp.integrable (P : Measure ℝ) s)]
    exact abs_integral_le_integral_abs.trans
      ((integral_mono ((hp.integrable (P : Measure ℝ) t.1).sub
        (hp.integrable (P : Measure ℝ) s)).abs (integrable_const _) fun x ↦ hp.lip x t.1 s).trans
        (by simp [hts_lt.le]))
  have hsQ : |∫ x : ℝ, part x s ∂(Q : Measure ℝ) - ∫ x : ℝ, part x s ∂(Q₀ : Measure ℝ)| < ε / 4 :=
    by simpa [ψ] using Set.mem_iInter₂.mp hQ s hsF
  simp only [sub_apply, partExpectationMap_apply, Real.norm_eq_abs]
  rw [abs_le]; constructor <;> linarith [abs_le.mp (hint_diff Q), abs_le.mp (hint_diff Q₀),
    abs_lt.mp hsQ]

/-- Empirical process `t ↦ (n + 1)⁻¹ ∑_{j=0}^n Re h(X_j(ω), t)` in `K →ᵇ ℝ` (`ℓ_∞(K)`). -/
noncomputable def cayleyReEmpiricalProcess {Ω : Type*} (K : Set ℍ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : K →ᵇ ℝ :=
  partEmpiricalProcess spec_cayleyKernelRe K X n ω

@[simp]
theorem cayleyReEmpiricalProcess_apply {Ω : Type*} (K : Set ℍ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (t : K) :
    cayleyReEmpiricalProcess K X n ω t =
      ((n + 1 : ℝ))⁻¹ * ∑ j : Fin (n + 1), cayleyKernelRe (X j ω) t.1 := by rfl

/-- Empirical process `t ↦ (n + 1)⁻¹ ∑_{j=0}^n Im h(X_j(ω), t)` in `K →ᵇ ℝ` (`ℓ_∞(K)`). -/
noncomputable def cayleyImEmpiricalProcess {Ω : Type*} (K : Set ℍ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : K →ᵇ ℝ :=
  partEmpiricalProcess spec_cayleyKernelIm K X n ω

@[simp]
theorem cayleyImEmpiricalProcess_apply {Ω : Type*} (K : Set ℍ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (t : K) :
    cayleyImEmpiricalProcess K X n ω t =
      ((n + 1 : ℝ))⁻¹ * ∑ j : Fin (n + 1), cayleyKernelIm (X j ω) t.1 := by rfl

/-- Expectation map `Q ↦ (t ↦ ∫ Re h(x, t) dQ(x))` from `ProbabilityMeasure ℝ` into `K →ᵇ ℝ`. -/
noncomputable def cayleyReExpectationMap (K : Set ℍ) (Q : ProbabilityMeasure ℝ) : K →ᵇ ℝ :=
  partExpectationMap spec_cayleyKernelRe K Q

@[simp]
theorem cayleyReExpectationMap_apply (K : Set ℍ) (Q : ProbabilityMeasure ℝ) (t : K) :
    cayleyReExpectationMap K Q t = ∫ x : ℝ, cayleyKernelRe x t.1 ∂(Q : Measure ℝ) := by rfl

/-- Expectation map `Q ↦ (t ↦ ∫ Im h(x, t) dQ(x))` from `ProbabilityMeasure ℝ` into `K →ᵇ ℝ`. -/
noncomputable def cayleyImExpectationMap (K : Set ℍ) (Q : ProbabilityMeasure ℝ) : K →ᵇ ℝ :=
  partExpectationMap spec_cayleyKernelIm K Q

@[simp]
theorem cayleyImExpectationMap_apply (K : Set ℍ) (Q : ProbabilityMeasure ℝ) (t : K) :
    cayleyImExpectationMap K Q t = ∫ x : ℝ, cayleyKernelIm x t.1 ∂(Q : Measure ℝ) := by rfl

theorem cayleyReEmpiricalProcess_eq_expectationMap {Ω : Type*} (K : Set ℍ)
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cayleyReEmpiricalProcess K X n ω =
      cayleyReExpectationMap K (TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n) :=
  partEmpiricalProcess_eq_expectationMap spec_cayleyKernelRe K X n ω

theorem cayleyImEmpiricalProcess_eq_expectationMap {Ω : Type*} (K : Set ℍ)
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cayleyImEmpiricalProcess K X n ω =
      cayleyImExpectationMap K (TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n) :=
  partEmpiricalProcess_eq_expectationMap spec_cayleyKernelIm K X n ω

/-- Continuity of `cayleyReExpectationMap K` on `ProbabilityMeasure ℝ` for compact `K ⊆ ℍ`. -/
theorem continuous_cayleyReExpectationMap {K : Set ℍ} (hK : IsCompact K) :
    Continuous (cayleyReExpectationMap K) :=
  continuous_partExpectationMap spec_cayleyKernelRe hK

/-- Continuity of `cayleyImExpectationMap K` on `ProbabilityMeasure ℝ` for compact `K ⊆ ℍ`. -/
theorem continuous_cayleyImExpectationMap {K : Set ℍ} (hK : IsCompact K) :
    Continuous (cayleyImExpectationMap K) :=
  continuous_partExpectationMap spec_cayleyKernelIm hK

theorem measurable_cayleyReEmpiricalProcess {Ω : Type*} [MeasurableSpace Ω]
    {K : Set ℍ} (hK : IsCompact K) {X : ℕ → Ω → ℝ} (n : ℕ)
    (hX : ∀ i ∈ Finset.range (n + 1), Measurable (X i)) :
    Measurable (cayleyReEmpiricalProcess K X n) := by
  rw [show cayleyReEmpiricalProcess K X n =
    cayleyReExpectationMap K ∘ fun ω ↦ TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n from
    funext fun ω ↦ cayleyReEmpiricalProcess_eq_expectationMap K X n ω]
  exact (continuous_cayleyReExpectationMap hK).measurable.comp
    (TauCeti.Probability.measurable_empiricalMeasure n hX)

theorem measurable_cayleyImEmpiricalProcess {Ω : Type*} [MeasurableSpace Ω]
    {K : Set ℍ} (hK : IsCompact K) {X : ℕ → Ω → ℝ} (n : ℕ)
    (hX : ∀ i ∈ Finset.range (n + 1), Measurable (X i)) :
    Measurable (cayleyImEmpiricalProcess K X n) := by
  rw [show cayleyImEmpiricalProcess K X n =
    cayleyImExpectationMap K ∘ fun ω ↦ TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n from
    funext fun ω ↦ cayleyImEmpiricalProcess_eq_expectationMap K X n ω]
  exact (continuous_cayleyImExpectationMap hK).measurable.comp
    (TauCeti.Probability.measurable_empiricalMeasure n hX)

/-! ### 4. Daniell–Stone / Orlicz duality and Lemma 6.3 (`\label{LDP-h}`) -/

private noncomputable def partDualRate {part : ℝ → ℍ → ℝ} (hp : CayleyPartSpec part)
    (θ : ℍ) (K : Set ℍ) (z : K →ᵇ ℝ) : ℝ≥0∞ :=
  ⨅ (l : Module.Dual ℝ (expIntegrableSubspace θ))
    (_ : ∀ t : K, l ⟨fun x : ℝ ↦ part x t.1, hp.mem_exp θ t.1⟩ = z t),
    dualRateJ θ l

private theorem integrable_of_klDiv_ne_top (θ : ℍ) {Q : ProbabilityMeasure ℝ}
    (hkl : klDiv (Q : Measure ℝ) (cauchyUHP θ) ≠ ⊤) (g : expIntegrableSubspace θ) :
    Integrable g.1 (Q : Measure ℝ) := by
  rcases InformationTheory.klDiv_ne_top_iff.mp hkl with ⟨hQ_ac, hllr⟩
  have hkl_int : Integrable
      (fun x : ℝ ↦ klFun (((Q : Measure ℝ).rnDeriv (cauchyUHP θ) x).toReal)) (cauchyUHP θ) :=
    (InformationTheory.integrable_klFun_rnDeriv_iff hQ_ac).mpr hllr
  rcases g.2 with ⟨hg_meas, lam, hlam, hexp⟩
  rw [← MeasureTheory.integrable_toReal_rnDeriv_mul_iff hQ_ac]
  refine ((hkl_int.norm.add hexp).const_mul lam⁻¹).mono'
    (((Q : Measure ℝ).measurable_rnDeriv (cauchyUHP θ)).ennreal_toReal.aestronglyMeasurable.mul
      hg_meas)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  let r : ℝ := ((Q : Measure ℝ).rnDeriv (cauchyUHP θ) x).toReal
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hineq := TauCeti.mul_sub_exp_sub_one_le_klFun hr0 (lam * |g.1 x|)
  have hry : r * (lam * |g.1 x|) ≤ ‖klFun r‖ + Real.exp (lam * |g.1 x|) := by
    rw [Real.norm_eq_abs]; linarith [le_abs_self (klFun r)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr0,
    show r * |g.1 x| = lam⁻¹ * (r * (lam * |g.1 x|)) by field_simp [hlam.ne']]
  exact mul_le_mul_of_nonneg_left hry (inv_nonneg.mpr hlam.le)

private theorem exists_probMeasure_of_dualRateJ_ne_top {part : ℝ → ℍ → ℝ}
    (hp : CayleyPartSpec part) (θ : ℍ) (K : Set ℍ)
    {l : Module.Dual ℝ (expIntegrableSubspace θ)} (hJ : dualRateJ θ l ≠ ⊤) :
    ∃ Q : ProbabilityMeasure ℝ,
      (∀ t : K, l ⟨fun x : ℝ ↦ part x t.1, hp.mem_exp θ t.1⟩ = partExpectationMap hp K Q t) ∧
      klDiv (Q : Measure ℝ) (cauchyUHP θ) ≤ dualRateJ θ l := by
  let M : ℝ := (dualRateJ θ l).toReal
  let incl : bddMeasSubspace →ₗ[ℝ] expIntegrableSubspace θ :=
    { toFun := fun f ↦ ⟨f.1, bounded_mem_expIntegrableSubspace θ f.2.1 f.2.2.choose_spec⟩
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
  have hbound : ∀ f : bddMeasSubspace,
      (l.comp incl) f - Real.log (∫ x : ℝ, Real.exp (f.1 x) ∂cauchyUHP θ) ≤ M := by
    intro f
    have hle : ENNReal.ofReal
        (l (incl f) - Real.log (∫ x : ℝ, Real.exp ((incl f).1 x) ∂cauchyUHP θ)) ≤
        dualRateJ θ l := by
      rw [dualRateJ_apply]
      exact le_iSup_of_le (incl f) (le_iSup_of_le (integrable_exp_bddMeas θ f) le_rfl)
    by_cases hpos : 0 ≤ (l.comp incl) f - Real.log (∫ x : ℝ, Real.exp (f.1 x) ∂cauchyUHP θ)
    · exact (ENNReal.ofReal_le_iff_le_toReal hJ).mp hle
    · linarith [ENNReal.toReal_nonneg (a := dualRateJ θ l)]
  rcases exists_probMeasure_of_bddMeas_dual θ (l.comp incl) M ENNReal.toReal_nonneg hbound with
    ⟨Q, _, hQ_rep, hQ_kl⟩
  refine ⟨Q, fun t ↦ ?_, hQ_kl.trans ?_⟩
  · let fElem : bddMeasSubspace := ⟨fun x ↦ part x t.1, hp.measurable t.1, 1, fun x ↦ hp.bdd x t.1⟩
    rw [show (⟨fun x ↦ part x t.1, hp.mem_exp θ t.1⟩ : expIntegrableSubspace θ) = incl fElem by
      ext x; rfl, partExpectationMap_apply]
    exact hQ_rep fElem
  · refine iSup_le fun f ↦ ?_; rw [dualRateJ_apply]
    exact le_iSup_of_le (incl f) (le_iSup_of_le (integrable_exp_bddMeas θ f) le_rfl)

private theorem contractedRate_partExpectationMap_eq {part : ℝ → ℍ → ℝ}
    (hp : CayleyPartSpec part) (θ : ℍ) (K : Set ℍ) (z : K →ᵇ ℝ) :
    TauCeti.Probability.contractedRate (partExpectationMap hp K)
        (TauCeti.Probability.sanovRate (cauchyUHP θ).toProbabilityMeasure) z =
      partDualRate hp θ K z := by
  apply le_antisymm
  · refine le_iInf₂ fun l hl ↦ ?_
    by_cases hJ : dualRateJ θ l = ⊤
    · rw [hJ]; exact le_top
    · rcases exists_probMeasure_of_dualRateJ_ne_top hp θ K hJ with ⟨Q, hQ_eval, hQ_kl⟩
      have hΦQ : partExpectationMap hp K Q = z := by ext t; rw [← hQ_eval t, hl t]
      rw [← hΦQ]; refine TauCeti.Probability.contractedRate_le.trans ?_
      rw [TauCeti.Probability.sanovRate_def, Measure.coe_toProbabilityMeasure]; exact hQ_kl
  · rw [TauCeti.Probability.le_contractedRate_iff]; intro Q hΦQ
    rw [TauCeti.Probability.sanovRate_def, Measure.coe_toProbabilityMeasure]
    by_cases hkl : klDiv (Q : Measure ℝ) (cauchyUHP θ) = ⊤
    · rw [hkl]; exact le_top
    · have hint_Q : ∀ g : expIntegrableSubspace θ, Integrable g.1 (Q : Measure ℝ) :=
        integrable_of_klDiv_ne_top θ hkl
      let l_Q : Module.Dual ℝ (expIntegrableSubspace θ) :=
        { toFun := fun g ↦ ∫ x : ℝ, g.1 x ∂(Q : Measure ℝ)
          map_add' := fun g₁ g₂ ↦ integral_add (hint_Q g₁) (hint_Q g₂)
          map_smul' := fun c g ↦ by simp [integral_const_mul] }
      have hl_Q : ∀ t : K, l_Q ⟨fun x : ℝ ↦ part x t.1, hp.mem_exp θ t.1⟩ = z t := fun t ↦ by
        rw [← hΦQ]; rfl
      refine iInf₂_le_of_le l_Q hl_Q ?_; rw [dualRateJ_apply]
      exact iSup₂_le fun g hg_exp ↦
        TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (hint_Q g) hg_exp

private theorem isGoodRateFunction_partDualRate {part : ℝ → ℍ → ℝ} (hp : CayleyPartSpec part)
    (θ : ℍ) {K : Set ℍ} (hK : IsCompact K) :
    TauCeti.Probability.IsGoodRateFunction (partDualRate hp θ K) := by
  rw [show partDualRate hp θ K = TauCeti.Probability.contractedRate (partExpectationMap hp K)
      (TauCeti.Probability.sanovRate (cauchyUHP θ).toProbabilityMeasure) from
    funext fun z ↦ (contractedRate_partExpectationMap_eq hp θ K z).symm]
  exact (TauCeti.Probability.isGoodRateFunction_sanovRate_polish
    (cauchyUHP θ).toProbabilityMeasure).contractedRate (continuous_partExpectationMap hp hK)

private theorem hasLDP_partEmpiricalProcess {part : ℝ → ℍ → ℝ} (hp : CayleyPartSpec part)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (θ : ℍ) {K : Set ℍ} (hK : IsCompact K)
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (cauchyUHP θ) P) :
    TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ P.map (partEmpiricalProcess hp K X n))
      (partDualRate hp θ K) := by
  have hX' : ∀ k, HasLaw (X k) (((cauchyUHP θ).toProbabilityMeasure : Measure ℝ)) P := by
    simpa [Measure.coe_toProbabilityMeasure] using hX
  have hΦ_cont := continuous_partExpectationMap hp hK
  have hmap := (TauCeti.Probability.hasLDP_empiricalMeasure_polish_of_iIndepFun hind hX').map
    (TauCeti.Probability.isGoodRateFunction_sanovRate_polish (cauchyUHP θ).toProbabilityMeasure)
    hΦ_cont
  have hmeas_eq : (fun n ↦ (P.map (fun ω ↦
        TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n)).map (partExpectationMap hp K)) =
      fun n ↦ P.map (partEmpiricalProcess hp K X n) := by
    ext n : 1
    have hemp_eq : (fun ω ↦ TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n) =
        TauCeti.Probability.empiricalMeasureOfFintype ∘ fun ω (i : Fin (n + 1)) ↦ X i ω :=
      funext fun ω ↦ ProbabilityMeasure.toMeasure_injective <| by
        rw [TauCeti.Probability.empiricalMeasure_toMeasure, Function.comp_apply,
          TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
        exact (Fin.sum_univ_eq_sum_range
          (fun i ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (X i ω)) (n + 1)).symm
    have hpi := (hind.precomp Fin.val_injective).hasLaw_pi fun i : Fin (n + 1) ↦ hX' i
    have hemp_ae : AEMeasurable
        (fun ω ↦ TauCeti.Probability.empiricalMeasure (fun k ↦ X k ω) n) P := by
      rw [hemp_eq]
      exact TauCeti.Probability.measurable_empiricalMeasureOfFintype.aemeasurable.comp_aemeasurable
        hpi.aemeasurable
    rw [AEMeasurable.map_map_of_aemeasurable hΦ_cont.measurable.aemeasurable hemp_ae]
    exact congrArg (fun f ↦ P.map f)
      (funext fun ω ↦ (partEmpiricalProcess_eq_expectationMap hp K X n ω).symm)
  rwa [hmeas_eq, show TauCeti.Probability.contractedRate (partExpectationMap hp K)
      (TauCeti.Probability.sanovRate (cauchyUHP θ).toProbabilityMeasure) =
      partDualRate hp θ K from funext fun z ↦ contractedRate_partExpectationMap_eq hp θ K z]
    at hmap

/-- Dual rate function `I₁(z) = inf { J_θ(l) : l(Re h(·, t)) = z(t) ∀ t ∈ K }` on `K →ᵇ ℝ`. -/
noncomputable def cayleyReDualRate (θ : ℍ) (K : Set ℍ) (z : K →ᵇ ℝ) : ℝ≥0∞ :=
  partDualRate spec_cayleyKernelRe θ K z

theorem cayleyReDualRate_def (θ : ℍ) (K : Set ℍ) :
    cayleyReDualRate θ K = fun z : K →ᵇ ℝ ↦
      ⨅ (l : Module.Dual ℝ (expIntegrableSubspace θ))
        (_ : ∀ t : K, l ⟨fun x : ℝ ↦ cayleyKernelRe x t.1,
          cayleyKernelRe_mem_expIntegrableSubspace θ t.1⟩ = z t),
        dualRateJ θ l := by rfl

@[simp]
theorem cayleyReDualRate_apply (θ : ℍ) (K : Set ℍ) (z : K →ᵇ ℝ) :
    cayleyReDualRate θ K z =
      ⨅ (l : Module.Dual ℝ (expIntegrableSubspace θ))
        (_ : ∀ t : K, l ⟨fun x : ℝ ↦ cayleyKernelRe x t.1,
          cayleyKernelRe_mem_expIntegrableSubspace θ t.1⟩ = z t),
        dualRateJ θ l := by rfl

/-- Dual rate function `I₂(z) = inf { J_θ(l) : l(Im h(·, t)) = z(t) ∀ t ∈ K }` on `K →ᵇ ℝ`. -/
noncomputable def cayleyImDualRate (θ : ℍ) (K : Set ℍ) (z : K →ᵇ ℝ) : ℝ≥0∞ :=
  partDualRate spec_cayleyKernelIm θ K z

theorem cayleyImDualRate_def (θ : ℍ) (K : Set ℍ) :
    cayleyImDualRate θ K = fun z : K →ᵇ ℝ ↦
      ⨅ (l : Module.Dual ℝ (expIntegrableSubspace θ))
        (_ : ∀ t : K, l ⟨fun x : ℝ ↦ cayleyKernelIm x t.1,
          cayleyKernelIm_mem_expIntegrableSubspace θ t.1⟩ = z t),
        dualRateJ θ l := by rfl

@[simp]
theorem cayleyImDualRate_apply (θ : ℍ) (K : Set ℍ) (z : K →ᵇ ℝ) :
    cayleyImDualRate θ K z =
      ⨅ (l : Module.Dual ℝ (expIntegrableSubspace θ))
        (_ : ∀ t : K, l ⟨fun x : ℝ ↦ cayleyKernelIm x t.1,
          cayleyKernelIm_mem_expIntegrableSubspace θ t.1⟩ = z t),
        dualRateJ θ l := by rfl

/-- **Daniell–Stone / Orlicz duality (`Re h`)**: the Sanov contracted rate along
`cayleyReExpectationMap K` coincides identically with `cayleyReDualRate θ K`. -/
theorem contractedRate_cayleyReExpectationMap_eq (θ : ℍ) (K : Set ℍ) (z : K →ᵇ ℝ) :
    TauCeti.Probability.contractedRate (cayleyReExpectationMap K)
        (TauCeti.Probability.sanovRate (cauchyUHP θ).toProbabilityMeasure) z =
      cayleyReDualRate θ K z :=
  contractedRate_partExpectationMap_eq spec_cayleyKernelRe θ K z

/-- **Daniell–Stone / Orlicz duality (`Im h`)**: the Sanov contracted rate along
`cayleyImExpectationMap K` coincides identically with `cayleyImDualRate θ K`. -/
theorem contractedRate_cayleyImExpectationMap_eq (θ : ℍ) (K : Set ℍ) (z : K →ᵇ ℝ) :
    TauCeti.Probability.contractedRate (cayleyImExpectationMap K)
        (TauCeti.Probability.sanovRate (cauchyUHP θ).toProbabilityMeasure) z =
      cayleyImDualRate θ K z :=
  contractedRate_partExpectationMap_eq spec_cayleyKernelIm θ K z

/-- **Lemma 6.3(i) (`Re h`)**: `cayleyReDualRate θ K` is a good rate function on `K →ᵇ ℝ`
whenever `K ⊆ ℍ` is compact. -/
theorem isGoodRateFunction_cayleyReDualRate (θ : ℍ) {K : Set ℍ} (hK : IsCompact K) :
    TauCeti.Probability.IsGoodRateFunction (cayleyReDualRate θ K) :=
  isGoodRateFunction_partDualRate spec_cayleyKernelRe θ hK

/-- **Lemma 6.3(i) (`Im h`)**: `cayleyImDualRate θ K` is a good rate function on `K →ᵇ ℝ`
whenever `K ⊆ ℍ` is compact. -/
theorem isGoodRateFunction_cayleyImDualRate (θ : ℍ) {K : Set ℍ} (hK : IsCompact K) :
    TauCeti.Probability.IsGoodRateFunction (cayleyImDualRate θ K) :=
  isGoodRateFunction_partDualRate spec_cayleyKernelIm θ hK

/-- **Lemma 6.3 (`\label{LDP-h}`, `Re h`)**: for every compact `K ⊆ ℍ` and i.i.d. sequence
`X_k ~ cauchyUHP θ`, the empirical process `cayleyReEmpiricalProcess K X n` satisfies the full
large deviation principle in `K →ᵇ ℝ` at speed `(n + 1)⁻¹` with rate `cayleyReDualRate θ K`. -/
theorem hasLDP_cayleyReEmpiricalProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (θ : ℍ) {K : Set ℍ} (hK : IsCompact K)
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (cauchyUHP θ) P) :
    TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ P.map (cayleyReEmpiricalProcess K X n))
      (cayleyReDualRate θ K) :=
  hasLDP_partEmpiricalProcess spec_cayleyKernelRe θ hK hind hX

/-- **Lemma 6.3 (`\label{LDP-h}`, `Im h`)**: for every compact `K ⊆ ℍ` and i.i.d. sequence
`X_k ~ cauchyUHP θ`, the empirical process `cayleyImEmpiricalProcess K X n` satisfies the full
large deviation principle in `K →ᵇ ℝ` at speed `(n + 1)⁻¹` with rate `cayleyImDualRate θ K`. -/
theorem hasLDP_cayleyImEmpiricalProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (θ : ℍ) {K : Set ℍ} (hK : IsCompact K)
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (cauchyUHP θ) P) :
    TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ P.map (cayleyImEmpiricalProcess K X n))
      (cayleyImDualRate θ K) :=
  hasLDP_partEmpiricalProcess spec_cayleyKernelIm θ hK hind hX

/-- Literal `liminf` closed-set upper-bound corollary matching printed Lemma 6.3(iii) (`Re h`). -/
theorem liminf_cayleyReEmpiricalProcess_isClosed_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (θ : ℍ) {K : Set ℍ} (hK : IsCompact K)
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (cauchyUHP θ) P)
    {F : Set (K →ᵇ ℝ)} (hF : IsClosed F) :
    liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((P.map (cayleyReEmpiricalProcess K X n)) F)) atTop ≤
      -((⨅ z ∈ F, cayleyReDualRate θ K z : ℝ≥0∞) : EReal) :=
  le_trans Filter.liminf_le_limsup
    ((hasLDP_cayleyReEmpiricalProcess θ hK hind hX).upper_bound F hF)

/-- Literal `liminf` closed-set upper-bound corollary matching printed Lemma 6.3(iii) (`Im h`). -/
theorem liminf_cayleyImEmpiricalProcess_isClosed_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (θ : ℍ) {K : Set ℍ} (hK : IsCompact K)
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (cauchyUHP θ) P)
    {F : Set (K →ᵇ ℝ)} (hF : IsClosed F) :
    liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((P.map (cayleyImEmpiricalProcess K X n)) F)) atTop ≤
      -((⨅ z ∈ F, cayleyImDualRate θ K z : ℝ≥0∞) : EReal) :=
  le_trans Filter.liminf_le_limsup
    ((hasLDP_cayleyImEmpiricalProcess θ hK hind hX).upper_bound F hF)

/-! ### 5. Zero-set rate reductions Eqs. (6.3)–(6.4) (`\label{LDP-J1}`, `\label{LDP-I1}`) -/

/-- Closed zero-infimum set `C_L = {z ∈ L →ᵇ ℝ | ⨅ t : L, |z t| = 0}`. -/
def zeroInfSet (L : Set ℍ) : Set (L →ᵇ ℝ) :=
  {z : L →ᵇ ℝ | (⨅ t : L, |z t|) = 0}

theorem zeroInfSet_def (L : Set ℍ) :
    zeroInfSet L = {z : L →ᵇ ℝ | (⨅ t : L, |z t|) = 0} := by rfl

@[simp]
theorem mem_zeroInfSet_iff {L : Set ℍ} {z : L →ᵇ ℝ} :
    z ∈ zeroInfSet L ↔ (⨅ t : L, |z t|) = 0 := by rfl

/-- `zeroInfSet L` is closed in `L →ᵇ ℝ` for every `L : Set ℍ`. -/
theorem isClosed_zeroInfSet (L : Set ℍ) : IsClosed (zeroInfSet L) := by
  have hcont : Continuous (fun z : L →ᵇ ℝ ↦ ⨅ t : L, |z t|) := by
    by_cases hne : L.Nonempty
    · have : Nonempty L := hne.to_subtype
      rw [Metric.continuous_iff]; intro z₀ ε hε
      refine ⟨ε, hε, fun z hz ↦ ?_⟩; rw [dist_eq_norm] at hz
      have hsub : ∀ a b : L →ᵇ ℝ, (⨅ t : L, |a t|) - ‖a - b‖ ≤ ⨅ t : L, |b t| := fun a b ↦
        le_ciInf fun t ↦ by
          have hle : ⨅ s : L, |a s| ≤ |a t| :=
            ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact abs_nonneg _⟩ t
          have hd : |a t| - |b t| ≤ ‖a - b‖ :=
            (abs_sub_abs_le_abs_sub (a t) (b t)).trans
              (BoundedContinuousFunction.norm_coe_le_norm (a - b) t)
          linarith
      have h1 := hsub z₀ z; rw [norm_sub_rev] at h1
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hsub z z₀]
    · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
      rw [show (fun z : (∅ : Set ℍ) →ᵇ ℝ ↦ ⨅ t : (∅ : Set ℍ), |z t|) = fun _ ↦ 0 by ext z; simp]
      exact continuous_const
  exact isClosed_singleton.preimage hcont

/-- On nonempty compact `L ⊆ ℍ`, `z ∈ zeroInfSet L` if and only if `z` vanishes at some `t ∈ L`. -/
theorem mem_zeroInfSet_iff_exists_eq_zero {L : Set ℍ} (hL : IsCompact L) (hne : L.Nonempty)
    {z : L →ᵇ ℝ} :
    z ∈ zeroInfSet L ↔ ∃ t : L, z t = 0 := by
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have : Nonempty L := hne.to_subtype
  rw [mem_zeroInfSet_iff]; constructor
  · intro hinf
    rcases isCompact_univ.exists_isMinOn univ_nonempty
        (continuous_abs.comp z.continuous).continuousOn with ⟨t₀, _, ht₀⟩
    have hle : |z t₀| ≤ ⨅ t : L, |z t| := le_ciInf fun t ↦ ht₀ (mem_univ t)
    rw [hinf] at hle; exact ⟨t₀, abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))⟩
  · rintro ⟨t₀, ht₀⟩
    exact le_antisymm ((ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact abs_nonneg _⟩ t₀).trans_eq
      (by simp [ht₀])) (le_ciInf fun _ ↦ abs_nonneg _)

theorem cayleyReEmpiricalProcess_mem_zeroInfSet_iff {Ω : Type*} {L : Set ℍ}
    (hL : IsCompact L) (hne : L.Nonempty) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cayleyReEmpiricalProcess L X n ω ∈ zeroInfSet L ↔
      ∃ t ∈ L, ∑ j : Fin (n + 1), cayleyKernelRe (X j ω) t = 0 := by
  rw [mem_zeroInfSet_iff_exists_eq_zero hL hne]
  have hn : ((n + 1 : ℝ))⁻¹ ≠ 0 := by positivity
  exact ⟨fun ⟨⟨t, ht⟩, h0⟩ ↦ ⟨t, ht, ((mul_eq_zero.mp h0).resolve_left hn)⟩,
    fun ⟨t, ht, h0⟩ ↦ ⟨⟨t, ht⟩, by rw [cayleyReEmpiricalProcess_apply, h0, mul_zero]⟩⟩

theorem cayleyImEmpiricalProcess_mem_zeroInfSet_iff {Ω : Type*} {L : Set ℍ}
    (hL : IsCompact L) (hne : L.Nonempty) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cayleyImEmpiricalProcess L X n ω ∈ zeroInfSet L ↔
      ∃ t ∈ L, ∑ j : Fin (n + 1), cayleyKernelIm (X j ω) t = 0 := by
  rw [mem_zeroInfSet_iff_exists_eq_zero hL hne]
  have hn : ((n + 1 : ℝ))⁻¹ ≠ 0 := by positivity
  exact ⟨fun ⟨⟨t, ht⟩, h0⟩ ↦ ⟨t, ht, ((mul_eq_zero.mp h0).resolve_left hn)⟩,
    fun ⟨t, ht, h0⟩ ↦ ⟨⟨t, ht⟩, by rw [cayleyImEmpiricalProcess_apply, h0, mul_zero]⟩⟩

private theorem iInf_dualRateJ_part_eq_zero {part : ℝ → ℍ → ℝ} (hp : CayleyPartSpec part)
    (θ t : ℍ) :
    (⨅ (l : Module.Dual ℝ (expIntegrableSubspace θ))
      (_ : l ⟨fun x : ℝ ↦ part x t, hp.mem_exp θ t⟩ = 0), dualRateJ θ l) =
      ⨆ lam : ℝ, ENNReal.ofReal (-Real.log (∫ x : ℝ, Real.exp (lam * part x t) ∂cauchyUHP θ)) := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ cauchyUHP θ)
  let Coord : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hind_C : iIndepFun Coord P₀ := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hlaw_C : ∀ k : ℕ, HasLaw (Coord k) (cauchyUHP θ) P₀ :=
    fun k ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ cauchyUHP θ) k).hasLaw
  have hpart_meas : Measurable (fun x : ℝ ↦ part x t) := hp.measurable t
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ part (Coord k ω) t
  have hind_Y : iIndepFun Y P₀ := hind_C.comp (fun _ x ↦ part x t) (fun _ ↦ hpart_meas)
  have hident_Y : ∀ k : ℕ, IdentDistrib (Y k) (Y 0) P₀ P₀ :=
    fun k ↦ ((hlaw_C k).identDistrib (hlaw_C 0)).comp hpart_meas
  have hexp_Y : ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * Y 0 ω)) P₀ := fun lam ↦ by
    refine (integrable_const (Real.exp |lam|)).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable
        ((hpart_meas.comp (measurable_pi_apply 0)).const_mul lam).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans
      ((abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg lam) (hp.bdd (ω 0) t))))
  have hLDP_cramer := ProbabilityTheory.hasLDP_empiricalMean_of_forall_integrable_exp
    hind_Y hident_Y hexp_Y
  let K₀ : Set ℍ := {t}
  have hK₀ : IsCompact K₀ := isCompact_singleton
  let ev : (K₀ →ᵇ ℝ) → ℝ := fun z ↦ z ⟨t, rfl⟩
  have hev_cont : Continuous ev := by
    rw [Metric.continuous_iff]; intro z₀ ε hε
    refine ⟨ε, hε, fun z hz ↦ lt_of_le_of_lt ?_ hz⟩
    simpa [ev, dist_eq_norm] using BoundedContinuousFunction.norm_coe_le_norm (z - z₀) ⟨t, rfl⟩
  have hLDP_sanov := (hasLDP_partEmpiricalProcess hp θ hK₀ hind_C hlaw_C).map
    (isGoodRateFunction_partDualRate hp θ hK₀) hev_cont
  have hmap_eq : (fun n : ℕ ↦ (P₀.map (partEmpiricalProcess hp K₀ Coord n)).map ev) =
      fun n : ℕ ↦ P₀.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), Y k ω) := by
    ext n : 1
    have hproc_meas : Measurable (partEmpiricalProcess hp K₀ Coord n) := by
      rw [show partEmpiricalProcess hp K₀ Coord n = partExpectationMap hp K₀ ∘
        fun ω ↦ TauCeti.Probability.empiricalMeasure (fun k ↦ Coord k ω) n from
        funext fun ω ↦ partEmpiricalProcess_eq_expectationMap hp K₀ Coord n ω]
      exact (continuous_partExpectationMap hp hK₀).measurable.comp
        (TauCeti.Probability.measurable_empiricalMeasure n fun i _ ↦ measurable_pi_apply i)
    rw [Measure.map_map hev_cont.measurable hproc_meas]
    congr 1; ext ω; simp only [Function.comp_apply, ev, partEmpiricalProcess_apply, Y]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ part (Coord k ω) t) (n + 1)]
  rw [hmap_eq] at hLDP_sanov
  have hrate_eq := congrFun (hLDP_sanov.rate_unique hLDP_cramer) 0
  have hsanov_zero : TauCeti.Probability.contractedRate ev (partDualRate hp θ K₀) 0 =
      ⨅ (l : Module.Dual ℝ (expIntegrableSubspace θ))
        (_ : l ⟨fun x : ℝ ↦ part x t, hp.mem_exp θ t⟩ = 0), dualRateJ θ l := by
    have hpre : ev ⁻¹' ({0} : Set ℝ) = ({0} : Set (K₀ →ᵇ ℝ)) := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, ev]
      refine ⟨fun hz ↦ ?_, fun hz ↦ by simp [hz]⟩
      ext ⟨s, hs⟩; rw [Set.mem_singleton_iff] at hs; subst hs; simpa using hz
    rw [TauCeti.Probability.contractedRate_apply, hpre, iInf_singleton]; simp only [partDualRate]
    refine iInf_congr fun l ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
    exact ⟨fun hl ↦ by simpa using hl ⟨t, rfl⟩,
      fun hl ⟨s, hs⟩ ↦ by rw [Set.mem_singleton_iff] at hs; subst hs; simpa using hl⟩
  have hcramer_zero : ProbabilityTheory.cramerRate (Y 0) P₀ 0 =
      ⨆ lam : ℝ, ENNReal.ofReal (-Real.log (∫ x : ℝ, Real.exp (lam * part x t) ∂cauchyUHP θ)) := by
    have huniv : integrableExpSet (Y 0) P₀ = univ := eq_univ_of_forall hexp_Y
    rw [ProbabilityTheory.cramerRate_def, huniv, Set.image_univ, sSup_range]
    refine iSup_congr fun lam ↦ ?_
    have hcgf : cgf (Y 0) P₀ lam = Real.log (∫ x : ℝ, Real.exp (lam * part x t) ∂cauchyUHP θ) := by
      have hint_eq : ∫ x : ℝ, Real.exp (lam * part x t) ∂cauchyUHP θ = mgf (Y 0) P₀ lam := by
        rw [← (hlaw_C 0).map_eq, MeasureTheory.integral_map (measurable_pi_apply 0).aemeasurable
          (Real.continuous_exp.comp_aestronglyMeasurable
            (hpart_meas.aestronglyMeasurable.const_mul lam))]
        rfl
      rw [hint_eq, ← ProbabilityTheory.exp_cgf (hexp_Y lam), Real.log_exp]
    rw [mul_zero, zero_sub, hcgf]
  rw [← hsanov_zero, hrate_eq, hcramer_zero]

/-- Single-parameter Orlicz-to-MGF zero-rate identity for `cayleyKernelRe`. -/
theorem iInf_dualRateJ_cayleyKernelRe_eq_zero (θ t : ℍ) :
    (⨅ (l : Module.Dual ℝ (expIntegrableSubspace θ))
      (_ : l ⟨fun x : ℝ ↦ cayleyKernelRe x t, cayleyKernelRe_mem_expIntegrableSubspace θ t⟩ = 0),
      dualRateJ θ l) =
      ⨆ lam : ℝ,
        ENNReal.ofReal (-Real.log (∫ x : ℝ, Real.exp (lam * cayleyKernelRe x t) ∂cauchyUHP θ)) :=
  iInf_dualRateJ_part_eq_zero spec_cayleyKernelRe θ t

/-- Single-parameter Orlicz-to-MGF zero-rate identity for `cayleyKernelIm`. -/
theorem iInf_dualRateJ_cayleyKernelIm_eq_zero (θ t : ℍ) :
    (⨅ (l : Module.Dual ℝ (expIntegrableSubspace θ))
      (_ : l ⟨fun x : ℝ ↦ cayleyKernelIm x t, cayleyKernelIm_mem_expIntegrableSubspace θ t⟩ = 0),
      dualRateJ θ l) =
      ⨆ lam : ℝ,
        ENNReal.ofReal (-Real.log (∫ x : ℝ, Real.exp (lam * cayleyKernelIm x t) ∂cauchyUHP θ)) :=
  iInf_dualRateJ_part_eq_zero spec_cayleyKernelIm θ t

private theorem iInf_zeroInfSet_partDualRate_chain {part : ℝ → ℍ → ℝ} (hp : CayleyPartSpec part)
    (θ : ℍ) {L : Set ℍ} (hL : IsCompact L) (hne : L.Nonempty) :
    (⨅ z ∈ zeroInfSet L, partDualRate hp θ L z) =
      (⨅ (l : Module.Dual ℝ (expIntegrableSubspace θ))
        (_ : (⨅ t : L, |l ⟨fun x : ℝ ↦ part x t.1, hp.mem_exp θ t.1⟩|) = 0), dualRateJ θ l) ∧
    (⨅ z ∈ zeroInfSet L, partDualRate hp θ L z) =
      (⨅ t : L, ⨅ (l : Module.Dual ℝ (expIntegrableSubspace θ))
        (_ : l ⟨fun x : ℝ ↦ part x t.1, hp.mem_exp θ t.1⟩ = 0), dualRateJ θ l) := by
  let A : ℝ≥0∞ := ⨅ z ∈ zeroInfSet L, partDualRate hp θ L z
  let B : ℝ≥0∞ := ⨅ (l : Module.Dual ℝ (expIntegrableSubspace θ))
    (_ : (⨅ t : L, |l ⟨fun x : ℝ ↦ part x t.1, hp.mem_exp θ t.1⟩|) = 0), dualRateJ θ l
  let C : ℝ≥0∞ := ⨅ t : L, ⨅ (l : Module.Dual ℝ (expIntegrableSubspace θ))
    (_ : l ⟨fun x : ℝ ↦ part x t.1, hp.mem_exp θ t.1⟩ = 0), dualRateJ θ l
  have hBA : B ≤ A := le_iInf₂ fun z hz ↦ le_iInf₂ fun l hl ↦
    iInf₂_le l (by simp_rw [hl]; exact mem_zeroInfSet_iff.mp hz)
  have hCB : C ≤ B := le_iInf₂ fun l hl ↦ by
    by_cases hJ : dualRateJ θ l = ⊤
    · rw [hJ]; exact le_top
    · rcases exists_probMeasure_of_dualRateJ_ne_top hp θ L hJ with ⟨Q, hQ_eval, _⟩
      let z : L →ᵇ ℝ := partExpectationMap hp L Q
      have hz_mem : z ∈ zeroInfSet L := by
        rw [mem_zeroInfSet_iff]; simp_rw [show ∀ t : L, z t = _ from fun t ↦ (hQ_eval t).symm]
        exact hl
      rcases (mem_zeroInfSet_iff_exists_eq_zero hL hne).mp hz_mem with ⟨t₀, ht₀⟩
      rw [← hQ_eval t₀] at ht₀; exact iInf_le_of_le t₀ (iInf₂_le l ht₀)
  have hAC : A ≤ C := le_iInf fun t₀ ↦ le_iInf₂ fun l hl₀ ↦ by
    by_cases hJ : dualRateJ θ l = ⊤
    · rw [hJ]; exact le_top
    · rcases exists_probMeasure_of_dualRateJ_ne_top hp θ L hJ with ⟨Q, hQ_eval, _⟩
      let z : L →ᵇ ℝ := partExpectationMap hp L Q
      have hz_mem : z ∈ zeroInfSet L :=
        (mem_zeroInfSet_iff_exists_eq_zero hL hne).mpr ⟨t₀, by rw [← hQ_eval t₀, hl₀]⟩
      exact iInf₂_le_of_le z hz_mem (iInf₂_le l hQ_eval)
  exact ⟨le_antisymm (hAC.trans hCB) hBA, le_antisymm hAC (hCB.trans hBA)⟩

/-- Zero-set dual-infimum reduction Eq. (6.3) (`\label{LDP-J1}`, `Re h`) on nonempty compact `L`. -/
theorem iInf_zeroInfSet_cayleyReDualRate_eq_dual (θ : ℍ) {L : Set ℍ}
    (hL : IsCompact L) (hne : L.Nonempty) :
    (⨅ z ∈ zeroInfSet L, cayleyReDualRate θ L z) =
      ⨅ (l : Module.Dual ℝ (expIntegrableSubspace θ))
        (_ : (⨅ t : L, |l ⟨fun x : ℝ ↦ cayleyKernelRe x t.1,
          cayleyKernelRe_mem_expIntegrableSubspace θ t.1⟩|) = 0),
        dualRateJ θ l :=
  (iInf_zeroInfSet_partDualRate_chain spec_cayleyKernelRe θ hL hne).1

/-- Zero-set dual-infimum reduction Eq. (6.3) (`\label{LDP-J1}`, `Im h`) on nonempty compact `L`. -/
theorem iInf_zeroInfSet_cayleyImDualRate_eq_dual (θ : ℍ) {L : Set ℍ}
    (hL : IsCompact L) (hne : L.Nonempty) :
    (⨅ z ∈ zeroInfSet L, cayleyImDualRate θ L z) =
      ⨅ (l : Module.Dual ℝ (expIntegrableSubspace θ))
        (_ : (⨅ t : L, |l ⟨fun x : ℝ ↦ cayleyKernelIm x t.1,
          cayleyKernelIm_mem_expIntegrableSubspace θ t.1⟩|) = 0),
        dualRateJ θ l :=
  (iInf_zeroInfSet_partDualRate_chain spec_cayleyKernelIm θ hL hne).1

/-- **Zero-set MGF rate reduction Eq. (6.4) (`\label{LDP-I1}`, `Re h`)**: on nonempty compact
`L ⊆ ℍ`, the `cayleyReDualRate` infimum over `zeroInfSet L` equals the pointwise MGF rate
`⨅ t : L, ⨆ λ : ℝ, ENNReal.ofReal (-log E^θ[exp(λ Re h(X₁, t))])`. -/
theorem iInf_zeroInfSet_cayleyReDualRate (θ : ℍ) {L : Set ℍ}
    (hL : IsCompact L) (hne : L.Nonempty) :
    (⨅ z ∈ zeroInfSet L, cayleyReDualRate θ L z) =
      ⨅ t : L, ⨆ lam : ℝ,
        ENNReal.ofReal (-Real.log (∫ x : ℝ, Real.exp (lam * cayleyKernelRe x t.1) ∂cauchyUHP θ)) :=
  (iInf_zeroInfSet_partDualRate_chain spec_cayleyKernelRe θ hL hne).2.trans <|
    iInf_congr fun t ↦ iInf_dualRateJ_cayleyKernelRe_eq_zero θ t.1

/-- **Zero-set MGF rate reduction Eq. (6.4) (`\label{LDP-I1}`, `Im h`)**: on nonempty compact
`L ⊆ ℍ`, the `cayleyImDualRate` infimum over `zeroInfSet L` equals the pointwise MGF rate
`⨅ t : L, ⨆ λ : ℝ, ENNReal.ofReal (-log E^θ[exp(λ Im h(X₁, t))])`. -/
theorem iInf_zeroInfSet_cayleyImDualRate (θ : ℍ) {L : Set ℍ}
    (hL : IsCompact L) (hne : L.Nonempty) :
    (⨅ z ∈ zeroInfSet L, cayleyImDualRate θ L z) =
      ⨅ t : L, ⨆ lam : ℝ,
        ENNReal.ofReal (-Real.log (∫ x : ℝ, Real.exp (lam * cayleyKernelIm x t.1) ∂cauchyUHP θ)) :=
  (iInf_zeroInfSet_partDualRate_chain spec_cayleyKernelIm θ hL hne).2.trans <|
    iInf_congr fun t ↦ iInf_dualRateJ_cayleyKernelIm_eq_zero θ t.1

/-- Large-deviation `limsup` bound on `zeroInfSet L` (`Re h`) for nonempty compact `L ⊆ ℍ`. -/
theorem limsup_cayleyReEmpiricalProcess_zeroInfSet_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (θ : ℍ) {L : Set ℍ} (hL : IsCompact L) (hne : L.Nonempty)
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (cauchyUHP θ) P) :
    limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((P.map (cayleyReEmpiricalProcess L X n)) (zeroInfSet L))) atTop ≤
      -((⨅ t : L, ⨆ lam : ℝ, ENNReal.ofReal
        (-Real.log (∫ x : ℝ, Real.exp (lam * cayleyKernelRe x t.1) ∂cauchyUHP θ)) :
        ℝ≥0∞) : EReal) := by
  rw [← iInf_zeroInfSet_cayleyReDualRate θ hL hne]
  exact (hasLDP_cayleyReEmpiricalProcess θ hL hind hX).upper_bound
    (zeroInfSet L) (isClosed_zeroInfSet L)

/-- Large-deviation `limsup` bound on `zeroInfSet L` (`Im h`) for nonempty compact `L ⊆ ℍ`. -/
theorem limsup_cayleyImEmpiricalProcess_zeroInfSet_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (θ : ℍ) {L : Set ℍ} (hL : IsCompact L) (hne : L.Nonempty)
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (cauchyUHP θ) P) :
    limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((P.map (cayleyImEmpiricalProcess L X n)) (zeroInfSet L))) atTop ≤
      -((⨅ t : L, ⨆ lam : ℝ, ENNReal.ofReal
        (-Real.log (∫ x : ℝ, Real.exp (lam * cayleyKernelIm x t.1) ∂cauchyUHP θ)) :
        ℝ≥0∞) : EReal) := by
  rw [← iInf_zeroInfSet_cayleyImDualRate θ hL hne]
  exact (hasLDP_cayleyImEmpiricalProcess θ hL hind hX).upper_bound
    (zeroInfSet L) (isClosed_zeroInfSet L)

end Papers.arxiv_2104_06112
