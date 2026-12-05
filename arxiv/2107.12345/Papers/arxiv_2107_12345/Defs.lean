module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Uniqueness of Meromorphic
   functions concerning k-th derivatives and difference operators", arXiv:2107.12345,
   https://arxiv.org/abs/2107.12345. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
public import PaperLib.Analysis.Nevanlinna.Counting
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Truncated
public import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Basic

import PaperLib.Analysis.MeromorphicDifference.Valiron
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem

/-!
# Weighted Value Sharing, Restricted Counting Functions, and Difference Operators

Core definitions and basic API for `arXiv:2107.12345v1`, *Uniqueness of Meromorphic functions
concerning k-th derivatives and difference operators* by Goutam Haldar:

1. Non-constant meromorphic and entire function predicates (`IsNonConstantMeromorphic`,
   `IsNonConstantEntire`), value divisors (`valueDivisor`), and value multiplicities
   (`valueMultiplicity`) on `ℂ` with values in `WithTop ℂ` (`ℂ ∪ {∞}`).
2. Weighted value sharing (`weightedMultiplicity`, `SharesWithWeight`) together with CM and IM
   value sharing (`SharesCM`, `SharesIM`), weight monotonicity, and the equivalences with weights
   `0` and `⊤`.
3. Restricted integrated and reduced Nevanlinna counting functions (`restrictedValueCounting`,
   `reducedRestrictedValueCounting`, `simpleValueCounting`, `leValueCounting`, `geValueCounting`,
   `ltValueCounting`, `gtValueCounting`, `reducedLeValueCounting`, `reducedGeValueCounting`,
   `reducedLtValueCounting`, `reducedGtValueCounting`), the truncated weight-2 sum `n2Counting`
   ($N_2(r, a; f)$), and the multiplicity-mismatch counting function `diffMultCounting`
   ($\overline{N}_*(r, a; f, g)$).
4. Linear shift-difference polynomials `linearDiffPoly` ($L(z, f)$), $q$-shift and $q$-difference
   operators `qShift`, `qDiff`, linear $q$-difference polynomials `linearQDiffPoly` ($L_q(z, f)$),
   Lahiri's auxiliary function `lahiriAux` ($H$), and the auxiliary sharing counting functions used
   in Section 2 (`commonSimpleOneCounting`, `commonMultGeTwoOneCounting`, `largerMultOneCounting`,
   `exceedMultOneCounting`, `extraDerivZeroCounting`, `reducedExtraDerivZeroCounting`,
   `derivZeroOffBaseCounting`).

## Main declarations

* `Papers.arxiv_2107_12345.IsNonConstantMeromorphic`,
  `Papers.arxiv_2107_12345.IsNonConstantEntire`
* `Papers.arxiv_2107_12345.weightedMultiplicity`,
  `Papers.arxiv_2107_12345.SharesWithWeight`, `Papers.arxiv_2107_12345.SharesCM`,
  `Papers.arxiv_2107_12345.SharesIM`
* `Papers.arxiv_2107_12345.restrictedValueCounting`,
  `Papers.arxiv_2107_12345.reducedRestrictedValueCounting`,
  `Papers.arxiv_2107_12345.n2Counting`, `Papers.arxiv_2107_12345.diffMultCounting`
* `Papers.arxiv_2107_12345.linearDiffPoly`, `Papers.arxiv_2107_12345.linearQDiffPoly`,
  `Papers.arxiv_2107_12345.lahiriAux`

## Source correspondence

* `main.tex` (`arXiv:2107.12345v1`):
  - §1 inline sharing CM/IM (`main.tex:69, 74`): `SharesCM`, `SharesIM`,
    `SharesWithWeight.mono`, `sharesIM_iff_sharesWithWeight_zero`,
    `sharesCM_iff_sharesWithWeight_top`
  - Definition 1.1 (`main.tex:71-73`): `weightedMultiplicity`, `SharesWithWeight`
  - Definition 1.2 & inline (`main.tex:75-78`): `restrictedValueCounting`,
    `reducedRestrictedValueCounting`, `simpleValueCounting`, `leValueCounting`,
    `geValueCounting`, `ltValueCounting`, `gtValueCounting`, `reducedLeValueCounting`,
    `reducedGeValueCounting`, `reducedLtValueCounting`, `reducedGtValueCounting`
  - Definition 1.3 (`main.tex:79-81`): `n2Counting`
  - Definition 1.4 (`main.tex:82-83`): `diffMultCounting`
  - Equation `(1.1)` (`main.tex:86`): `linearDiffPoly`
  - Equation `(1.2)` (`main.tex:88`): `linearQDiffPoly`
  - Equation `(2.1)` (`main.tex:196`): `lahiriAux`
-/

public section

namespace Papers.arxiv_2107_12345

open Filter MeromorphicOn Metric Real Set Topology ValueDistribution
open scoped ENNReal Polynomial

/-! ### Section 1: Non-Constant Meromorphic and Entire Functions -/

/-- A function `f : ℂ → ℂ` is a non-constant meromorphic function on `ℂ` if it is meromorphic on
`ℂ` and not codiscretely equal to any complex constant. -/
def IsNonConstantMeromorphic (f : ℂ → ℂ) : Prop :=
  Meromorphic f ∧ ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w

/-- Definitional unfolding of `IsNonConstantMeromorphic`. -/
theorem isNonConstantMeromorphic_def (f : ℂ → ℂ) :
    IsNonConstantMeromorphic f ↔ Meromorphic f ∧ ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w := by
  rfl

/-- Characterizes `IsNonConstantMeromorphic` by meromorphicity and codiscrete non-constancy. -/
@[simp]
theorem isNonConstantMeromorphic_iff {f : ℂ → ℂ} :
    IsNonConstantMeromorphic f ↔ Meromorphic f ∧ ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w := by
  rfl

/-- Extracts meromorphicity from `IsNonConstantMeromorphic`. -/
theorem IsNonConstantMeromorphic.meromorphic {f : ℂ → ℂ} (hf : IsNonConstantMeromorphic f) :
    Meromorphic f :=
  hf.1

/-- Extracts codiscrete non-constancy from `IsNonConstantMeromorphic`. -/
theorem IsNonConstantMeromorphic.not_eventuallyEq_const {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) :
    ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w :=
  hf.2

/-- `IsNonConstantMeromorphic` is invariant under codiscrete equality. -/
theorem IsNonConstantMeromorphic.congr {f g : ℂ → ℂ} (hf : IsNonConstantMeromorphic f)
    (hfg : f =ᶠ[codiscrete ℂ] g) : IsNonConstantMeromorphic g :=
  ⟨meromorphicOn_univ.mp ((meromorphicOn_congr_codiscreteWithin hfg isOpen_univ).mp
      hf.1.meromorphicOn),
    fun ⟨w, hw⟩ ↦ hf.2 ⟨w, hfg.trans hw⟩⟩

/-- Every non-constant meromorphic function has finite meromorphic order at every point. -/
theorem IsNonConstantMeromorphic.meromorphicOrderAt_ne_top {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (z : ℂ) : meromorphicOrderAt f z ≠ ⊤ := fun htop ↦
  hf.2 ⟨0, (hf.1.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩⟩

/-- Shifting a non-constant meromorphic function by a constant preserves non-constancy. -/
theorem IsNonConstantMeromorphic.sub_const {f : ℂ → ℂ} (hf : IsNonConstantMeromorphic f)
    (a : ℂ) : IsNonConstantMeromorphic (fun z ↦ f z - a) := by
  refine ⟨hf.1.fun_sub (Meromorphic.const a), ?_⟩
  rintro ⟨w, hw⟩
  refine hf.2 ⟨w + a, ?_⟩
  filter_upwards [hw] with z hz
  linear_combination hz

/-- Multiplying a non-constant meromorphic function by a nonzero scalar preserves non-constancy. -/
theorem IsNonConstantMeromorphic.const_mul {f : ℂ → ℂ} (hf : IsNonConstantMeromorphic f)
    {c : ℂ} (hc : c ≠ 0) : IsNonConstantMeromorphic (fun z ↦ c * f z) := by
  refine ⟨(Meromorphic.const c).fun_mul hf.1, ?_⟩
  rintro ⟨w, hw⟩
  refine hf.2 ⟨c⁻¹ * w, ?_⟩
  filter_upwards [hw] with z hz
  calc f z = c⁻¹ * (c * f z) := by field_simp [hc]
    _ = c⁻¹ * w := by rw [hz]

/-- Inverting a non-constant meromorphic function preserves non-constancy. -/
theorem IsNonConstantMeromorphic.inv {f : ℂ → ℂ} (hf : IsNonConstantMeromorphic f) :
    IsNonConstantMeromorphic (fun z ↦ (f z)⁻¹) := by
  refine ⟨hf.1.fun_inv, ?_⟩
  rintro ⟨w, hw⟩
  refine hf.2 ⟨w⁻¹, ?_⟩
  filter_upwards [hw] with z hz
  calc f z = (f z)⁻¹⁻¹ := (inv_inv (f z)).symm
    _ = w⁻¹ := by rw [hz]

/-- Taking a positive power of a non-constant meromorphic function preserves non-constancy. -/
theorem IsNonConstantMeromorphic.pow {f : ℂ → ℂ} (hf : IsNonConstantMeromorphic f)
    {n : ℕ} (hn : 1 ≤ n) : IsNonConstantMeromorphic (fun z ↦ f z ^ n) := by
  have hfn : Meromorphic (fun z ↦ f z ^ n) := hf.1.fun_pow (n := n)
  refine ⟨hfn, fun hconst ↦ ?_⟩
  have hO1 : characteristic (fun z ↦ (Polynomial.X ^ n : ℂ[X]).eval (f z)) ⊤ =O[atTop]
      (1 : ℝ → ℝ) := by
    simpa [Polynomial.eval_pow, Polynomial.eval_X] using
      (isBigO_characteristic_top_one_iff hfn).mpr hconst
  have hXn : (Polynomial.X ^ n : ℂ[X]) ≠ 0 := pow_ne_zero n Polynomial.X_ne_zero
  have hsub := isBigO_characteristic_polynomial_comp_sub hXn hf.1
  have hdeg : ((Polynomial.X ^ n : ℂ[X]).natDegree : ℝ) = (n : ℝ) := by simp
  rw [hdeg] at hsub
  have hmul : (fun r ↦ (n : ℝ) * characteristic f ⊤ r) =O[atTop] (1 : ℝ → ℝ) := by
    have hdiff := hO1.sub hsub
    refine hdiff.congr' ?_ EventuallyEq.rfl
    filter_upwards with r
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfO1 : characteristic f ⊤ =O[atTop] (1 : ℝ → ℝ) := by
    have hinv := hmul.const_mul_left (n : ℝ)⁻¹
    refine hinv.congr' ?_ EventuallyEq.rfl
    filter_upwards with r
    field_simp [hn0]
  exact hf.2 ((isBigO_characteristic_top_one_iff hf.1).mp hfO1)

/-- A function `f : ℂ → ℂ` is a non-constant entire function if it is complex-differentiable on
all of `ℂ` and not identically constant. -/
def IsNonConstantEntire (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ¬ ∃ w : ℂ, ∀ z : ℂ, f z = w

/-- Definitional unfolding of `IsNonConstantEntire`. -/
theorem isNonConstantEntire_def (f : ℂ → ℂ) :
    IsNonConstantEntire f ↔ Differentiable ℂ f ∧ ¬ ∃ w : ℂ, ∀ z : ℂ, f z = w := by
  rfl

/-- Characterizes `IsNonConstantEntire` by differentiability and pointwise non-constancy. -/
@[simp]
theorem isNonConstantEntire_iff {f : ℂ → ℂ} :
    IsNonConstantEntire f ↔ Differentiable ℂ f ∧ ¬ ∃ w : ℂ, ∀ z : ℂ, f z = w := by
  rfl

/-- Extracts global differentiability from `IsNonConstantEntire`. -/
theorem IsNonConstantEntire.differentiable {f : ℂ → ℂ} (hf : IsNonConstantEntire f) :
    Differentiable ℂ f :=
  hf.1

/-- Two continuous functions on `ℂ` that agree codiscretely agree at every point of `ℂ`. -/
theorem eq_of_continuous_of_eventuallyEq_codiscrete {f g : ℂ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hfg : f =ᶠ[codiscrete ℂ] g) (z : ℂ) :
    f z = g z := by
  have h_nhds : f =ᶠ[𝓝[≠] z] g := mem_codiscrete_iff_forall_mem_nhdsNE.mp hfg z
  have hlim1 : Tendsto f (𝓝[≠] z) (𝓝 (f z)) := hf.continuousAt.continuousWithinAt.tendsto
  have hlim2 : Tendsto f (𝓝[≠] z) (𝓝 (g z)) :=
    hg.continuousAt.continuousWithinAt.tendsto.congr' h_nhds.symm
  exact tendsto_nhds_unique hlim1 hlim2

/-- Every non-constant entire function is a non-constant meromorphic function. -/
theorem IsNonConstantEntire.isNonConstantMeromorphic {f : ℂ → ℂ} (hf : IsNonConstantEntire f) :
    IsNonConstantMeromorphic f := by
  have hmero : Meromorphic f :=
    meromorphicOn_univ.mp (hf.1.differentiableOn.analyticOnNhd isOpen_univ).meromorphicOn
  refine ⟨hmero, ?_⟩
  rintro ⟨w, hw⟩
  exact hf.2 ⟨w, eq_of_continuous_of_eventuallyEq_codiscrete hf.1.continuous continuous_const hw⟩

/-! ### Section 2: Locally Finite Support Combinators and Value Multiplicities -/

/-- Combines two functions in `Function.locallyFinsupp ℂ ℤ` pointwise via `ψ : ℤ → ℤ → ℤ`
satisfying `ψ 0 0 = 0`. -/
noncomputable def zipLocallyFinsupp (ψ : ℤ → ℤ → ℤ) (hψ : ψ 0 0 = 0)
    (D₁ D₂ : Function.locallyFinsupp ℂ ℤ) : Function.locallyFinsupp ℂ ℤ where
  toFun z := ψ (D₁ z) (D₂ z)
  supportWithinDomain' := subset_univ _
  supportLocallyFiniteWithinDomain' z hz := by
    obtain ⟨t₁, ht₁, hfin₁⟩ := D₁.supportLocallyFiniteWithinDomain' z hz
    obtain ⟨t₂, ht₂, hfin₂⟩ := D₂.supportLocallyFiniteWithinDomain' z hz
    refine ⟨t₁ ∩ t₂, Filter.inter_mem ht₁ ht₂, (hfin₁.union hfin₂).subset fun w hw ↦ ?_⟩
    rcases hw with ⟨⟨hw₁, hw₂⟩, hw_supp⟩
    rw [Function.mem_support] at hw_supp
    by_cases h1 : D₁ w = 0
    · right
      refine ⟨hw₂, fun h2 ↦ hw_supp ?_⟩
      have h2' : D₂ w = 0 := h2
      rw [h1, h2', hψ]
    · left
      exact ⟨hw₁, h1⟩

/-- Pointwise evaluation of `zipLocallyFinsupp`. -/
@[simp]
theorem zipLocallyFinsupp_apply (ψ : ℤ → ℤ → ℤ) (hψ : ψ 0 0 = 0)
    (D₁ D₂ : Function.locallyFinsupp ℂ ℤ) (z : ℂ) :
    zipLocallyFinsupp ψ hψ D₁ D₂ z = ψ (D₁ z) (D₂ z) := by
  rfl

/-- Nonnegative divisor of `a`-points of `f : ℂ → ℂ` for `a : WithTop ℂ`: the pole divisor
`(divisor f univ)⁻` when `a = ⊤`, and the zero divisor `(divisor (f · - w) univ)⁺` when
`a = (w : ℂ)`. -/
noncomputable def valueDivisor (f : ℂ → ℂ) (a : WithTop ℂ) : Function.locallyFinsupp ℂ ℤ :=
  match a with
  | ⊤ => (divisor f univ)⁻
  | (w : ℂ) => (divisor (fun z ↦ f z - w) univ)⁺

/-- Definitional unfolding of `valueDivisor`. -/
theorem valueDivisor_def (f : ℂ → ℂ) (a : WithTop ℂ) :
    valueDivisor f a =
      match a with
      | ⊤ => (divisor f univ)⁻
      | (w : ℂ) => (divisor (fun z ↦ f z - w) univ)⁺ := by
  rfl

/-- At `⊤`, `valueDivisor` is the negative part of `divisor f univ`. -/
@[simp]
theorem valueDivisor_top (f : ℂ → ℂ) : valueDivisor f ⊤ = (divisor f univ)⁻ := by
  rfl

/-- At a finite value `(w : ℂ)`, `valueDivisor` is the positive part of `divisor (f · - w) univ`. -/
@[simp]
theorem valueDivisor_coe (f : ℂ → ℂ) (w : ℂ) :
    valueDivisor f (w : WithTop ℂ) = (divisor (fun z ↦ f z - w) univ)⁺ := by
  rfl

/-- At `0`, `valueDivisor` is the positive part of `divisor f univ`. -/
@[simp]
theorem valueDivisor_zero (f : ℂ → ℂ) :
    valueDivisor f 0 = (divisor f univ)⁺ := by
  have h := valueDivisor_coe f 0
  simpa [WithTop.coe_zero, sub_zero] using h

/-- `valueDivisor f a` is nonnegative everywhere on `ℂ`. -/
theorem valueDivisor_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) : 0 ≤ valueDivisor f a := by
  cases a <;> simp

/-- `valueDivisor` is invariant under codiscrete equality. -/
theorem valueDivisor_congr {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g) (a : WithTop ℂ) :
    valueDivisor f a = valueDivisor g a := by
  cases a with
  | top =>
    rw [valueDivisor_top, valueDivisor_top, divisor_congr_codiscreteWithin hfg isOpen_univ]
  | coe w =>
    have hsub : (fun z ↦ f z - w) =ᶠ[codiscrete ℂ] fun z ↦ g z - w := by
      filter_upwards [hfg] with z hz using congrArg (· - w) hz
    rw [valueDivisor_coe, valueDivisor_coe, divisor_congr_codiscreteWithin hsub isOpen_univ]

/-- The logarithmic counting function of `valueDivisor f a` equals `logCounting f a`. -/
@[simp]
theorem logCounting_valueDivisor (f : ℂ → ℂ) (a : WithTop ℂ) :
    (valueDivisor f a).logCounting = ValueDistribution.logCounting f a := by
  cases a with
  | top => exact ValueDistribution.logCounting_top.symm
  | coe w => exact ValueDistribution.logCounting_coe.symm

/-- The logarithmic counting function of `(valueDivisor f a).truncate₁` equals
`truncatedLogCounting f a`. -/
@[simp]
theorem logCounting_truncate_valueDivisor (f : ℂ → ℂ) (a : WithTop ℂ) :
    (valueDivisor f a).truncate₁.logCounting = ValueDistribution.truncatedLogCounting f a := by
  cases a with
  | top => exact ValueDistribution.truncatedLogCounting_top.symm
  | coe w => exact ValueDistribution.truncatedLogCounting_coe.symm

/-- Multiplicity of an `a`-point of `f : ℂ → ℂ` at `z : ℂ` for `a : WithTop ℂ`. -/
noncomputable def valueMultiplicity (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) : ℕ :=
  (valueDivisor f a z).toNat

/-- Definitional unfolding of `valueMultiplicity`. -/
theorem valueMultiplicity_def (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    valueMultiplicity f a z = (valueDivisor f a z).toNat := by
  rfl

/-- Integer cast of `valueMultiplicity` recovers `valueDivisor`. -/
@[simp]
theorem natCast_valueMultiplicity (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    (valueMultiplicity f a z : ℤ) = valueDivisor f a z :=
  Int.toNat_of_nonneg (valueDivisor_nonneg f a z)

/-- At `⊤`, `valueMultiplicity` coincides with `ValueDistribution.poleMultiplicity`. -/
@[simp]
theorem valueMultiplicity_top (f : ℂ → ℂ) (z : ℂ) :
    valueMultiplicity f ⊤ z = poleMultiplicity f z := by
  rw [valueMultiplicity_def, poleMultiplicity_def, valueDivisor_top,
    Function.locallyFinsuppWithin.negPart_apply, negPart_def]
  omega

/-- At `(w : ℂ)`, `valueMultiplicity` coincides with `zeroMultiplicity (fun u ↦ f u - w)`. -/
@[simp]
theorem valueMultiplicity_coe (f : ℂ → ℂ) (w z : ℂ) :
    valueMultiplicity f (w : WithTop ℂ) z = zeroMultiplicity (fun u ↦ f u - w) z := by
  rw [valueMultiplicity_def, zeroMultiplicity_def, valueDivisor_coe,
    Function.locallyFinsuppWithin.posPart_apply, posPart_def]
  omega

/-- At `0`, `valueMultiplicity` coincides with `ValueDistribution.zeroMultiplicity`. -/
@[simp]
theorem valueMultiplicity_zero (f : ℂ → ℂ) (z : ℂ) :
    valueMultiplicity f 0 z = zeroMultiplicity f z := by
  simpa [WithTop.coe_zero, sub_zero] using valueMultiplicity_coe f 0 z

/-- `valueMultiplicity` is invariant under codiscrete equality. -/
theorem valueMultiplicity_congr {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (a : WithTop ℂ) (z : ℂ) :
    valueMultiplicity f a z = valueMultiplicity g a z := by
  rw [valueMultiplicity_def, valueMultiplicity_def, valueDivisor_congr hfg a]

/-! ### Section 3: Weighted Value Sharing, CM, and IM -/

/-- Weighted multiplicity of an `a`-point of `f` at `z` with weight `k : WithTop ℕ`: an `a`-point
of multiplicity `m ≥ 1` is counted `m` times if `m ≤ k` and `k + 1` times if `m > k` (and `m`
times when `k = ⊤`). -/
noncomputable def weightedMultiplicity (k : WithTop ℕ) (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) : ℕ :=
  match valueMultiplicity f a z with
  | 0 => 0
  | m + 1 =>
    match k with
    | ⊤ => m + 1
    | (k₀ : ℕ) => if m + 1 ≤ k₀ then m + 1 else k₀ + 1

/-- Definitional unfolding of `weightedMultiplicity`. -/
theorem weightedMultiplicity_def (k : WithTop ℕ) (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    weightedMultiplicity k f a z =
      match valueMultiplicity f a z with
      | 0 => 0
      | m + 1 =>
        match k with
        | ⊤ => m + 1
        | (k₀ : ℕ) => if m + 1 ≤ k₀ then m + 1 else k₀ + 1 := by
  rfl

/-- At weight `⊤` (`∞`), `weightedMultiplicity` equals full multiplicity `valueMultiplicity`. -/
@[simp]
theorem weightedMultiplicity_top (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    weightedMultiplicity ⊤ f a z = valueMultiplicity f a z := by
  rw [weightedMultiplicity_def]
  cases valueMultiplicity f a z <;> rfl

/-- At weight `0`, `weightedMultiplicity` is `1` at `a`-points and `0` elsewhere. -/
@[simp]
theorem weightedMultiplicity_zero (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    weightedMultiplicity 0 f a z = if 0 < valueMultiplicity f a z then 1 else 0 := by
  change weightedMultiplicity ((0 : ℕ) : WithTop ℕ) f a z = _
  rw [weightedMultiplicity_def]
  cases valueMultiplicity f a z <;> simp

/-- At a finite weight `k₀ : ℕ`, `weightedMultiplicity` at an `a`-point of multiplicity `m > 0`
equals `min m (k₀ + 1)`. -/
theorem weightedMultiplicity_coe_of_pos (k₀ : ℕ) {f : ℂ → ℂ} {a : WithTop ℂ} {z : ℂ}
    (hm : 0 < valueMultiplicity f a z) :
    weightedMultiplicity (k₀ : WithTop ℕ) f a z = min (valueMultiplicity f a z) (k₀ + 1) := by
  rw [weightedMultiplicity_def]
  obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [hm']
  change (if m + 1 ≤ k₀ then m + 1 else k₀ + 1) = min (m + 1) (k₀ + 1)
  rw [min_def]
  split_ifs <;> omega

/-- `weightedMultiplicity` vanishes if and only if `valueMultiplicity` vanishes. -/
@[simp]
theorem weightedMultiplicity_eq_zero_iff {k : WithTop ℕ} {f : ℂ → ℂ} {a : WithTop ℂ} {z : ℂ} :
    weightedMultiplicity k f a z = 0 ↔ valueMultiplicity f a z = 0 := by
  rw [weightedMultiplicity_def]
  cases hm : valueMultiplicity f a z with
  | zero => simp
  | succ m =>
    cases k with
    | top => simp
    | coe k₀ =>
      change (if m + 1 ≤ k₀ then m + 1 else k₀ + 1) = 0 ↔ m + 1 = 0
      split_ifs <;> simp

/-- `weightedMultiplicity` is positive if and only if `valueMultiplicity` is positive. -/
@[simp]
theorem weightedMultiplicity_pos_iff {k : WithTop ℕ} {f : ℂ → ℂ} {a : WithTop ℂ} {z : ℂ} :
    0 < weightedMultiplicity k f a z ↔ 0 < valueMultiplicity f a z := by
  rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, not_iff_not, weightedMultiplicity_eq_zero_iff]

/-- Two non-constant meromorphic functions `f` and `g` share a value `a : WithTop ℂ` with weight
`k : WithTop ℕ` (`f, g` share `(a, k)`, i.e. $E_k(a, f) = E_k(a, g)$) if their weighted `a`-point
multiplicities agree at every point of `ℂ`. -/
def SharesWithWeight (a : WithTop ℂ) (k : WithTop ℕ) (f g : ℂ → ℂ) : Prop :=
  IsNonConstantMeromorphic f ∧ IsNonConstantMeromorphic g ∧
    ∀ z : ℂ, weightedMultiplicity k f a z = weightedMultiplicity k g a z

/-- Definitional unfolding of `SharesWithWeight`. -/
theorem sharesWithWeight_def (a : WithTop ℂ) (k : WithTop ℕ) (f g : ℂ → ℂ) :
    SharesWithWeight a k f g ↔
      IsNonConstantMeromorphic f ∧ IsNonConstantMeromorphic g ∧
        ∀ z : ℂ, weightedMultiplicity k f a z = weightedMultiplicity k g a z := by
  rfl

/-- Characterizes `SharesWithWeight` in terms of non-constancy and pointwise equality of
`weightedMultiplicity`. -/
@[simp]
theorem sharesWithWeight_iff {a : WithTop ℂ} {k : WithTop ℕ} {f g : ℂ → ℂ} :
    SharesWithWeight a k f g ↔
      IsNonConstantMeromorphic f ∧ IsNonConstantMeromorphic g ∧
        ∀ z : ℂ, weightedMultiplicity k f a z = weightedMultiplicity k g a z := by
  rfl

/-- Two non-constant meromorphic functions `f` and `g` share `a : WithTop ℂ` counting
multiplicities (CM) if their `a`-point multiplicities agree at every point of `ℂ`. -/
def SharesCM (a : WithTop ℂ) (f g : ℂ → ℂ) : Prop :=
  IsNonConstantMeromorphic f ∧ IsNonConstantMeromorphic g ∧
    ∀ z : ℂ, valueMultiplicity f a z = valueMultiplicity g a z

/-- Definitional unfolding of `SharesCM`. -/
theorem sharesCM_def (a : WithTop ℂ) (f g : ℂ → ℂ) :
    SharesCM a f g ↔
      IsNonConstantMeromorphic f ∧ IsNonConstantMeromorphic g ∧
        ∀ z : ℂ, valueMultiplicity f a z = valueMultiplicity g a z := by
  rfl

/-- Characterizes `SharesCM` in terms of non-constancy and pointwise equality of
`valueMultiplicity`. -/
@[simp]
theorem sharesCM_iff {a : WithTop ℂ} {f g : ℂ → ℂ} :
    SharesCM a f g ↔
      IsNonConstantMeromorphic f ∧ IsNonConstantMeromorphic g ∧
        ∀ z : ℂ, valueMultiplicity f a z = valueMultiplicity g a z := by
  rfl

/-- Two non-constant meromorphic functions `f` and `g` share `a : WithTop ℂ` ignoring
multiplicities (IM) if they have the same set of `a`-points on `ℂ`. -/
def SharesIM (a : WithTop ℂ) (f g : ℂ → ℂ) : Prop :=
  IsNonConstantMeromorphic f ∧ IsNonConstantMeromorphic g ∧
    ∀ z : ℂ, 0 < valueMultiplicity f a z ↔ 0 < valueMultiplicity g a z

/-- Definitional unfolding of `SharesIM`. -/
theorem sharesIM_def (a : WithTop ℂ) (f g : ℂ → ℂ) :
    SharesIM a f g ↔
      IsNonConstantMeromorphic f ∧ IsNonConstantMeromorphic g ∧
        ∀ z : ℂ, 0 < valueMultiplicity f a z ↔ 0 < valueMultiplicity g a z := by
  rfl

/-- Characterizes `SharesIM` in terms of non-constancy and coinciding `a`-point loci. -/
@[simp]
theorem sharesIM_iff {a : WithTop ℂ} {f g : ℂ → ℂ} :
    SharesIM a f g ↔
      IsNonConstantMeromorphic f ∧ IsNonConstantMeromorphic g ∧
        ∀ z : ℂ, 0 < valueMultiplicity f a z ↔ 0 < valueMultiplicity g a z := by
  rfl

/-- Symmetry of `SharesWithWeight`. -/
theorem SharesWithWeight.symm {a : WithTop ℂ} {k : WithTop ℕ} {f g : ℂ → ℂ}
    (h : SharesWithWeight a k f g) : SharesWithWeight a k g f :=
  ⟨h.2.1, h.1, fun z ↦ (h.2.2 z).symm⟩

/-- Symmetry of `SharesCM`. -/
theorem SharesCM.symm {a : WithTop ℂ} {f g : ℂ → ℂ} (h : SharesCM a f g) : SharesCM a g f :=
  ⟨h.2.1, h.1, fun z ↦ (h.2.2 z).symm⟩

/-- Symmetry of `SharesIM`. -/
theorem SharesIM.symm {a : WithTop ℂ} {f g : ℂ → ℂ} (h : SharesIM a f g) : SharesIM a g f :=
  ⟨h.2.1, h.1, fun z ↦ (h.2.2 z).symm⟩

/-- Sharing `(a, k)` implies sharing `(a, p)` for every weight `p ≤ k`. -/
theorem SharesWithWeight.mono {a : WithTop ℂ} {p k : WithTop ℕ} {f g : ℂ → ℂ}
    (hpk : p ≤ k) (h : SharesWithWeight a k f g) : SharesWithWeight a p f g := by
  refine ⟨h.1, h.2.1, fun z ↦ ?_⟩
  have hz := h.2.2 z
  cases p with
  | top =>
    have hk : k = ⊤ := top_le_iff.mp hpk
    subst hk
    exact hz
  | coe p₀ =>
    by_cases hm0 : valueMultiplicity f a z = 0
    · have hg0 : valueMultiplicity g a z = 0 :=
        weightedMultiplicity_eq_zero_iff.mp (hz.symm.trans
          (weightedMultiplicity_eq_zero_iff.mpr hm0))
      simp [weightedMultiplicity_def, hm0, hg0]
    · have hmf : 0 < valueMultiplicity f a z := Nat.pos_of_ne_zero hm0
      have hmg : 0 < valueMultiplicity g a z :=
        weightedMultiplicity_pos_iff.mp (hz ▸ weightedMultiplicity_pos_iff.mpr hmf)
      have hwf := weightedMultiplicity_coe_of_pos p₀ hmf
      have hwg := weightedMultiplicity_coe_of_pos p₀ hmg
      change weightedMultiplicity (p₀ : WithTop ℕ) f a z =
        weightedMultiplicity (p₀ : WithTop ℕ) g a z
      rw [hwf, hwg]
      cases k with
      | top =>
        simp only [weightedMultiplicity_top] at hz
        rw [hz]
      | coe k₀ =>
        have hpk₀ : p₀ ≤ k₀ := WithTop.coe_le_coe.mp hpk
        have hkf := weightedMultiplicity_coe_of_pos k₀ hmf
        have hkg := weightedMultiplicity_coe_of_pos k₀ hmg
        change weightedMultiplicity (k₀ : WithTop ℕ) f a z =
          weightedMultiplicity (k₀ : WithTop ℕ) g a z at hz
        rw [hkf, hkg] at hz
        omega

/-- Sharing `a` IM is equivalent to sharing `(a, 0)`. -/
theorem sharesIM_iff_sharesWithWeight_zero {a : WithTop ℂ} {f g : ℂ → ℂ} :
    SharesIM a f g ↔ SharesWithWeight a 0 f g := by
  refine ⟨fun ⟨hf, hg, h⟩ ↦ ⟨hf, hg, fun z ↦ ?_⟩, fun ⟨hf, hg, h⟩ ↦ ⟨hf, hg, fun z ↦ ?_⟩⟩
  · simp [h z]
  · have hz := h z
    simp only [weightedMultiplicity_zero] at hz
    split_ifs at hz with h1 h2 <;> simp_all

/-- Sharing `a` CM is equivalent to sharing `(a, ⊤)`. -/
theorem sharesCM_iff_sharesWithWeight_top {a : WithTop ℂ} {f g : ℂ → ℂ} :
    SharesCM a f g ↔ SharesWithWeight a ⊤ f g := by
  simp [SharesCM, SharesWithWeight]

/-- Sharing `(a, k)` for any weight `k` implies sharing `a` IM. -/
theorem SharesWithWeight.sharesIM {a : WithTop ℂ} {k : WithTop ℕ} {f g : ℂ → ℂ}
    (h : SharesWithWeight a k f g) : SharesIM a f g :=
  sharesIM_iff_sharesWithWeight_zero.mpr (h.mono bot_le)

/-- Sharing `a` CM implies sharing `(a, k)` for every weight `k`. -/
theorem SharesCM.sharesWithWeight {a : WithTop ℂ} {f g : ℂ → ℂ} (h : SharesCM a f g)
    (k : WithTop ℕ) : SharesWithWeight a k f g :=
  (sharesCM_iff_sharesWithWeight_top.mp h).mono le_top

/-! ### Section 4: Restricted, Weighted, and Auxiliary Counting Functions -/

/-- Divisor of `a`-points of `f` whose multiplicity `m > 0` satisfies `P m`, counted with
multiplicity. -/
noncomputable def restrictedValueDivisor (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) :
    Function.locallyFinsupp ℂ ℤ :=
  (valueDivisor f a).mapRange
    (fun d : ℤ ↦ by classical exact if 0 < d ∧ P d.toNat then d else 0) (by simp)

/-- Pointwise evaluation of `restrictedValueDivisor`. -/
@[simp]
theorem restrictedValueDivisor_apply (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) (z : ℂ) :
    restrictedValueDivisor f a P z =
      by classical exact if 0 < valueMultiplicity f a z ∧ P (valueMultiplicity f a z)
        then (valueMultiplicity f a z : ℤ) else 0 := by
  classical
  simp only [restrictedValueDivisor, Function.locallyFinsuppWithin.mapRange_apply]
  have hcast := natCast_valueMultiplicity f a z
  have htoNat : (valueDivisor f a z).toNat = valueMultiplicity f a z :=
    (valueMultiplicity_def f a z).symm
  have hpos : 0 < valueDivisor f a z ↔ 0 < valueMultiplicity f a z := by
    rw [← hcast, Nat.cast_pos]
  simp only [htoNat, hpos, hcast]

/-- Reduced divisor of `a`-points of `f` whose multiplicity `m > 0` satisfies `P m`, counting each
qualifying `a`-point with weight `1`. -/
noncomputable def reducedRestrictedValueDivisor (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) :
    Function.locallyFinsupp ℂ ℤ :=
  (valueDivisor f a).mapRange
    (fun d : ℤ ↦ by classical exact if 0 < d ∧ P d.toNat then 1 else 0) (by simp)

/-- Pointwise evaluation of `reducedRestrictedValueDivisor`. -/
@[simp]
theorem reducedRestrictedValueDivisor_apply (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) (z : ℂ) :
    reducedRestrictedValueDivisor f a P z =
      by classical exact if 0 < valueMultiplicity f a z ∧ P (valueMultiplicity f a z)
        then 1 else 0 := by
  classical
  simp only [reducedRestrictedValueDivisor, Function.locallyFinsuppWithin.mapRange_apply]
  have hcast := natCast_valueMultiplicity f a z
  have htoNat : (valueDivisor f a z).toNat = valueMultiplicity f a z :=
    (valueMultiplicity_def f a z).symm
  have hpos : 0 < valueDivisor f a z ↔ 0 < valueMultiplicity f a z := by
    rw [← hcast, Nat.cast_pos]
  simp only [htoNat, hpos]

/-- Integrated counting function $N(r, a; f \mid P)$ of `a`-points of `f` whose multiplicity
satisfies `P`, counted with multiplicity. -/
noncomputable def restrictedValueCounting (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) : ℝ → ℝ :=
  (restrictedValueDivisor f a P).logCounting

/-- Definitional unfolding of `restrictedValueCounting`. -/
theorem restrictedValueCounting_def (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) :
    restrictedValueCounting f a P = (restrictedValueDivisor f a P).logCounting := by
  rfl

/-- Reduced integrated counting function $\overline{N}(r, a; f \mid P)$ of `a`-points of `f` whose
multiplicity satisfies `P`, ignoring multiplicity. -/
noncomputable def reducedRestrictedValueCounting (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) :
    ℝ → ℝ :=
  (reducedRestrictedValueDivisor f a P).logCounting

/-- Definitional unfolding of `reducedRestrictedValueCounting`. -/
theorem reducedRestrictedValueCounting_def (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) :
    reducedRestrictedValueCounting f a P = (reducedRestrictedValueDivisor f a P).logCounting := by
  rfl

/-- Counting function $N(r, a; f \mid = 1)$ of simple `a`-points of `f`. -/
noncomputable def simpleValueCounting (f : ℂ → ℂ) (a : WithTop ℂ) : ℝ → ℝ :=
  restrictedValueCounting f a (· = 1)

/-- Definitional unfolding of `simpleValueCounting`. -/
theorem simpleValueCounting_def (f : ℂ → ℂ) (a : WithTop ℂ) :
    simpleValueCounting f a = restrictedValueCounting f a (· = 1) := by
  rfl

/-- Counting function $N(r, a; f \mid \le m)$ of `a`-points of `f` of multiplicity at most `m`. -/
noncomputable def leValueCounting (f : ℂ → ℂ) (a : WithTop ℂ) (m : ℕ) : ℝ → ℝ :=
  restrictedValueCounting f a (· ≤ m)

/-- Counting function $N(r, a; f \mid \ge m)$ of `a`-points of `f` of multiplicity at least `m`. -/
noncomputable def geValueCounting (f : ℂ → ℂ) (a : WithTop ℂ) (m : ℕ) : ℝ → ℝ :=
  restrictedValueCounting f a (· ≥ m)

/-- Counting function $N(r, a; f \mid < m)$ of `a`-points of `f` of multiplicity strictly less
than `m`. -/
noncomputable def ltValueCounting (f : ℂ → ℂ) (a : WithTop ℂ) (m : ℕ) : ℝ → ℝ :=
  restrictedValueCounting f a (· < m)

/-- Counting function $N(r, a; f \mid > m)$ of `a`-points of `f` of multiplicity strictly greater
than `m`. -/
noncomputable def gtValueCounting (f : ℂ → ℂ) (a : WithTop ℂ) (m : ℕ) : ℝ → ℝ :=
  restrictedValueCounting f a (· > m)

/-- Reduced counting function $\overline{N}(r, a; f \mid \le m)$. -/
noncomputable def reducedLeValueCounting (f : ℂ → ℂ) (a : WithTop ℂ) (m : ℕ) : ℝ → ℝ :=
  reducedRestrictedValueCounting f a (· ≤ m)

/-- Reduced counting function $\overline{N}(r, a; f \mid \ge m)$. -/
noncomputable def reducedGeValueCounting (f : ℂ → ℂ) (a : WithTop ℂ) (m : ℕ) : ℝ → ℝ :=
  reducedRestrictedValueCounting f a (· ≥ m)

/-- Reduced counting function $\overline{N}(r, a; f \mid < m)$. -/
noncomputable def reducedLtValueCounting (f : ℂ → ℂ) (a : WithTop ℂ) (m : ℕ) : ℝ → ℝ :=
  reducedRestrictedValueCounting f a (· < m)

/-- Reduced counting function $\overline{N}(r, a; f \mid > m)$. -/
noncomputable def reducedGtValueCounting (f : ℂ → ℂ) (a : WithTop ℂ) (m : ℕ) : ℝ → ℝ :=
  reducedRestrictedValueCounting f a (· > m)

/-- Definitional unfolding of `leValueCounting`. -/
theorem leValueCounting_def (f : ℂ → ℂ) (a : WithTop ℂ) (m : ℕ) :
    leValueCounting f a m = restrictedValueCounting f a (· ≤ m) := by
  rfl

/-- Definitional unfolding of `geValueCounting`. -/
theorem geValueCounting_def (f : ℂ → ℂ) (a : WithTop ℂ) (m : ℕ) :
    geValueCounting f a m = restrictedValueCounting f a (· ≥ m) := by
  rfl

/-- Definitional unfolding of `ltValueCounting`. -/
theorem ltValueCounting_def (f : ℂ → ℂ) (a : WithTop ℂ) (m : ℕ) :
    ltValueCounting f a m = restrictedValueCounting f a (· < m) := by
  rfl

/-- Definitional unfolding of `gtValueCounting`. -/
theorem gtValueCounting_def (f : ℂ → ℂ) (a : WithTop ℂ) (m : ℕ) :
    gtValueCounting f a m = restrictedValueCounting f a (· > m) := by
  rfl

/-- Definitional unfolding of `reducedLeValueCounting`. -/
theorem reducedLeValueCounting_def (f : ℂ → ℂ) (a : WithTop ℂ) (m : ℕ) :
    reducedLeValueCounting f a m = reducedRestrictedValueCounting f a (· ≤ m) := by
  rfl

/-- Definitional unfolding of `reducedGeValueCounting`. -/
theorem reducedGeValueCounting_def (f : ℂ → ℂ) (a : WithTop ℂ) (m : ℕ) :
    reducedGeValueCounting f a m = reducedRestrictedValueCounting f a (· ≥ m) := by
  rfl

/-- Definitional unfolding of `reducedLtValueCounting`. -/
theorem reducedLtValueCounting_def (f : ℂ → ℂ) (a : WithTop ℂ) (m : ℕ) :
    reducedLtValueCounting f a m = reducedRestrictedValueCounting f a (· < m) := by
  rfl

/-- Definitional unfolding of `reducedGtValueCounting`. -/
theorem reducedGtValueCounting_def (f : ℂ → ℂ) (a : WithTop ℂ) (m : ℕ) :
    reducedGtValueCounting f a m = reducedRestrictedValueCounting f a (· > m) := by
  rfl

/-- Weight-2 truncated counting function $N_2(r, a; f) = \overline{N}(r, a; f) +
\overline{N}(r, a; f \mid \ge 2)$. -/
noncomputable def n2Counting (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) : ℝ :=
  truncatedLogCounting f a r + reducedGeValueCounting f a 2 r

/-- Definitional unfolding of `n2Counting`. -/
theorem n2Counting_def (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    n2Counting f a r = truncatedLogCounting f a r + reducedGeValueCounting f a 2 r := by
  rfl

/-- Evaluation formula for `n2Counting`. -/
@[simp]
theorem n2Counting_apply (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    n2Counting f a r = truncatedLogCounting f a r + reducedGeValueCounting f a 2 r := by
  rfl

/-- Divisor of common `a`-points of `f` and `g` whose multiplicities in `f` and `g` differ. -/
noncomputable def diffMultDivisor (a : WithTop ℂ) (f g : ℂ → ℂ) : Function.locallyFinsupp ℂ ℤ :=
  zipLocallyFinsupp (fun d₁ d₂ : ℤ ↦ if 0 < d₁ ∧ 0 < d₂ ∧ d₁ ≠ d₂ then 1 else 0) (by simp)
    (valueDivisor f a) (valueDivisor g a)

/-- Pointwise evaluation of `diffMultDivisor`. -/
@[simp]
theorem diffMultDivisor_apply (a : WithTop ℂ) (f g : ℂ → ℂ) (z : ℂ) :
    diffMultDivisor a f g z =
      if 0 < valueMultiplicity f a z ∧ 0 < valueMultiplicity g a z ∧
        valueMultiplicity f a z ≠ valueMultiplicity g a z then 1 else 0 := by
  simp only [diffMultDivisor, zipLocallyFinsupp_apply, ← natCast_valueMultiplicity]
  split_ifs with h1 h2 <;> omega

/-- Reduced counting function $\overline{N}_*(r, a; f, g)$ of common `a`-points of `f` and `g`
where the multiplicities of `f` and `g` differ. -/
noncomputable def diffMultCounting (a : WithTop ℂ) (f g : ℂ → ℂ) : ℝ → ℝ :=
  (diffMultDivisor a f g).logCounting

/-- Definitional unfolding of `diffMultCounting`. -/
theorem diffMultCounting_def (a : WithTop ℂ) (f g : ℂ → ℂ) :
    diffMultCounting a f g = (diffMultDivisor a f g).logCounting := by
  rfl

/-- Symmetry of `diffMultCounting`. -/
theorem diffMultCounting_comm (a : WithTop ℂ) (f g : ℂ → ℂ) :
    diffMultCounting a f g = diffMultCounting a g f := by
  rw [diffMultCounting_def, diffMultCounting_def]
  congr 1
  ext z
  simp only [diffMultDivisor_apply]
  split_ifs <;> omega

/-- Divisor of common simple `1`-points of `F` and `G` ($m_F = m_G = 1$). -/
noncomputable def commonSimpleOneDivisor (F G : ℂ → ℂ) : Function.locallyFinsupp ℂ ℤ :=
  zipLocallyFinsupp (fun d₁ d₂ : ℤ ↦ if d₁ = 1 ∧ d₂ = 1 then 1 else 0) (by simp)
    (valueDivisor F 1) (valueDivisor G 1)

/-- Pointwise evaluation of `commonSimpleOneDivisor`. -/
@[simp]
theorem commonSimpleOneDivisor_apply (F G : ℂ → ℂ) (z : ℂ) :
    commonSimpleOneDivisor F G z =
      if valueMultiplicity F 1 z = 1 ∧ valueMultiplicity G 1 z = 1 then 1 else 0 := by
  simp only [commonSimpleOneDivisor, zipLocallyFinsupp_apply, ← natCast_valueMultiplicity]
  split_ifs <;> omega

/-- Counting function $N_E^{1)}(r, 1; F)$ of common simple `1`-points of `F` and `G`. -/
noncomputable def commonSimpleOneCounting (F G : ℂ → ℂ) : ℝ → ℝ :=
  (commonSimpleOneDivisor F G).logCounting

/-- Definitional unfolding of `commonSimpleOneCounting`. -/
theorem commonSimpleOneCounting_def (F G : ℂ → ℂ) :
    commonSimpleOneCounting F G = (commonSimpleOneDivisor F G).logCounting := by
  rfl

/-- Reduced divisor of common `1`-points of `F` and `G` of equal multiplicity `≥ 2`. -/
noncomputable def commonMultGeTwoOneDivisor (F G : ℂ → ℂ) : Function.locallyFinsupp ℂ ℤ :=
  zipLocallyFinsupp (fun d₁ d₂ : ℤ ↦ if 2 ≤ d₁ ∧ d₁ = d₂ then 1 else 0) (by simp)
    (valueDivisor F 1) (valueDivisor G 1)

/-- Pointwise evaluation of `commonMultGeTwoOneDivisor`. -/
@[simp]
theorem commonMultGeTwoOneDivisor_apply (F G : ℂ → ℂ) (z : ℂ) :
    commonMultGeTwoOneDivisor F G z =
      if 2 ≤ valueMultiplicity F 1 z ∧ valueMultiplicity F 1 z = valueMultiplicity G 1 z
        then 1 else 0 := by
  simp only [commonMultGeTwoOneDivisor, zipLocallyFinsupp_apply, ← natCast_valueMultiplicity]
  split_ifs <;> omega

/-- Reduced counting function $\overline{N}_E^{(2}(r, 1; F)$ of common `1`-points of `F` and `G`
of equal multiplicity `≥ 2`. -/
noncomputable def commonMultGeTwoOneCounting (F G : ℂ → ℂ) : ℝ → ℝ :=
  (commonMultGeTwoOneDivisor F G).logCounting

/-- Definitional unfolding of `commonMultGeTwoOneCounting`. -/
theorem commonMultGeTwoOneCounting_def (F G : ℂ → ℂ) :
    commonMultGeTwoOneCounting F G = (commonMultGeTwoOneDivisor F G).logCounting := by
  rfl

/-- Reduced divisor of common `1`-points of `F` and `G` where `F` has strictly larger multiplicity
than `G` ($m_F > m_G > 0$). -/
noncomputable def largerMultOneDivisor (F G : ℂ → ℂ) : Function.locallyFinsupp ℂ ℤ :=
  zipLocallyFinsupp (fun d₁ d₂ : ℤ ↦ if 0 < d₂ ∧ d₂ < d₁ then 1 else 0) (by simp)
    (valueDivisor F 1) (valueDivisor G 1)

/-- Pointwise evaluation of `largerMultOneDivisor`. -/
@[simp]
theorem largerMultOneDivisor_apply (F G : ℂ → ℂ) (z : ℂ) :
    largerMultOneDivisor F G z =
      if 0 < valueMultiplicity G 1 z ∧ valueMultiplicity G 1 z < valueMultiplicity F 1 z
        then 1 else 0 := by
  simp only [largerMultOneDivisor, zipLocallyFinsupp_apply, ← natCast_valueMultiplicity]
  split_ifs <;> omega

/-- Reduced counting function $\overline{N}_L(r, 1; F)$ of common `1`-points of `F` and `G` where
`F` has strictly larger multiplicity than `G`. -/
noncomputable def largerMultOneCounting (F G : ℂ → ℂ) : ℝ → ℝ :=
  (largerMultOneDivisor F G).logCounting

/-- Definitional unfolding of `largerMultOneCounting`. -/
theorem largerMultOneCounting_def (F G : ℂ → ℂ) :
    largerMultOneCounting F G = (largerMultOneDivisor F G).logCounting := by
  rfl

/-- Reduced divisor of common `1`-points of `F` and `G` where $0 < m_G \le k < m_F$. -/
noncomputable def exceedMultOneDivisor (k : ℕ) (F G : ℂ → ℂ) : Function.locallyFinsupp ℂ ℤ :=
  zipLocallyFinsupp (fun d₁ d₂ : ℤ ↦ if 0 < d₂ ∧ d₂ ≤ (k : ℤ) ∧ (k : ℤ) < d₁ then 1 else 0)
    (by simp) (valueDivisor F 1) (valueDivisor G 1)

/-- Pointwise evaluation of `exceedMultOneDivisor`. -/
@[simp]
theorem exceedMultOneDivisor_apply (k : ℕ) (F G : ℂ → ℂ) (z : ℂ) :
    exceedMultOneDivisor k F G z =
      if 0 < valueMultiplicity G 1 z ∧ valueMultiplicity G 1 z ≤ k ∧ k < valueMultiplicity F 1 z
        then 1 else 0 := by
  simp only [exceedMultOneDivisor, zipLocallyFinsupp_apply, ← natCast_valueMultiplicity]
  split_ifs <;> omega

/-- Reduced counting function $\overline{N}_{F > k}(r, 1; G)$ of common `1`-points of `F` and `G`
where $0 < m_G \le k < m_F$. -/
noncomputable def exceedMultOneCounting (k : ℕ) (F G : ℂ → ℂ) : ℝ → ℝ :=
  (exceedMultOneDivisor k F G).logCounting

/-- Definitional unfolding of `exceedMultOneCounting`. -/
theorem exceedMultOneCounting_def (k : ℕ) (F G : ℂ → ℂ) :
    exceedMultOneCounting k F G = (exceedMultOneDivisor k F G).logCounting := by
  rfl

/-- Divisor of zeros of `deriv F` that are neither `0`-points nor `1`-points of `F`, counted with
their multiplicity in `deriv F`. -/
noncomputable def extraDerivZeroDivisor (F : ℂ → ℂ) : Function.locallyFinsupp ℂ ℤ :=
  zipLocallyFinsupp (fun dF d' : ℤ ↦ if dF = 0 ∧ 0 < d' then d' else 0) (by simp)
    (valueDivisor F 0 + valueDivisor F 1) (valueDivisor (deriv F) 0)

/-- Pointwise evaluation of `extraDerivZeroDivisor`. -/
@[simp]
theorem extraDerivZeroDivisor_apply (F : ℂ → ℂ) (z : ℂ) :
    extraDerivZeroDivisor F z =
      if valueMultiplicity F 0 z = 0 ∧ valueMultiplicity F 1 z = 0
        then (valueMultiplicity (deriv F) 0 z : ℤ) else 0 := by
  have hsum : (valueDivisor F 0 + valueDivisor F 1) z =
      (valueMultiplicity F 0 z : ℤ) + (valueMultiplicity F 1 z : ℤ) := by
    change valueDivisor F 0 z + valueDivisor F 1 z = _
    rw [← natCast_valueMultiplicity, ← natCast_valueMultiplicity]
  simp only [extraDerivZeroDivisor, zipLocallyFinsupp_apply, hsum, ← natCast_valueMultiplicity]
  split_ifs <;> omega

/-- Counting function $N_0(r, 0; F')$ of zeros of `deriv F` that are not zeros of `F (F - 1)`,
counted with multiplicity. -/
noncomputable def extraDerivZeroCounting (F : ℂ → ℂ) : ℝ → ℝ :=
  (extraDerivZeroDivisor F).logCounting

/-- Definitional unfolding of `extraDerivZeroCounting`. -/
theorem extraDerivZeroCounting_def (F : ℂ → ℂ) :
    extraDerivZeroCounting F = (extraDerivZeroDivisor F).logCounting := by
  rfl

/-- Reduced counting function $\overline{N}_0(r, 0; F')$ of zeros of `deriv F` that are not zeros
of `F (F - 1)`, ignoring multiplicity. -/
noncomputable def reducedExtraDerivZeroCounting (F : ℂ → ℂ) : ℝ → ℝ :=
  (extraDerivZeroDivisor F).truncate₁.logCounting

/-- Definitional unfolding of `reducedExtraDerivZeroCounting`. -/
theorem reducedExtraDerivZeroCounting_def (F : ℂ → ℂ) :
    reducedExtraDerivZeroCounting F = (extraDerivZeroDivisor F).truncate₁.logCounting := by
  rfl

/-- Divisor of zeros of `iteratedDeriv k f` that are not zeros of `f`, counted with their
multiplicity in `iteratedDeriv k f`. -/
noncomputable def derivZeroOffBaseDivisor (k : ℕ) (f : ℂ → ℂ) : Function.locallyFinsupp ℂ ℤ :=
  zipLocallyFinsupp (fun df dfk : ℤ ↦ if df = 0 ∧ 0 < dfk then dfk else 0) (by simp)
    (valueDivisor f 0) (valueDivisor (iteratedDeriv k f) 0)

/-- Pointwise evaluation of `derivZeroOffBaseDivisor`. -/
@[simp]
theorem derivZeroOffBaseDivisor_apply (k : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    derivZeroOffBaseDivisor k f z =
      if valueMultiplicity f 0 z = 0
        then (valueMultiplicity (iteratedDeriv k f) 0 z : ℤ) else 0 := by
  simp only [derivZeroOffBaseDivisor, zipLocallyFinsupp_apply, ← natCast_valueMultiplicity]
  split_ifs <;> omega

/-- Counting function $N(r, 0; f^{(k)} \mid f \neq 0)$ of zeros of `iteratedDeriv k f` that are
not zeros of `f`, counted with multiplicity. -/
noncomputable def derivZeroOffBaseCounting (k : ℕ) (f : ℂ → ℂ) : ℝ → ℝ :=
  (derivZeroOffBaseDivisor k f).logCounting

/-- Definitional unfolding of `derivZeroOffBaseCounting`. -/
theorem derivZeroOffBaseCounting_def (k : ℕ) (f : ℂ → ℂ) :
    derivZeroOffBaseCounting k f = (derivZeroOffBaseDivisor k f).logCounting := by
  rfl

/-! ### Section 5: Difference Operators and Lahiri's Auxiliary Function -/

/-- Linear shift-difference polynomial $L(z, f) = \sum_{j=0}^p a_j f(z + c_j)$. -/
def linearDiffPoly {p : ℕ} (a c : Fin (p + 1) → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin (p + 1), a j * f (z + c j)

/-- Definitional unfolding of `linearDiffPoly`. -/
theorem linearDiffPoly_def {p : ℕ} (a c : Fin (p + 1) → ℂ) (f : ℂ → ℂ) :
    linearDiffPoly a c f = fun z ↦ ∑ j : Fin (p + 1), a j * f (z + c j) := by
  rfl

/-- Pointwise evaluation of `linearDiffPoly`. -/
@[simp]
theorem linearDiffPoly_apply {p : ℕ} (a c : Fin (p + 1) → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    linearDiffPoly a c f z = ∑ j : Fin (p + 1), a j * f (z + c j) := by
  rfl

/-- Meromorphicity of `linearDiffPoly a c f` when `f` is meromorphic. -/
theorem Meromorphic.linearDiffPoly {p : ℕ} (a c : Fin (p + 1) → ℂ) {f : ℂ → ℂ}
    (hf : Meromorphic f) : Meromorphic (Papers.arxiv_2107_12345.linearDiffPoly a c f) := by
  rw [linearDiffPoly_def]
  refine Meromorphic.fun_sum fun j _ ↦ (Meromorphic.const (a j)).fun_mul fun z ↦ ?_
  exact MeromorphicAt.comp_analyticAt (f := f) (g := fun w ↦ w + c j) (hf (z + c j)) (by fun_prop)

/-- Differentiability of `linearDiffPoly a c f` when `f` is entire. -/
theorem Differentiable.linearDiffPoly {p : ℕ} (a c : Fin (p + 1) → ℂ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    Differentiable ℂ (Papers.arxiv_2107_12345.linearDiffPoly a c f) := by
  rw [linearDiffPoly_def]
  intro z
  exact DifferentiableAt.fun_sum fun j _ ↦
    (differentiableAt_const (a j)).mul (hf.differentiableAt.comp z
      (differentiableAt_id.add (differentiableAt_const (c j))))

/-- The $q$-shift operator $f(q z)$. -/
def qShift (q : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f (q * z)

/-- Definitional unfolding of `qShift`. -/
theorem qShift_def (q : ℂ) (f : ℂ → ℂ) : qShift q f = fun z ↦ f (q * z) := by
  rfl

/-- Pointwise evaluation of `qShift`. -/
@[simp]
theorem qShift_apply (q : ℂ) (f : ℂ → ℂ) (z : ℂ) : qShift q f z = f (q * z) := by
  rfl

/-- The $q$-difference operator $\Delta_q f(z) = f(q z) - f(z)$. -/
def qDiff (q : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f (q * z) - f z

/-- Definitional unfolding of `qDiff`. -/
theorem qDiff_def (q : ℂ) (f : ℂ → ℂ) : qDiff q f = fun z ↦ f (q * z) - f z := by
  rfl

/-- Pointwise evaluation of `qDiff`. -/
@[simp]
theorem qDiff_apply (q : ℂ) (f : ℂ → ℂ) (z : ℂ) : qDiff q f z = f (q * z) - f z := by
  rfl

/-- Linear $q$-difference polynomial $L_q(z, f) = \sum_{j=0}^r b_j f(q_j z + d_j)$. -/
def linearQDiffPoly {r : ℕ} (b q d : Fin (r + 1) → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin (r + 1), b j * f (q j * z + d j)

/-- Definitional unfolding of `linearQDiffPoly`. -/
theorem linearQDiffPoly_def {r : ℕ} (b q d : Fin (r + 1) → ℂ) (f : ℂ → ℂ) :
    linearQDiffPoly b q d f = fun z ↦ ∑ j : Fin (r + 1), b j * f (q j * z + d j) := by
  rfl

/-- Pointwise evaluation of `linearQDiffPoly`. -/
@[simp]
theorem linearQDiffPoly_apply {r : ℕ} (b q d : Fin (r + 1) → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    linearQDiffPoly b q d f z = ∑ j : Fin (r + 1), b j * f (q j * z + d j) := by
  rfl

/-- Meromorphicity of `linearQDiffPoly b q d f` when `f` is meromorphic. -/
theorem Meromorphic.linearQDiffPoly {r : ℕ} (b q d : Fin (r + 1) → ℂ) {f : ℂ → ℂ}
    (hf : Meromorphic f) : Meromorphic (Papers.arxiv_2107_12345.linearQDiffPoly b q d f) := by
  rw [linearQDiffPoly_def]
  refine Meromorphic.fun_sum fun j _ ↦ (Meromorphic.const (b j)).fun_mul fun z ↦ ?_
  exact MeromorphicAt.comp_analyticAt (f := f) (g := fun w ↦ q j * w + d j)
    (hf (q j * z + d j)) (by fun_prop)

/-- Single-function term $\frac{F''}{F'} - \frac{2 F'}{F - 1}$ in Lahiri's auxiliary function. -/
noncomputable def lahiriAuxTerm (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (deriv F) z / deriv F z - 2 * deriv F z / (F z - 1)

/-- Definitional unfolding of `lahiriAuxTerm`. -/
theorem lahiriAuxTerm_def (F : ℂ → ℂ) (z : ℂ) :
    lahiriAuxTerm F z = deriv (deriv F) z / deriv F z - 2 * deriv F z / (F z - 1) := by
  rfl

/-- Pointwise evaluation of `lahiriAuxTerm`. -/
@[simp]
theorem lahiriAuxTerm_apply (F : ℂ → ℂ) (z : ℂ) :
    lahiriAuxTerm F z = deriv (deriv F) z / deriv F z - 2 * deriv F z / (F z - 1) := by
  rfl

/-- Lahiri's auxiliary function
$H = \left(\frac{F''}{F'} - \frac{2 F'}{F - 1}\right) -
\left(\frac{G''}{G'} - \frac{2 G'}{G - 1}\right)$. -/
noncomputable def lahiriAux (F G : ℂ → ℂ) (z : ℂ) : ℂ :=
  lahiriAuxTerm F z - lahiriAuxTerm G z

/-- Definitional unfolding of `lahiriAux`. -/
theorem lahiriAux_def (F G : ℂ → ℂ) :
    lahiriAux F G = fun z ↦ lahiriAuxTerm F z - lahiriAuxTerm G z := by
  rfl

/-- Pointwise evaluation of `lahiriAux`. -/
@[simp]
theorem lahiriAux_apply (F G : ℂ → ℂ) (z : ℂ) :
    lahiriAux F G z = lahiriAuxTerm F z - lahiriAuxTerm G z := by
  rfl

/-- Meromorphicity of `lahiriAuxTerm F` when `F` is meromorphic. -/
theorem Meromorphic.lahiriAuxTerm {F : ℂ → ℂ} (hF : Meromorphic F) :
    Meromorphic (Papers.arxiv_2107_12345.lahiriAuxTerm F) := by
  have h1 : Meromorphic (fun z ↦ deriv (deriv F) z / deriv F z) :=
    hF.deriv.deriv.fun_div hF.deriv
  have h2 : Meromorphic (fun z ↦ 2 * deriv F z / (F z - 1)) :=
    ((Meromorphic.const 2).fun_mul hF.deriv).fun_div (hF.fun_sub (Meromorphic.const 1))
  exact h1.fun_sub h2

/-- Meromorphicity of `lahiriAux F G` when `F` and `G` are meromorphic. -/
theorem Meromorphic.lahiriAux {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G) :
    Meromorphic (Papers.arxiv_2107_12345.lahiriAux F G) :=
  (Meromorphic.lahiriAuxTerm hF).fun_sub (Meromorphic.lahiriAuxTerm hG)

end Papers.arxiv_2107_12345
