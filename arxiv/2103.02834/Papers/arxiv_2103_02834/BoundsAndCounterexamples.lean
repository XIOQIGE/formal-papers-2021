module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Shu, "Causal Channels",
   arXiv:2103.02834 (v1), https://arxiv.org/abs/2103.02834. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02834.Defs
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import TauCeti.InformationTheory.KullbackLeibler.Finite
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Causal Channels: Information-Theoretic Bounds, Diagonal Bounds, and Counterexamples

Formalization of the mutual-information / correlation-distance bounds (Sections 2.3 and 5.1),
the AM-HM lemma and diagonal functional lower bound (Sections 2.2 and 6), the
`\epsilon`-perfect channel non-independence corollary (Section 2.2), and counterexamples
documenting errata in Kevin Shu, *Causal Channels* (`arXiv:2103.02834v1`).

## Main declarations

* `minMarginalX`: the minimum observational marginal probability `\min_{x \in \Omega} \pi(X = x)`.
* `l1DistCond_le_inv_min_mul_corrDist`: Theorem `\ref{thm:mutual_info}`, bounding
  `\|\zeta - \eta\|_1 \le (\min_x \pi(X = x))^{-1} \delta(\mu)`.
* `jointMeasure`, `jointMutualInfo`: probability measure representation and mutual information
  `I(X; U)` of a finite joint distribution `\mu \in \mathcal{J}(\Omega, \Gamma)`.
* `corrDist_le_sqrt_two_mul_jointMutualInfo`,
  `l1DistCond_le_inv_min_mul_sqrt_two_mul_jointMutualInfo`: Pinsker bound
  `\delta(\mu) \le \sqrt{2 I(X; U)}` and the corrected mutual-information bound
  `\|\zeta - \eta\|_1 \le (\min_x \pi(X = x))^{-1} \sqrt{2 I(X; U)}`.
* `sq_card_div_sum_le_sum_inv`: Lemma `\ref{lmma:amhm}`, the Cauchy-Schwarz / AM-HM inequality
  `|S|^2 / \sum_{i \in S} a_i \le \sum_{i \in S} a_i^{-1}`.
* `exists_mem_diagSupp_bound_le_evalLinear`: Theorem `\ref{thm:diagonal_bound}`, lower-bounding
  diagonal functionals `L(\zeta)` over `I_\pi`.
* `not_isIndependentOfX_of_epsPerfect`: Lemma `\ref{lem:eps_perf}`, showing interventional
  distributions in `I_\pi` cannot be independent of `X` for sufficiently `\epsilon`-perfect
  channels.
* `exists_infeasible_muSlice_without_marginal_match`, `exists_pinsker_half_factor_counterexample`:
  explicit counterexamples to the unguarded feasibility claim of Lemma `\ref{lmma:bound_feas}` and
  the `\sqrt{(1/2) I(X; U)}` constant in Section 2.3 / Section 5.1.

## Source correspondence

* `causal2.tex`, Section 2.2 (`\ref{lem:eps_perf}`,
  `\ref{thm:diagonal_bound}`, lines 245–285), Section 2.3 (`\ref{thm:mutual_info}` and Pinsker
  lemma, lines 289–327), Section 5 (`\ref{lmma:bound_feas}`, `\ref{lmma:dual_bound}`,
  `\ref{thm:mutual_info}`, lines 655–775), and Section 6 (`\ref{lmma:amhm}`,
  `\ref{thm:diagonal_bound}`, lines 911–1000).
-/

public section

namespace Papers.arxiv_2103_02834

open Convexity Finset

section WeakDuality

private noncomputable def dualInnerMin {Ω Γ : Type*} [Fintype Ω] [Nonempty Ω]
    (ℓ α : Ω → Ω → ℝ) (μ : JointDist Ω Γ) (x : Ω) (u : Γ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun z : Ω ↦
    ℓ x z * (marginalU μ).weights u - μ.weights (x, u) * α x z

private lemma weak_duality_bound {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [Nonempty Ω]
    {π : JointDist Ω Ω} {μ : JointDist Ω Γ} {ν : CondDist Ω (Γ × Ω)}
    (hcomp : (μ, ν) ∈ compatibleModels π) (ℓ α : Ω → Ω → ℝ) :
    (∑ x : Ω, ∑ z : Ω, π.weights (x, z) * α x z) +
      (∑ x : Ω, ∑ u : Γ, dualInnerMin ℓ α μ x u) ≤
      evalLinear ℓ (intDist μ ν) := by
  have hterm (x : Ω) (u : Γ) :
      dualInnerMin ℓ α μ x u ≤
        (∑ z : Ω, ℓ x z * ((marginalU μ).weights u * (ν (u, x)).weights z)) -
          (∑ z : Ω, μ.weights (x, u) * (ν (u, x)).weights z * α x z) := by
    have hle : ∑ z : Ω, dualInnerMin ℓ α μ x u * (ν (u, x)).weights z ≤
        ∑ z : Ω, (ℓ x z * (marginalU μ).weights u - μ.weights (x, u) * α x z) *
          (ν (u, x)).weights z :=
      Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right
        (Finset.inf'_le _ (Finset.mem_univ z)) ((ν (u, x)).weights_nonneg z)
    have hsum1 : ∑ z : Ω, dualInnerMin ℓ α μ x u * (ν (u, x)).weights z =
        dualInnerMin ℓ α μ x u := by
      rw [← Finset.mul_sum, (ν (u, x)).total_of_fintype, mul_one]
    simp only [hsum1, sub_mul, Finset.sum_sub_distrib] at hle
    refine hle.trans_eq ?_
    congr 1 <;> refine Finset.sum_congr rfl fun z _ ↦ by ring
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦
    Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ hterm x u
  simp only [Finset.sum_sub_distrib] at hsum
  have h1 : ∑ x : Ω, ∑ u : Γ, ∑ z : Ω,
      ℓ x z * ((marginalU μ).weights u * (ν (u, x)).weights z) =
      evalLinear ℓ (intDist μ ν) := by
    rw [evalLinear_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [intDist_apply, Finset.mul_sum]
  have h2 : ∑ x : Ω, ∑ u : Γ, ∑ z : Ω,
      μ.weights (x, u) * (ν (u, x)).weights z * α x z =
      ∑ x : Ω, ∑ z : Ω, π.weights (x, z) * α x z := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hobs : ∑ u : Γ, μ.weights (x, u) * (ν (u, x)).weights z = π.weights (x, z) := by
      have hz := congrArg (fun q : JointDist Ω Ω ↦ q.weights (x, z)) hcomp
      simpa [obsDist_apply] using hz
    rw [← Finset.sum_mul, hobs, mul_comm]
  linarith

end WeakDuality

section MutualInfoBounds

/-- The minimum observational marginal probability `\min_{x \in \Omega} \pi(X = x)`. -/
@[expose] noncomputable def minMarginalX {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (π : JointDist Ω Ω) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun x : Ω ↦ (marginalX π).weights x

lemma minMarginalX_def {Ω : Type*} [Fintype Ω] [Nonempty Ω] (π : JointDist Ω Ω) :
    minMarginalX π =
      Finset.univ.inf' Finset.univ_nonempty fun x : Ω ↦ (marginalX π).weights x :=
  rfl

private lemma minMarginalX_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (π : JointDist Ω Ω) (x : Ω) :
    minMarginalX π ≤ (marginalX π).weights x :=
  Finset.inf'_le _ (Finset.mem_univ x)

private lemma minMarginalX_pos {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {π : JointDist Ω Ω} (hπ : ∀ x : Ω, 0 < (marginalX π).weights x) :
    0 < minMarginalX π :=
  (Finset.lt_inf'_iff _).2 fun x _ ↦ hπ x

/-- **Theorem `\ref{thm:mutual_info}` (`causal2.tex`, Sections 2.3 and 5.1)**: for any
causal model `(\mu, \nu) \in M_\pi` with strictly positive marginal `\pi(X = x) > 0`, the
`\ell_1` distance between `\zeta = \phi_{\mathrm{int}}(\mu, \nu)` and `\eta` satisfies
`\|\zeta - \eta\|_1 \le (\min_x \pi(X = x))^{-1} \delta(\mu)`. -/
theorem l1DistCond_le_inv_min_mul_corrDist {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [Nonempty Ω]
    {π : JointDist Ω Ω} {μ : JointDist Ω Γ} {ν : CondDist Ω (Γ × Ω)}
    (hcomp : (μ, ν) ∈ compatibleModels π)
    (hπ : ∀ x : Ω, 0 < (marginalX π).weights x) :
    l1DistCond (intDist μ ν) (obsCondDist π) ≤ (minMarginalX π)⁻¹ * corrDist μ := by
  classical
  let ζ := intDist μ ν
  let η := obsCondDist π
  let ℓ : Ω → Ω → ℝ := fun x z ↦ if 0 ≤ (ζ x).weights z - (η x).weights z then (-1 : ℝ) else 1
  let α : Ω → Ω → ℝ := fun x z ↦ ℓ x z / (marginalX π).weights x
  have hℓ_abs (x z : Ω) : |ℓ x z| = 1 := by dsimp [ℓ]; split_ifs <;> norm_num
  have hℓ_diff : evalLinear ℓ ζ - evalLinear ℓ η = -l1DistCond ζ η := by
    rw [evalLinear_def, evalLinear_def, l1DistCond_def, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp [ℓ]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hobs_sum : ∑ x : Ω, ∑ z : Ω, π.weights (x, z) * α x z = evalLinear ℓ η := by
    rw [evalLinear_def]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp [α, η]
    rw [obsCondDist_apply_of_pos (hπ x) z]
    ring
  have hmin_pos : 0 < minMarginalX π := minMarginalX_pos hπ
  have hdual_term (x : Ω) (u : Γ) :
      -((minMarginalX π)⁻¹ *
        |μ.weights (x, u) - (marginalX μ).weights x * (marginalU μ).weights u|) ≤
        dualInnerMin ℓ α μ x u := by
    refine Finset.le_inf' _ _ fun z _ ↦ ?_
    have hmx : (marginalX μ).weights x = (marginalX π).weights x :=
      marginalX_eq_of_mem_compatibleModels hcomp x
    have hπx_ne : (marginalX π).weights x ≠ 0 := ne_of_gt (hπ x)
    set d := μ.weights (x, u) - (marginalX μ).weights x * (marginalU μ).weights u
    have hid : ℓ x z * (marginalU μ).weights u - μ.weights (x, u) * α x z =
        -(ℓ x z * d / (marginalX π).weights x) := by
      dsimp [α, d]; rw [hmx]; field_simp [hπx_ne]; ring
    rw [hid, neg_le_neg_iff]
    have habs : ℓ x z * d ≤ |d| := by
      calc
        ℓ x z * d ≤ |ℓ x z * d| := le_abs_self _
        _ = |ℓ x z| * |d| := abs_mul _ _
        _ = |d| := by rw [hℓ_abs, one_mul]
    have hinv : ((marginalX π).weights x)⁻¹ ≤ (minMarginalX π)⁻¹ :=
      inv_anti₀ hmin_pos (minMarginalX_le π x)
    calc
      ℓ x z * d / (marginalX π).weights x
        = ((marginalX π).weights x)⁻¹ * (ℓ x z * d) := by ring
      _ ≤ ((marginalX π).weights x)⁻¹ * |d| :=
          mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr (le_of_lt (hπ x)))
      _ ≤ (minMarginalX π)⁻¹ * |d| :=
          mul_le_mul_of_nonneg_right hinv (abs_nonneg d)
  have hweak := weak_duality_bound hcomp ℓ α
  rw [hobs_sum] at hweak
  have hsum_dual : -((minMarginalX π)⁻¹ * corrDist μ) ≤
      ∑ x : Ω, ∑ u : Γ, dualInnerMin ℓ α μ x u := by
    rw [corrDist_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun u _ ↦ hdual_term x u
  linarith

/-- The finite probability measure on `\Omega \times \Gamma` induced by a joint distribution
`\mu \in \mathcal{J}(\Omega, \Gamma)`. -/
@[expose] noncomputable def jointMeasure {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μ : JointDist Ω Γ) : MeasureTheory.Measure (Ω × Γ) := by
  classical
  exact ∑ p : Ω × Γ, ENNReal.ofReal (μ.weights p) • MeasureTheory.Measure.dirac p

lemma jointMeasure_def {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [MeasurableSpace Ω] [MeasurableSpace Γ] (μ : JointDist Ω Γ) :
    jointMeasure μ =
      ∑ p : Ω × Γ, ENNReal.ofReal (μ.weights p) • MeasureTheory.Measure.dirac p :=
  rfl

private lemma jointMeasure_apply {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μ : JointDist Ω Γ) (s : Set (Ω × Γ)) :
    (jointMeasure μ) s =
      ∑ p : Ω × Γ, ENNReal.ofReal (μ.weights p) * (MeasureTheory.Measure.dirac p) s := by
  classical
  rw [jointMeasure_def]
  induction (Finset.univ : Finset (Ω × Γ)) using Finset.induction_on with
  | empty => simp
  | @insert p t hp ih =>
    rw [Finset.sum_insert hp, Finset.sum_insert hp]
    simp [ih]

instance instIsProbabilityMeasureJointMeasure {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [MeasurableSpace Ω] [MeasurableSpace Γ] (μ : JointDist Ω Γ) :
    MeasureTheory.IsProbabilityMeasure (jointMeasure μ) where
  measure_univ := by
    rw [jointMeasure_apply]
    simp only [MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ μ.weights_nonneg p), μ.total_of_fintype,
      ENNReal.ofReal_one]

private lemma jointMeasure_singleton {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (μ : JointDist Ω Γ) (p : Ω × Γ) :
    (jointMeasure μ) {p} = ENNReal.ofReal (μ.weights p) := by
  classical
  rw [jointMeasure_apply]
  simp only [MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton p),
    Set.indicator_singleton, Pi.one_apply]
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
  · simp
  · intro q _ hq
    simp [Ne.symm hq]

private lemma jointMeasure_real_singleton {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (μ : JointDist Ω Γ) (p : Ω × Γ) :
    (jointMeasure μ).real {p} = μ.weights p := by
  rw [MeasureTheory.Measure.real, jointMeasure_singleton,
    ENNReal.toReal_ofReal (μ.weights_nonneg p)]

private lemma jointMeasure_fst_singleton {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [MeasurableSpace Γ]
    (μ : JointDist Ω Γ) (x : Ω) :
    (jointMeasure μ).fst {x} = ENNReal.ofReal ((marginalX μ).weights x) := by
  classical
  rw [MeasureTheory.Measure.fst_apply (measurableSet_singleton x), jointMeasure_apply]
  have hm : MeasurableSet (Prod.fst ⁻¹' ({x} : Set Ω) : Set (Ω × Γ)) :=
    measurableSet_preimage measurable_fst (measurableSet_singleton x)
  simp only [MeasureTheory.Measure.dirac_apply' _ hm, Set.indicator_apply, Set.mem_preimage,
    Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero]
  have hif : ∀ p : Ω × Γ,
      (if p.1 = x then ENNReal.ofReal (μ.weights p) else 0) =
        ENNReal.ofReal (if p.1 = x then μ.weights p else 0) := fun p ↦ by split_ifs <;> simp
  simp_rw [hif]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ by split_ifs <;> simp [μ.weights_nonneg p]),
    marginalX_apply, Fintype.sum_prod_type]
  congr 1
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
  · simp
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun u _ ↦ by simp [hx']

private lemma jointMeasure_snd_singleton {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (μ : JointDist Ω Γ) (u : Γ) :
    (jointMeasure μ).snd {u} = ENNReal.ofReal ((marginalU μ).weights u) := by
  classical
  rw [MeasureTheory.Measure.snd_apply (measurableSet_singleton u), jointMeasure_apply]
  have hm : MeasurableSet (Prod.snd ⁻¹' ({u} : Set Γ) : Set (Ω × Γ)) :=
    measurableSet_preimage measurable_snd (measurableSet_singleton u)
  simp only [MeasureTheory.Measure.dirac_apply' _ hm, Set.indicator_apply, Set.mem_preimage,
    Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero]
  have hif : ∀ p : Ω × Γ,
      (if p.2 = u then ENNReal.ofReal (μ.weights p) else 0) =
        ENNReal.ofReal (if p.2 = u then μ.weights p else 0) := fun p ↦ by split_ifs <;> simp
  simp_rw [hif]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ by split_ifs <;> simp [μ.weights_nonneg p]),
    marginalU_apply, Fintype.sum_prod_type_right]
  congr 1
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ u)]
  · simp
  · intro u' _ hu'
    exact Finset.sum_eq_zero fun x _ ↦ by simp [hu']

private lemma jointMeasure_prod_real_singleton {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (μ : JointDist Ω Γ) (x : Ω) (u : Γ) :
    ((jointMeasure μ).fst.prod (jointMeasure μ).snd).real {(x, u)} =
      (marginalX μ).weights x * (marginalU μ).weights u := by
  rw [MeasureTheory.Measure.real, ← Set.singleton_prod_singleton,
    MeasureTheory.Measure.prod_prod, jointMeasure_fst_singleton, jointMeasure_snd_singleton,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ((marginalX μ).weights_nonneg x),
    ENNReal.toReal_ofReal ((marginalU μ).weights_nonneg u)]

/-- The Shannon mutual information `I(X; U)` (in nats) of a joint distribution
`\mu \in \mathcal{J}(\Omega, \Gamma)`. -/
@[expose] noncomputable def jointMutualInfo {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [MeasurableSpace Ω] [MeasurableSpace Γ] (μ : JointDist Ω Γ) : ℝ :=
  (InformationTheory.mutualInfo (jointMeasure μ)).toReal

lemma jointMutualInfo_def {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [MeasurableSpace Ω] [MeasurableSpace Γ] (μ : JointDist Ω Γ) :
    jointMutualInfo μ = (InformationTheory.mutualInfo (jointMeasure μ)).toReal :=
  rfl

/-- **Pinsker bound on correlation distance**: for any finite joint distribution
`\mu \in \mathcal{J}(\Omega, \Gamma)`, `\delta(\mu) \le \sqrt{2 I(X; U)}`. -/
theorem corrDist_le_sqrt_two_mul_jointMutualInfo {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    (μ : JointDist Ω Γ) :
    corrDist μ ≤ Real.sqrt (2 * jointMutualInfo μ) := by
  let ρ := jointMeasure μ
  let σ := ρ.fst.prod ρ.snd
  have hfin : InformationTheory.klDiv ρ σ ≠ ⊤ := by
    rw [← InformationTheory.mutualInfo_def]
    exact InformationTheory.mutualInfo_ne_top_of_fintype ρ
  have hpinsker := InformationTheory.probTvDist_le_sqrt_half_klDiv hfin
  rw [InformationTheory.probTvDist_eq_half_sum_abs, Fintype.sum_prod_type,
    ← InformationTheory.mutualInfo_def] at hpinsker
  have hsum_eq : ∑ x : Ω, ∑ u : Γ,
      |ρ.real {(x, u)} - σ.real {(x, u)}| =
      ∑ x : Ω, ∑ u : Γ,
        |μ.weights (x, u) - (marginalX μ).weights x * (marginalU μ).weights u| := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [jointMeasure_real_singleton, jointMeasure_prod_real_singleton]
  rw [hsum_eq] at hpinsker
  have h2 : corrDist μ = 2 * ((1 / 2 : ℝ) * corrDist μ) := by ring
  rw [h2, corrDist_def]
  calc
    2 * ((1 / 2 : ℝ) * corrDist μ)
      ≤ 2 * Real.sqrt (jointMutualInfo μ / 2) := mul_le_mul_of_nonneg_left hpinsker (by norm_num)
    _ = Real.sqrt (2 ^ 2) * Real.sqrt (jointMutualInfo μ / 2) := by
          rw [Real.sqrt_sq (by norm_num)]
    _ = Real.sqrt (2 ^ 2 * (jointMutualInfo μ / 2)) := (Real.sqrt_mul (by norm_num) _).symm
    _ = Real.sqrt (2 * jointMutualInfo μ) := by congr 1; ring

/-- **Mutual information bound (`causal2.tex`, Section 2.3, sharp Pinsker constant)**: for any
`(\mu, \nu) \in M_\pi` with `\pi(X = x) > 0`,
`\|\zeta - \eta\|_1 \le (\min_x \pi(X = x))^{-1} \sqrt{2 I(X; U)}`. -/
theorem l1DistCond_le_inv_min_mul_sqrt_two_mul_jointMutualInfo
    {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    {π : JointDist Ω Ω} {μ : JointDist Ω Γ} {ν : CondDist Ω (Γ × Ω)}
    (hcomp : (μ, ν) ∈ compatibleModels π)
    (hπ : ∀ x : Ω, 0 < (marginalX π).weights x) :
    l1DistCond (intDist μ ν) (obsCondDist π) ≤
      (minMarginalX π)⁻¹ * Real.sqrt (2 * jointMutualInfo μ) := by
  have hinv_nonneg : 0 ≤ (minMarginalX π)⁻¹ :=
    inv_nonneg.mpr (le_of_lt (minMarginalX_pos hπ))
  exact (l1DistCond_le_inv_min_mul_corrDist hcomp hπ).trans
    (mul_le_mul_of_nonneg_left (corrDist_le_sqrt_two_mul_jointMutualInfo μ) hinv_nonneg)

end MutualInfoBounds

section DiagonalBounds

/-- **Lemma `\ref{lmma:amhm}` (`causal2.tex`, Section 6)**: for positive real numbers
`(a_i)_{i \in s}`, `|s|^2 / \sum_{i \in s} a_i \le \sum_{i \in s} a_i^{-1}`. -/
theorem sq_card_div_sum_le_sum_inv {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) :
    ((s.card : ℝ) ^ 2) / (∑ i ∈ s, a i) ≤ ∑ i ∈ s, (a i)⁻¹ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hsum_pos : 0 < ∑ i ∈ s, a i := Finset.sum_pos ha hs
    rw [div_le_iff₀ hsum_pos]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i ↦ Real.sqrt (a i)) (fun i ↦ (Real.sqrt (a i))⁻¹)
    have hlhs : ∑ i ∈ s, Real.sqrt (a i) * (Real.sqrt (a i))⁻¹ = (s.card : ℝ) := by
      have h1 : ∀ i ∈ s, Real.sqrt (a i) * (Real.sqrt (a i))⁻¹ = 1 := fun i hi ↦
        mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (ha i hi)))
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hrhs1 : ∑ i ∈ s, Real.sqrt (a i) ^ 2 = ∑ i ∈ s, a i :=
      Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (le_of_lt (ha i hi))
    have hrhs2 : ∑ i ∈ s, ((Real.sqrt (a i))⁻¹) ^ 2 = ∑ i ∈ s, (a i)⁻¹ :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [inv_pow, Real.sq_sqrt (le_of_lt (ha i hi))]
    rw [hlhs, hrhs1, hrhs2, mul_comm] at hcs
    exact hcs

private lemma evalLinear_diag_nonneg {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {ℓ : Ω → ℝ} (hℓ : IsDiagonalFunctional ℓ) (ζ : CondDist Ω Ω) :
    0 ≤ evalLinear (fun x' z ↦ if z = x' then ℓ x' else 0) ζ := by
  rw [evalLinear_def]
  refine Finset.sum_nonneg fun x' _ ↦ Finset.sum_nonneg fun z _ ↦ ?_
  split_ifs
  · exact mul_nonneg (hℓ x') ((ζ x').weights_nonneg z)
  · simp

/-- **Theorem `\ref{thm:diagonal_bound}` (`causal2.tex`, Sections 2.2 and 6)**: for any diagonal
functional `L(\zeta) = \sum_{x \in \Omega} \ell_x \zeta(x)(x)` with nonempty support
`\mathrm{supp}(L)`, any observed distribution `\pi`, any latent bound `|\Gamma| \le k`, and any
`\zeta \in I_\pi`, there exists `x \in \mathrm{supp}(L)` such that
`L(\zeta) \ge \frac{|\mathrm{supp}(L)|^2}{k} \ell_x \pi(X = x, Z = x)`. -/
theorem exists_mem_diagSupp_bound_le_evalLinear {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [DecidableEq Ω] {ℓ : Ω → ℝ} (hℓ : IsDiagonalFunctional ℓ)
    (hsupp : (diagSupp ℓ).Nonempty) {π : JointDist Ω Ω} {k : ℕ}
    (hk : Fintype.card Γ ≤ k) {ζ : CondDist Ω Ω} (hζ : ζ ∈ interventionalSet Γ π) :
    ∃ x ∈ diagSupp ℓ,
      (((diagSupp ℓ).card : ℝ) ^ 2 / (k : ℝ)) * ℓ x * π.weights (x, x) ≤
        evalLinear (fun x' z ↦ if z = x' then ℓ x' else 0) ζ := by
  classical
  rcases mem_interventionalSet_iff.mp hζ with ⟨μ, ν, hcomp, rfl⟩
  let L : Ω → Ω → ℝ := fun x' z ↦ if z = x' then ℓ x' else 0
  have hnonempty_Ω : Nonempty Ω := ⟨hsupp.choose⟩
  by_cases hzero : ∃ x ∈ diagSupp ℓ, π.weights (x, x) = 0
  · rcases hzero with ⟨x, hx, hπ0⟩
    refine ⟨x, hx, ?_⟩
    rw [hπ0, mul_zero]
    exact evalLinear_diag_nonneg hℓ (intDist μ ν)
  · push Not at hzero
    have hπ_pos (x : Ω) (hx : x ∈ diagSupp ℓ) : 0 < π.weights (x, x) :=
      lt_of_le_of_ne (π.weights_nonneg (x, x)) (Ne.symm (hzero x hx))
    let S : Ω → Finset Γ := fun x ↦ Finset.univ.filter fun u : Γ ↦ 0 < μ.weights (x, u)
    have hS_nonempty (x : Ω) (hx : x ∈ diagSupp ℓ) : (S x).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hμ0 (u : Γ) : μ.weights (x, u) = 0 := by
        have hnot : ¬ (0 < μ.weights (x, u)) := fun hpos ↦ by
          have hmem : u ∈ S x := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpos⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty u hmem
        exact le_antisymm (le_of_not_gt hnot) (μ.weights_nonneg (x, u))
      have hπxx : π.weights (x, x) = 0 := by
        have hz := congrArg (fun q : JointDist Ω Ω ↦ q.weights (x, x)) hcomp
        simp only [obsDist_apply, hμ0, zero_mul, Finset.sum_const_zero] at hz
        exact hz.symm
      exact hzero x hx hπxx
    let r : Ω → Γ → ℝ := fun x u ↦ (marginalU μ).weights u / μ.weights (x, u)
    have hg_ex : ∀ y : {x // x ∈ diagSupp ℓ},
        ∃ u ∈ S y.1, ∀ u' ∈ S y.1, r y.1 u ≤ r y.1 u' := fun y ↦
      Finset.exists_min_image (S y.1) (r y.1) (hS_nonempty y.1 y.2)
    choose g hg_mem hg_min using hg_ex
    have hg_pos (y : {x // x ∈ diagSupp ℓ}) : 0 < μ.weights (y.1, g y) :=
      (Finset.mem_filter.mp (hg_mem y)).2
    have hmargU_pos (u : Γ) (x : Ω) (hx : 0 < μ.weights (x, u)) :
        0 < (marginalU μ).weights u := by
      rw [marginalU_apply]
      exact lt_of_lt_of_le hx
        (Finset.single_le_sum (fun x' _ ↦ μ.weights_nonneg (x', u)) (Finset.mem_univ x))
    let α : Ω → Ω → ℝ := fun x z ↦
      if h : x ∈ diagSupp ℓ ∧ z = x then
        ℓ x * (marginalU μ).weights (g ⟨x, h.1⟩) / μ.weights (x, g ⟨x, h.1⟩)
      else 0
    have hdual_nonneg (x : Ω) (u : Γ) : 0 ≤ dualInnerMin L α μ x u := by
      refine Finset.le_inf' _ _ fun z _ ↦ ?_
      by_cases hzx : z = x
      · subst hzx
        by_cases hx : z ∈ diagSupp ℓ
        · have hα : α z z =
              ℓ z * (marginalU μ).weights (g ⟨z, hx⟩) / μ.weights (z, g ⟨z, hx⟩) := by
            simp [α, hx]
          have hL : L z z = ℓ z := by simp [L]
          rw [hL, hα, sub_nonneg]
          rcases eq_or_lt_of_le (μ.weights_nonneg (z, u)) with hμ0 | hμpos
          · rw [← hμ0, zero_mul]
            exact mul_nonneg (hℓ z) ((marginalU μ).weights_nonneg u)
          · have huS : u ∈ S z := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hμpos⟩
            have hle := hg_min ⟨z, hx⟩ u huS
            dsimp [r] at hle
            have hmul := mul_le_mul_of_nonneg_left
              ((div_le_div_iff₀ (hg_pos ⟨z, hx⟩) hμpos).mp hle) (hℓ z)
            dsimp only at hmul
            have hmul' :
                μ.weights (z, u) * (ℓ z * (marginalU μ).weights (g ⟨z, hx⟩)) ≤
                  ℓ z * (marginalU μ).weights u * μ.weights (z, g ⟨z, hx⟩) := by
              linarith [show μ.weights (z, u) * (ℓ z * (marginalU μ).weights (g ⟨z, hx⟩)) =
                ℓ z * ((marginalU μ).weights (g ⟨z, hx⟩) * μ.weights (z, u)) by ring,
                show ℓ z * (marginalU μ).weights u * μ.weights (z, g ⟨z, hx⟩) =
                ℓ z * ((marginalU μ).weights u * μ.weights (z, g ⟨z, hx⟩)) by ring]
            calc
              μ.weights (z, u) *
                  (ℓ z * (marginalU μ).weights (g ⟨z, hx⟩) / μ.weights (z, g ⟨z, hx⟩))
                = μ.weights (z, u) * (ℓ z * (marginalU μ).weights (g ⟨z, hx⟩)) /
                    μ.weights (z, g ⟨z, hx⟩) := by ring
              _ ≤ ℓ z * (marginalU μ).weights u := (div_le_iff₀ (hg_pos ⟨z, hx⟩)).mpr hmul'
        · have hα : α z z = 0 := by simp [α, hx]
          have hℓ0 : ℓ z = 0 :=
            le_antisymm (le_of_not_gt (mt mem_diagSupp_iff.mpr hx)) (hℓ z)
          simp [L, hα, hℓ0]
      · simp [L, α, hzx]
    have hweak := weak_duality_bound hcomp L α
    have hsum_dual_nonneg : 0 ≤ ∑ x : Ω, ∑ u : Γ, dualInnerMin L α μ x u :=
      Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun u _ ↦ hdual_nonneg x u
    have hobj_eq : ∑ x : Ω, ∑ z : Ω, π.weights (x, z) * α x z =
        ∑ y : {x // x ∈ diagSupp ℓ},
          (ℓ y.1 * π.weights (y.1, y.1)) *
            ((marginalU μ).weights (g y) / μ.weights (y.1, g y)) := by
      have h1 : ∑ x : Ω, ∑ z : Ω, π.weights (x, z) * α x z =
          ∑ x ∈ diagSupp ℓ, π.weights (x, x) * α x x := by
        rw [← Finset.sum_subset (Finset.subset_univ (diagSupp ℓ))]
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
          intro z _ hzx
          have hα0 : α x z = 0 := by simp [α, hzx]
          rw [hα0, mul_zero]
        · intro x _ hx
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          have hα0 : α x z = 0 := by simp [α, hx]
          rw [hα0, mul_zero]
      rw [h1, ← Finset.sum_attach (diagSupp ℓ), Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hα : α y.1 y.1 =
          ℓ y.1 * (marginalU μ).weights (g y) / μ.weights (y.1, g y) := by
        simp [α, y.2]
      rw [hα]
      ring
    let D := Finset.univ (α := {x // x ∈ diagSupp ℓ})
    have hD_nonempty : D.Nonempty := Finset.attach_nonempty_iff.mpr hsupp
    let w : {x // x ∈ diagSupp ℓ} → ℝ := fun y ↦ ℓ y.1 * π.weights (y.1, y.1)
    rcases Finset.exists_min_image D w hD_nonempty with ⟨y₀, _, hy₀_min⟩
    have hw_pos (y : {x // x ∈ diagSupp ℓ}) : 0 < w y :=
      mul_pos (mem_diagSupp_iff.mp y.2) (hπ_pos y.1 y.2)
    let fiber : Γ → Finset {x // x ∈ diagSupp ℓ} := fun u ↦ D.filter fun y ↦ g y = u
    have hfib_sum :
        w y₀ * ∑ u : Γ, (marginalU μ).weights u *
          ∑ y ∈ fiber u, (μ.weights (y.1, u))⁻¹ ≤
          ∑ y ∈ D, w y * ((marginalU μ).weights (g y) / μ.weights (y.1, g y)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      have hgu : g y = u := (Finset.mem_filter.mp hy).2
      rw [← hgu]
      have hnonneg : 0 ≤ (marginalU μ).weights (g y) / μ.weights (y.1, g y) :=
        div_nonneg ((marginalU μ).weights_nonneg _) (le_of_lt (hg_pos y))
      calc
        w y₀ * (marginalU μ).weights (g y) * (μ.weights (y.1, g y))⁻¹
          = w y₀ * ((marginalU μ).weights (g y) / μ.weights (y.1, g y)) := by ring
        _ ≤ w y * ((marginalU μ).weights (g y) / μ.weights (y.1, g y)) :=
          mul_le_mul_of_nonneg_right (hy₀_min y (Finset.mem_univ y)) hnonneg
    have hfib_bound (u : Γ) :
        ((fiber u).card : ℝ) ^ 2 ≤
          (marginalU μ).weights u * ∑ y ∈ fiber u, (μ.weights (y.1, u))⁻¹ := by
      rcases (fiber u).eq_empty_or_nonempty with hempty | hne
      · simp [hempty]
      · have hpos_y : ∀ y ∈ fiber u, 0 < μ.weights (y.1, u) := fun y hy ↦ by
          have hgu : g y = u := (Finset.mem_filter.mp hy).2
          rw [← hgu]; exact hg_pos y
        have hamhm := sq_card_div_sum_le_sum_inv (fiber u)
          (fun y ↦ μ.weights (y.1, u)) hpos_y
        have hsum_pos : 0 < ∑ y ∈ fiber u, μ.weights (y.1, u) :=
          Finset.sum_pos hpos_y hne
        have hsum_le_marg : ∑ y ∈ fiber u, μ.weights (y.1, u) ≤
            (marginalU μ).weights u := by
          rw [marginalU_apply]
          have hinj : Set.InjOn (fun y : {x // x ∈ diagSupp ℓ} ↦ y.1) (fiber u) :=
            fun _ _ _ _ h ↦ Subtype.ext h
          rw [← Finset.sum_image (f := fun x : Ω ↦ μ.weights (x, u))
            (g := fun y : {x // x ∈ diagSupp ℓ} ↦ y.1) hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun x _ _ ↦ μ.weights_nonneg (x, u)
        rcases hne with ⟨y₁, hy₁⟩
        have hmu_pos : 0 < (marginalU μ).weights u := hmargU_pos u y₁.1 (hpos_y y₁ hy₁)
        calc
          ((fiber u).card : ℝ) ^ 2
            = ((fiber u).card : ℝ) ^ 2 / (∑ y ∈ fiber u, μ.weights (y.1, u)) *
                (∑ y ∈ fiber u, μ.weights (y.1, u)) :=
              (div_mul_cancel₀ _ (ne_of_gt hsum_pos)).symm
          _ ≤ (∑ y ∈ fiber u, (μ.weights (y.1, u))⁻¹) * (marginalU μ).weights u :=
              mul_le_mul hamhm hsum_le_marg (le_of_lt hsum_pos)
                (Finset.sum_nonneg fun y hy ↦ inv_nonneg.mpr (le_of_lt (hpos_y y hy)))
          _ = (marginalU μ).weights u * ∑ y ∈ fiber u, (μ.weights (y.1, u))⁻¹ := mul_comm _ _
    have hcard_sum : ∑ u : Γ, ((fiber u).card : ℝ) = ((diagSupp ℓ).card : ℝ) := by
      have hnat : ∑ u : Γ, (fiber u).card = (diagSupp ℓ).card := by
        have hfib_eq : ∑ u : Γ, (fiber u).card = D.card := by
          rw [Finset.card_eq_sum_ones,
            ← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ)
              (fun _ _ ↦ Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.card_eq_sum_ones]
        rw [hfib_eq]; simp [D]
      exact_mod_cast hnat
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Γ)
      (fun _ : Γ ↦ (1 : ℝ)) (fun u : Γ ↦ ((fiber u).card : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, hcard_sum] at hcs
    have hk_le : (Fintype.card Γ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hnonempty_Γ : Nonempty Γ := ⟨g ⟨hsupp.choose, hsupp.choose_spec⟩⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast lt_of_lt_of_le Fintype.card_pos hk
    have hcs_k : ((diagSupp ℓ).card : ℝ) ^ 2 / (k : ℝ) ≤
        ∑ u : Γ, ((fiber u).card : ℝ) ^ 2 := by
      rw [div_le_iff₀ hk_pos, mul_comm]
      exact hcs.trans (mul_le_mul_of_nonneg_right hk_le
        (Finset.sum_nonneg fun u _ ↦ sq_nonneg _))
    refine ⟨y₀.1, y₀.2, ?_⟩
    have hmain : (((diagSupp ℓ).card : ℝ) ^ 2 / (k : ℝ)) * w y₀ ≤
        evalLinear L (intDist μ ν) := by
      calc
        (((diagSupp ℓ).card : ℝ) ^ 2 / (k : ℝ)) * w y₀
          = w y₀ * (((diagSupp ℓ).card : ℝ) ^ 2 / (k : ℝ)) := mul_comm _ _
        _ ≤ w y₀ * ∑ u : Γ, ((fiber u).card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hcs_k (le_of_lt (hw_pos y₀))
        _ ≤ w y₀ * ∑ u : Γ, (marginalU μ).weights u *
              ∑ y ∈ fiber u, (μ.weights (y.1, u))⁻¹ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hfib_bound u)
            (le_of_lt (hw_pos y₀))
        _ ≤ ∑ y ∈ D, w y * ((marginalU μ).weights (g y) / μ.weights (y.1, g y)) := hfib_sum
        _ = ∑ x : Ω, ∑ z : Ω, π.weights (x, z) * α x z := hobj_eq.symm
        _ ≤ evalLinear L (intDist μ ν) := by linarith
    dsimp [w] at hmain
    linarith [show (((diagSupp ℓ).card : ℝ) ^ 2 / (k : ℝ)) * ℓ y₀.1 * π.weights (y₀.1, y₀.1) =
      (((diagSupp ℓ).card : ℝ) ^ 2 / (k : ℝ)) * (ℓ y₀.1 * π.weights (y₀.1, y₀.1)) by ring]

/-- **Lemma `\ref{lem:eps_perf}` (`causal2.tex`, Section 2.2)**: if `X` and `Z` are
`\epsilon`-perfectly correlated (`\pi(X = x, Z = x) / \pi(X = x) \ge 1 - \epsilon` for all `x`)
and `\epsilon < 1 - \frac{|\Gamma|}{|\Omega|^2 \pi(X = x)}` for every `x \in \Omega`, then no
interventional distribution `\zeta \in I_\pi` is independent of `X`. -/
theorem not_isIndependentOfX_of_epsPerfect {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [Nonempty Ω]
    {π : JointDist Ω Ω} {ε : ℝ}
    (hπ : ∀ x : Ω, 0 < (marginalX π).weights x)
    (heps : ∀ x : Ω, 1 - ε ≤ π.weights (x, x) / (marginalX π).weights x)
    (hbound : ∀ x : Ω, ε < 1 - (Fintype.card Γ : ℝ) /
      (((Fintype.card Ω : ℝ) ^ 2) * (marginalX π).weights x))
    {ζ : CondDist Ω Ω} (hζ : ζ ∈ interventionalSet Γ π) :
    ¬ IsIndependentOfX ζ := by
  classical
  intro hind
  rcases mem_interventionalSet_iff.mp hζ with ⟨μ, ν, hcomp, _⟩
  have hnonempty_Γ : Nonempty Γ := by
    obtain ⟨x₀⟩ := ‹Nonempty Ω›
    have hpos : 0 < ∑ u : Γ, μ.weights (x₀, u) := by
      rw [← marginalX_apply, marginalX_eq_of_mem_compatibleModels hcomp x₀]
      exact hπ x₀
    rcases (Finset.sum_pos_iff_of_nonneg fun u _ ↦ μ.weights_nonneg (x₀, u)).mp hpos with
      ⟨u₀, _, _⟩
    exact ⟨u₀⟩
  let ℓ : Ω → ℝ := fun _ ↦ 1
  have hsupp_eq : diagSupp ℓ = Finset.univ := by ext x; simp [ℓ, mem_diagSupp_iff]
  rcases exists_mem_diagSupp_bound_le_evalLinear (fun _ ↦ zero_le_one)
    (by rw [hsupp_eq]; exact Finset.univ_nonempty) (le_refl (Fintype.card Γ)) hζ with
    ⟨x, _, hdiag⟩
  rw [hsupp_eq, Finset.card_univ] at hdiag
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have hΓ_pos : (0 : ℝ) < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hratio : (Fintype.card Γ : ℝ) /
      (((Fintype.card Ω : ℝ) ^ 2) * (marginalX π).weights x) <
      π.weights (x, x) / (marginalX π).weights x := by linarith [heps x, hbound x]
  have hπxx : (Fintype.card Γ : ℝ) / ((Fintype.card Ω : ℝ) ^ 2) < π.weights (x, x) := by
    have hmul := mul_lt_mul_of_pos_right hratio (hπ x)
    have hπx_ne : (marginalX π).weights x ≠ 0 := ne_of_gt (hπ x)
    field_simp [hπx_ne] at hmul
    rw [div_lt_iff₀ hΩ_pos, mul_comm]
    exact hmul
  have hone_lt : 1 < (((Fintype.card Ω : ℝ) ^ 2 / (Fintype.card Γ : ℝ)) *
      ℓ x * π.weights (x, x)) := by
    have hmul := mul_lt_mul_of_pos_left hπxx (div_pos hΩ_pos hΓ_pos)
    have hΩ_ne : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hΓ_ne : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    dsimp [ℓ]
    field_simp [hΩ_ne, hΓ_ne] at hmul ⊢
    exact hmul
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  have heval_one : evalLinear (fun x' z ↦ if z = x' then ℓ x' else 0) ζ = 1 := by
    rw [evalLinear_def]
    have hrow (x' : Ω) :
        ∑ z : Ω, (if z = x' then ℓ x' else 0) * (ζ x').weights z = (ζ x₀).weights x' := by
      rw [Finset.sum_eq_single_of_mem x' (Finset.mem_univ x')]
      · simp [ℓ, hind x' x₀ x']
      · intro z _ hzx; simp [hzx]
    simp_rw [hrow]
    exact (ζ x₀).total_of_fintype
  linarith

end DiagonalBounds

section Counterexamples

/-- **Erratum counterexample 1 (`causal2.tex`, Lemma `\ref{lmma:bound_feas}`, lines 655–657)**:
when `\mu_X \neq \pi_X`, the fixed-`\mu` slice `M_{\pi, \mu}` can be empty (`\pi` concentrated at
`(0, 0)` and `\mu` concentrated at `(1, 0)`). -/
theorem exists_infeasible_muSlice_without_marginal_match :
    ∃ (π : JointDist (Fin 2) (Fin 2)) (μ : JointDist (Fin 2) (Fin 1)),
      muSlice π μ = ∅ := by
  let π : JointDist (Fin 2) (Fin 2) := StdSimplex.single ((0 : Fin 2), (0 : Fin 2))
  let μ : JointDist (Fin 2) (Fin 1) := StdSimplex.single ((1 : Fin 2), (0 : Fin 1))
  refine ⟨π, μ, Set.eq_empty_of_forall_notMem fun ν hν ↦ ?_⟩
  have hmx := marginalX_eq_of_mem_compatibleModels hν (0 : Fin 2)
  simp only [marginalX_apply, Fin.sum_univ_two, Fin.sum_univ_one] at hmx
  have hμ0 : μ.weights ((0 : Fin 2), (0 : Fin 1)) = 0 := by simp [μ]
  have hπ00 : π.weights ((0 : Fin 2), (0 : Fin 2)) = 1 := by simp [π]
  have hπ01 : π.weights ((0 : Fin 2), (1 : Fin 2)) = 0 := by simp [π]
  linarith

/-- **Erratum counterexample 2 (`causal2.tex`, Section 2.3 and Section 5.1, Pinsker constant)**:
for `X = U \sim \mathrm{Unif}(\{0, 1\})` and `Z = U`, we have `I(X; U) = \log 2`,
`\min_x \pi(X = x) = 1/2`, and
`\|\zeta - \eta\|_1 = 2 > \sqrt{2 \log 2} = (\min_x \pi(X = x))^{-1} \sqrt{I(X; U) / 2}`,
refuting the `\sqrt{\frac{1}{2} I(X; U)}` factor in favor of `\sqrt{2 I(X; U)}`. -/
theorem exists_pinsker_half_factor_counterexample :
    ∃ (π : JointDist (Fin 2) (Fin 2)) (μ : JointDist (Fin 2) (Fin 2))
      (ν : CondDist (Fin 2) (Fin 2 × Fin 2)),
      (μ, ν) ∈ compatibleModels π ∧
      (∀ x : Fin 2, 0 < (marginalX π).weights x) ∧
      (minMarginalX π)⁻¹ * Real.sqrt ((1 / 2 : ℝ) * jointMutualInfo μ) <
        l1DistCond (intDist μ ν) (obsCondDist π) := by
  let μ : JointDist (Fin 2) (Fin 2) := witnessUniformDiagJoint
  let ν : CondDist (Fin 2) (Fin 2 × Fin 2) := fun p ↦ StdSimplex.single p.1
  let π : JointDist (Fin 2) (Fin 2) := obsDist μ ν
  have hμ_w (x u : Fin 2) : μ.weights (x, u) = if x = u then (1 / 2 : ℝ) else 0 :=
    mkSimplex_weights _ _ _ (x, u)
  have hν_w (u x z : Fin 2) : (ν (u, x)).weights z = if z = u then (1 : ℝ) else 0 := by
    fin_cases u <;> fin_cases z <;> simp [ν, StdSimplex.weights_single]
  have hπ_w (x z : Fin 2) : π.weights (x, z) = if x = z then (1 / 2 : ℝ) else 0 := by
    simp only [π, obsDist_apply, Fin.sum_univ_two, hμ_w, hν_w]
    fin_cases x <;> fin_cases z <;> norm_num
  have hmargX_π (x : Fin 2) : (marginalX π).weights x = 1 / 2 := by
    simp only [marginalX_apply, Fin.sum_univ_two, hπ_w]
    fin_cases x <;> norm_num
  have hmargU_μ (u : Fin 2) : (marginalU μ).weights u = 1 / 2 := by
    simp only [marginalU_apply, Fin.sum_univ_two, hμ_w]
    fin_cases u <;> norm_num
  have hmin : minMarginalX π = 1 / 2 := by simp [minMarginalX_def, hmargX_π]
  have hint_w (x z : Fin 2) : (intDist μ ν x).weights z = 1 / 2 := by
    simp only [intDist_apply, Fin.sum_univ_two, hmargU_μ, hν_w]
    fin_cases x <;> fin_cases z <;> norm_num
  have hobs_w (x z : Fin 2) : (obsCondDist π x).weights z = if x = z then 1 else 0 := by
    rw [obsCondDist_apply_of_pos (by rw [hmargX_π]; norm_num) z, hπ_w, hmargX_π]
    fin_cases x <;> fin_cases z <;> norm_num
  have hl1 : l1DistCond (intDist μ ν) (obsCondDist π) = 2 := by
    simp only [l1DistCond_def, Fin.sum_univ_two, hint_w, hobs_w]
    norm_num
  have hmi : jointMutualInfo μ = Real.log 2 := by
    let ρ := jointMeasure μ
    let σ := ρ.fst.prod ρ.snd
    have hσ_ne (p : Fin 2 × Fin 2) : σ {p} ≠ 0 := by
      rcases p with ⟨x, u⟩
      rw [← Set.singleton_prod_singleton, MeasureTheory.Measure.prod_prod,
        jointMeasure_fst_singleton, jointMeasure_snd_singleton]
      have hx : (marginalX μ).weights x = 1 / 2 := by
        simp only [marginalX_apply, Fin.sum_univ_two, hμ_w]
        fin_cases x <;> norm_num
      rw [hx, hmargU_μ]
      simp
    have hkl := TauCeti.klDiv_eq_ofReal_sum_log_singleton (μ := ρ) (ν := σ) hσ_ne
    have hsum_log : ∑ p : Fin 2 × Fin 2, ρ.real {p} * Real.log (ρ.real {p} / σ.real {p}) =
        Real.log 2 := by
      dsimp [ρ, σ]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two,
        jointMeasure_real_singleton, jointMeasure_prod_real_singleton, hμ_w, hmargU_μ]
      have hx0 : (marginalX μ).weights 0 = 1 / 2 := by simp [marginalX_apply, hμ_w]
      have hx1 : (marginalX μ).weights 1 = 1 / 2 := by simp [marginalX_apply, hμ_w]
      rw [hx0, hx1]
      norm_num
      linarith [show (1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log 2 = Real.log 2 by ring]
    have hρ_univ : ρ.real Set.univ = 1 := by simp [MeasureTheory.Measure.real]
    have hσ_univ : σ.real Set.univ = 1 := by simp [MeasureTheory.Measure.real]
    rw [jointMutualInfo_def, InformationTheory.mutualInfo_def]
    change (InformationTheory.klDiv ρ σ).toReal = Real.log 2
    rw [hkl, hsum_log, hρ_univ, hσ_univ, add_sub_cancel_right,
      ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  refine ⟨π, μ, ν, rfl, fun x ↦ by rw [hmargX_π]; norm_num, ?_⟩
  rw [hmin, hmi, hl1]
  have hlt : Real.log 2 < 2 - 1 := Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
  have hlog2 : (1 / 2 : ℝ) * Real.log 2 < 1 := by linarith
  have hsqrt : Real.sqrt ((1 / 2 : ℝ) * Real.log 2) < 1 := by
    calc
      Real.sqrt ((1 / 2 : ℝ) * Real.log 2) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt (by positivity) hlog2
      _ = 1 := Real.sqrt_one
  linarith

end Counterexamples

end Papers.arxiv_2103_02834
