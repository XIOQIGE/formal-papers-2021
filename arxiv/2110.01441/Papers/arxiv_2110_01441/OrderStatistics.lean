/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Negro, "Sample distribution theory
   using Coarea Formula", arXiv:2110.01441v1, https://arxiv.org/abs/2110.01441v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01441.SampleDistribution
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.CDF
import TauCeti.Probability.Distributions.OrderStatistic.Independent
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Order Statistics via the Area and Coarea Formulas

Formalization of Section 6.2 (`\subsection{Order Statistics}`, lines 837–923) of Luigi Negro,
*"Sample distribution theory using Coarea Formula"* (`arXiv:2110.01441`):

1. **Order-statistic maps & Lemma 6.5 (`mJacobian_subOrderStatVec_ae_one`)**: `orderStatVec` and
   `subOrderStatVec I` (`I : Fin n ↪o Fin k`) are `1`-Lipschitz (`lipschitzWith_orderStatVec`,
   `lipschitzWith_subOrderStatVec`) and agree on each open strict-order chamber `orderChamber σ`
   with a linear coordinate projection whose adjoint has orthonormal columns, yielding
   `mJacobian n (subOrderStatVec I) x = 1` outside a Lebesgue-null hyperplane union.
2. **Proposition 6.6(i) (`distribution_orderStatVec_iid`)**: `(X_{(0)}, ..., X_{(k-1)})` for an
   i.i.d. sample with density `f` has joint density `jointOrderStatDensity k f`.
3. **Proposition 6.6(ii) (`distribution_singleOrderStatistic_iid`)**: `X_{(i)}` (`i : Fin k`) has
   marginal density `singleOrderStatDensity k i f`.
4. **Proposition 6.6(iii) (`distribution_bivariateOrderStatistic_iid`)**: for `i < j`,
   `(X_{(i)}, X_{(j)})` has bivariate density `bivariateOrderStatDensity k i j f`.
5. **Remark 6.7(ii) (`distribution_orderStatVec_iIndepFun`)**: `(X_{(0)}, ..., X_{(k-1)})` for
   independent variables with densities `f_i` has joint density `indepJointOrderStatDensity k f`.

## Source correspondence & errata

* `SamplingDistrTheory.tex` (Section 6.2, lines 837–923: Lemma 6.5,
  Proposition 6.6(i)–(iii), Remark 6.7(ii)). Source discrepancies: None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Filter Metric Module Function
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2110_01441

/-! ### 1. Order-Statistic Maps, Chamber Decomposition, and Lemma 6.5 -/

section OrderStatMapsAndJacobian

/-- The canonical order-statistic map `x ↦ (x_{(0)}, ..., x_{(k-1)})` on
`EuclideanSpace ℝ (Fin k)` (`SamplingDistrTheory.tex`, line 839). -/
def orderStatVec {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k ↦ TauCeti.orderStatistic i x.ofLp)

/-- Definitional unfolding of `orderStatVec`. -/
theorem orderStatVec_def {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    orderStatVec x = WithLp.toLp 2 (fun i : Fin k ↦ TauCeti.orderStatistic i x.ofLp) := by
  rfl

/-- Coordinate evaluation of `orderStatVec`. -/
@[simp]
theorem orderStatVec_ofLp {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    (orderStatVec x).ofLp i = TauCeti.orderStatistic i x.ofLp := by
  rfl

/-- The sub-tuple order-statistic map `x ↦ (x_{(i_0)}, ..., x_{(i_{n-1})})` associated with an
order embedding `I : Fin n ↪o Fin k` (`SamplingDistrTheory.tex`, Lemma 6.5, line 844). -/
def subOrderStatVec {k n : ℕ} (I : Fin n ↪o Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ TauCeti.orderStatistic (I j) x.ofLp)

/-- Definitional unfolding of `subOrderStatVec`. -/
theorem subOrderStatVec_def {k n : ℕ} (I : Fin n ↪o Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    subOrderStatVec I x =
      WithLp.toLp 2 (fun j : Fin n ↦ TauCeti.orderStatistic (I j) x.ofLp) := by
  rfl

/-- Coordinate evaluation of `subOrderStatVec`. -/
@[simp]
theorem subOrderStatVec_ofLp {k n : ℕ} (I : Fin n ↪o Fin k) (x : EuclideanSpace ℝ (Fin k))
    (j : Fin n) : (subOrderStatVec I x).ofLp j = TauCeti.orderStatistic (I j) x.ofLp := by
  rfl

/-- For `RelEmbedding.refl (· ≤ ·)`, `subOrderStatVec` coincides with `orderStatVec`. -/
@[simp]
theorem subOrderStatVec_refl {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    subOrderStatVec (RelEmbedding.refl (· ≤ · : Fin k → Fin k → Prop)) x =
      orderStatVec x := by
  rfl

/-- Sorting is a `1`-Lipschitz contraction on `EuclideanSpace ℝ (Fin k)` (via the rearrangement
inequality). -/
theorem lipschitzWith_orderStatVec {k : ℕ} : LipschitzWith 1 (orderStatVec (k := k)) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  let σ : Equiv.Perm (Fin k) := Tuple.sort x.ofLp; let τ : Equiv.Perm (Fin k) := Tuple.sort y.ofLp
  have hmono : Monovary (x.ofLp ∘ σ) (y.ofLp ∘ τ) := fun _ _ hlt ↦
    Tuple.monotone_sort x.ofLp ((Tuple.monotone_sort y.ofLp).reflect_lt hlt).le
  have hrearr :
      ∑ i : Fin k, x.ofLp (σ i) * y.ofLp (σ i) ≤ ∑ i : Fin k, x.ofLp (σ i) * y.ofLp (τ i) := by
    simpa [smul_eq_mul, Function.comp_apply, Equiv.Perm.coe_mul] using
      hmono.sum_smul_comp_perm_le_sum_smul (σ := τ.symm * σ)
  have hsum_x := Equiv.sum_comp σ (fun i ↦ x.ofLp i ^ 2)
  have hsum_y := Equiv.sum_comp τ (fun i ↦ y.ofLp i ^ 2)
  have hsum_xy := Equiv.sum_comp σ (fun i ↦ x.ofLp i * y.ofLp i)
  have hexp_lhs : ∑ i : Fin k, ‖(orderStatVec x - orderStatVec y).ofLp i‖ ^ 2 =
      (∑ i : Fin k, x.ofLp (σ i) ^ 2) + (∑ i : Fin k, y.ofLp (τ i) ^ 2) -
        2 * ∑ i : Fin k, x.ofLp (σ i) * y.ofLp (τ i) := by
    simp only [PiLp.sub_apply, orderStatVec_ofLp, TauCeti.orderStatistic_def,
      Real.norm_eq_abs, sq_abs, sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]; ring
  have hexp_rhs : ∑ i : Fin k, ‖(x - y).ofLp i‖ ^ 2 =
      (∑ i : Fin k, x.ofLp i ^ 2) + (∑ i : Fin k, y.ofLp i ^ 2) -
        2 * ∑ i : Fin k, x.ofLp i * y.ofLp i := by
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, sub_sq, mul_assoc, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  linarith

/-- `orderStatVec` is locally Lipschitz. -/
theorem locallyLipschitz_orderStatVec {k : ℕ} : LocallyLipschitz (orderStatVec (k := k)) :=
  lipschitzWith_orderStatVec.locallyLipschitz

/-- Every sub-tuple order-statistic map `subOrderStatVec I` is `1`-Lipschitz. -/
theorem lipschitzWith_subOrderStatVec {k n : ℕ} (I : Fin n ↪o Fin k) :
    LipschitzWith 1 (subOrderStatVec I) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y; rw [NNReal.coe_one, one_mul]
  have hproj : dist (subOrderStatVec I x) (subOrderStatVec I y) ≤
      dist (orderStatVec x) (orderStatVec y) := by
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    have hsub : (∑ j : Fin n, ‖(subOrderStatVec I x - subOrderStatVec I y).ofLp j‖ ^ 2) =
        ∑ i ∈ Finset.univ.map I.toEmbedding, ‖(orderStatVec x - orderStatVec y).ofLp i‖ ^ 2 := by
      rw [Finset.sum_map]; rfl
    rw [hsub]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  exact hproj.trans (by
    simpa [NNReal.coe_one] using lipschitzWith_iff_dist_le_mul.mp lipschitzWith_orderStatVec x y)

/-- Every sub-tuple order-statistic map `subOrderStatVec I` is locally Lipschitz. -/
theorem locallyLipschitz_subOrderStatVec {k n : ℕ} (I : Fin n ↪o Fin k) :
    LocallyLipschitz (subOrderStatVec I) :=
  (lipschitzWith_subOrderStatVec I).locallyLipschitz

/-- The open strict-order chamber `A_σ := {x ∈ ℝ^k : x_{σ(0)} < x_{σ(1)} < ... < x_{σ(k-1)}}`
associated with a permutation `σ : Equiv.Perm (Fin k)` (`SamplingDistrTheory.tex`, line 849). -/
def orderChamber {k : ℕ} (σ : Equiv.Perm (Fin k)) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x | StrictMono (x.ofLp ∘ σ)}

/-- Definitional unfolding of `orderChamber`. -/
theorem orderChamber_def {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    orderChamber σ = {x : EuclideanSpace ℝ (Fin k) | StrictMono (x.ofLp ∘ σ)} := by
  rfl

/-- Membership characterization of `orderChamber`. -/
@[simp, grind =]
theorem mem_orderChamber_iff {k : ℕ} {σ : Equiv.Perm (Fin k)} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ orderChamber σ ↔ StrictMono (x.ofLp ∘ σ) := Iff.rfl

/-- Each chamber `orderChamber σ` is open in `EuclideanSpace ℝ (Fin k)`. -/
theorem isOpen_orderChamber {k : ℕ} (σ : Equiv.Perm (Fin k)) : IsOpen (orderChamber σ) := by
  rw [show orderChamber σ = ⋂ (i : Fin k) (j : Fin k) (_ : i < j),
      {x : EuclideanSpace ℝ (Fin k) | x.ofLp (σ i) < x.ofLp (σ j)} by
    ext x; simp [orderChamber_def, StrictMono]]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (EuclideanSpace.proj (σ i)).continuous (EuclideanSpace.proj (σ j)).continuous

/-- Distinct permutations define disjoint chambers. -/
theorem pairwise_disjoint_orderChamber {k : ℕ} :
    Pairwise (Disjoint on (orderChamber (k := k))) := by
  intro σ τ hστ; refine disjoint_left.mpr fun x hxσ hxτ ↦ hστ ?_
  have heq := Tuple.unique_monotone hxσ.monotone hxτ.monotone
  have hinj : Injective x.ofLp := hxσ.injective.of_comp_right σ.surjective
  exact DFunLike.ext _ _ fun i ↦ hinj (congrFun heq i)

/-- The complement of the union of all strict-order chambers is contained in the union of
coordinate hyperplanes `{x | x_i = x_j}` (`i ≠ j`) and therefore has `volume`-measure zero. -/
theorem volume_compl_iUnion_orderChamber_eq_zero {k : ℕ} :
    volume (⋃ σ : Equiv.Perm (Fin k), orderChamber σ)ᶜ = 0 := by
  have hsub : (⋃ σ : Equiv.Perm (Fin k), orderChamber σ)ᶜ ⊆
      ⋃ (i : Fin k) (j : Fin k) (_ : i ≠ j),
        {x : EuclideanSpace ℝ (Fin k) | x.ofLp i = x.ofLp j} := by
    intro x hx; rw [mem_compl_iff, mem_iUnion] at hx; push Not at hx; by_contra hno
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hno
    have hinj : Injective x.ofLp := injective_iff_pairwise_ne.mpr hno
    exact hx (Tuple.sort x.ofLp) ((Tuple.monotone_sort x.ofLp).strictMono_of_injective
      (hinj.comp (Tuple.sort x.ofLp).injective))
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
    measure_iUnion_null fun hij ↦ ?_)
  let L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x.ofLp i - x.ofLp j
      map_add' := fun _ _ ↦ by simp; ring, map_smul' := fun _ _ ↦ by simp; ring }
  have hker : {x : EuclideanSpace ℝ (Fin k) | x.ofLp i = x.ofLp j} =
      (LinearMap.ker L : Set (EuclideanSpace ℝ (Fin k))) := by ext x; simp [L, sub_eq_zero]
  have hne_top : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.basisFun (Fin k) ℝ i ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem; simp [L, EuclideanSpace.basisFun_apply, hij] at hmem
  rw [hker]; exact Measure.addHaar_submodule volume (LinearMap.ker L) hne_top

/-- Lebesgue-almost every point of `EuclideanSpace ℝ (Fin k)` lies in a unique strict-order
chamber `orderChamber σ`. -/
theorem ae_mem_iUnion_orderChamber {k : ℕ} :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin k))),
      x ∈ ⋃ σ : Equiv.Perm (Fin k), orderChamber σ :=
  ae_iff.mpr volume_compl_iUnion_orderChamber_eq_zero

private def chamberPermProj {k n : ℕ} (σ : Equiv.Perm (Fin k)) (I : Fin n ↪o Fin k) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun j : Fin n ↦ x.ofLp (σ (I j)))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma chamberPermProj_ofLp {k n : ℕ} (σ : Equiv.Perm (Fin k)) (I : Fin n ↪o Fin k)
    (x : EuclideanSpace ℝ (Fin k)) (j : Fin n) :
    (chamberPermProj σ I x).ofLp j = x.ofLp (σ (I j)) := rfl

private lemma subOrderStatVec_eqOn_orderChamber {k n : ℕ} (σ : Equiv.Perm (Fin k))
    (I : Fin n ↪o Fin k) : EqOn (subOrderStatVec I) (chamberPermProj σ I) (orderChamber σ) := by
  intro x hx; ext j
  simp only [subOrderStatVec_ofLp, chamberPermProj_ofLp, TauCeti.orderStatistic_def]
  exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort x.ofLp) hx.monotone) (I j)

private lemma mJacobianLinear_chamberPermProj {k n : ℕ} (σ : Equiv.Perm (Fin k))
    (I : Fin n ↪o Fin k) : mJacobianLinear (chamberPermProj σ I).toLinearMap n = 1 := by
  rw [mJacobianLinear_adjoint_eq_sqrt_det_gram]
  let adjMap : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    { toFun := fun y ↦ ∑ j : Fin n, y.ofLp j • EuclideanSpace.basisFun (Fin k) ℝ (σ (I j))
      map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hadj : (chamberPermProj σ I).toLinearMap.adjoint = adjMap := by
    rw [eq_comm, LinearMap.eq_adjoint_iff]; intro x y
    change ⟪∑ j : Fin n, x.ofLp j • EuclideanSpace.basisFun (Fin k) ℝ (σ (I j)), y⟫ =
      ⟪x, chamberPermProj σ I y⟫
    rw [sum_inner, PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [inner_smul_left, EuclideanSpace.basisFun_inner, RCLike.inner_apply, conj_trivial,
      chamberPermProj_ofLp]; ring
  have hgram : (Matrix.gram ℝ fun j : Fin n ↦
      (chamberPermProj σ I).toLinearMap.adjoint (EuclideanSpace.basisFun (Fin n) ℝ j)) = 1 := by
    ext i j; rw [Matrix.gram_apply, hadj]
    have hbasis (l : Fin n) : adjMap (EuclideanSpace.basisFun (Fin n) ℝ l) =
        EuclideanSpace.basisFun (Fin k) ℝ (σ (I l)) := by
      simp only [adjMap, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.basisFun_apply]
      rw [Finset.sum_eq_single l]; · simp
      · intro r _ hrl; simp [hrl]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    rw [hbasis i, hbasis j, orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin k) ℝ).orthonormal]
    simp only [Matrix.one_apply, σ.injective.eq_iff, I.injective.eq_iff]
  rw [hgram, Matrix.det_one, Real.sqrt_one]

/-- On every strict-order chamber `orderChamber σ`, the `n`-dimensional Jacobian of
`subOrderStatVec I` equals `1` (`SamplingDistrTheory.tex`, line 863). -/
theorem mJacobian_subOrderStatVec_on_orderChamber {k n : ℕ} {σ : Equiv.Perm (Fin k)}
    (I : Fin n ↪o Fin k) {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ orderChamber σ) :
    mJacobian n (subOrderStatVec I) x = 1 := by
  have hev : subOrderStatVec I =ᶠ[𝓝 x] chamberPermProj σ I :=
    Filter.eventuallyEq_of_mem ((isOpen_orderChamber σ).mem_nhds hx)
      (subOrderStatVec_eqOn_orderChamber σ I)
  rw [mJacobian_def, hev.fderiv_eq, ContinuousLinearMap.fderiv]
  exact mJacobianLinear_chamberPermProj σ I

/-- **Lemma 6.5 (`SamplingDistrTheory.tex`, line 842)**: for any order embedding
`I : Fin n ↪o Fin k`, the `n`-dimensional Jacobian `J_n φ_I` of `subOrderStatVec I` equals `1`
Lebesgue-almost everywhere. -/
theorem mJacobian_subOrderStatVec_ae_one {k n : ℕ} (I : Fin n ↪o Fin k) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin k))),
      mJacobian n (subOrderStatVec I) x = 1 := by
  filter_upwards [ae_mem_iUnion_orderChamber] with x hx
  obtain ⟨σ, hσ⟩ := mem_iUnion.mp hx; exact mJacobian_subOrderStatVec_on_orderChamber I hσ

/-- **Lemma 6.5 (full order-statistic vector case)**: the `k`-dimensional Jacobian `J_k φ` of
`orderStatVec` equals `1` Lebesgue-almost everywhere. -/
theorem mJacobian_orderStatVec_ae_one {k : ℕ} :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin k))),
      mJacobian k (orderStatVec (k := k)) x = 1 :=
  mJacobian_subOrderStatVec_ae_one (RelEmbedding.refl (· ≤ · : Fin k → Fin k → Prop))

end OrderStatMapsAndJacobian

/-! ### 2. Proposition 6.6(i) and Remark 6.7(ii): Joint Density of All Order Statistics -/

section JointOrderStatDensity

/-- Joint probability density function of `(X_{(0)}, ..., X_{(k-1)})` for an i.i.d. sample with
common marginal density `f`: `k! ∏ i, f(y_i)` on `{y | StrictMono y.ofLp}` and `0` otherwise
(`SamplingDistrTheory.tex`, Proposition 6.6(i), line 870). -/
def jointOrderStatDensity (k : ℕ) (f : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin k)) : ℝ := by
  classical
  exact if StrictMono y.ofLp then (k.factorial : ℝ) * ∏ i : Fin k, f (y.ofLp i) else 0

/-- Definitional unfolding of `jointOrderStatDensity`. -/
theorem jointOrderStatDensity_def (k : ℕ) (f : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    jointOrderStatDensity k f y = by
      classical
      exact if StrictMono y.ofLp then
        (k.factorial : ℝ) * ∏ i : Fin k, f (y.ofLp i) else 0 := by
  rfl

/-- Joint probability density function of `(X_{(0)}, ..., X_{(k-1)})` for independent (not
necessarily identically distributed) variables with densities `f_0, ..., f_{k-1}`
(`SamplingDistrTheory.tex`, Remark 6.7(ii), line 920). -/
def indepJointOrderStatDensity (k : ℕ) (f : Fin k → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin k)) : ℝ := by
  classical
  exact if StrictMono y.ofLp then
    ∑ σ : Equiv.Perm (Fin k), ∏ i : Fin k, f i (y.ofLp (σ i))
  else 0

/-- Definitional unfolding of `indepJointOrderStatDensity`. -/
theorem indepJointOrderStatDensity_def (k : ℕ) (f : Fin k → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    indepJointOrderStatDensity k f y = by
      classical
      exact if StrictMono y.ofLp then
        ∑ σ : Equiv.Perm (Fin k), ∏ i : Fin k, f i (y.ofLp (σ i))
      else 0 := by
  rfl

/-- When all marginal densities coincide (`f_i = f`), `indepJointOrderStatDensity` reduces to
`jointOrderStatDensity`. -/
theorem indepJointOrderStatDensity_const (k : ℕ) (f : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    indepJointOrderStatDensity k (fun _ ↦ f) y = jointOrderStatDensity k f y := by
  dsimp only [indepJointOrderStatDensity, jointOrderStatDensity]
  split_ifs with hsm
  · simp_rw [fun σ : Equiv.Perm (Fin k) ↦ Equiv.prod_comp σ (fun i ↦ f (y.ofLp i))]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · rfl

private lemma injOn_orderStatVec_orderChamber {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    InjOn (orderStatVec (k := k)) (orderChamber σ) := by
  intro x₁ hx₁ x₂ hx₂ heq
  have h1 := subOrderStatVec_eqOn_orderChamber σ (RelEmbedding.refl _) hx₁
  have h2 := subOrderStatVec_eqOn_orderChamber σ (RelEmbedding.refl _) hx₂
  rw [subOrderStatVec_refl] at h1 h2; rw [h1, h2] at heq
  ext i; simpa [chamberPermProj_ofLp] using congrFun (congrArg WithLp.ofLp heq) (σ.symm i)

private lemma image_orderStatVec_orderChamber {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    orderStatVec '' orderChamber σ = {y : EuclideanSpace ℝ (Fin k) | StrictMono y.ofLp} := by
  ext y; simp only [mem_image, mem_orderChamber_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 := subOrderStatVec_eqOn_orderChamber σ (RelEmbedding.refl _) hx
    rw [subOrderStatVec_refl] at h1; rwa [h1]
  · intro hy
    let x : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun i : Fin k ↦ y.ofLp (σ.symm i))
    have hx : StrictMono (x.ofLp ∘ σ) := by
      rw [show x.ofLp ∘ σ = y.ofLp from funext fun j ↦ by simp [x]]; exact hy
    refine ⟨x, hx, ?_⟩
    have h1 := subOrderStatVec_eqOn_orderChamber σ (RelEmbedding.refl _) hx
    rw [subOrderStatVec_refl] at h1; rw [h1]; ext j; simp [x, chamberPermProj_ofLp]

/-- **Remark 6.7(ii) (`SamplingDistrTheory.tex`, line 918)**: for independent (not necessarily
identically distributed) absolutely continuous real random variables `X_0, ..., X_{k-1}` with
densities `f_0, ..., f_{k-1}`, the vector `(X_{(0)}, ..., X_{(k-1)})` of all order statistics is an
absolutely continuous random vector with density `indepJointOrderStatDensity k f`. -/
theorem distribution_orderStatVec_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {X : Fin k → Ω → ℝ} {f : Fin k → ℝ → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, IsAbsContRealRV (X i) P (f i)) :
    IsAbsContRandomVec
      (orderStatVec ∘ fun ω ↦ WithLp.toLp 2 (fun i : Fin k ↦ X i ω)) P
      (indepJointOrderStatDensity k f) := by
  have hXvec := isAbsContRandomVec_of_iIndepFun hindep hX
  have hrank : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin k))),
      0 < mJacobian k (orderStatVec (k := k)) x := by
    filter_upwards [mJacobian_orderStatVec_ae_one] with x hx; rw [hx]; exact zero_lt_one
  have hpart := distribution_isAbsCont_of_eq_partition hXvec locallyLipschitz_orderStatVec hrank
    pairwise_disjoint_orderChamber ae_mem_iUnion_orderChamber injOn_orderStatVec_orderChamber
  have hdens_eq :
      (fun y : EuclideanSpace ℝ (Fin k) ↦
        ∑' σ : Equiv.Perm (Fin k), (orderStatVec '' orderChamber σ).indicator
          (fun z ↦ (∏ i : Fin k, f i ((Function.invFunOn orderStatVec (orderChamber σ) z).ofLp i)) /
            |(fderiv ℝ orderStatVec (Function.invFunOn orderStatVec (orderChamber σ) z)).det|) y) =
        indepJointOrderStatDensity k f := by
    ext y; dsimp only [indepJointOrderStatDensity]; rw [tsum_fintype]
    simp_rw [image_orderStatVec_orderChamber]
    by_cases hy : StrictMono y.ofLp
    · simp only [hy, ite_true]
      have hterm (σ : Equiv.Perm (Fin k)) :
          ({z : EuclideanSpace ℝ (Fin k) | StrictMono z.ofLp}.indicator
            (fun z ↦
              (∏ i : Fin k, f i ((Function.invFunOn orderStatVec (orderChamber σ) z).ofLp i)) /
                |(fderiv ℝ orderStatVec
                  (Function.invFunOn orderStatVec (orderChamber σ) z)).det|) y) =
            ∏ i : Fin k, f i (y.ofLp (σ.symm i)) := by
        rw [indicator_of_mem hy]
        let x₀ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun i : Fin k ↦ y.ofLp (σ.symm i))
        have hx₀ : x₀ ∈ orderChamber σ := by
          rw [mem_orderChamber_iff, show x₀.ofLp ∘ σ = y.ofLp from funext fun j ↦ by simp [x₀]]
          exact hy
        have hfx₀ : orderStatVec x₀ = y := by
          have h1 := subOrderStatVec_eqOn_orderChamber σ (RelEmbedding.refl _) hx₀
          rw [subOrderStatVec_refl] at h1; rw [h1]; ext j; simp [x₀, chamberPermProj_ofLp]
        have hinv : Function.invFunOn orderStatVec (orderChamber σ) y = x₀ := by
          rw [← hfx₀]; exact (injOn_orderStatVec_orderChamber σ).leftInvOn_invFunOn hx₀
        have hdet : |(fderiv ℝ orderStatVec x₀).det| = 1 := by
          have hj := mJacobian_subOrderStatVec_on_orderChamber (RelEmbedding.refl _) hx₀
          rwa [mJacobian_eq_abs_det] at hj
        rw [hinv, hdet, div_one]
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k)))
        (fun σ : Equiv.Perm (Fin k) ↦ ∏ i : Fin k, f i (y.ofLp (σ i)))
    · simp [hy]
  rwa [hdens_eq] at hpart

/-- **Proposition 6.6(i) (`SamplingDistrTheory.tex`, line 868)**: for an i.i.d. sample
`X_0, ..., X_{k-1}` of absolutely continuous real random variables with common density `f`,
`(X_{(0)}, ..., X_{(k-1)})` is an absolutely continuous random vector with density
`jointOrderStatDensity k f`. -/
theorem distribution_orderStatVec_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {X : Fin k → Ω → ℝ} {f : ℝ → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, IsAbsContRealRV (X i) P f) :
    IsAbsContRandomVec
      (orderStatVec ∘ fun ω ↦ WithLp.toLp 2 (fun i : Fin k ↦ X i ω)) P
      (jointOrderStatDensity k f) := by
  have h := distribution_orderStatVec_iIndepFun hindep hX
  rwa [show indepJointOrderStatDensity k (fun _ ↦ f) = jointOrderStatDensity k f from
    funext (indepJointOrderStatDensity_const k f)] at h

end JointOrderStatDensity

/-! ### 3. Simplex Symmetry Identity and Marginals: Proposition 6.6(ii) and (iii) -/

section MarginalOrderStatDensities

/-- Marginal probability density function of the `(i + 1)`-st order statistic `X_{(i)}`
(`i : Fin k`) for an i.i.d. sample of size `k` with density `f` and cumulative distribution
function `F(y) = ∫ t in Set.Iic y, f t` (`SamplingDistrTheory.tex`, Proposition 6.6(ii),
line 875). -/
def singleOrderStatDensity (k : ℕ) (i : Fin k) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  let F : ℝ → ℝ := fun z ↦ ∫ t in Set.Iic z, f t
  ((i.1 + 1) * k.choose (i.1 + 1) : ℝ) * f y * F y ^ i.1 * (1 - F y) ^ (k - 1 - i.1)

/-- Definitional unfolding of `singleOrderStatDensity`. -/
theorem singleOrderStatDensity_def (k : ℕ) (i : Fin k) (f : ℝ → ℝ) (y : ℝ) :
    singleOrderStatDensity k i f y =
      ((i.1 + 1) * k.choose (i.1 + 1) : ℝ) * f y * (∫ t in Set.Iic y, f t) ^ i.1 *
        (1 - ∫ t in Set.Iic y, f t) ^ (k - 1 - i.1) := by
  rfl

/-- Bivariate joint probability density function of `(X_{(i)}, X_{(j)})` (`i, j : Fin k`) for an
i.i.d. sample of size `k` with density `f` and cumulative distribution function
`F(y) = ∫ t in Set.Iic y, f t` (`SamplingDistrTheory.tex`, Proposition 6.6(iii), line 879). -/
def bivariateOrderStatDensity (k : ℕ) (i j : Fin k) (f : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let F : ℝ → ℝ := fun z ↦ ∫ t in Set.Iic z, f t
  if y.ofLp 0 < y.ofLp 1 then
    ((k.factorial : ℝ) /
      ((i.1.factorial * (j.1 - i.1 - 1).factorial * (k - 1 - j.1).factorial : ℕ) : ℝ)) *
      f (y.ofLp 0) * f (y.ofLp 1) * F (y.ofLp 0) ^ i.1 *
      (F (y.ofLp 1) - F (y.ofLp 0)) ^ (j.1 - i.1 - 1) *
      (1 - F (y.ofLp 1)) ^ (k - 1 - j.1)
  else 0

/-- Definitional unfolding of `bivariateOrderStatDensity`. -/
theorem bivariateOrderStatDensity_def (k : ℕ) (i j : Fin k) (f : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    bivariateOrderStatDensity k i j f y =
      if y.ofLp 0 < y.ofLp 1 then
        ((k.factorial : ℝ) /
          ((i.1.factorial * (j.1 - i.1 - 1).factorial * (k - 1 - j.1).factorial : ℕ) : ℝ)) *
          f (y.ofLp 0) * f (y.ofLp 1) * (∫ t in Set.Iic (y.ofLp 0), f t) ^ i.1 *
          ((∫ t in Set.Iic (y.ofLp 1), f t) - ∫ t in Set.Iic (y.ofLp 0), f t) ^
            (j.1 - i.1 - 1) *
          (1 - ∫ t in Set.Iic (y.ofLp 1), f t) ^ (k - 1 - j.1)
      else 0 := by
  rfl

private lemma volume_preserving_toLp_fin (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ))
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) volume := by
  convert PiLp.volume_preserving_toLp (Fin n); rfl

private lemma isAbsCont_of_pos_ae {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {Y : Ω → α} {gPos g : α → ℝ}
    (hY : AEMeasurable Y P) (hgPos_m : Measurable gPos) (hgPos_nn : ∀ y, 0 ≤ gPos y)
    (hg_ae : gPos =ᵐ[μ] g) (hmap : P.map Y = μ.withDensity fun y ↦ ENNReal.ofReal (gPos y)) :
    AEMeasurable Y P ∧ HasMeasureDensity (P.map Y) μ g :=
  ⟨hY, hgPos_m.aemeasurable.congr hg_ae, hg_ae.mono fun y hy ↦ hy ▸ hgPos_nn y,
    hmap.trans (withDensity_congr_ae (hg_ae.mono fun y hy ↦ by dsimp only; rw [hy]))⟩

private lemma measurable_jointOrderStatDensity {k : ℕ} {fPos : ℝ → ℝ} (hf : Measurable fPos) :
    Measurable (jointOrderStatDensity k fPos) := by
  rw [funext (jointOrderStatDensity_def k fPos)]; classical
  have hsm : MeasurableSet {z : EuclideanSpace ℝ (Fin k) | StrictMono z.ofLp} :=
    TauCeti.measurableSet_setOf_strictMono.preimage
      (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.measurable
  exact (measurable_const.mul (Finset.measurable_fun_prod Finset.univ fun l _ ↦
    hf.comp (EuclideanSpace.proj l).continuous.measurable)).piecewise hsm measurable_const

private lemma exists_nonneg_measurable_density {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} {X : Fin k → Ω → ℝ} {f : ℝ → ℝ} (i₀ : Fin k)
    (hX : ∀ j, IsAbsContRealRV (X j) P f) :
    ∃ (fPos : ℝ → ℝ) (F : ℝ → ℝ),
      Measurable fPos ∧ (∀ t, 0 ≤ fPos t) ∧ fPos =ᵐ[volume] f ∧
      (∀ j, IsAbsContRealRV (X j) P fPos) ∧
      (∀ y : ℝ, F y = ∫ t in Set.Iic y, fPos t) ∧ (∀ y : ℝ, (∫ t in Set.Iic y, f t) = F y) ∧
      IsProbabilityMeasure (volume.withDensity fun t ↦ ENNReal.ofReal (fPos t)) ∧
      Measurable F ∧ Monotone F ∧ (∀ y, 0 ≤ F y) ∧ (∀ y, F y ≤ 1) ∧
      (∀ y, (volume.withDensity fun t ↦ ENNReal.ofReal (fPos t)).real (Set.Iio y) = F y) ∧
      (∀ y, (volume.withDensity fun t ↦ ENNReal.ofReal (fPos t)).real (Set.Ioi y) = 1 - F y) ∧
      (∀ y₁ y₂, y₁ ≤ y₂ →
        (volume.withDensity fun t ↦ ENNReal.ofReal (fPos t)).real (Set.Ioo y₁ y₂) =
          F y₂ - F y₁) := by
  have hX0 := hX i₀
  let fPos : ℝ → ℝ := fun t ↦ max (hX0.2.1.mk f t) 0
  have hfPos_meas : Measurable fPos := hX0.2.1.measurable_mk.max measurable_const
  have hfPos_nn : ∀ t, 0 ≤ fPos t := fun _ ↦ le_max_right _ _
  have hfPos_ae : fPos =ᵐ[volume] f := by
    filter_upwards [hX0.2.1.ae_eq_mk, hX0.2.2.1] with t hmk hnn
    dsimp [fPos]; rw [← hmk]; exact max_eq_left hnn
  have hXPos (j : Fin k) : IsAbsContRealRV (X j) P fPos := by
    refine ⟨(hX j).1, hfPos_meas.aemeasurable, Filter.Eventually.of_forall hfPos_nn, ?_⟩
    rw [(hX j).2.2.2]
    exact withDensity_congr_ae (hfPos_ae.symm.mono fun t ht ↦ by dsimp only; rw [ht])
  let μ_f : Measure ℝ := volume.withDensity fun t ↦ ENNReal.ofReal (fPos t)
  have hμ_eq : P.map (X i₀) = μ_f := (hXPos i₀).2.2.2
  have hprob : IsProbabilityMeasure μ_f := ⟨by
    rw [← hμ_eq, Measure.map_apply_of_aemeasurable (hXPos i₀).1 MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure μ_f := hprob
  have hnoatom : NullSingletonClass μ_f := ⟨fun x ↦ by simp [μ_f]⟩
  let F : ℝ → ℝ := fun y ↦ ∫ t in Set.Iic y, fPos t
  have hF_cdf (y : ℝ) : F y = cdf μ_f y := by
    rw [cdf_eq_real, ← hμ_eq,
      (hXPos i₀).2.measureReal_eq_setIntegral_of_isFiniteMeasure measurableSet_Iic]
  have hF_mono : Monotone F := by rw [show F = cdf μ_f from funext hF_cdf]; exact monotone_cdf μ_f
  refine ⟨fPos, F, hfPos_meas, hfPos_nn, hfPos_ae, hXPos, fun _ ↦ rfl,
    fun y ↦ setIntegral_congr_ae measurableSet_Iic (hfPos_ae.symm.mono fun t ht _ ↦ ht),
    hprob, hF_mono.measurable, hF_mono,
    fun y ↦ by rw [hF_cdf]; exact cdf_nonneg μ_f y, fun y ↦ by rw [hF_cdf]; exact cdf_le_one μ_f y,
    fun y ↦ by rw [hF_cdf, cdf_eq_real, Measure.real_def, Measure.real_def, ← Set.Iic_sdiff_right,
      measure_sdiff_null (measure_singleton y)],
    fun y ↦ by rw [← Set.compl_Iic, Measure.real_def,
      measure_compl measurableSet_Iic (measure_ne_top μ_f _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      ← Measure.real_def, hF_cdf, cdf_eq_real],
    fun y₁ y₂ hle ↦ ?_⟩
  rw [Measure.real_def, ← Set.Ioc_sdiff_right, measure_sdiff_null (measure_singleton y₂),
    ← Set.Iic_sdiff_Iic, measure_sdiff (Set.Iic_subset_Iic.mpr hle)
      measurableSet_Iic.nullMeasurableSet (measure_ne_top μ_f _),
    ENNReal.toReal_sub_of_le (measure_mono (Set.Iic_subset_Iic.mpr hle)) (measure_ne_top μ_f _),
    ← Measure.real_def, ← Measure.real_def, hF_cdf, hF_cdf, cdf_eq_real, cdf_eq_real]

private lemma simplex_lintegral_prod_ofReal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {f : ℝ → ℝ} (hf_m : AEMeasurable f volume)
    (hμ_eq : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (r : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    (∫⁻ x : Fin r → ℝ in {x | StrictMono x ∧ ∀ m : Fin r, x m ∈ S},
      ∏ m : Fin r, ENNReal.ofReal (f (x m)) ∂(Measure.pi fun _ : Fin r ↦ volume)) =
      ENNReal.ofReal ((μ.real S) ^ r / (r.factorial : ℝ)) := by
  have hpi_wd : (Measure.pi fun _ : Fin r ↦ μ) =
      (Measure.pi fun _ : Fin r ↦ (volume : Measure ℝ)).withDensity
        (fun x : Fin r → ℝ ↦ ∏ m : Fin r, ENNReal.ofReal (f (x m))) := by
    have hsf : ∀ _ : Fin r,
        SigmaFinite ((volume : Measure ℝ).withDensity fun t ↦ ENNReal.ofReal (f t)) := fun _ ↦ by
      rw [← hμ_eq]; infer_instance
    rw [show (Measure.pi fun _ : Fin r ↦ μ) = Measure.pi fun _ : Fin r ↦
          (volume : Measure ℝ).withDensity fun t ↦ ENNReal.ofReal (f t) by
        congr 1; funext _; exact hμ_eq,
      TauCeti.pi_withDensity₀ (fun _ : Fin r ↦ (volume : Measure ℝ)) fun _ ↦ hf_m.ennreal_ofReal]
  let E : Set (Fin r → ℝ) := {x | StrictMono x ∧ ∀ m : Fin r, x m ∈ S}
  have hEm : MeasurableSet E := by
    rw [show E = {x : Fin r → ℝ | StrictMono x} ∩ Set.univ.pi fun _ ↦ S by ext x; simp [E]]
    exact TauCeti.measurableSet_setOf_strictMono.inter (MeasurableSet.univ_pi fun _ ↦ hS)
  have heval := congrArg (fun ν ↦ ν (Set.univ.pi fun _ : Fin r ↦ S))
    (TauCeti.Probability.map_orderStatistics_pi (μ := μ) (n := r))
  rw [Measure.map_apply (Measurable.of_eval fun m ↦ TauCeti.measurable_orderStatistic m)
    (MeasurableSet.univ_pi fun _ ↦ hS), smul_apply,
    Measure.restrict_apply (MeasurableSet.univ_pi fun _ ↦ hS), nsmul_eq_mul] at heval
  have hpre :
      (fun x (m : Fin r) ↦ TauCeti.orderStatistic m x) ⁻¹' (Set.univ.pi fun _ : Fin r ↦ S) =
        Set.univ.pi fun _ : Fin r ↦ S := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, TauCeti.orderStatistic_def]
    exact ⟨fun h m ↦ by simpa using h ((Tuple.sort x).symm m), fun h m ↦ h (Tuple.sort x m)⟩
  have hinter : (Set.univ.pi fun _ : Fin r ↦ S) ∩ {x : Fin r → ℝ | StrictMono x} = E := by
    ext x; simp [E, and_comm]
  rw [hpre, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hinter,
    hpi_wd, withDensity_apply _ hEm] at heval
  have hfac_ne : (r.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hlint : (∫⁻ x : Fin r → ℝ in E, ∏ m : Fin r, ENNReal.ofReal (f (x m))
      ∂(Measure.pi fun _ : Fin r ↦ volume)) = (μ S) ^ r / (r.factorial : ℝ≥0∞) := by
    rw [ENNReal.eq_div_iff hfac_ne (ENNReal.natCast_ne_top r.factorial)]
    simpa [mul_comm] using heval.symm
  rw [hlint, ← ENNReal.ofReal_toReal (measure_ne_top μ S),
    ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (r.factorial : ℝ))]; rfl

private lemma strictMono_sum_iff {r s : ℕ} (w : Fin (r + s) → ℝ) :
    StrictMono w ↔
      StrictMono (fun a : Fin r ↦ w (finSumFinEquiv (Sum.inl a))) ∧
      StrictMono (fun b : Fin s ↦ w (finSumFinEquiv (Sum.inr b))) ∧
      ∀ (a : Fin r) (b : Fin s),
        w (finSumFinEquiv (Sum.inl a)) < w (finSumFinEquiv (Sum.inr b)) := by
  constructor
  · intro hsm; exact ⟨fun _ _ ha ↦ hsm ha, fun _ _ hb ↦ hsm (Nat.add_lt_add_left hb r),
      fun a b ↦ hsm (Fin.lt_def.mpr (lt_of_lt_of_le a.2 (Nat.le_add_right r b.1)))⟩
  · rintro ⟨hu, hv, hcross⟩ l₁ l₂ hl
    obtain ⟨a₁ | b₁, rfl⟩ := finSumFinEquiv.surjective l₁
    all_goals obtain ⟨a₂ | b₂, rfl⟩ := finSumFinEquiv.surjective l₂
    · exact hu hl
    · exact hcross a₁ b₂
    · change r + b₁.1 < a₂.1 at hl; omega
    · exact hv (Nat.lt_of_add_lt_add_left hl)

private lemma strictMono_insertNth_iff {m : ℕ} (i : Fin (m + 1)) (y : ℝ) (w : Fin m → ℝ) :
    StrictMono (i.insertNth y w) ↔
      StrictMono w ∧ (∀ l : Fin m, (l : ℕ) < i.1 → w l < y) ∧
      (∀ l : Fin m, i.1 ≤ (l : ℕ) → y < w l) := by
  constructor
  · intro hsm
    refine ⟨fun _ _ hl ↦ by simpa using hsm (Fin.strictMono_succAbove i hl),
      fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · have hlt : i.succAbove l < i := by
        rwa [Fin.succAbove_of_castSucc_lt i l
          (Fin.castSucc_lt_iff_succ_le.mpr (Nat.succ_le_of_lt hl))]
      simpa using hsm hlt
    · have hgt : i < i.succAbove l := by
        rw [Fin.succAbove_of_le_castSucc i l (Fin.le_castSucc_iff.mpr (Nat.lt_succ_of_le hl))]
        exact Fin.lt_def.mpr (Nat.lt_succ_of_le hl)
      simpa using hsm hgt
  · rintro ⟨hw, hlt, hgt⟩ a b hab
    rcases eq_or_ne i a with rfl | ha <;> rcases eq_or_ne i b with rfl | hb
    · exact absurd hab (lt_irrefl _)
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hb.symm
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      refine hgt l (not_lt.mp fun hli ↦ lt_asymm hab ?_)
      rwa [Fin.succAbove_of_castSucc_lt i l
        (Fin.castSucc_lt_iff_succ_le.mpr (Nat.succ_le_of_lt hli))]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq ha.symm
      simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
      refine hlt l (lt_of_not_ge fun hil ↦ lt_asymm hab ?_)
      rw [Fin.succAbove_of_le_castSucc i l (Fin.le_castSucc_iff.mpr (Nat.lt_succ_of_le hil))]
      exact Fin.lt_def.mpr (Nat.lt_succ_of_le hil)
    · obtain ⟨l₁, rfl⟩ := Fin.exists_succAbove_eq ha.symm
      obtain ⟨l₂, rfl⟩ := Fin.exists_succAbove_eq hb.symm
      simp only [Fin.insertNth_apply_succAbove]
      exact hw ((Fin.strictMono_succAbove i).lt_iff_lt.mp hab)

private lemma strictMono_insertNth_two_iff {m : ℕ} {i j : Fin (m + 2)} (hij : i < j)
    (y₁ y₂ : ℝ) (w : Fin m → ℝ) :
    let i' : Fin (m + 1) := ⟨i.1, by omega⟩
    StrictMono (j.insertNth y₂ (i'.insertNth y₁ w)) ↔
      y₁ < y₂ ∧ StrictMono w ∧ (∀ u : Fin m, u.1 < i.1 → w u < y₁) ∧
      (∀ u : Fin m, i.1 ≤ u.1 ∧ u.1 < j.1 - 1 → y₁ < w u ∧ w u < y₂) ∧
      (∀ u : Fin m, j.1 - 1 ≤ u.1 → y₂ < w u) := by
  intro i'; rw [strictMono_insertNth_iff, strictMono_insertNth_iff]
  have hsucc (u : Fin m) (hu : i'.1 ≤ u.1) : i'.succAbove u = u.succ :=
    Fin.succAbove_of_le_castSucc i' u (Fin.le_castSucc_iff.mpr (Nat.lt_succ_of_le hu))
  have hcast (u : Fin m) (hu : u.1 < i'.1) : i'.succAbove u = u.castSucc :=
    Fin.succAbove_of_castSucc_lt i' u (Fin.castSucc_lt_iff_succ_le.mpr (Nat.succ_le_of_lt hu))
  constructor
  · rintro ⟨⟨hw, hlt1, hgt1⟩, hlt2, hgt2⟩
    refine ⟨by simpa using hlt2 i' (by simpa [i'] using hij), hw, hlt1,
      fun u ⟨hui, huj⟩ ↦ ⟨hgt1 u hui, ?_⟩, fun u huj ↦ ?_⟩
    · simpa using hlt2 (i'.succAbove u) (by rw [hsucc u hui]; simp; omega)
    · simpa using hgt2 (i'.succAbove u) (by rw [hsucc u (by dsimp [i']; omega)]; simp; omega)
  · rintro ⟨hy12, hw, hlt1, hmid, hgt2⟩
    refine ⟨⟨hw, hlt1, fun u hui ↦ ?_⟩, fun l hlj ↦ ?_, fun l hjl ↦ ?_⟩
    · by_cases huj : u.1 < j.1 - 1
      · exact (hmid u ⟨hui, huj⟩).1
      · exact hy12.trans (hgt2 u (by omega))
    · rcases eq_or_ne i' l with rfl | hl
      · simpa using hy12
      · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hl.symm
        simp only [Fin.insertNth_apply_succAbove]
        by_cases hui : u.1 < i'.1
        · exact (hlt1 u hui).trans hy12
        · rw [hsucc u (not_lt.mp hui)] at hlj
          exact (hmid u ⟨not_lt.mp hui, by simp at hlj; omega⟩).2
    · rcases eq_or_ne i' l with rfl | hl
      · dsimp [i'] at hjl; omega
      · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hl.symm
        simp only [Fin.insertNth_apply_succAbove]
        by_cases hui : u.1 < i'.1
        · rw [hcast u hui] at hjl; dsimp [i'] at hui; simp at hjl; omega
        · rw [hsucc u (not_lt.mp hui)] at hjl; exact hgt2 u (by simp at hjl; omega)

private lemma lintegral_pi_split_weighted {fPos : ℝ → ℝ} (hf_meas : Measurable fPos)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ_eq : μ = volume.withDensity fun t ↦ ENNReal.ofReal (fPos t))
    {r s : ℕ} (g₁ : (Fin r → ℝ) → ℝ≥0∞) (hg₁ : Measurable g₁)
    (hg₁_top : ∀ u, g₁ u ≠ ⊤) (S₂ : Set ℝ) (hS₂ : MeasurableSet S₂) :
    (∫⁻ w : Fin (r + s) → ℝ, g₁ (fun a ↦ w (finSumFinEquiv (Sum.inl a))) *
      ({v : Fin s → ℝ | StrictMono v ∧ ∀ b : Fin s, v b ∈ S₂}.indicator
        (fun v ↦ ∏ b : Fin s, ENNReal.ofReal (fPos (v b)))
        (fun b ↦ w (finSumFinEquiv (Sum.inr b))))
      ∂(Measure.pi fun _ : Fin (r + s) ↦ volume)) =
      (∫⁻ u : Fin r → ℝ, g₁ u ∂(Measure.pi fun _ : Fin r ↦ volume)) *
        ENNReal.ofReal ((μ.real S₂) ^ s / (s.factorial : ℝ)) := by
  let eBlk := (MeasurableEquiv.piCongrLeft (fun _ : Fin (r + s) ↦ ℝ) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin r ⊕ Fin s ↦ ℝ))
  have heBlk : MeasurePreserving eBlk (Measure.pi fun _ : Fin (r + s) ↦ (volume : Measure ℝ))
      ((Measure.pi fun _ : Fin r ↦ (volume : Measure ℝ)).prod
        (Measure.pi fun _ : Fin s ↦ (volume : Measure ℝ))) := by
    have h1 : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (r + s) ↦ ℝ) finSumFinEquiv).symm
        (Measure.pi fun _ : Fin (r + s) ↦ (volume : Measure ℝ))
        (Measure.pi fun _ : Fin r ⊕ Fin s ↦ (volume : Measure ℝ)) := by
      convert (measurePreserving_piCongrLeft
        (fun _ : Fin (r + s) ↦ (volume : Measure ℝ)) finSumFinEquiv).symm
    exact h1.trans (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin r ⊕ Fin s ↦ ℝ))
  let Ev : Set (Fin s → ℝ) := {v | StrictMono v ∧ ∀ b : Fin s, v b ∈ S₂}
  have hEv_m : MeasurableSet Ev := by
    rw [show Ev = {v : Fin s → ℝ | StrictMono v} ∩ Set.univ.pi fun _ ↦ S₂ by ext v; simp [Ev]]
    exact TauCeti.measurableSet_setOf_strictMono.inter (MeasurableSet.univ_pi fun _ ↦ hS₂)
  have hmeas_v :
      Measurable (Ev.indicator fun v : Fin s → ℝ ↦ ∏ b : Fin s, ENNReal.ofReal (fPos (v b))) :=
    (Finset.measurable_fun_prod Finset.univ fun b _ ↦
      ENNReal.measurable_ofReal.comp (hf_meas.comp (measurable_pi_apply b))).indicator hEv_m
  have hprod :
      (∫⁻ uv : (Fin r → ℝ) × (Fin s → ℝ),
        g₁ uv.1 * Ev.indicator (fun v ↦ ∏ b : Fin s, ENNReal.ofReal (fPos (v b))) uv.2
        ∂((Measure.pi fun _ : Fin r ↦ (volume : Measure ℝ)).prod
          (Measure.pi fun _ : Fin s ↦ (volume : Measure ℝ)))) =
      (∫⁻ u : Fin r → ℝ, g₁ u ∂(Measure.pi fun _ : Fin r ↦ volume)) *
        ENNReal.ofReal ((μ.real S₂) ^ s / (s.factorial : ℝ)) := by
    rw [lintegral_prod (fun uv : (Fin r → ℝ) × (Fin s → ℝ) ↦
        g₁ uv.1 * Ev.indicator (fun v ↦ ∏ b : Fin s, ENNReal.ofReal (fPos (v b))) uv.2)
      ((hg₁.comp measurable_fst).mul (hmeas_v.comp measurable_snd)).aemeasurable]
    simp_rw [lintegral_const_mul' _ _ (hg₁_top _), lintegral_indicator hEv_m]
    dsimp only [Ev]
    simp_rw [simplex_lintegral_prod_ofReal hf_meas.aemeasurable hμ_eq s hS₂,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  dsimp only [Ev] at hprod
  exact (heBlk.lintegral_comp_emb eBlk.measurableEmbedding
    (f := fun uv : (Fin r → ℝ) × (Fin s → ℝ) ↦
      g₁ uv.1 * {v : Fin s → ℝ | StrictMono v ∧ ∀ b : Fin s, v b ∈ S₂}.indicator
        (fun v ↦ ∏ b : Fin s, ENNReal.ofReal (fPos (v b))) uv.2)).trans hprod

private lemma lintegral_split_three_blocks {fPos : ℝ → ℝ} (hf_meas : Measurable fPos)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ_eq : μ = volume.withDensity fun t ↦ ENNReal.ofReal (fPos t))
    {m r q s : ℕ} (hrqs : (r + q) + s = m) {y₁ y₂ : ℝ} (hy12 : y₁ ≤ y₂) :
    (∫⁻ w : Fin m → ℝ,
      {w : Fin m → ℝ | StrictMono w ∧ (∀ l : Fin m, (l : ℕ) < r → w l < y₁) ∧
        (∀ l : Fin m, r ≤ (l : ℕ) ∧ (l : ℕ) < r + q → y₁ < w l ∧ w l < y₂) ∧
        (∀ l : Fin m, r + q ≤ (l : ℕ) → y₂ < w l)}.indicator
        (fun w ↦ ∏ l : Fin m, ENNReal.ofReal (fPos (w l))) w
      ∂(Measure.pi fun _ : Fin m ↦ volume)) =
      ENNReal.ofReal ((μ.real (Set.Iio y₁)) ^ r / (r.factorial : ℝ)) *
        ENNReal.ofReal ((μ.real (Set.Ioo y₁ y₂)) ^ q / (q.factorial : ℝ)) *
        ENNReal.ofReal ((μ.real (Set.Ioi y₂)) ^ s / (s.factorial : ℝ)) := by
  subst hrqs
  let Eu : Set (Fin r → ℝ) := {u | StrictMono u ∧ ∀ a : Fin r, u a < y₁}
  have hEu_m : MeasurableSet Eu := by
    have heq : Eu = {u : Fin r → ℝ | StrictMono u} ∩ Set.univ.pi fun _ ↦ Set.Iio y₁ := by
      ext u; simp [Eu]
    rw [heq]; exact TauCeti.measurableSet_setOf_strictMono.inter
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio)
  let g₁ : (Fin r → ℝ) → ℝ≥0∞ := Eu.indicator fun u ↦ ∏ a : Fin r, ENNReal.ofReal (fPos (u a))
  have hg₁_m : Measurable g₁ :=
    (Finset.measurable_fun_prod Finset.univ fun a _ ↦
      ENNReal.measurable_ofReal.comp (hf_meas.comp (measurable_pi_apply a))).indicator hEu_m
  have hg₁_top (u : Fin r → ℝ) : g₁ u ≠ ⊤ := by
    by_cases hu : u ∈ Eu
    · simp only [g₁, indicator_of_mem hu]; exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
    · simp [g₁, indicator_of_notMem hu]
  let Ev : Set (Fin q → ℝ) := {v | StrictMono v ∧ ∀ b : Fin q, v b ∈ Set.Ioo y₁ y₂}
  have hEv_m : MeasurableSet Ev := by
    have heq : Ev = {v : Fin q → ℝ | StrictMono v} ∩ Set.univ.pi fun _ ↦ Set.Ioo y₁ y₂ := by
      ext v; simp [Ev]
    rw [heq]; exact TauCeti.measurableSet_setOf_strictMono.inter
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  let Ew' : Set (Fin s → ℝ) := {w' | StrictMono w' ∧ ∀ c : Fin s, w' c ∈ Set.Ioi y₂}
  let g₁₂ : (Fin (r + q) → ℝ) → ℝ≥0∞ := fun u' ↦
    g₁ (fun a ↦ u' (finSumFinEquiv (Sum.inl a))) *
      Ev.indicator (fun v ↦ ∏ b : Fin q, ENNReal.ofReal (fPos (v b)))
        (fun b ↦ u' (finSumFinEquiv (Sum.inr b)))
  have hg₁₂_m : Measurable g₁₂ :=
    (hg₁_m.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)).mul
      (((Finset.measurable_fun_prod Finset.univ fun b _ ↦
        ENNReal.measurable_ofReal.comp (hf_meas.comp (measurable_pi_apply b))).indicator hEv_m).comp
        (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
  have hg₁₂_top (u' : Fin (r + q) → ℝ) : g₁₂ u' ≠ ⊤ := by
    refine ENNReal.mul_ne_top (hg₁_top _) ?_
    by_cases hv : (fun b : Fin q ↦ u' (finSumFinEquiv (Sum.inr b))) ∈ Ev
    · simp only [indicator_of_mem hv]; exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
    · rw [indicator_of_notMem hv]; exact ENNReal.zero_ne_top
  have hcongr :
      (∫⁻ w : Fin ((r + q) + s) → ℝ,
        {w : Fin ((r + q) + s) → ℝ | StrictMono w ∧
          (∀ l : Fin ((r + q) + s), (l : ℕ) < r → w l < y₁) ∧
          (∀ l : Fin ((r + q) + s), r ≤ (l : ℕ) ∧ (l : ℕ) < r + q → y₁ < w l ∧ w l < y₂) ∧
          (∀ l : Fin ((r + q) + s), r + q ≤ (l : ℕ) → y₂ < w l)}.indicator
          (fun w ↦ ∏ l : Fin ((r + q) + s), ENNReal.ofReal (fPos (w l))) w
        ∂(Measure.pi fun _ : Fin ((r + q) + s) ↦ volume)) =
      ∫⁻ w : Fin ((r + q) + s) → ℝ, g₁₂ (fun ab ↦ w (finSumFinEquiv (Sum.inl ab))) *
        (Ew'.indicator (fun w' ↦ ∏ c : Fin s, ENNReal.ofReal (fPos (w' c)))
          (fun c ↦ w (finSumFinEquiv (Sum.inr c))))
        ∂(Measure.pi fun _ : Fin ((r + q) + s) ↦ volume) := by
    refine lintegral_congr fun w ↦ ?_
    let u : Fin r → ℝ := fun a ↦ w (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl a))))
    let v : Fin q → ℝ := fun b ↦ w (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr b))))
    let w' : Fin s → ℝ := fun c ↦ w (finSumFinEquiv (Sum.inr c))
    have hiff : (StrictMono w ∧ (∀ l : Fin ((r + q) + s), (l : ℕ) < r → w l < y₁) ∧
        (∀ l : Fin ((r + q) + s), r ≤ (l : ℕ) ∧ (l : ℕ) < r + q → y₁ < w l ∧ w l < y₂) ∧
        (∀ l : Fin ((r + q) + s), r + q ≤ (l : ℕ) → y₂ < w l)) ↔
        u ∈ Eu ∧ v ∈ Ev ∧ w' ∈ Ew' := by
      rw [strictMono_sum_iff, strictMono_sum_iff]
      refine ⟨fun ⟨⟨⟨hu, hv, _⟩, hw', _⟩, hlt, hmid, hgt⟩ ↦ ⟨⟨hu, fun a ↦ hlt _ a.2⟩,
          ⟨hv, fun b ↦ hmid _ ⟨by change r ≤ r + b.1; omega, by change r + b.1 < r + q; omega⟩⟩,
          ⟨hw', fun c ↦ hgt _ (by change r + q ≤ r + q + c.1; omega)⟩⟩,
        fun ⟨⟨hu, hult⟩, ⟨hv, hvmid⟩, ⟨hw', hwgt⟩⟩ ↦
          ⟨⟨⟨hu, hv, fun a b ↦ (hult a).trans (hvmid b).1⟩, hw', fun ab c ↦ ?_⟩,
            fun l hlr ↦ ?_, fun l hm ↦ ?_, fun l hrq ↦ ?_⟩⟩
      · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective ab
        · exact ((hult a).trans_le hy12).trans (hwgt c)
        · exact (hvmid b).2.trans (hwgt c)
      · obtain ⟨ab | c, rfl⟩ := finSumFinEquiv.surjective l
        · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective ab
          · exact hult a
          · change r + b.1 < r at hlr; omega
        · change r + q + c.1 < r at hlr; omega
      · obtain ⟨ab | c, rfl⟩ := finSumFinEquiv.surjective l
        · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective ab
          · change r ≤ a.1 ∧ a.1 < r + q at hm; omega
          · exact hvmid b
        · change r ≤ r + q + c.1 ∧ r + q + c.1 < r + q at hm; omega
      · obtain ⟨ab | c, rfl⟩ := finSumFinEquiv.surjective l
        · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective ab
          · change r + q ≤ a.1 at hrq; omega
          · change r + q ≤ r + b.1 at hrq; omega
        · exact hwgt c
    have hprod_eq : (∏ l : Fin ((r + q) + s), ENNReal.ofReal (fPos (w l))) =
        (∏ a : Fin r, ENNReal.ofReal (fPos (u a))) *
          (∏ b : Fin q, ENNReal.ofReal (fPos (v b))) *
          (∏ c : Fin s, ENNReal.ofReal (fPos (w' c))) := by
      rw [← finSumFinEquiv.prod_comp (fun l ↦ ENNReal.ofReal (fPos (w l))), Fintype.prod_sum_type,
        ← finSumFinEquiv.prod_comp
          (fun ab ↦ ENNReal.ofReal (fPos (w (finSumFinEquiv (Sum.inl ab))))),
        Fintype.prod_sum_type]
    by_cases h : u ∈ Eu ∧ v ∈ Ev ∧ w' ∈ Ew'
    · rw [indicator_of_mem (hiff.mpr h), hprod_eq]; dsimp only [g₁, g₁₂]
      rw [indicator_of_mem h.1, indicator_of_mem h.2.1, indicator_of_mem h.2.2]
    · rw [indicator_of_notMem (fun hc ↦ h (hiff.mp hc))]; dsimp only [g₁, g₁₂]
      by_cases hu : u ∈ Eu
      · by_cases hv : v ∈ Ev
        · have hw' : w' ∉ Ew' := fun hw' ↦ h ⟨hu, hv, hw'⟩
          have h0 : Ew'.indicator (fun w' ↦ ∏ c : Fin s, ENNReal.ofReal (fPos (w' c))) w' = 0 :=
            indicator_of_notMem hw' _
          rw [h0, mul_zero]
        · have h0 : Ev.indicator (fun v ↦ ∏ b : Fin q, ENNReal.ofReal (fPos (v b))) v = 0 :=
            indicator_of_notMem hv _
          rw [h0, mul_zero, zero_mul]
      · have h0 : Eu.indicator (fun u ↦ ∏ a : Fin r, ENNReal.ofReal (fPos (u a))) u = 0 :=
          indicator_of_notMem hu _
        rw [h0, zero_mul, zero_mul]
  rw [hcongr,
    lintegral_pi_split_weighted hf_meas hμ_eq g₁₂ hg₁₂_m hg₁₂_top _ measurableSet_Ioi,
    lintegral_pi_split_weighted hf_meas hμ_eq g₁ hg₁_m hg₁_top _ measurableSet_Ioo,
    lintegral_indicator hEu_m,
    show Eu = {x : Fin r → ℝ | StrictMono x ∧ ∀ m : Fin r, x m ∈ Set.Iio y₁} from rfl,
    simplex_lintegral_prod_ofReal hf_meas.aemeasurable hμ_eq r measurableSet_Iio]

private lemma lintegral_split_two_blocks {fPos : ℝ → ℝ} (hf_meas : Measurable fPos)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ_eq : μ = volume.withDensity fun t ↦ ENNReal.ofReal (fPos t))
    {m r s : ℕ} (hrs : r + s = m) (y : ℝ) :
    (∫⁻ w : Fin m → ℝ,
      {w : Fin m → ℝ | StrictMono w ∧ (∀ l : Fin m, (l : ℕ) < r → w l < y) ∧
        (∀ l : Fin m, r ≤ (l : ℕ) → y < w l)}.indicator
        (fun w ↦ ∏ l : Fin m, ENNReal.ofReal (fPos (w l))) w
      ∂(Measure.pi fun _ : Fin m ↦ volume)) =
      ENNReal.ofReal ((μ.real (Set.Iio y)) ^ r / (r.factorial : ℝ)) *
        ENNReal.ofReal ((μ.real (Set.Ioi y)) ^ s / (s.factorial : ℝ)) := by
  have h3 := lintegral_split_three_blocks hf_meas hμ_eq (q := 0) (by omega : (r + 0) + s = m)
    (le_rfl : y ≤ y)
  simp only [add_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, ENNReal.ofReal_one,
    mul_one] at h3
  refine Eq.trans ?_ h3; congr 1; ext w
  have hset_eq : (w ∈ {w : Fin m → ℝ | StrictMono w ∧ (∀ l : Fin m, (l : ℕ) < r → w l < y) ∧
      (∀ l : Fin m, r ≤ (l : ℕ) → y < w l)}) ↔
      (w ∈ {w : Fin m → ℝ | StrictMono w ∧ (∀ l : Fin m, (l : ℕ) < r → w l < y) ∧
        (∀ l : Fin m, r ≤ (l : ℕ) ∧ (l : ℕ) < r → y < w l ∧ w l < y) ∧
        (∀ l : Fin m, r ≤ (l : ℕ) → y < w l)}) :=
    ⟨fun ⟨h1, h2, h4⟩ ↦ ⟨h1, h2, fun _ h ↦ absurd h.2 (by omega), fun l h ↦ h4 l (by omega)⟩,
      fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, fun l h ↦ h4 l (by omega)⟩⟩
  by_cases hw : w ∈ {w : Fin m → ℝ | StrictMono w ∧ (∀ l : Fin m, (l : ℕ) < r → w l < y) ∧
      (∀ l : Fin m, r ≤ (l : ℕ) → y < w l)}
  · rw [indicator_of_mem hw, indicator_of_mem (hset_eq.mp hw)]
  · rw [indicator_of_notMem hw, indicator_of_notMem (fun hc ↦ hw (hset_eq.mpr hc))]

/-- **Proposition 6.6(ii) (`SamplingDistrTheory.tex`, line 873)**: for an i.i.d. sample
`X_0, ..., X_{k-1}` of absolutely continuous real random variables with common density `f`, the
`(i + 1)`-st order statistic `X_{(i)}` (`i : Fin k`) is an absolutely continuous real random
variable with density `singleOrderStatDensity k i f`. -/
theorem distribution_singleOrderStatistic_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (i : Fin k)
    {X : Fin k → Ω → ℝ} {f : ℝ → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ j, IsAbsContRealRV (X j) P f) :
    IsAbsContRealRV (fun ω ↦ TauCeti.orderStatistic i (fun j ↦ X j ω)) P
      (singleOrderStatDensity k i f) := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ m =>
    obtain ⟨fPos, F, hfPos_meas, hfPos_nn, hfPos_ae, hXPos, hF_def, hF_eq, hprob, hF_meas, _,
      hF_nonneg, hF_le_one, hμ_Iio, hμ_Ioi, _⟩ := exists_nonneg_measurable_density i hX
    have hjoint := distribution_orderStatVec_iid hindep hXPos
    let μ_f : Measure ℝ := volume.withDensity fun t ↦ ENNReal.ofReal (fPos t)
    have : IsProbabilityMeasure μ_f := hprob; have : NullSingletonClass μ_f := inferInstance
    have hcoeff_eq : (((m + 1).factorial : ℝ) / ((i.1.factorial : ℝ) * ((m - i.1).factorial : ℝ))) =
        ((i.1 + 1) * (m + 1).choose (i.1 + 1) : ℝ) := by
      have hcho := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_of_lt i.2)
      rw [show m + 1 - (i.1 + 1) = m - i.1 by omega, Nat.factorial_succ] at hcho
      have hchoR :
          ((m + 1).choose (i.1 + 1) * ((i.1 + 1) * i.1.factorial) * (m - i.1).factorial : ℝ) =
            ((m + 1).factorial : ℝ) := by exact_mod_cast hcho
      rw [div_eq_iff (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero i.1)
        (by exact_mod_cast Nat.factorial_ne_zero (m - i.1)))]; linarith
    have hdensPos_meas : Measurable (singleOrderStatDensity (m + 1) i fPos) := by
      rw [show singleOrderStatDensity (m + 1) i fPos =
          fun y ↦ ((i.1 + 1) * (m + 1).choose (i.1 + 1) : ℝ) * fPos y * F y ^ i.1 *
            (1 - F y) ^ (m + 1 - 1 - i.1) from funext fun y ↦ by
        dsimp only [singleOrderStatDensity]; rw [← hF_def y]]
      exact (((measurable_const.mul hfPos_meas).mul (hF_meas.pow_const _)).mul
        ((measurable_const.sub hF_meas).pow_const _))
    have hdens_ae : singleOrderStatDensity (m + 1) i fPos =ᵐ[volume]
        singleOrderStatDensity (m + 1) i f := by
      filter_upwards [hfPos_ae] with y hy
      dsimp only [singleOrderStatDensity]; rw [hy, ← hF_def y, hF_eq y]
    refine isAbsCont_of_pos_ae ((TauCeti.measurable_orderStatistic i).comp_aemeasurable
        (AEMeasurable.of_eval fun j ↦ (hX j).1)) hdensPos_meas
      (fun y ↦ by
        dsimp only [singleOrderStatDensity]; rw [← hF_def y]
        have := sub_nonneg.mpr (hF_le_one y); have := hF_nonneg y; have := hfPos_nn y; positivity)
      hdens_ae ?_
    ext B hB
    have hpi_meas : Measurable (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
      (EuclideanSpace.proj i).continuous.measurable
    rw [show (fun ω ↦ TauCeti.orderStatistic i (fun j ↦ X j ω)) = (EuclideanSpace.proj i) ∘
          (orderStatVec ∘ fun ω ↦ WithLp.toLp 2 (fun j : Fin (m + 1) ↦ X j ω)) from rfl,
      ← hpi_meas.aemeasurable.map_map_of_aemeasurable hjoint.1, hjoint.2.2.2,
      Measure.map_apply hpi_meas hB, withDensity_apply _ (hB.preimage hpi_meas),
      withDensity_apply _ hB, ← lintegral_indicator (hB.preimage hpi_meas)]
    let eLp := MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
    let eIns := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
    have heIns : MeasurePreserving eIns (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ))
        ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ))) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
    rw [← (volume_preserving_toLp_fin (m + 1)).lintegral_comp_emb eLp.measurableEmbedding,
      ← heIns.symm.lintegral_comp_emb eIns.symm.measurableEmbedding]
    let r : ℕ := i.1; let s : ℕ := m - i.1
    have hrs : r + s = m := Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)
    let E₂ (y : ℝ) : Set (Fin m → ℝ) :=
      {w | StrictMono w ∧ (∀ l : Fin m, (l : ℕ) < r → w l < y) ∧
        (∀ l : Fin m, r ≤ (l : ℕ) → y < w l)}
    let gTwo : ℝ × (Fin m → ℝ) → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal ((m + 1).factorial : ℝ) * ENNReal.ofReal (fPos p.1) *
        ((E₂ p.1).indicator (fun w ↦ ∏ l : Fin m, ENNReal.ofReal (fPos (w l))) p.2)
    have hgTwo_meas : Measurable gTwo := by
      have hset : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.2 ∈ E₂ p.1} := by
        rw [show {p : ℝ × (Fin m → ℝ) | p.2 ∈ E₂ p.1} =
            {p : ℝ × (Fin m → ℝ) | StrictMono (eIns.symm p)} by
          ext ⟨y, w⟩; dsimp only [E₂, r]
          simp only [mem_ofPred_eq, eIns, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv_apply, strictMono_insertNth_iff]]
        exact TauCeti.measurableSet_setOf_strictMono.preimage eIns.symm.measurable
      have hp : Measurable (fun p : ℝ × (Fin m → ℝ) ↦ ∏ l : Fin m, ENNReal.ofReal (fPos (p.2 l))) :=
        Finset.measurable_fun_prod Finset.univ fun l _ ↦
          ENNReal.measurable_ofReal.comp
            (hfPos_meas.comp ((measurable_pi_apply l).comp measurable_snd))
      have hind : Measurable (fun p : ℝ × (Fin m → ℝ) ↦
          (E₂ p.1).indicator (fun w ↦ ∏ l : Fin m, ENNReal.ofReal (fPos (w l))) p.2) := by
        convert hp.indicator hset using 1
        ext ⟨y, w⟩; by_cases h : w ∈ E₂ y
        · simp only [indicator, mem_ofPred_eq, h]
        · simp only [indicator, mem_ofPred_eq, h, ite_false]
      exact (measurable_const.mul
        (ENNReal.measurable_ofReal.comp (hfPos_meas.comp measurable_fst))).mul hind
    have hcongr_int :
        (∫⁻ p : ℝ × (Fin m → ℝ), ((EuclideanSpace.proj i) ⁻¹' B).indicator
            (fun z ↦ ENNReal.ofReal (jointOrderStatDensity (m + 1) fPos z)) (eLp (eIns.symm p))
          ∂((volume : Measure ℝ).prod (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)))) =
        ∫⁻ p in B ×ˢ Set.univ, gTwo p
          ∂((volume : Measure ℝ).prod (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ))) := by
      rw [← lintegral_indicator (hB.prod MeasurableSet.univ)]
      refine lintegral_congr fun ⟨y, w⟩ ↦ ?_
      have hmem :
          eLp (eIns.symm (y, w)) ∈ (EuclideanSpace.proj i) ⁻¹' B ↔ (y, w) ∈ B ×ˢ Set.univ := by
        simp [eLp, eIns, MeasurableEquiv.piFinSuccAbove_symm_apply]
      by_cases hyB : (y, w) ∈ B ×ˢ Set.univ
      · rw [indicator_of_mem (hmem.mpr hyB), indicator_of_mem hyB]
        dsimp only [jointOrderStatDensity, gTwo, eLp, eIns]
        simp only [MeasurableEquiv.coe_toLp, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv_apply]
        have hprod_split :
            (∏ l : Fin (m + 1), ENNReal.ofReal (fPos (Fin.insertNth (α := fun _ ↦ ℝ) i y w l))) =
              ENNReal.ofReal (fPos y) * ∏ l : Fin m, ENNReal.ofReal (fPos (w l)) := by
          rw [i.prod_univ_succAbove
            (fun l ↦ ENNReal.ofReal (fPos (Fin.insertNth (α := fun _ ↦ ℝ) i y w l)))]
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        by_cases hsm : StrictMono (Fin.insertNth (α := fun _ ↦ ℝ) i y w)
        · have hsm' : w ∈ E₂ y := (strictMono_insertNth_iff i y w).mp hsm
          split_ifs; rw [indicator_of_mem hsm', ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ hfPos_nn _), hprod_split, mul_assoc]
        · have hsm' : w ∉ E₂ y := fun hc ↦ hsm ((strictMono_insertNth_iff i y w).mpr hc)
          split_ifs; rw [ENNReal.ofReal_zero, indicator_of_notMem hsm', mul_zero]
      · rw [indicator_of_notMem (fun hm ↦ hyB (hmem.mp hm)), indicator_of_notMem hyB]
    rw [hcongr_int, setLIntegral_prod _ hgTwo_meas.aemeasurable]
    refine setLIntegral_congr_fun hB fun y _ ↦ ?_
    dsimp only [gTwo, E₂]
    have hrfac : (0 : ℝ) < r.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hsfac : (0 : ℝ) < s.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have := hfPos_nn y; have := hF_nonneg y; have := sub_nonneg.mpr (hF_le_one y)
    rw [setLIntegral_univ, lintegral_const_mul' _ _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      lintegral_split_two_blocks hfPos_meas rfl hrs y, hμ_Iio y, hμ_Ioi y,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp only [singleOrderStatDensity]; rw [← hF_def y, show m + 1 - 1 - i.1 = s from rfl]
    calc ((m + 1).factorial : ℝ) * fPos y *
          ((F y ^ r / (r.factorial : ℝ)) * ((1 - F y) ^ s / (s.factorial : ℝ)))
        = (((m + 1).factorial : ℝ) / ((r.factorial : ℝ) * (s.factorial : ℝ))) *
            fPos y * F y ^ r * (1 - F y) ^ s := by ring
      _ = ((i.1 + 1) * (m + 1).choose (i.1 + 1) : ℝ) * fPos y * F y ^ r * (1 - F y) ^ s := by
            rw [hcoeff_eq]

/-- **Proposition 6.6(iii) (`SamplingDistrTheory.tex`, line 877)**: for an i.i.d. sample
`X_0, ..., X_{k-1}` of absolutely continuous real random variables with common density `f` and
indices `i < j` in `Fin k`, `(X_{(i)}, X_{(j)})` is an absolutely continuous random vector on
`EuclideanSpace ℝ (Fin 2)` with density `bivariateOrderStatDensity k i j f`. -/
theorem distribution_bivariateOrderStatistic_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} {i j : Fin k} (hij : i < j)
    {X : Fin k → Ω → ℝ} {f : ℝ → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ m, IsAbsContRealRV (X m) P f) :
    IsAbsContRandomVec
      (fun ω ↦ WithLp.toLp 2 ![TauCeti.orderStatistic i (fun m ↦ X m ω),
        TauCeti.orderStatistic j (fun m ↦ X m ω)]) P
      (bivariateOrderStatDensity k i j f) := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k' =>
    cases k' with
    | zero => omega
    | succ m =>
      obtain ⟨fPos, F, hfPos_meas, hfPos_nn, hfPos_ae, hXPos, hF_def, hF_eq, hprob, hF_meas,
        hF_mono, hF_nonneg, hF_le_one, hμ_Iio, hμ_Ioi, hμ_Ioo⟩ :=
        exists_nonneg_measurable_density i hX
      have hjoint := distribution_orderStatVec_iid hindep hXPos
      let μ_f : Measure ℝ := volume.withDensity fun t ↦ ENNReal.ofReal (fPos t)
      have : IsProbabilityMeasure μ_f := hprob; have : NullSingletonClass μ_f := inferInstance
      let proj_ij : EuclideanSpace ℝ (Fin (m + 2)) → EuclideanSpace ℝ (Fin 2) :=
        fun z ↦ WithLp.toLp 2 ![z.ofLp i, z.ofLp j]
      have hproj_meas : Measurable proj_ij := by
        refine (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp (Measurable.of_eval fun l ↦ ?_)
        fin_cases l <;> exact (EuclideanSpace.proj _).continuous.measurable
      have hdensPos_meas : Measurable (bivariateOrderStatDensity (m + 2) i j fPos) := by
        have hp0 : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) :=
          (EuclideanSpace.proj 0).continuous.measurable
        have hp1 : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) :=
          (EuclideanSpace.proj 1).continuous.measurable
        rw [show bivariateOrderStatDensity (m + 2) i j fPos =
            fun y : EuclideanSpace ℝ (Fin 2) ↦ if y.ofLp 0 < y.ofLp 1 then
              (((m + 2).factorial : ℝ) / ((i.1.factorial * (j.1 - i.1 - 1).factorial *
                (m + 2 - 1 - j.1).factorial : ℕ) : ℝ)) * fPos (y.ofLp 0) * fPos (y.ofLp 1) *
                F (y.ofLp 0) ^ i.1 * (F (y.ofLp 1) - F (y.ofLp 0)) ^ (j.1 - i.1 - 1) *
                (1 - F (y.ofLp 1)) ^ (m + 2 - 1 - j.1) else 0 from funext fun y ↦ by
          dsimp only [bivariateOrderStatDensity]; rw [← hF_def (y.ofLp 0), ← hF_def (y.ofLp 1)]]
        exact ((((((measurable_const.mul (hfPos_meas.comp hp0)).mul (hfPos_meas.comp hp1)).mul
          ((hF_meas.comp hp0).pow_const _)).mul
          (((hF_meas.comp hp1).sub (hF_meas.comp hp0)).pow_const _)).mul
          ((measurable_const.sub (hF_meas.comp hp1)).pow_const _))).piecewise
          (measurableSet_lt hp0 hp1) measurable_const
      have hdens_ae : bivariateOrderStatDensity (m + 2) i j fPos =ᵐ[volume]
          bivariateOrderStatDensity (m + 2) i j f := by
        have hall0 : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
            fPos (y.ofLp 0) = f (y.ofLp 0) := ((Measure.quasiMeasurePreserving_eval _ 0).comp
          (volume_preserving_toLp_fin 2).symm.quasiMeasurePreserving).ae hfPos_ae
        have hall1 : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
            fPos (y.ofLp 1) = f (y.ofLp 1) := ((Measure.quasiMeasurePreserving_eval _ 1).comp
          (volume_preserving_toLp_fin 2).symm.quasiMeasurePreserving).ae hfPos_ae
        filter_upwards [hall0, hall1] with y hy0 hy1
        dsimp only [bivariateOrderStatDensity]; split_ifs
        · rw [hy0, hy1, ← hF_def _, ← hF_def _, hF_eq _, hF_eq _]
        · rfl
      refine isAbsCont_of_pos_ae (hproj_meas.comp_aemeasurable hjoint.1) hdensPos_meas
        (fun y ↦ by
          dsimp only [bivariateOrderStatDensity]; rw [← hF_def (y.ofLp 0), ← hF_def (y.ofLp 1)]
          split_ifs with hy01
          · have := hF_nonneg (y.ofLp 0); have := sub_nonneg.mpr (hF_mono hy01.le)
            have := sub_nonneg.mpr (hF_le_one (y.ofLp 1))
            have := hfPos_nn (y.ofLp 0); have := hfPos_nn (y.ofLp 1); positivity
          · exact le_rfl)
        hdens_ae ?_
      ext B hB
      rw [show (fun ω ↦ WithLp.toLp 2 ![TauCeti.orderStatistic i (fun l ↦ X l ω),
            TauCeti.orderStatistic j (fun l ↦ X l ω)]) =
          proj_ij ∘ (orderStatVec ∘ fun ω ↦ WithLp.toLp 2 (fun l : Fin (m + 2) ↦ X l ω)) from rfl,
        ← hproj_meas.aemeasurable.map_map_of_aemeasurable hjoint.1, hjoint.2.2.2,
        Measure.map_apply hproj_meas hB, withDensity_apply _ (hB.preimage hproj_meas),
        withDensity_apply _ hB, ← lintegral_indicator (hB.preimage hproj_meas)]
      let eLp := MeasurableEquiv.toLp 2 (Fin (m + 2) → ℝ)
      let i' : Fin (m + 1) := ⟨i.1, by omega⟩
      have hji' : j.succAbove i' = i := by
        have h := Fin.succAbove_of_castSucc_lt j i' (by simpa [i'] using hij); simpa [i'] using h
      let eIns₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) j
      have heIns₁ : MeasurePreserving eIns₁
          (Measure.pi fun _ : Fin (m + 2) ↦ (volume : Measure ℝ))
          ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ))) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) j
      let eIns₂ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i'
      rw [← (volume_preserving_toLp_fin (m + 2)).lintegral_comp_emb eLp.measurableEmbedding,
        ← heIns₁.symm.lintegral_comp_emb eIns₁.symm.measurableEmbedding]
      let r : ℕ := i.1; let q : ℕ := j.1 - i.1 - 1; let s : ℕ := m + 1 - j.1
      have hrqs : (r + q) + s = m := by have := j.2; have := hij; dsimp [r, q, s]; omega
      have hrq_eq : r + q = j.1 - 1 := by dsimp only [r, q]; omega
      let E₃ (y₁ y₂ : ℝ) : Set (Fin m → ℝ) :=
        {w | StrictMono w ∧ (∀ u : Fin m, (u : ℕ) < r → w u < y₁) ∧
          (∀ u : Fin m, r ≤ (u : ℕ) ∧ (u : ℕ) < r + q → y₁ < w u ∧ w u < y₂) ∧
          (∀ u : Fin m, r + q ≤ (u : ℕ) → y₂ < w u)}
      have hmeas_lhs : Measurable (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ (proj_ij ⁻¹' B).indicator
          (fun z ↦ ENNReal.ofReal (jointOrderStatDensity (m + 2) fPos z)) (eLp (eIns₁.symm p))) :=
        ((ENNReal.measurable_ofReal.comp (measurable_jointOrderStatDensity hfPos_meas)).indicator
          (hB.preimage hproj_meas)).comp (eLp.measurable.comp eIns₁.symm.measurable)
      rw [lintegral_prod _ hmeas_lhs.aemeasurable]
      let ins2 (y₂ y₁ : ℝ) (w : Fin m → ℝ) : Fin (m + 2) → ℝ :=
        Fin.insertNth (α := fun _ ↦ ℝ) j y₂ (Fin.insertNth (α := fun _ ↦ ℝ) i' y₁ w)
      have hins2_i (y₂ y₁ : ℝ) (w : Fin m → ℝ) : ins2 y₂ y₁ w i = y₁ := by
        dsimp only [ins2]; rw [← hji', Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
      have hins2_j (y₂ y₁ : ℝ) (w : Fin m → ℝ) : ins2 y₂ y₁ w j = y₂ :=
        Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j y₂ _
      have hstep_y₂ (y₂ : ℝ) :
          (∫⁻ x' : Fin (m + 1) → ℝ, (proj_ij ⁻¹' B).indicator
            (fun z ↦ ENNReal.ofReal (jointOrderStatDensity (m + 2) fPos z))
            (eLp (eIns₁.symm (y₂, x')))
            ∂(Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ))) =
            ∫⁻ y₁ : ℝ,
              B.indicator (fun z ↦ ENNReal.ofReal (bivariateOrderStatDensity (m + 2) i j fPos z))
                (WithLp.toLp 2 ![y₁, y₂]) := by
        have heIns₂ : MeasurePreserving eIns₂
            (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ))
            ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ))) :=
          volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i'
        rw [← heIns₂.symm.lintegral_comp_emb eIns₂.symm.measurableEmbedding,
          lintegral_prod (fun a : ℝ × (Fin m → ℝ) ↦ (proj_ij ⁻¹' B).indicator
            (fun z ↦ ENNReal.ofReal (jointOrderStatDensity (m + 2) fPos z))
            (eLp (eIns₁.symm (y₂, eIns₂.symm a))))
            (hmeas_lhs.comp (measurable_const.prodMk eIns₂.symm.measurable)).aemeasurable]
        refine lintegral_congr fun y₁ ↦ ?_
        by_cases hyB : WithLp.toLp 2 ![y₁, y₂] ∈ B
        · rw [indicator_of_mem hyB]
          have hcongr_w : (∫⁻ w : Fin m → ℝ, (proj_ij ⁻¹' B).indicator
              (fun z ↦ ENNReal.ofReal (jointOrderStatDensity (m + 2) fPos z))
              (eLp (eIns₁.symm (y₂, eIns₂.symm (y₁, w))))
              ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ))) =
              ∫⁻ w : Fin m → ℝ, (if y₁ < y₂ then ENNReal.ofReal ((m + 2).factorial : ℝ) *
                ENNReal.ofReal (fPos y₁) * ENNReal.ofReal (fPos y₂) *
                ((E₃ y₁ y₂).indicator (fun w ↦ ∏ u : Fin m, ENNReal.ofReal (fPos (w u))) w)
                else 0) ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) := by
            refine lintegral_congr fun w ↦ ?_
            have hsym : eIns₁.symm (y₂, eIns₂.symm (y₁, w)) = ins2 y₂ y₁ w := rfl
            have hmem : eLp (eIns₁.symm (y₂, eIns₂.symm (y₁, w))) ∈ proj_ij ⁻¹' B := by
              rw [hsym]; change WithLp.toLp 2 ![ins2 y₂ y₁ w i, ins2 y₂ y₁ w j] ∈ B
              rw [hins2_i, hins2_j]; exact hyB
            rw [indicator_of_mem hmem, hsym]; dsimp only [jointOrderStatDensity, eLp]
            simp only [MeasurableEquiv.coe_toLp]
            have hprod_split :
                (∏ l : Fin (m + 2), ENNReal.ofReal (fPos (ins2 y₂ y₁ w l))) =
                  ENNReal.ofReal (fPos y₁) * ENNReal.ofReal (fPos y₂) *
                    ∏ u : Fin m, ENNReal.ofReal (fPos (w u)) := by
              dsimp only [ins2]
              rw [j.prod_univ_succAbove (fun l ↦ ENNReal.ofReal (fPos
                (Fin.insertNth (α := fun _ ↦ ℝ) j y₂
                  (Fin.insertNth (α := fun _ ↦ ℝ) i' y₁ w) l)))]
              simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
              rw [i'.prod_univ_succAbove
                (fun l ↦ ENNReal.ofReal (fPos (Fin.insertNth (α := fun _ ↦ ℝ) i' y₁ w l)))]
              simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; ring
            change ENNReal.ofReal (if StrictMono (ins2 y₂ y₁ w) then
              ((m + 2).factorial : ℝ) * ∏ l : Fin (m + 2), fPos (ins2 y₂ y₁ w l) else 0) = _
            by_cases hy12 : y₁ < y₂
            · by_cases hsm : StrictMono (ins2 y₂ y₁ w)
              · have hsm' : w ∈ E₃ y₁ y₂ := by
                  dsimp only [E₃]; rw [mem_ofPred_eq, hrq_eq]; dsimp only [r]
                  exact ((strictMono_insertNth_two_iff hij y₁ y₂ w).mp hsm).2
                split_ifs; rw [indicator_of_mem hsm', ENNReal.ofReal_mul (by positivity),
                  ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ hfPos_nn _),
                  hprod_split, mul_assoc, mul_assoc, ← mul_assoc]
              · have hsm' : w ∉ E₃ y₁ y₂ := by
                  dsimp only [E₃]; rw [mem_ofPred_eq, hrq_eq]; dsimp only [r]
                  exact fun hc ↦ hsm ((strictMono_insertNth_two_iff hij y₁ y₂ w).mpr ⟨hy12, hc⟩)
                split_ifs; rw [ENNReal.ofReal_zero, indicator_of_notMem hsm', mul_zero]
            · have hsm : ¬ StrictMono (ins2 y₂ y₁ w) :=
                fun hc ↦ hy12 ((strictMono_insertNth_two_iff hij y₁ y₂ w).mp hc).1
              split_ifs; exact ENNReal.ofReal_zero
          rw [hcongr_w]; by_cases hy12 : y₁ < y₂
          · simp only [hy12, ite_true]; dsimp only [bivariateOrderStatDensity, E₃]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hy12, ite_true]
            rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
                ENNReal.ofReal_ne_top),
              lintegral_split_three_blocks hfPos_meas rfl hrqs hy12.le,
              hμ_Iio y₁, hμ_Ioo y₁ y₂ hy12.le, hμ_Ioi y₂]
            have := hfPos_nn y₁; have := hfPos_nn y₂; have := hF_nonneg y₁
            have := sub_nonneg.mpr (hF_mono hy12.le); have := sub_nonneg.mpr (hF_le_one y₂)
            have : (0 : ℝ) < r.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
            have : (0 : ℝ) < q.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
            have : (0 : ℝ) < s.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [← hF_def y₁, ← hF_def y₂, show m + 2 - 1 - j.1 = s from rfl]
            dsimp only [r, q]; push_cast; ring
          · simp only [hy12, ite_false, lintegral_zero]; dsimp only [bivariateOrderStatDensity]
            simp [hy12]
        · rw [indicator_of_notMem hyB, ← lintegral_zero]
          refine lintegral_congr fun w ↦ indicator_of_notMem (fun hm ↦ hyB ?_) _
          have hsym : eIns₁.symm (y₂, eIns₂.symm (y₁, w)) = ins2 y₂ y₁ w := rfl
          rw [hsym] at hm; change WithLp.toLp 2 ![ins2 y₂ y₁ w i, ins2 y₂ y₁ w j] ∈ B at hm
          rwa [hins2_i, hins2_j] at hm
      simp_rw [hstep_y₂]
      let e2 := (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
      have he2 : MeasurePreserving e2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) volume :=
        (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans (volume_preserving_toLp_fin 2)
      have hmeas_e2 : Measurable (fun p : ℝ × ℝ ↦
          (B.indicator (fun z ↦ ENNReal.ofReal (bivariateOrderStatDensity (m + 2) i j fPos z)))
            (e2 p)) :=
        ((ENNReal.measurable_ofReal.comp hdensPos_meas).indicator hB).comp e2.measurable
      rw [← lintegral_indicator hB, ← he2.lintegral_comp_emb e2.measurableEmbedding,
        lintegral_prod _ hmeas_e2.aemeasurable,
        MeasureTheory.lintegral_lintegral_swap (f := fun y₁ y₂ ↦
          (B.indicator (fun z ↦ ENNReal.ofReal (bivariateOrderStatDensity (m + 2) i j fPos z)))
            (e2 (y₁, y₂))) hmeas_e2.aemeasurable]
      refine lintegral_congr fun y₂ ↦ lintegral_congr fun y₁ ↦ ?_
      rw [show e2 (y₁, y₂) = WithLp.toLp 2 ![y₁, y₂] by ext l; fin_cases l <;> rfl]

end MarginalOrderStatDensities

end Papers.arxiv_2110_01441
