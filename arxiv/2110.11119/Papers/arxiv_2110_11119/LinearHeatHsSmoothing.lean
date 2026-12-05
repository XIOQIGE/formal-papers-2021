module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhael Balabane, "On the Burgers dynamical
   system with an external force and its Koopman decomposition", arXiv:2110.11119,
   https://arxiv.org/abs/2110.11119. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.DirichletSpectrum
public import Papers.arxiv_2110_11119.SturmLiouvilleBasis
public import Papers.arxiv_2110_11119.SturmLiouvilleGroundState

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Arbitrary-Order Sobolev Regularizing Estimates for the Linear Heat Semigroup

This module establishes the exact Hilbert norm formula on `H^s(0, 1)` for $C^s([0, 1])$
functions, proves a uniform elliptic regularity bound for finite linear combinations of
Sturm--Liouville eigenfunctions, constructs the regularizing linear heat semigroup
`linearHeatFlowHs : L²(0, 1) →L[ℝ] H^s(0, 1)` for $t > 0$, identifies its `L²(0, 1)` value
with `TauCeti.PDE.modalParabolicSemigroup`, and proves the arbitrary-order smoothing estimate
$\|v(t, \cdot)\|_{H^s(0, 1)} \le (C_s / \sqrt{t^s}) \|u_0\|_{L^2(0, 1)}$ for all $t > 0$ and
$s \in \mathbb{N}$, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2110.11119».exists_hs_of_contDiffOn`, `Papers.«arxiv-2110.11119».hsOfContDiffOn`,
  `Papers.«arxiv-2110.11119».norm_sq_hsOfContDiffOn`, `Papers.«arxiv-2110.11119».eigenfuncHs`,
  `Papers.«arxiv-2110.11119».value_eigenfuncHs`
* `Papers.«arxiv-2110.11119».exists_finiteMode_hs_bound`,
  `Papers.«arxiv-2110.11119».hsModeBound`, `Papers.«arxiv-2110.11119».hsModeBound_pos`,
  `Papers.«arxiv-2110.11119».norm_sum_eigenfuncHs_sq_le`
* `Papers.«arxiv-2110.11119».one_add_pow_mul_exp_neg_two_mul_le`,
  `Papers.«arxiv-2110.11119».linearHeatFlowHs`,
  `Papers.«arxiv-2110.11119».hasSum_linearHeatFlowHs`,
  `Papers.«arxiv-2110.11119».value_linearHeatFlowHs`,
  `Papers.«arxiv-2110.11119».norm_linearHeatFlowHs_le`,
  `Papers.«arxiv-2110.11119».exists_const_norm_linearHeatFlowHs_le`

## Source correspondence

`main.tex` (`arXiv:2110.11119v1`):
* Section 4.1.1 `\label{sssHest}` (lines 220--222): arbitrary-order Sobolev smoothing
  estimate $\|v(t, \cdot)\|_{H^s} \le (C_s / \sqrt{t^s}) \|u_0\|_{L^2}$ for $t > 0$ and
  $s \in \mathbb{N}$.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2110_11119

/-! ### 1. Exact `H^s(0, 1)` Hilbert Norm Formula for `C^s([0, 1])` Functions -/

section HsNormOfContDiffOn

private lemma memLp_iteratedFDeriv_of_contDiffOn {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc (0 : ℝ) 1)) {i : ℕ} (hi : i ≤ k) :
    MemLp (iteratedFDeriv ℝ i f) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hmem : MemLp (iteratedFDerivWithin ℝ i f (Icc (0 : ℝ) 1)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi)
      (uniqueDiffOn_Icc zero_lt_one)).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  refine MemLp.ae_eq ?_ hmem
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hcd : ContDiffAt ℝ i f x :=
    ((hf.of_le (by exact_mod_cast hi)) x (Ioo_subset_Icc_self hx)).contDiffAt
      (Icc_mem_nhds hx.1 hx.2)
  exact iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc zero_lt_one) hcd
    (Ioo_subset_Icc_self hx)

/-- Every `C^k([0, 1])` function represents an element of `HsUnitInterval k`. -/
theorem exists_hs_of_contDiffOn (k : ℕ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Icc (0 : ℝ) 1)) :
    ∃ u : HsUnitInterval k,
      (TauCeti.Wkp.value k u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f :=
  TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn k (hf.mono Ioo_subset_Icc_self)
    fun _ hi ↦ memLp_iteratedFDeriv_of_contDiffOn hf hi

/-- Canonical lift of a `C^k([0, 1])` function to `HsUnitInterval k`. -/
def hsOfContDiffOn (k : ℕ) (f : ℝ → ℝ) (hf : ContDiffOn ℝ k f (Icc (0 : ℝ) 1)) :
    HsUnitInterval k := (exists_hs_of_contDiffOn k hf).choose

/-- Unfolding identity for `hsOfContDiffOn`. -/
theorem hsOfContDiffOn_def (k : ℕ) (f : ℝ → ℝ) (hf : ContDiffOn ℝ k f (Icc (0 : ℝ) 1)) :
    hsOfContDiffOn k f hf = (exists_hs_of_contDiffOn k hf).choose := by rfl

/-- Almost everywhere on `(0, 1)`, the value of `hsOfContDiffOn k f hf` agrees with `f`. -/
theorem value_hsOfContDiffOn_ae (k : ℕ) (f : ℝ → ℝ) (hf : ContDiffOn ℝ k f (Icc (0 : ℝ) 1)) :
    (TauCeti.Wkp.value k (hsOfContDiffOn k f hf) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] f := (exists_hs_of_contDiffOn k hf).choose_spec

/-- Congruence of `hsOfContDiffOn` under almost-everywhere equality on `(0, 1)`. -/
theorem hsOfContDiffOn_eq_of_ae_eq {k : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc (0 : ℝ) 1)) (hg : ContDiffOn ℝ k g (Icc (0 : ℝ) 1))
    (hfg : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g) :
    hsOfContDiffOn k f hf = hsOfContDiffOn k g hg :=
  TauCeti.Wkp.ext k <| Lp.ext <| (value_hsOfContDiffOn_ae k f hf).trans
    (hfg.trans (value_hsOfContDiffOn_ae k g hg).symm)

/-- Congruence of `hsOfContDiffOn` under pointwise equality on `[0, 1]`. -/
theorem hsOfContDiffOn_congr {k : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc (0 : ℝ) 1)) (hg : ContDiffOn ℝ k g (Icc (0 : ℝ) 1))
    (hfg : EqOn f g (Icc (0 : ℝ) 1)) : hsOfContDiffOn k f hf = hsOfContDiffOn k g hg :=
  hsOfContDiffOn_eq_of_ae_eq hf hg
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ hfg (Ioo_subset_Icc_self hx))

/-- Compatibility of `hsOfContDiffOn` with `TauCeti.Wkp.lowerOrder`. -/
theorem lowerOrder_hsOfContDiffOn (k : ℕ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f (Icc (0 : ℝ) 1)) :
    TauCeti.Wkp.lowerOrder k (hsOfContDiffOn (k + 1) f hf) =
      hsOfContDiffOn k f (hf.of_le (by exact_mod_cast Nat.le_succ k)) := by
  apply TauCeti.Wkp.ext k; apply Lp.ext; rw [← TauCeti.Wkp.value_succ]
  exact (value_hsOfContDiffOn_ae (k + 1) f hf).trans
    (value_hsOfContDiffOn_ae k f (hf.of_le (by exact_mod_cast Nat.le_succ k))).symm

/-- Additivity of `hsOfContDiffOn`. -/
theorem hsOfContDiffOn_add (k : ℕ) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc (0 : ℝ) 1)) (hg : ContDiffOn ℝ k g (Icc (0 : ℝ) 1)) :
    hsOfContDiffOn k (f + g) (hf.add hg) = hsOfContDiffOn k f hf + hsOfContDiffOn k g hg := by
  apply TauCeti.Wkp.ext k; apply Lp.ext; rw [TauCeti.Wkp.value_add]
  filter_upwards [value_hsOfContDiffOn_ae k (f + g) (hf.add hg),
    Lp.coeFn_add (TauCeti.Wkp.value k (hsOfContDiffOn k f hf))
      (TauCeti.Wkp.value k (hsOfContDiffOn k g hg)),
    value_hsOfContDiffOn_ae k f hf, value_hsOfContDiffOn_ae k g hg] with x hx ha hfx hgx
  rw [hx, ha, Pi.add_apply, Pi.add_apply, hfx, hgx]

/-- Scalar homogeneity of `hsOfContDiffOn`. -/
theorem hsOfContDiffOn_smul (k : ℕ) (c : ℝ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc (0 : ℝ) 1)) :
    hsOfContDiffOn k (c • f) (contDiffOn_const.smul hf) = c • hsOfContDiffOn k f hf := by
  apply TauCeti.Wkp.ext k; apply Lp.ext; rw [TauCeti.Wkp.value_smul]
  filter_upwards [value_hsOfContDiffOn_ae k (c • f) (contDiffOn_const.smul hf),
    Lp.coeFn_smul c (TauCeti.Wkp.value k (hsOfContDiffOn k f hf)),
    value_hsOfContDiffOn_ae k f hf] with x hx hs hfx
  rw [hx, hs, Pi.smul_apply, Pi.smul_apply, hfx]

/-- Finite-sum linearity of `hsOfContDiffOn`. -/
theorem hsOfContDiffOn_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, ContDiffOn ℝ k (f i) (Icc (0 : ℝ) 1)) :
    hsOfContDiffOn k (fun x ↦ ∑ i ∈ s, f i x) (ContDiffOn.sum fun i _ ↦ hf i) =
      ∑ i ∈ s, hsOfContDiffOn k (f i) (hf i) := by
  apply TauCeti.Wkp.ext k; apply Lp.ext
  filter_upwards [value_hsOfContDiffOn_ae k (fun x ↦ ∑ i ∈ s, f i x) _,
    TauCeti.Wkp.value_finsetSum_ae k s fun i ↦ hsOfContDiffOn k (f i) (hf i),
    (Filter.eventually_all_finset s).2 fun i _ ↦
      value_hsOfContDiffOn_ae k (f i) (hf i)] with x hx hsum hfi
  rw [hx, hsum]; exact Finset.sum_congr rfl fun i hi ↦ (hfi i hi).symm

/-- Exact Hilbert norm formula on `HsUnitInterval k` for a `C^k([0, 1])` function:
`‖hsOfContDiffOn k f hf‖ ^ 2 = ∑ i ∈ range (k + 1), ∫ x in 0..1, f^{(i)}(x)^2`. -/
theorem norm_sq_hsOfContDiffOn (k : ℕ) (f : ℝ → ℝ) (hf : ContDiffOn ℝ k f (Icc (0 : ℝ) 1)) :
    ‖hsOfContDiffOn k f hf‖ ^ 2 = ∑ i ∈ Finset.range (k + 1),
      ∫ x in (0 : ℝ)..1, iteratedDerivWithin i f (Icc (0 : ℝ) 1) x ^ 2 := by
  induction k with
  | zero =>
    have hval : hsOfContDiffOn 0 f hf = l2OfContinuousOn f hf.continuousOn := by
      apply Lp.ext; rw [← TauCeti.Wkp.value_zero (hsOfContDiffOn 0 f hf)]
      exact (value_hsOfContDiffOn_ae 0 f hf).trans
        (coeFn_l2OfContinuousOn f hf.continuousOn).symm
    rw [Finset.sum_range_one, hval, norm_l2OfContinuousOn_sq f hf.continuousOn,
      iteratedDerivWithin_zero]
  | succ k ih =>
    rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k
        (hsOfContDiffOn (k + 1) f hf),
      lowerOrder_hsOfContDiffOn k f hf, ih (hf.of_le (by exact_mod_cast Nat.le_succ k)),
      Finset.sum_range_succ _ (k + 1)]
    congr 1
    set g : ℝ → ℝ := iteratedDerivWithin (k + 1) f (Icc (0 : ℝ) 1)
    have hg : ContinuousOn g (Icc (0 : ℝ) 1) :=
      hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)
    have hgrad : ‖TauCeti.Wkp.iteratedGradient k (hsOfContDiffOn (k + 1) f hf)‖ =
        ‖l2OfContinuousOn g hg‖ := by
      rw [TauCeti.Wkp.norm_iteratedGradient_eq_lpNorm_of_contDiffOn k
          (hsOfContDiffOn (k + 1) f hf) (hf.mono Ioo_subset_Icc_self)
          (value_hsOfContDiffOn_ae (k + 1) f hf),
        Lp.norm_eq_lpNorm_of_ae_eq (coeFn_l2OfContinuousOn g hg), lpNorm, lpNorm]
      refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
        (memLp_iteratedFDeriv_of_contDiffOn hf le_rfl).aestronglyMeasurable
        ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hcd : ContDiffAt ℝ (k + 1 : ℕ) f x :=
        (hf x (Ioo_subset_Icc_self hx)).contDiffAt (Icc_mem_nhds hx.1 hx.2)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hcd
          (Ioo_subset_Icc_self hx)]
    rw [hgrad, norm_l2OfContinuousOn_sq g hg]

/-- The `n`-th Sturm--Liouville eigenfunction lifted to `HsUnitInterval s`. -/
def eigenfuncHs (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (s n : ℕ) : HsUnitInterval s :=
  hsOfContDiffOn s (eigenfunc V n) ((contDiffOn_eigenfunc hV n).of_le (by simp))

/-- Unfolding identity for `eigenfuncHs`. -/
theorem eigenfuncHs_def (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (s n : ℕ) :
    eigenfuncHs V hV s n =
      hsOfContDiffOn s (eigenfunc V n) ((contDiffOn_eigenfunc hV n).of_le (by simp)) := by rfl

/-- The `L²(0, 1)` value projection of `eigenfuncHs V hV s n` is `eigenfuncL2 V n`. -/
theorem value_eigenfuncHs {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (s n : ℕ) :
    TauCeti.Wkp.value s (eigenfuncHs V hV s n) = eigenfuncL2 V n := by
  apply Lp.ext
  refine (value_hsOfContDiffOn_ae s (eigenfunc V n) _).trans ?_
  filter_upwards [value_ae_eq_evalH1 (eigenfuncH1 V n)] with x hx
  rw [eigenfuncL2_def, hx, eigenfunc_apply]

/-- At order `0`, `eigenfuncHs V hV 0 n` equals `eigenfuncL2 V n`. -/
theorem eigenfuncHs_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ) :
    eigenfuncHs V hV 0 n = eigenfuncL2 V n := by
  rw [← TauCeti.Wkp.value_zero (eigenfuncHs V hV 0 n), value_eigenfuncHs hV 0 n]

/-- At order `1`, `eigenfuncHs V hV 1 n` equals `eigenfuncH1 V n`. -/
theorem eigenfuncHs_one {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ) :
    eigenfuncHs V hV 1 n = eigenfuncH1 V n := by
  apply TauCeti.Wkp.ext 1
  rw [value_eigenfuncHs hV 1 n,
    TauCeti.Wkp.value_one (mu := volume) (Omega := unitOpenInterval) (p := 2)
      (eigenfuncH1 V n : HsUnitInterval 1), ← eigenfuncL2_def]

end HsNormOfContDiffOn

/-! ### 2. Uniform Finite-Mode Elliptic Regularity Bound -/

section FiniteModeRegularity

private lemma contDiffOn_sum_eigenfunc {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (F : Finset ℕ) (β : ℕ → ℝ) :
    ContDiffOn ℝ ∞ (fun x ↦ ∑ n ∈ F, β n * eigenfunc V n x) (Icc (0 : ℝ) 1) :=
  ContDiffOn.sum fun n _ ↦ contDiffOn_const.mul (contDiffOn_eigenfunc hV n)

private lemma hsOfContDiffOn_sum_eigenfunc {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (s : ℕ) (F : Finset ℕ) (β : ℕ → ℝ) :
    hsOfContDiffOn s (fun x ↦ ∑ n ∈ F, β n * eigenfunc V n x)
        ((contDiffOn_sum_eigenfunc hV F β).of_le (by simp)) =
      ∑ n ∈ F, β n • eigenfuncHs V hV s n := by
  have h1 := hsOfContDiffOn_sum s F (fun n x ↦ β n * eigenfunc V n x)
    fun n ↦ contDiffOn_const.mul ((contDiffOn_eigenfunc hV n).of_le (by simp))
  refine (hsOfContDiffOn_congr _ _ fun _ _ ↦ rfl).trans (h1.trans (Finset.sum_congr rfl ?_))
  intro n _
  have hc : ContDiffOn ℝ s (β n • eigenfunc V n) (Icc (0 : ℝ) 1) :=
    contDiffOn_const.smul ((contDiffOn_eigenfunc hV n).of_le (by simp))
  exact (hsOfContDiffOn_congr _ hc fun _ _ ↦ rfl).trans <|
    (hsOfContDiffOn_smul s (β n) ((contDiffOn_eigenfunc hV n).of_le (by simp))).trans
      (congrArg (β n • ·) (eigenfuncHs_def V hV s n).symm)

private lemma iteratedDerivWithin_two_sum_eigenfunc {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (F : Finset ℕ) (α : ℕ → ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin 2 (fun y ↦ ∑ n ∈ F, α n * eigenfunc V n y) (Icc (0 : ℝ) 1) x =
      V x * (∑ n ∈ F, α n * eigenfunc V n x) -
        ∑ n ∈ F, (eigenval V n * α n) * eigenfunc V n x := by
  rw [iteratedDerivWithin_fun_sum hx (uniqueDiffOn_Icc zero_lt_one) fun n _ ↦
    (contDiffOn_const.mul ((contDiffOn_eigenfunc hV n).of_le (by simp))) x hx]
  have hterm : ∀ n ∈ F,
      iteratedDerivWithin 2 (fun y ↦ α n * eigenfunc V n y) (Icc (0 : ℝ) 1) x =
        α n * (V x * eigenfunc V n x - eigenval V n * eigenfunc V n x) := fun n _ ↦ by
    rw [iteratedDerivWithin_const_mul_field, show (2 : ℕ) = 1 + 1 from rfl,
      iteratedDerivWithin_succ', iteratedDerivWithin_one]
    congr 1; linarith [secondDerivWithin_eigenfunc_sub_mul_eq hV n hx]
  rw [Finset.sum_congr rfl hterm]; simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun n _ ↦ by ring

private lemma finiteMode_hs_bound_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (F : Finset ℕ) (α : ℕ → ℝ) : ‖∑ n ∈ F, α n • eigenfuncHs V hV 0 n‖ ^ 2 ≤
      1 ^ 2 * ∑ n ∈ F, (1 + eigenval V n) ^ 0 * α n ^ 2 := by
  have hw : ∑ n ∈ F, α n • eigenfuncHs V hV 0 n = ∑ n ∈ F, α n • eigenfuncL2 V n :=
    Finset.sum_congr rfl fun n _ ↦ by rw [eigenfuncHs_zero hV n]
  have hsq : ‖∑ n ∈ F, α n • eigenfuncL2 V n‖ ^ 2 = ∑ n ∈ F, α n ^ 2 := by
    classical
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        norm_eigenfuncL2 hV k, one_pow, mul_one, sq]
    · intro l _ hlk
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        inner_eigenfuncL2_eq_zero hV hlk.symm, mul_zero, mul_zero]
    · intro hk'; exact absurd hk hk'
  rw [hw, hsq]; simp only [one_pow, pow_zero, one_mul, le_refl]

private lemma finiteMode_hs_bound_one {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (F : Finset ℕ) (α : ℕ → ℝ) : ‖∑ n ∈ F, α n • eigenfuncHs V hV 1 n‖ ^ 2 ≤
      Real.sqrt (min 1 (infPot V))⁻¹ ^ 2 * ∑ n ∈ F, (1 + eigenval V n) ^ 1 * α n ^ 2 := by
  let w : H1UnitInterval := ∑ n ∈ F, α n • eigenfuncH1 V n
  have hsum : ∑ n ∈ F, α n • eigenfuncHs V hV 1 n = (w : HsUnitInterval 1) := by
    apply TauCeti.Wkp.ext 1
    rw [← TauCeti.Wkp.valueL_apply, map_sum, TauCeti.Wkp.value_one (mu := volume)
      (Omega := unitOpenInterval) (p := 2) (w : HsUnitInterval 1)]
    dsimp only [w]; rw [← TauCeti.W1p.valueL_apply, map_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [map_smul, map_smul, TauCeti.Wkp.valueL_apply, TauCeti.W1p.valueL_apply,
        value_eigenfuncHs hV 1 n, eigenfuncL2_def]
  have hnorm : ‖∑ n ∈ F, α n • eigenfuncHs V hV 1 n‖ = ‖w‖ := (congrArg norm hsum).trans rfl
  set γ : ℝ := min 1 (infPot V)
  have hγ : 0 < γ := lt_min zero_lt_one hV.infPot_pos
  have hcoerc := min_one_infPot_mul_norm_sq_le_schrodingerForm hV w
  rw [schrodingerForm_sum_eigen hV F (eigenval V) (eigenfuncH1 V)
      (fun n _ ↦ schrodingerForm_eigenfuncH1_self hV n)
      (fun m _ n _ hmn ↦ schrodingerForm_eigenfuncH1_eq_zero hV hmn) α] at hcoerc
  have hbound : ‖w‖ ^ 2 ≤ γ⁻¹ * ∑ n ∈ F, eigenval V n * α n ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcoerc (inv_pos.mpr hγ).le
    rwa [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul] at hmul
  have hsum_le : ∑ n ∈ F, eigenval V n * α n ^ 2 ≤
      ∑ n ∈ F, (1 + eigenval V n) ^ 1 * α n ^ 2 := Finset.sum_le_sum fun n _ ↦ by
    rw [pow_one]; exact mul_le_mul_of_nonneg_right (by linarith [eigenval_pos hV n]) (sq_nonneg _)
  rw [hnorm, Real.sq_sqrt (inv_pos.mpr hγ).le]
  exact hbound.trans (mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hγ).le)

private lemma finiteMode_hs_bound_succ_succ {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (k : ℕ) {B₁ B₀ : ℝ}
    (hB₁ : ∀ (F : Finset ℕ) (α : ℕ → ℝ), ‖∑ n ∈ F, α n • eigenfuncHs V hV (k + 1) n‖ ^ 2 ≤
      B₁ ^ 2 * ∑ n ∈ F, (1 + eigenval V n) ^ (k + 1) * α n ^ 2)
    (hB₀ : ∀ (F : Finset ℕ) (α : ℕ → ℝ), ‖∑ n ∈ F, α n • eigenfuncHs V hV k n‖ ^ 2 ≤
      B₀ ^ 2 * ∑ n ∈ F, (1 + eigenval V n) ^ k * α n ^ 2) :
    ∃ B ≥ 0, ∀ (F : Finset ℕ) (α : ℕ → ℝ), ‖∑ n ∈ F, α n • eigenfuncHs V hV (k + 2) n‖ ^ 2 ≤
      B ^ 2 * ∑ n ∈ F, (1 + eigenval V n) ^ (k + 2) * α n ^ 2 := by
  have hM_ex : ∀ j : ℕ, ∃ C ≥ 0,
      ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin j V (Icc (0 : ℝ) 1) x| ≤ C := fun j ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hV.contDiffOn.continuousOn_iteratedDerivWithin (by simp) (uniqueDiffOn_Icc zero_lt_one))
    exact ⟨max 0 C, le_max_left 0 C, fun x hx ↦ by
      simpa only [Real.norm_eq_abs] using (hC x hx).trans (le_max_right 0 C)⟩
  choose M hM_nn hM using hM_ex
  set K₀ : ℝ := ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) * M j) ^ 2
  have hK₀_nn : 0 ≤ K₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨Real.sqrt (B₁ ^ 2 + 2 * K₀ * (k + 1 : ℝ) * B₀ ^ 2 + 2 * B₀ ^ 2),
    Real.sqrt_nonneg _, fun F α ↦ ?_⟩
  let wFun : ℝ → ℝ := fun x ↦ ∑ n ∈ F, α n * eigenfunc V n x
  let awFun : ℝ → ℝ := fun x ↦ ∑ n ∈ F, (eigenval V n * α n) * eigenfunc V n x
  have hw_cd : ContDiffOn ℝ ∞ wFun (Icc (0 : ℝ) 1) := contDiffOn_sum_eigenfunc hV F α
  have haw_cd : ContDiffOn ℝ ∞ awFun (Icc (0 : ℝ) 1) :=
    contDiffOn_sum_eigenfunc hV F (fun n ↦ eigenval V n * α n)
  have hnorm_k : ∀ s : ℕ, ‖∑ n ∈ F, α n • eigenfuncHs V hV s n‖ ^ 2 = ∑ i ∈ Finset.range (s + 1),
      ∫ x in (0 : ℝ)..1, iteratedDerivWithin i wFun (Icc (0 : ℝ) 1) x ^ 2 := fun s ↦ by
    rw [← hsOfContDiffOn_sum_eigenfunc hV s F α,
      norm_sq_hsOfContDiffOn s wFun (hw_cd.of_le (by simp))]
  have hnorm_k2 : ‖∑ n ∈ F, α n • eigenfuncHs V hV (k + 2) n‖ ^ 2 =
      ‖∑ n ∈ F, α n • eigenfuncHs V hV (k + 1) n‖ ^ 2 +
        ∫ x in (0 : ℝ)..1, iteratedDerivWithin (k + 2) wFun (Icc (0 : ℝ) 1) x ^ 2 := by
    rw [hnorm_k (k + 2), hnorm_k (k + 1), Finset.sum_range_succ _ (k + 2)]
  have hnorm_aw : ‖∑ n ∈ F, (eigenval V n * α n) • eigenfuncHs V hV k n‖ ^ 2 =
      ∑ i ∈ Finset.range (k + 1),
        ∫ x in (0 : ℝ)..1, iteratedDerivWithin i awFun (Icc (0 : ℝ) 1) x ^ 2 := by
    rw [← hsOfContDiffOn_sum_eigenfunc hV k F (fun n ↦ eigenval V n * α n),
      norm_sq_hsOfContDiffOn k awFun (haw_cd.of_le (by simp))]
  have hderiv_pt : ∀ x ∈ Icc (0 : ℝ) 1, iteratedDerivWithin (k + 2) wFun (Icc (0 : ℝ) 1) x ^ 2 ≤
      2 * K₀ * (∑ j ∈ Finset.range (k + 1),
        iteratedDerivWithin (k - j) wFun (Icc (0 : ℝ) 1) x ^ 2) +
        2 * iteratedDerivWithin k awFun (Icc (0 : ℝ) 1) x ^ 2 := fun x hx ↦ by
    have hsplit : iteratedDerivWithin (k + 2) wFun (Icc (0 : ℝ) 1) x =
        iteratedDerivWithin k (fun y ↦ V y * wFun y - awFun y) (Icc (0 : ℝ) 1) x := by
      rw [show k + 2 = k + 1 + 1 from rfl, iteratedDerivWithin_succ', iteratedDerivWithin_succ']
      refine iteratedDerivWithin_congr (fun y hy ↦ ?_) hx
      rw [← iteratedDerivWithin_one, ← iteratedDerivWithin_succ']
      exact iteratedDerivWithin_two_sum_eigenfunc hV F α hy
    have hVw_cd : ContDiffWithinAt ℝ k (V * wFun) (Icc (0 : ℝ) 1) x :=
      ((hV.contDiffOn.of_le (by simp)).mul (hw_cd.of_le (by simp))) x hx
    have hexpand : iteratedDerivWithin (k + 2) wFun (Icc (0 : ℝ) 1) x =
        (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
          iteratedDerivWithin j V (Icc (0 : ℝ) 1) x *
          iteratedDerivWithin (k - j) wFun (Icc (0 : ℝ) 1) x) -
          iteratedDerivWithin k awFun (Icc (0 : ℝ) 1) x := by
      rw [hsplit, show (fun y ↦ V y * wFun y - awFun y) = (V * wFun) - awFun from rfl,
        iteratedDerivWithin_sub hx (uniqueDiffOn_Icc zero_lt_one) hVw_cd
          ((haw_cd.of_le (by simp)) x hx),
        iteratedDerivWithin_mul hx (uniqueDiffOn_Icc zero_lt_one)
          ((hV.contDiffOn.of_le (by simp)) x hx) ((hw_cd.of_le (by simp)) x hx)]
    have hcoeff : ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * iteratedDerivWithin j V (Icc (0 : ℝ) 1) x) ^ 2 ≤ K₀ :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_left
          (sq_le_sq.mpr (by rw [abs_of_nonneg (hM_nn j)]; exact hM j x hx)) (sq_nonneg _)
    have hprod := (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k + 1))
      (fun j ↦ (k.choose j : ℝ) * iteratedDerivWithin j V (Icc (0 : ℝ) 1) x)
      (fun j ↦ iteratedDerivWithin (k - j) wFun (Icc (0 : ℝ) 1) x)).trans
      (mul_le_mul_of_nonneg_right hcoeff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [hexpand]
    nlinarith [sq_nonneg ((∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
      iteratedDerivWithin j V (Icc (0 : ℝ) 1) x *
      iteratedDerivWithin (k - j) wFun (Icc (0 : ℝ) 1) x) +
      iteratedDerivWithin k awFun (Icc (0 : ℝ) 1) x)]
  have hint_w : ∀ i : ℕ, IntervalIntegrable
      (fun x ↦ iteratedDerivWithin i wFun (Icc (0 : ℝ) 1) x ^ 2) volume 0 1 := fun i ↦
    (((hw_cd.continuousOn_iteratedDerivWithin (by simp)
      (uniqueDiffOn_Icc zero_lt_one))).pow 2).intervalIntegrable_of_Icc zero_le_one
  have hint_aw : IntervalIntegrable
      (fun x ↦ iteratedDerivWithin k awFun (Icc (0 : ℝ) 1) x ^ 2) volume 0 1 :=
    (((haw_cd.continuousOn_iteratedDerivWithin (by simp)
      (uniqueDiffOn_Icc zero_lt_one))).pow 2).intervalIntegrable_of_Icc zero_le_one
  have hint_sum : IntervalIntegrable (fun x ↦ ∑ j ∈ Finset.range (k + 1),
      iteratedDerivWithin (k - j) wFun (Icc (0 : ℝ) 1) x ^ 2) volume 0 1 := by
    convert IntervalIntegrable.sum (Finset.range (k + 1)) fun j _ ↦ hint_w (k - j) using 1
    ext x; simp only [Finset.sum_apply]
  have hint_mono := intervalIntegral.integral_mono_on zero_le_one (hint_w (k + 2))
    ((hint_sum.const_mul (2 * K₀)).add (hint_aw.const_mul 2)) hderiv_pt
  rw [intervalIntegral.integral_add (hint_sum.const_mul _) (hint_aw.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun j _ ↦ hint_w (k - j)] at hint_mono
  have hsum_w_le : ∑ j ∈ Finset.range (k + 1),
      ∫ x in (0 : ℝ)..1, iteratedDerivWithin (k - j) wFun (Icc (0 : ℝ) 1) x ^ 2 ≤
      (k + 1 : ℝ) * ‖∑ n ∈ F, α n • eigenfuncHs V hV k n‖ ^ 2 := by
    refine (Finset.sum_le_sum (g := fun _ ↦ ‖∑ n ∈ F, α n • eigenfuncHs V hV k n‖ ^ 2)
      fun j hj ↦ ?_).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    rw [hnorm_k k]
    exact Finset.single_le_sum
      (f := fun i ↦ ∫ x in (0 : ℝ)..1, iteratedDerivWithin i wFun (Icc (0 : ℝ) 1) x ^ 2)
      (fun _ _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
      (Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
  have haw_le : ∫ x in (0 : ℝ)..1, iteratedDerivWithin k awFun (Icc (0 : ℝ) 1) x ^ 2 ≤
      ‖∑ n ∈ F, (eigenval V n * α n) • eigenfuncHs V hV k n‖ ^ 2 := by
    rw [hnorm_aw]
    exact Finset.single_le_sum
      (f := fun i ↦ ∫ x in (0 : ℝ)..1, iteratedDerivWithin i awFun (Icc (0 : ℝ) 1) x ^ 2)
      (fun _ _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
      (Finset.self_mem_range_succ k)
  have hpow1 : ∑ n ∈ F, (1 + eigenval V n) ^ (k + 1) * α n ^ 2 ≤
      ∑ n ∈ F, (1 + eigenval V n) ^ (k + 2) * α n ^ 2 := Finset.sum_le_sum fun n _ ↦
    mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith [eigenval_pos hV n]) (Nat.le_succ (k + 1))) (sq_nonneg _)
  have hpow0 : ∑ n ∈ F, (1 + eigenval V n) ^ k * α n ^ 2 ≤
      ∑ n ∈ F, (1 + eigenval V n) ^ (k + 2) * α n ^ 2 := Finset.sum_le_sum fun n _ ↦
    mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith [eigenval_pos hV n]) (by omega : k ≤ k + 2)) (sq_nonneg _)
  have hpow_aw : ∑ n ∈ F, (1 + eigenval V n) ^ k * (eigenval V n * α n) ^ 2 ≤
      ∑ n ∈ F, (1 + eigenval V n) ^ (k + 2) * α n ^ 2 := Finset.sum_le_sum fun n _ ↦ by
    have hμ : eigenval V n ^ 2 ≤ (1 + eigenval V n) ^ 2 := by nlinarith [eigenval_pos hV n]
    rw [mul_pow, ← mul_assoc, pow_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ
      (pow_nonneg (by linarith [eigenval_pos hV n]) _)) (sq_nonneg _)
  have h1 := (hB₁ F α).trans (mul_le_mul_of_nonneg_left hpow1 (sq_nonneg B₁))
  have h0 := (hB₀ F α).trans (mul_le_mul_of_nonneg_left hpow0 (sq_nonneg B₀))
  have haw := (hB₀ F (fun n ↦ eigenval V n * α n)).trans
    (mul_le_mul_of_nonneg_left hpow_aw (sq_nonneg B₀))
  have h2 : 2 * K₀ * ∑ j ∈ Finset.range (k + 1),
      ∫ x in (0 : ℝ)..1, iteratedDerivWithin (k - j) wFun (Icc (0 : ℝ) 1) x ^ 2 ≤
      2 * K₀ * ((k + 1 : ℝ) * (B₀ ^ 2 * ∑ n ∈ F, (1 + eigenval V n) ^ (k + 2) * α n ^ 2)) :=
    mul_le_mul_of_nonneg_left (hsum_w_le.trans (mul_le_mul_of_nonneg_left h0 (by positivity)))
      (by positivity)
  rw [Real.sq_sqrt (by positivity)]; linarith [hnorm_k2, hint_mono, h1, h2, haw_le, haw]

/-- Uniform finite-mode elliptic regularity bound: for every `s : ℕ`, there is `B ≥ 0`
bounding `‖∑ n ∈ F, α n • eigenfuncHs V hV s n‖ ^ 2` by
`B ^ 2 * ∑ n ∈ F, (1 + eigenval V n) ^ s * α n ^ 2`. -/
theorem exists_finiteMode_hs_bound {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (s : ℕ) :
    ∃ B ≥ 0, ∀ (F : Finset ℕ) (α : ℕ → ℝ),
      ‖∑ n ∈ F, α n • eigenfuncHs V hV s n‖ ^ 2 ≤
        B ^ 2 * ∑ n ∈ F, (1 + eigenval V n) ^ s * α n ^ 2 := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases s with _ | _ | k
    · exact ⟨1, zero_le_one, finiteMode_hs_bound_zero hV⟩
    · exact ⟨Real.sqrt (min 1 (infPot V))⁻¹, Real.sqrt_nonneg _, finiteMode_hs_bound_one hV⟩
    · obtain ⟨B₁, _, hB₁⟩ := ih (k + 1) (by omega)
      obtain ⟨B₀, _, hB₀⟩ := ih k (by omega)
      exact finiteMode_hs_bound_succ_succ hV k hB₁ hB₀

/-- Strictly positive uniform finite-mode elliptic regularity constant `B_s > 0`. -/
def hsModeBound (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (s : ℕ) : ℝ :=
  max 1 (exists_finiteMode_hs_bound hV s).choose

/-- Unfolding identity for `hsModeBound`. -/
theorem hsModeBound_def (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (s : ℕ) :
    hsModeBound V hV s = max 1 (exists_finiteMode_hs_bound hV s).choose := by rfl

/-- Strict positivity `0 < hsModeBound V hV s`. -/
theorem hsModeBound_pos {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (s : ℕ) :
    0 < hsModeBound V hV s := zero_lt_one.trans_le (le_max_left 1 _)

/-- Squared `H^s(0, 1)` bound for arbitrary finite eigenfunction sums. -/
theorem norm_sum_eigenfuncHs_sq_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (s : ℕ)
    (F : Finset ℕ) (α : ℕ → ℝ) :
    ‖∑ n ∈ F, α n • eigenfuncHs V hV s n‖ ^ 2 ≤
      hsModeBound V hV s ^ 2 * ∑ n ∈ F, (1 + eigenval V n) ^ s * α n ^ 2 := by
  have hspec := (exists_finiteMode_hs_bound hV s).choose_spec
  refine (hspec.2 F α).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun n _ ↦ ?_))
  · exact pow_le_pow_left₀ hspec.1 (le_max_right 1 _) 2
  · exact mul_nonneg (pow_nonneg (by linarith [eigenval_pos hV n]) s) (sq_nonneg _)

/-- Non-squared `H^s(0, 1)` bound for arbitrary finite eigenfunction sums. -/
theorem norm_sum_eigenfuncHs_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (s : ℕ)
    (F : Finset ℕ) (α : ℕ → ℝ) :
    ‖∑ n ∈ F, α n • eigenfuncHs V hV s n‖ ≤
      hsModeBound V hV s * Real.sqrt (∑ n ∈ F, (1 + eigenval V n) ^ s * α n ^ 2) := by
  have hsq := Real.sqrt_le_sqrt (norm_sum_eigenfuncHs_sq_le hV s F α)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (hsModeBound_pos hV s).le] at hsq

end FiniteModeRegularity

/-! ### 3. Regularizing Semigroup `linearHeatFlowHs` and `L² → H^s` Smoothing Estimate -/

section LinearHeatHs

/-- Elementary exponential-factorial smoothing inequality: for `s : ℕ`, `0 < μ₀ ≤ μ`, and `t > 0`,
`(1 + μ) ^ s * exp (-2 * μ * t) ≤ (1 + 1 / μ₀) ^ s * (s ! / (2 * t) ^ s)`. -/
theorem one_add_pow_mul_exp_neg_two_mul_le (s : ℕ) {μ₀ μ t : ℝ} (hμ₀ : 0 < μ₀) (hμ : μ₀ ≤ μ)
    (ht : 0 < t) : (1 + μ) ^ s * Real.exp (-2 * μ * t) ≤
      (1 + 1 / μ₀) ^ s * ((s.factorial : ℝ) / (2 * t) ^ s) := by
  have hμ_pos : 0 < μ := hμ₀.trans_le hμ
  have h1 : 1 + μ ≤ μ * (1 + 1 / μ₀) := by
    have hinv : 1 / μ ≤ 1 / μ₀ := one_div_le_one_div_of_le hμ₀ hμ
    calc 1 + μ = μ * (1 + 1 / μ) := by field_simp; ring
      _ ≤ μ * (1 + 1 / μ₀) := mul_le_mul_of_nonneg_left (by linarith) hμ_pos.le
  have hpow1 : (1 + μ) ^ s ≤ (1 + 1 / μ₀) ^ s * μ ^ s :=
    (pow_le_pow_left₀ (by positivity) h1 s).trans_eq (by rw [mul_pow, mul_comm])
  have hexp : (2 * μ * t) ^ s / (s.factorial : ℝ) ≤ Real.exp (2 * μ * t) :=
    (Finset.single_le_sum (f := fun m ↦ (2 * μ * t) ^ m / (m.factorial : ℝ))
      (fun _ _ ↦ by positivity) (Finset.self_mem_range_succ s)).trans
      (Real.sum_le_exp_of_nonneg (by positivity) (s + 1))
  have hfac_pos : (0 : ℝ) < s.factorial := Nat.cast_pos.mpr (Nat.factorial_pos s)
  have hexp2 : (2 * μ * t) ^ s * Real.exp (-2 * μ * t) ≤ s.factorial := by
    have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hfac_pos).mp hexp)
      (Real.exp_pos (-2 * μ * t)).le
    have hcancel : Real.exp (2 * μ * t) * s.factorial * Real.exp (-2 * μ * t) = s.factorial := by
      calc Real.exp (2 * μ * t) * s.factorial * Real.exp (-2 * μ * t)
          = s.factorial * (Real.exp (2 * μ * t) * Real.exp (-2 * μ * t)) := by ring
        _ = s.factorial * Real.exp (2 * μ * t + (-2 * μ * t)) := by rw [Real.exp_add]
        _ = s.factorial := by simp
    exact hmul.trans_eq hcancel
  have hpow2 : μ ^ s * Real.exp (-2 * μ * t) ≤ (s.factorial : ℝ) / (2 * t) ^ s := by
    rw [le_div_iff₀ (pow_pos (by positivity) s), mul_right_comm, ← mul_pow]
    simpa only [show μ * (2 * t) = 2 * μ * t by ring] using hexp2
  calc (1 + μ) ^ s * Real.exp (-2 * μ * t)
      ≤ ((1 + 1 / μ₀) ^ s * μ ^ s) * Real.exp (-2 * μ * t) :=
        mul_le_mul_of_nonneg_right hpow1 (Real.exp_pos _).le
    _ = (1 + 1 / μ₀) ^ s * (μ ^ s * Real.exp (-2 * μ * t)) := mul_assoc _ _ _
    _ ≤ (1 + 1 / μ₀) ^ s * ((s.factorial : ℝ) / (2 * t) ^ s) :=
        mul_le_mul_of_nonneg_left hpow2 (by positivity)

private def hsTimeConst (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (s : ℕ) (t : ℝ) : ℝ :=
  hsModeBound V hV s * Real.sqrt ((1 + 1 / eigenval V 0) ^ s * (s.factorial : ℝ) / 2 ^ s) /
    Real.sqrt (t ^ s)

private lemma hsTimeConst_nonneg {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (s : ℕ) (t : ℝ) :
    0 ≤ hsTimeConst V hV s t :=
  div_nonneg (mul_nonneg (hsModeBound_pos hV s).le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

private lemma norm_sum_heatHsMode_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (s : ℕ)
    {t : ℝ} (ht : 0 < t) (u₀ : L2UnitInterval) (F : Finset ℕ) :
    ‖∑ n ∈ F, (Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀) •
        eigenfuncHs V hV s n‖ ≤
      hsTimeConst V hV s t * Real.sqrt (∑ n ∈ F, fourierCoeffL2 V n u₀ ^ 2) := by
  have hμ₀ := eigenval_pos hV 0
  set M₀ : ℝ := (1 + 1 / eigenval V 0) ^ s * (s.factorial : ℝ) / (2 * t) ^ s
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hsum : ∑ n ∈ F, (1 + eigenval V n) ^ s *
      (Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀) ^ 2 ≤
      M₀ * ∑ n ∈ F, fourierCoeffL2 V n u₀ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n _ ↦ ?_
    have hexp_sq : Real.exp (-eigenval V n * t) ^ 2 = Real.exp (-2 * eigenval V n * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hineq := (one_add_pow_mul_exp_neg_two_mul_le s (eigenval_pos hV 0)
      (monotone_eigenval hV (Nat.zero_le n)) ht).trans_eq (mul_div_assoc _ _ _).symm
    calc (1 + eigenval V n) ^ s * (Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀) ^ 2
        = ((1 + eigenval V n) ^ s * Real.exp (-2 * eigenval V n * t)) *
            fourierCoeffL2 V n u₀ ^ 2 := by rw [mul_pow, hexp_sq]; ring
      _ ≤ M₀ * fourierCoeffL2 V n u₀ ^ 2 := mul_le_mul_of_nonneg_right hineq (sq_nonneg _)
  have hsqrt := (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_mul hM₀_nn _)
  have hM₀_eq : M₀ = ((1 + 1 / eigenval V 0) ^ s * (s.factorial : ℝ) / 2 ^ s) / t ^ s := by
    simp only [M₀, mul_pow]; field_simp
  have hK : hsModeBound V hV s * Real.sqrt M₀ = hsTimeConst V hV s t := by
    rw [hM₀_eq, Real.sqrt_div (by positivity), hsTimeConst,
      mul_div_assoc (hsModeBound V hV s)]
  exact (norm_sum_eigenfuncHs_le hV s F _).trans <|
    (mul_le_mul_of_nonneg_left hsqrt (hsModeBound_pos hV s).le).trans_eq <| by
      rw [← mul_assoc, hK]

/-- Unconditional summability in `HsUnitInterval s` of the heat-semigroup eigenfunction series
for every `t > 0` and `u₀ : L2UnitInterval`. -/
theorem summable_linearHeatFlowHs_modes {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (s : ℕ)
    {t : ℝ} (ht : 0 < t) (u₀ : L2UnitInterval) : Summable (fun n ↦
      (Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀) • eigenfuncHs V hV s n) := by
  rw [summable_iff_vanishing_norm]; intro ε hε
  set K : ℝ := hsTimeConst V hV s t
  have hK_nn : 0 ≤ K := hsTimeConst_nonneg hV s t
  set M : ℝ := K + 1; have hM_pos : 0 < M := by positivity
  obtain ⟨F₀, hF₀⟩ := summable_iff_vanishing_norm.mp
    (hasSum_fourierCoeffL2_sq hV u₀).summable ((ε / M) ^ 2) (by positivity)
  refine ⟨F₀, fun T hT ↦ ?_⟩
  have htail := hF₀ T hT
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at htail
  have hsqrt_lt : Real.sqrt (∑ n ∈ T, fourierCoeffL2 V n u₀ ^ 2) < ε / M :=
    (Real.sqrt_lt' (div_pos hε hM_pos)).mpr htail
  calc ‖∑ n ∈ T, (Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀) •
          eigenfuncHs V hV s n‖
      ≤ K * Real.sqrt (∑ n ∈ T, fourierCoeffL2 V n u₀ ^ 2) :=
        norm_sum_heatHsMode_le hV s ht u₀ T
    _ ≤ M * Real.sqrt (∑ n ∈ T, fourierCoeffL2 V n u₀ ^ 2) :=
        mul_le_mul_of_nonneg_right (lt_add_one K).le (Real.sqrt_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hsqrt_lt hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- Regularizing linear heat semigroup `L²(0, 1) →L[ℝ] H^s(0, 1)` for `∂ₜv = ∂ₓₓ²v - V v` with
homogeneous Neumann boundary conditions (totalized to `0` for `t ≤ 0`). -/
def linearHeatFlowHs (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (s : ℕ) (t : ℝ) :
    L2UnitInterval →L[ℝ] HsUnitInterval s :=
  if ht : 0 < t then
    LinearMap.mkContinuous
      { toFun := fun u₀ ↦ ∑' n : ℕ,
          (Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀) • eigenfuncHs V hV s n
        map_add' := fun u₁ u₂ ↦ by
          have h1 := (summable_linearHeatFlowHs_modes hV s ht u₁).hasSum
          have h2 := (summable_linearHeatFlowHs_modes hV s ht u₂).hasSum
          refine HasSum.tsum_eq ((h1.add h2).congr_fun fun n ↦ ?_)
          simp only [map_add, mul_add, add_smul]
        map_smul' := fun c u₀ ↦ by
          have h := (summable_linearHeatFlowHs_modes hV s ht u₀).hasSum
          refine HasSum.tsum_eq ((h.const_smul c).congr_fun fun n ↦ ?_)
          rw [map_smul, smul_eq_mul, smul_smul, mul_left_comm] }
      (hsTimeConst V hV s t)
      (fun u₀ ↦ by
        have hsum := (summable_linearHeatFlowHs_modes hV s ht u₀).hasSum
        refine le_of_tendsto hsum.norm (Eventually.of_forall fun F ↦ ?_)
        have hfin : ∑ n ∈ F, fourierCoeffL2 V n u₀ ^ 2 ≤ ‖u₀‖ ^ 2 :=
          sum_le_hasSum F (fun _ _ ↦ sq_nonneg _) (hasSum_fourierCoeffL2_sq hV u₀)
        exact (norm_sum_heatHsMode_le hV s ht u₀ F).trans
          (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hfin).trans_eq
            (Real.sqrt_sq (norm_nonneg u₀))) (hsTimeConst_nonneg hV s t)))
  else 0

/-- For `t ≤ 0`, `linearHeatFlowHs V hV s t` vanishes by convention. -/
theorem linearHeatFlowHs_of_nonpos {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (s : ℕ)
    {t : ℝ} (ht : t ≤ 0) : linearHeatFlowHs V hV s t = 0 := by
  rw [linearHeatFlowHs, dite_eq_right (not_lt.mpr ht)]

/-- Series evaluation of `linearHeatFlowHs V hV s t u₀` for `t > 0`. -/
theorem linearHeatFlowHs_apply {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (s : ℕ)
    {t : ℝ} (ht : 0 < t) (u₀ : L2UnitInterval) : linearHeatFlowHs V hV s t u₀ = ∑' n : ℕ,
      (Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀) • eigenfuncHs V hV s n := by
  rw [linearHeatFlowHs, dite_eq_left ht]; rfl

/-- Unconditional `H^s(0, 1)` eigenfunction expansion of `linearHeatFlowHs V hV s t u₀` for
`t > 0`. -/
theorem hasSum_linearHeatFlowHs {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (s : ℕ)
    {t : ℝ} (ht : 0 < t) (u₀ : L2UnitInterval) : HasSum (fun n : ℕ ↦
      (Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀) • eigenfuncHs V hV s n)
      (linearHeatFlowHs V hV s t u₀) := by
  rw [linearHeatFlowHs_apply hV s ht u₀]
  exact (summable_linearHeatFlowHs_modes hV s ht u₀).hasSum

/-- For `t > 0`, the `L²(0, 1)` value of `linearHeatFlowHs V hV s t u₀` coincides with
`TauCeti.PDE.modalParabolicSemigroup (eigenbasisL2 V hV) (eigenval V) t u₀`. -/
theorem value_linearHeatFlowHs {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (s : ℕ)
    {t : ℝ} (ht : 0 < t) (u₀ : L2UnitInterval) :
    TauCeti.Wkp.value s (linearHeatFlowHs V hV s t u₀) =
      TauCeti.PDE.modalParabolicSemigroup (eigenbasisL2 V hV) (eigenval V) t u₀ := by
  have hhs : HasSum (fun n ↦
      TauCeti.Wkp.valueL (mu := volume) (Omega := unitOpenInterval) (p := 2) s
        ((Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀) • eigenfuncHs V hV s n))
      (TauCeti.Wkp.valueL (mu := volume) (Omega := unitOpenInterval) (p := 2) s
        (linearHeatFlowHs V hV s t u₀)) :=
    (hasSum_linearHeatFlowHs hV s ht u₀).map
      (TauCeti.Wkp.valueL (mu := volume) (Omega := unitOpenInterval) (p := 2) s).toAddMonoidHom
      (TauCeti.Wkp.valueL (mu := volume) (Omega := unitOpenInterval) (p := 2) s).continuous
  have hval : HasSum (fun n : ℕ ↦
      Real.exp (-t * eigenval V n) • ⟪eigenbasisL2 V hV n, u₀⟫_ℝ • eigenbasisL2 V hV n)
      (TauCeti.Wkp.value s (linearHeatFlowHs V hV s t u₀)) := by
    rw [← TauCeti.Wkp.valueL_apply]; refine hhs.congr_fun fun n ↦ ?_
    rw [map_smul, TauCeti.Wkp.valueL_apply, value_eigenfuncHs hV s n, eigenbasisL2_apply hV n,
      fourierCoeffL2_apply, smul_smul, show -t * eigenval V n = -eigenval V n * t by ring]
  exact hval.unique (TauCeti.PDE.hasSum_modalParabolicSemigroup (eigenbasisL2 V hV)
    (monotone_eigenval hV) ht.le u₀)

/-- Lowering the Sobolev order of `linearHeatFlowHs V hV (s + 1) t u₀` recovers
`linearHeatFlowHs V hV s t u₀`. -/
theorem lowerOrder_linearHeatFlowHs {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (s : ℕ)
    (t : ℝ) (u₀ : L2UnitInterval) :
    TauCeti.Wkp.lowerOrder s (linearHeatFlowHs V hV (s + 1) t u₀) =
      linearHeatFlowHs V hV s t u₀ := by
  rcases le_or_gt t 0 with ht | ht
  · rw [linearHeatFlowHs_of_nonpos hV (s + 1) ht, linearHeatFlowHs_of_nonpos hV s ht,
      zero_apply, zero_apply, ← TauCeti.Wkp.lowerOrderL_apply, map_zero]
  · apply TauCeti.Wkp.ext s
    rw [← TauCeti.Wkp.value_succ, value_linearHeatFlowHs hV (s + 1) ht u₀,
      value_linearHeatFlowHs hV s ht u₀]

/-- Quantitative `L²(0, 1) → H^s(0, 1)` smoothing estimate for all `t > 0` and `s : ℕ`. -/
theorem norm_linearHeatFlowHs_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (s : ℕ)
    {t : ℝ} (ht : 0 < t) (u₀ : L2UnitInterval) : ‖linearHeatFlowHs V hV s t u₀‖ ≤
      ((hsModeBound V hV s * Real.sqrt ((1 + 1 / eigenval V 0) ^ s * (s.factorial : ℝ) / 2 ^ s)) /
        Real.sqrt (t ^ s)) * ‖u₀‖ := by
  rw [linearHeatFlowHs, dite_eq_left ht]
  exact (ContinuousLinearMap.le_of_opNorm_le _
    (LinearMap.mkContinuous_norm_le _ (hsTimeConst_nonneg hV s t) _) u₀).trans_eq <| by
    rw [hsTimeConst]

/-- Arbitrary-order Sobolev regularizing estimate (`main.tex` §4.1.1, line 221): for every
`s : ℕ`, there exists `C ≥ 0` such that `‖linearHeatFlowHs V hV s t u₀‖ ≤ (C / √(t ^ s)) * ‖u₀‖`
for all `t > 0` and all `u₀ : L²(0, 1)`. -/
theorem exists_const_norm_linearHeatFlowHs_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (s : ℕ) : ∃ C ≥ 0, ∀ {t : ℝ}, 0 < t → ∀ u₀ : L2UnitInterval,
      ‖linearHeatFlowHs V hV s t u₀‖ ≤ (C / Real.sqrt (t ^ s)) * ‖u₀‖ :=
  ⟨hsModeBound V hV s * Real.sqrt ((1 + 1 / eigenval V 0) ^ s * (s.factorial : ℝ) / 2 ^ s),
    mul_nonneg (hsModeBound_pos hV s).le (Real.sqrt_nonneg _),
    fun ht u₀ ↦ norm_linearHeatFlowHs_le hV s ht u₀⟩

end LinearHeatHs

end Papers.arxiv_2110_11119
