module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Xu, "Fourier orthogonal series on a
   paraboloid", arXiv:2108.00247, https://arxiv.org/abs/2108.00247. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00247.SolidPDE
public import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.CornerKernel
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Cesàro Kernels, Integral Representations, and Intertwining Operators on the Solid Paraboloid

Formalizes the Cesàro `(C, δ)` kernel and polynomial convergence, Theorem 4.3, Corollary 4.4,
Definitions 4.5 and 4.7, and
kernel bridges `(4.9)`, `(4.12)`, `(4.13)` (`main.tex:1217--1347, 1415--1458`) of Yuan Xu,
*Fourier orthogonal series on a paraboloid* (`arXiv:2108.00247v1`), under standard Lean axioms.

## Main declarations

* `solidCesaroKernel`, `solidCesaroMean`,
  `solidCesaroMean_tendstoUniformly_of_mem_solidPolyLeSubmodule`.
* `solidReprodKernel_pos_pos_eq`, `solidReprodKernel_pos_zero_eq`,
  `tendsto_solidReprodKernel_pos_mu_zero`, `solidReprodKernel_zero_pos_eq`,
  `solidReprodKernel_zero_zero_eq`, `tendsto_solidReprodKernel_zero_mu_zero` (Theorem 4.3).
* `solidSumKernel_cap_zero_pos_eq`, `solidSumKernel_cap_zero_zero_eq` (Corollary 4.4).
* `solidTransOp`, `solidPseudoConv`, `solidReprodKernel_eq_solidTransOp` `(4.9)`,
  `solidProj_eq_solidPseudoConv` `(4.12)`, `solidCesaroKernel_eq_solidTransOp` `(4.13)`,
  `solidCesaroMean_eq_solidPseudoConv`.
* `erratum_reprodSV2_gegenbauer_idx_ne`, `erratum_cap_cor_unprimed_const_ne`.

## Formalization Notes

At `d = 2, β = 0, γ = 0, μ = 1 / 2, n = 0`, Theorem 4.3 `(4.7)` (`main.tex:1235`) prints
`gegenbauerWeightConst μ` in place of `gegenbauerWeightConst (μ - 1 / 2)` (`π / 2 ≠ 1`). In
Corollary 4.4 (`main.tex:1290`), printing `jacobiBetaConst` and `gegenbauerWeightConst μ`
instead of `jacobiWeightNormConst` and `gegenbauerWeightConst (μ - 1 / 2)` yields `8 * π ≠ 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_00247

open Finset MeasureTheory Metric Set
open scoped ENNReal Nat Polynomial RealInnerProductSpace Topology

/-! ## Private Infrastructure Helpers -/

private def solidKernelTerm (d : ℕ) (β γ μ : ℝ) (m n : ℕ) (p q : paraboloidSolid d) : ℝ :=
  ((Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)).eval
        (1 - 2 * p.1.2) *
      (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)).eval
        (1 - 2 * q.1.2) /
    solidBasisNormSq d β γ μ m n) * p.1.2 ^ ((m : ℝ) / 2) * q.1.2 ^ ((m : ℝ) / 2)

private def solidZonalSum (d : ℕ) (β γ μ : ℝ) (n : ℕ) (p q : paraboloidSolid d)
    (u : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), solidKernelTerm d β γ μ m n p q *
    (Polynomial.zonalGegenbauerPoly (μ + ((d : ℝ) - 1) / 2) m).eval (solidXi0 d p q u)

private lemma continuous_solidZonalSum (d : ℕ) (β γ μ : ℝ) (n : ℕ)
    (p q : paraboloidSolid d) : Continuous (solidZonalSum d β γ μ n p q) := by
  have hxi : Continuous (fun u : ℝ ↦ solidXi0 d p q u) := by simp only [solidXi0_apply]; fun_prop
  exact continuous_finsetSum _ fun _ _ ↦
    continuous_const.mul ((Polynomial.continuous _).comp hxi)

private lemma intervalIntegrable_mul_one_sub_sq {μ : ℝ} (hμ : 0 < μ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun u : ℝ ↦ f u * (1 - u ^ 2) ^ (μ - 1)) volume (-1) 1 := by
  refine (Polynomial.intervalIntegrable_jacobiWeight_mul (α := μ - 1) (β := μ - 1)
    (by linarith) (by linarith) hf).congr fun u hu ↦ ?_
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
  rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring,
    Real.mul_rpow (sub_nonneg.mpr hu.2) (by linarith [hu.1]), mul_comm]

private lemma finset_sum_tendsto {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma solidReprodKernel_eq_integral_zonalSum {d : ℕ} (hd : 1 ≤ d)
    (β γ : ℝ) {μ : ℝ} (hμ : 0 < μ) (n : ℕ) (p q : paraboloidSolid d) :
    solidReprodKernel d β γ μ n p q =
      Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
        ∫ u in (-1 : ℝ)..1, solidZonalSum d β γ μ n p q u * (1 - u ^ 2) ^ (μ - 1) :=
  solidReprodKernel_eq_integral_zonalGegenbauerPoly hd β γ hμ n p q

/-! ## 1. Cesàro `(C, δ)` Kernels, Means, and Uniform Polynomial Convergence -/

/-- Cesàro `(C, δ)` summability kernel `K_n^δ(W_{β, γ, μ}; p, q)` (`main.tex:1447`). -/
def solidCesaroKernel (d : ℕ) (β γ μ δ : ℝ) (n : ℕ) (p q : paraboloidSolid d) : ℝ :=
  (Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ m ∈ Finset.range (n + 1),
    Ring.choose (δ - 1 + ((n - m : ℕ) : ℝ)) (n - m) * solidSumKernel d β γ μ m p q

/-- Definitional unfolding of `solidCesaroKernel`. -/
theorem solidCesaroKernel_def (d : ℕ) (β γ μ δ : ℝ) (n : ℕ) (p q : paraboloidSolid d) :
    solidCesaroKernel d β γ μ δ n p q =
      (Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ m ∈ Finset.range (n + 1),
        Ring.choose (δ - 1 + ((n - m : ℕ) : ℝ)) (n - m) * solidSumKernel d β γ μ m p q := by rfl

/-- Symmetry `solidCesaroKernel d β γ μ δ n p q = solidCesaroKernel d β γ μ δ n q p`. -/
theorem solidCesaroKernel_symm (d : ℕ) (β γ μ δ : ℝ) (n : ℕ) (p q : paraboloidSolid d) :
    solidCesaroKernel d β γ μ δ n p q = solidCesaroKernel d β γ μ δ n q p := by
  simp only [solidCesaroKernel_def, solidSumKernel_symm]

/-- Joint continuity of `solidCesaroKernel d β γ μ δ n` on
`paraboloidSolid d × paraboloidSolid d`. -/
theorem continuous_solidCesaroKernel (d : ℕ) (β γ μ δ : ℝ) (n : ℕ) :
    Continuous (Function.uncurry (solidCesaroKernel d β γ μ δ n)) := by
  have h : Function.uncurry (solidCesaroKernel d β γ μ δ n) = fun pq ↦
      (Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ m ∈ Finset.range (n + 1),
        Ring.choose (δ - 1 + ((n - m : ℕ) : ℝ)) (n - m) *
          Function.uncurry (solidSumKernel d β γ μ m) pq := funext fun _ ↦ rfl
  rw [h]; exact continuous_const.mul (continuous_finsetSum _ fun m _ ↦
    continuous_const.mul (continuous_solidSumKernel d β γ μ m))

@[simp]
theorem solidCesaroKernel_zero {d : ℕ} {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    (δ : ℝ) (p q : paraboloidSolid d) : solidCesaroKernel d β γ μ δ 0 p q = 1 := by
  rw [solidCesaroKernel_def, Finset.sum_range_one]; simp [solidSumKernel_zero hβμ hγ hμ]

private lemma sum_ring_choose_hockey (δ : ℝ) (N : ℕ) :
    ∑ r ∈ Finset.range (N + 1), Ring.choose (δ - 1 + (r : ℝ)) r =
      Ring.choose (δ + (N : ℝ)) N := by
  induction N with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ,
      show δ + ((M : ℝ) + 1) = (δ + (M : ℝ)) + 1 by ring,
      Ring.choose_succ_succ (δ + (M : ℝ)) M,
      show δ - 1 + ((M : ℝ) + 1) = δ + (M : ℝ) by ring, add_comm]

/-- Direct expansion of `solidCesaroKernel` in terms of `solidReprodKernel`. -/
theorem solidCesaroKernel_eq_sum_reprodKernel (d : ℕ) (β γ μ δ : ℝ) (n : ℕ)
    (p q : paraboloidSolid d) :
    solidCesaroKernel d β γ μ δ n p q =
      (Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ m ∈ Finset.range (n + 1),
        Ring.choose (δ + ((n - m : ℕ) : ℝ)) (n - m) * solidReprodKernel d β γ μ m p q := by
  rw [solidCesaroKernel_def]; congr 1
  simp_rw [solidSumKernel_def, Finset.mul_sum, Finset.range_eq_Ico]
  rw [← Finset.sum_Ico_Ico_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.sum_mul]; congr 1
  rw [← sum_ring_choose_hockey δ (n - k), Finset.range_eq_Ico]
  exact Finset.sum_bij' (fun m _ ↦ n - m) (fun r _ ↦ n - r)
    (fun m hm ↦ by simp only [Finset.mem_Ico] at hm ⊢; omega)
    (fun r hr ↦ by simp only [Finset.mem_Ico] at hk hr ⊢; omega)
    (fun m hm ↦ by simp only [Finset.mem_Ico] at hm; omega)
    (fun r hr ↦ by simp only [Finset.mem_Ico] at hr; omega) (fun _ _ ↦ rfl)

/-- Cesàro `(C, δ)` mean operator `S_n^δ(W_{β, γ, μ}; f)` on `paraboloidSolidMeasure d β γ μ`. -/
def solidCesaroMean (d : ℕ) (β γ μ δ : ℝ) (n : ℕ) (f : paraboloidSolid d → ℝ)
    (p : paraboloidSolid d) : ℝ :=
  ∫ q, f q * solidCesaroKernel d β γ μ δ n p q ∂(paraboloidSolidMeasure d β γ μ)

/-- Definitional unfolding of `solidCesaroMean`. -/
theorem solidCesaroMean_def (d : ℕ) (β γ μ δ : ℝ) (n : ℕ) (f : paraboloidSolid d → ℝ)
    (p : paraboloidSolid d) :
    solidCesaroMean d β γ μ δ n f p =
      ∫ q, f q * solidCesaroKernel d β γ μ δ n p q ∂(paraboloidSolidMeasure d β γ μ) := by rfl

/-- Expansion of `solidCesaroMean d β γ μ δ n f p` as a Cesàro-weighted sum of `solidProj` for
any integrable `f`. -/
theorem solidCesaroMean_eq_sum_solidProj {d : ℕ} {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    (δ : ℝ) (n : ℕ) {f : paraboloidSolid d → ℝ}
    (hf : Integrable f (paraboloidSolidMeasure d β γ μ)) (p : paraboloidSolid d) :
    solidCesaroMean d β γ μ δ n f p =
      (Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ m ∈ Finset.range (n + 1),
        Ring.choose (δ + ((n - m : ℕ) : ℝ)) (n - m) * solidProj d β γ μ m f p := by
  have : IsProbabilityMeasure (paraboloidSolidMeasure d β γ μ) :=
    isProbabilityMeasure_paraboloidSolidMeasure hβμ hγ hμ
  rw [solidCesaroMean_def]
  have hcon : (fun q ↦ f q * solidCesaroKernel d β γ μ δ n p q) = fun q ↦
      (Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ m ∈ Finset.range (n + 1),
        Ring.choose (δ + ((n - m : ℕ) : ℝ)) (n - m) *
          (f q * solidReprodKernel d β γ μ m p q) := by
    ext q; rw [solidCesaroKernel_eq_sum_reprodKernel, mul_left_comm, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hint : ∀ m ∈ Finset.range (n + 1),
      Integrable (fun q ↦ Ring.choose (δ + ((n - m : ℕ) : ℝ)) (n - m) *
        (f q * solidReprodKernel d β γ μ m p q)) (paraboloidSolidMeasure d β γ μ) := fun m _ ↦ by
    have hcm : Continuous (fun q : paraboloidSolid d ↦ solidReprodKernel d β γ μ m p q) :=
      (continuous_solidReprodKernel d β γ μ m).comp₂ continuous_const continuous_id
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcm.continuousOn
    exact ((hf.bdd_mul hcm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ hC q (Set.mem_univ q))).congr
      (Filter.Eventually.of_forall fun q ↦ mul_comm _ _)).const_mul _
  rw [hcon, MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ hint]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, ← solidProj_def]

private lemma ring_choose_add_nat_eq_poch (s : ℝ) (n : ℕ) :
    Ring.choose (s + (n : ℝ)) n = (ascPochhammer ℝ n).eval (s + 1) / (n ! : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero), mul_comm]
  have h : (n ! : ℝ) * Ring.multichoose (s + 1) n = (ascPochhammer ℕ n).smeval (s + 1) := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (s + 1) n
  rw [Ring.multichoose_eq, Polynomial.ascPochhammer_smeval_eq_eval] at h
  rwa [show s + 1 + (n : ℝ) - 1 = s + (n : ℝ) by ring] at h

private lemma ring_choose_add_pos {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    0 < Ring.choose (δ + (k : ℝ)) k := by
  rw [ring_choose_add_nat_eq_poch]
  exact div_pos (ascPochhammer_pos k (δ + 1) (by linarith)) (Nat.cast_pos.mpr k.factorial_pos)

private lemma tendsto_ring_choose_ratio_one {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦
      Ring.choose (δ + ((n - m : ℕ) : ℝ)) (n - m) / Ring.choose (δ + (n : ℝ)) n)
      Filter.atTop (nhds 1) := by
  have hstep : Filter.Tendsto (fun k : ℕ ↦
      Ring.choose (δ + (k : ℝ)) k / Ring.choose (δ + ((k + 1 : ℕ) : ℝ)) (k + 1))
      Filter.atTop (nhds 1) := by
    have hval : (fun k : ℕ ↦
        Ring.choose (δ + (k : ℝ)) k / Ring.choose (δ + ((k + 1 : ℕ) : ℝ)) (k + 1)) =
        fun k : ℕ ↦ 1 - δ / ((k : ℝ) + δ + 1) := by
      ext k; rw [ring_choose_add_nat_eq_poch, ring_choose_add_nat_eq_poch,
        ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, Nat.factorial_succ]
      have hk_fac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hpoch := (ascPochhammer_pos k (δ + 1) (by linarith)).ne'
      have hden : (k : ℝ) + δ + 1 ≠ 0 := by positivity
      push_cast; field_simp [hk_fac, hpoch, hden]; ring
    rw [hval]
    have hadd : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + δ + 1) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hadd)
  induction m with
  | zero => simp [div_self (ring_choose_add_pos hδ _).ne']
  | succ m ih =>
    simpa only [one_mul] using ((hstep.comp (Filter.tendsto_sub_atTop_nat (m + 1))).mul ih).congr'
      (by filter_upwards [Filter.eventually_ge_atTop (m + 1)] with n hn
          have hsub : n - (m + 1) + 1 = n - m := by omega
          change Ring.choose (δ + ((n - (m + 1) : ℕ) : ℝ)) (n - (m + 1)) /
              Ring.choose (δ + (((n - (m + 1) + 1 : ℕ) : ℝ))) (n - (m + 1) + 1) *
              (Ring.choose (δ + ((n - m : ℕ) : ℝ)) (n - m) / Ring.choose (δ + (n : ℝ)) n) = _
          rw [hsub, div_mul_div_cancel₀ (ring_choose_add_pos hδ (n - m)).ne'])

/-- Uniform convergence on `paraboloidSolid d` of the Cesàro `(C, δ)` means
`solidCesaroMean d β γ μ δ n Q` to `Q` as `n → ∞` for every polynomial
`Q ∈ solidPolyLeSubmodule d deg` when `1 ≤ d`, `-((d + 1) / 2) < β + μ`, `-1 < γ`,
`-1 / 2 < μ`, and `0 < δ`. -/
theorem solidCesaroMean_tendstoUniformly_of_mem_solidPolyLeSubmodule {d : ℕ} (hd : 1 ≤ d)
    {β γ μ δ : ℝ} (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    (hδ : 0 < δ) (deg : ℕ) {Q : C(paraboloidSolid d, ℝ)} (hQ : Q ∈ solidPolyLeSubmodule d deg) :
    TendstoUniformly (fun n ↦ solidCesaroMean d β γ μ δ n Q) Q Filter.atTop := by
  have : IsProbabilityMeasure (paraboloidSolidMeasure d β γ μ) :=
    isProbabilityMeasure_paraboloidSolidMeasure hβμ hγ hμ
  let b := fun m ↦ stdOrthonormalBasis ℝ (UnitBallJacobi.ballOrthogonalLpSubmodule d μ m)
  let Pb (k : ℕ) (l : _) : MvPolynomial (Fin d) ℝ :=
    ((UnitBallJacobi.ballOrthogonalEquivLp hμ k).symm (b k l) :
      UnitBallJacobi.ballOrthogonalSubmodule d μ k)
  have hproj_zero : ∀ m > deg, ∀ p : paraboloidSolid d, solidProj d β γ μ m Q p = 0 := by
    intro m hm p; rw [solidProj_def]
    have hfn : (fun q ↦ Q q * solidReprodKernel d β γ μ m p q) = fun q ↦
        ∑ k ∈ Finset.range (m + 1), ∑ l,
          (solidBasisFun d β γ μ k m (Pb k l) p / solidBasisNormSq d β γ μ k m) *
            (solidBasisFun d β γ μ k m (Pb k l) q * Q q) := by
      ext q; rw [solidReprodKernel_eq_sum_basis hμ b m p q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by dsimp only [Pb]; ring
    have hint_kl (k : ℕ) (l : _) : Integrable (fun q ↦
        (solidBasisFun d β γ μ k m (Pb k l) p / solidBasisNormSq d β γ μ k m) *
          (solidBasisFun d β γ μ k m (Pb k l) q * Q q)) (paraboloidSolidMeasure d β γ μ) :=
      (((solidBasisFun d β γ μ k m (Pb k l)).continuous.mul
        Q.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
    rw [hfn, MeasureTheory.integral_finsetSum (Finset.range (m + 1)) fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hint_kl k l]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun l _ ↦ hint_kl k l]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [MeasureTheory.integral_const_mul,
      (mem_solidOrthSubmodule_iff hβμ hγ hμ).mp (solidBasisFun_mem_solidOrthSubmodule hd hβμ hγ
        hμ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        ((UnitBallJacobi.ballOrthogonalEquivLp hμ k).symm (b k l)).2) |>.2 deg hm Q hQ,
      mul_zero]
  have hQ_sum (p : paraboloidSolid d) :
      Q p = ∑ m ∈ Finset.range (deg + 1), solidProj d β γ μ m Q p := by
    rw [← integral_mul_solidSumKernel_eq_of_mem_solidPolyLeSubmodule hd hβμ hγ hμ deg hQ p]
    have hfun : (fun q ↦ Q q * solidSumKernel d β γ μ deg p q) =
        fun q ↦ ∑ m ∈ Finset.range (deg + 1), Q q * solidReprodKernel d β γ μ m p q := by
      ext q; rw [solidSumKernel_def, Finset.mul_sum]
    have hint_m (m : ℕ) : Integrable (fun q ↦ Q q * solidReprodKernel d β γ μ m p q)
        (paraboloidSolidMeasure d β γ μ) :=
      (Q.continuous.mul ((continuous_solidReprodKernel d β γ μ m).comp₂
        continuous_const continuous_id)).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hfun, MeasureTheory.integral_finsetSum (Finset.range (deg + 1)) fun m _ ↦ hint_m m]
    exact Finset.sum_congr rfl fun m _ ↦ (solidProj_def _ _ _ _ _ _ _).symm
  have hdiff : ∀ n ≥ deg, ∀ p : paraboloidSolid d, solidCesaroMean d β γ μ δ n Q p - Q p =
      ∑ m ∈ Finset.range (deg + 1),
        (Ring.choose (δ + ((n - m : ℕ) : ℝ)) (n - m) / Ring.choose (δ + (n : ℝ)) n - 1) *
          solidProj d β γ μ m Q p := by
    intro n hn p
    rw [solidCesaroMean_eq_sum_solidProj hβμ hγ hμ δ n
      (Q.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) p]
    have hsplit : ∑ m ∈ Finset.range (n + 1),
          Ring.choose (δ + ((n - m : ℕ) : ℝ)) (n - m) * solidProj d β γ μ m Q p =
        ∑ m ∈ Finset.range (deg + 1),
          Ring.choose (δ + ((n - m : ℕ) : ℝ)) (n - m) * solidProj d β γ μ m Q p := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hn 1))]
      intro m _ hnot; rw [Finset.mem_range, not_lt] at hnot; rw [hproj_zero m hnot p, mul_zero]
    rw [hsplit, Finset.mul_sum, hQ_sum p, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hproj_cont (m : ℕ) : Continuous (solidProj d β γ μ m Q) := by
    have hker : Continuous (fun pq : paraboloidSolid d × paraboloidSolid d ↦
        Q pq.2 * solidReprodKernel d β γ μ m pq.1 pq.2) :=
      (Q.continuous.comp continuous_snd).mul (continuous_solidReprodKernel d β γ μ m)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hker.continuousOn
    rw [show solidProj d β γ μ m Q = fun p ↦
        ∫ q, Q q * solidReprodKernel d β γ μ m p q ∂(paraboloidSolidMeasure d β γ μ) from
      funext fun p ↦ solidProj_def _ _ _ _ _ _ p]
    exact MeasureTheory.continuous_of_dominated (bound := fun _ ↦ M)
      (fun p ↦ (Q.continuous.mul ((continuous_solidReprodKernel d β γ μ m).comp₂
        continuous_const continuous_id)).aestronglyMeasurable)
      (fun p ↦ Filter.Eventually.of_forall fun q ↦ hM (p, q) (Set.mem_univ _))
      (integrable_const M)
      (Filter.Eventually.of_forall fun q ↦ hker.comp (continuous_id.prodMk continuous_const))
  choose M hM using fun m : ℕ ↦
    isCompact_univ.exists_bound_of_continuousOn (hproj_cont m).continuousOn
  have hbound : Filter.Tendsto (fun n : ℕ ↦ ∑ m ∈ Finset.range (deg + 1),
      |Ring.choose (δ + ((n - m : ℕ) : ℝ)) (n - m) / Ring.choose (δ + (n : ℝ)) n - 1| * |M m|)
      Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ _m ∈ Finset.range (deg + 1), 0 by simp]
    refine finset_sum_tendsto _ fun m _ ↦ ?_
    simpa using ((tendsto_ring_choose_ratio_one hδ m).sub_const 1).abs.mul_const |M m|
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  filter_upwards [Filter.eventually_ge_atTop deg, (tendsto_order.mp hbound).2 ε hε]
    with n hn hsum_lt p
  rw [Real.dist_eq, abs_sub_comm, hdiff n hn p]
  refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_))
    hsum_lt
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left
    ((hM m p (Set.mem_univ p)).trans (le_abs_self (M m))) (abs_nonneg _)

/-! ## 2. Integral Representations for the Reproducing Kernel (Theorem 4.3) -/

private lemma intervalIntegrable_zonalPoly_inner {σ : ℝ} (hσ : 0 < σ) (P : ℝ[X]) (t z₁ : ℝ) :
    IntervalIntegrable (fun z₂ ↦
      P.eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) * (1 - z₂ ^ 2) ^ (σ - 1 / 2))
      volume (-1) 1 := by
  have hc : Continuous fun z₂ : ℝ ↦ P.eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) :=
    P.continuous.comp (by fun_prop)
  exact (Polynomial.intervalIntegrable_jacobiWeight_mul (α := σ - 1 / 2) (β := σ - 1 / 2)
    (by linarith) (by linarith) hc.continuousOn).congr fun z₂ hz₂ ↦ by
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz₂
    rw [show 1 - z₂ ^ 2 = (1 - z₂) * (1 + z₂) by ring,
      Real.mul_rpow (sub_nonneg.mpr hz₂.2) (by linarith [hz₂.1]), mul_comm]

private lemma continuous_integral_zonalPoly_inner {σ : ℝ} (hσ : 0 < σ) (P : ℝ[X]) (t : ℝ) :
    Continuous fun z₁ ↦ ∫ z₂ in (-1 : ℝ)..1,
      P.eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) * (1 - z₂ ^ 2) ^ (σ - 1 / 2) := by
  let term (k j : ℕ) (z₁ z₂ : ℝ) : ℝ := P.coeff k * (k.choose j : ℝ) *
    (((1 - z₁) / 2 * t) ^ j * ((1 + z₁) / 2 * z₂) ^ (k - j)) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)
  have hint (k j : ℕ) (z₁ : ℝ) : IntervalIntegrable (term k j z₁) volume (-1) 1 :=
    (Polynomial.intervalIntegrable_jacobiWeight_mul (α := σ - 1 / 2) (β := σ - 1 / 2)
      (by linarith) (by linarith) (by fun_prop : Continuous fun z₂ : ℝ ↦ P.coeff k *
        (k.choose j : ℝ) * (((1 - z₁) / 2 * t) ^ j * ((1 + z₁) / 2 * z₂) ^ (k - j))
      ).continuousOn).congr fun z₂ hz₂ ↦ by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz₂; dsimp only [term]
      rw [show 1 - z₂ ^ 2 = (1 - z₂) * (1 + z₂) by ring,
        Real.mul_rpow (sub_nonneg.mpr hz₂.2) (by linarith [hz₂.1]), mul_comm]
  have heq : (fun z₁ ↦ ∫ z₂ in (-1 : ℝ)..1,
        P.eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)) =
      fun z₁ ↦ ∑ k ∈ Finset.range (P.natDegree + 1), ∑ j ∈ Finset.range (k + 1),
        (P.coeff k * (k.choose j : ℝ) * (((1 - z₁) / 2 * t) ^ j * ((1 + z₁) / 2) ^ (k - j))) *
          ∫ z₂ in (-1 : ℝ)..1, z₂ ^ (k - j) * (1 - z₂ ^ 2) ^ (σ - 1 / 2) := by
    ext z₁
    have hexp : (fun z₂ ↦ P.eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) *
          (1 - z₂ ^ 2) ^ (σ - 1 / 2)) = fun z₂ ↦
        ∑ k ∈ Finset.range (P.natDegree + 1), ∑ j ∈ Finset.range (k + 1), term k j z₁ z₂ :=
      funext fun z₂ ↦ by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [add_pow, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [term]; ring
    rw [hexp, intervalIntegral.integral_finsetSum
      (f := fun k z₂ ↦ ∑ j ∈ Finset.range (k + 1), term k j z₁ z₂) fun k _ ↦ by
        convert (IntervalIntegrable.sum (Finset.range (k + 1)) fun j _ ↦ hint k j z₁) using 1
        ext z₂; simp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint k j z₁]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z₂ _ ↦ by simp only [term, mul_pow]; ring
  rw [heq]; fun_prop

private lemma intervalIntegrable_zonalPoly_outer {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (P : ℝ[X]) (t : ℝ) :
    IntervalIntegrable (fun z₁ ↦ (∫ z₂ in (-1 : ℝ)..1,
      P.eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)) *
        (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1)) volume (-1) 1 :=
  (Polynomial.intervalIntegrable_jacobiWeight_mul (α := lam) (β := σ - 1) (by linarith)
    (by linarith) (continuous_integral_zonalPoly_inner hσ P t).continuousOn).congr fun _ _ ↦ by
    ring

private lemma sum_double_integral_poly_eval {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (t : ℝ) (N : ℕ) (P : ℕ → ℝ[X]) (c : ℕ → ℝ) :
    ∑ k ∈ Finset.range (N + 1), c k * ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
        (P k).eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) *
          (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2) =
      ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1, (∑ k ∈ Finset.range (N + 1), c k *
          (P k).eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂)) *
          (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2) := by
  have hterm : ∀ k ∈ Finset.range (N + 1), c k * (∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
        (P k).eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) *
          (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)) =
      ∫ z₁ in (-1 : ℝ)..1, c k * ((∫ z₂ in (-1 : ℝ)..1,
        (P k).eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)) *
          (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1)) := fun k _ ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z₁ _ ↦ ?_
    rw [show (fun z₂ ↦ (P k).eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) * (1 - z₁) ^ lam *
          (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)) = fun z₂ ↦
        ((P k).eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)) *
          ((1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1)) from funext fun _ ↦ by ring,
      intervalIntegral.integral_mul_const]; ring
  rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum fun k _ ↦
    (intervalIntegrable_zonalPoly_outer hlam hσ (P k) t).const_mul (c k)]
  refine intervalIntegral.integral_congr fun z₁ _ ↦ ?_
  have h1 (k : ℕ) : c k * ((∫ z₂ in (-1 : ℝ)..1,
        (P k).eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)) *
          (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1)) =
      (∫ z₂ in (-1 : ℝ)..1, c k * ((P k).eval ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) *
        (1 - z₂ ^ 2) ^ (σ - 1 / 2))) * (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) := by
    rw [intervalIntegral.integral_const_mul]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ h1 k, ← Finset.sum_mul, ← Finset.sum_mul,
    ← intervalIntegral.integral_finsetSum fun k _ ↦
      (intervalIntegrable_zonalPoly_inner hσ (P k) t z₁).const_mul (c k),
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun z₂ _ ↦ ?_
  simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sum_zonalGegenbauerPoly_eq_double_integral_solid {lam σ : ℝ} (hlam : 0 ≤ lam)
    (hσ : 0 < σ) (t : ℝ) (N : ℕ) (c : ℕ → ℝ) :
    ∑ m ∈ Finset.range (N + 1), c m * (Polynomial.zonalGegenbauerPoly lam m).eval t =
      Polynomial.jacobiWeightNormConst lam (σ - 1) * Polynomial.gegenbauerWeightConst σ *
        ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1, (∑ m ∈ Finset.range (N + 1), c m *
            (Polynomial.zonalGegenbauerPoly (lam + σ) m).eval
              ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂)) *
            (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2) := by
  have hterm : ∀ m ∈ Finset.range (N + 1), c m * (Polynomial.zonalGegenbauerPoly lam m).eval t =
      Polynomial.jacobiWeightNormConst lam (σ - 1) * Polynomial.gegenbauerWeightConst σ *
        (c m * ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
          (Polynomial.zonalGegenbauerPoly (lam + σ) m).eval
              ((1 - z₁) / 2 * t + (1 + z₁) / 2 * z₂) *
            (1 - z₁) ^ lam * (1 + z₁) ^ (σ - 1) * (1 - z₂ ^ 2) ^ (σ - 1 / 2)) :=
    fun m _ ↦ by rw [Polynomial.zonalGegenbauerPoly_eq_double_integral hlam hσ m t]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1
  exact sum_double_integral_poly_eval hlam hσ t N
    (fun m ↦ Polynomial.zonalGegenbauerPoly (lam + σ) m) c

private lemma solidBasisNormSq_inv_eq (d : ℕ) (β γ μ : ℝ) (m n : ℕ) :
    (solidBasisNormSq d β γ μ m n)⁻¹ =
      (Polynomial.jacobiBetaConst (β + μ + ((d : ℝ) - 1) / 2 + (m : ℝ)) γ /
          Polynomial.jacobiBetaConst (β + μ + ((d : ℝ) - 1) / 2) γ) /
        Polynomial.normalizedJacobiNormSq (β + μ + ((d : ℝ) - 1) / 2 + (m : ℝ)) γ (n - m) := by
  rw [solidBasisNormSq_def, mul_inv, inv_div,
    show (m : ℝ) + β + μ + ((d : ℝ) - 1) / 2 = β + μ + ((d : ℝ) - 1) / 2 + (m : ℝ) by ring,
    ← div_eq_mul_inv]

private lemma parabolicReprodKernel_solid_eq_sum_zonal {d : ℕ} (hd : 2 ≤ d) (β γ μ : ℝ)
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (n : ℕ) (t₀ s₀ : ℝ) (ht₀ : 0 ≤ t₀) (hs₀ : 0 ≤ s₀) (u : ℝ) :
    ParabolicBiangle.parabolicReprodKernel γ (β + μ + ((d : ℝ) - 1) / 2) n
        (Real.sqrt t₀, t₀) (Real.sqrt s₀ * u, s₀) =
      ∑ m ∈ Finset.range (n + 1),
        ((Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)).eval
              (1 - 2 * t₀) *
            (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)).eval
              (1 - 2 * s₀) / solidBasisNormSq d β γ μ m n) *
          t₀ ^ ((m : ℝ) / 2) * s₀ ^ ((m : ℝ) / 2) *
          (Polynomial.zonalGegenbauerPoly (β + μ + ((d : ℝ) - 1) / 2) m).eval u := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [ParabolicBiangle.parabolicReprodKernel_boundary_left γ (by linarith) n ht₀]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show β + μ + ((d : ℝ) - 1) / 2 + (m : ℝ) = (m : ℝ) + β + μ + ((d : ℝ) - 1) / 2 by ring,
    div_eq_mul_inv _ (solidBasisNormSq d β γ μ m n), solidBasisNormSq_inv_eq d β γ μ m n,
    show β + μ + ((d : ℝ) - 1) / 2 + (m : ℝ) = (m : ℝ) + β + μ + ((d : ℝ) - 1) / 2 by ring]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [Polynomial.zonalGegenbauerPoly_zero]; ring
  · rcases eq_or_lt_of_le hs₀ with rfl | hs_pos
    · simp [Real.zero_rpow (div_ne_zero (Nat.cast_ne_zero.mpr hm0) two_ne_zero)]
    · rw [mul_div_cancel_left₀ u (Real.sqrt_pos.mpr hs_pos).ne']; ring

private lemma solidZonalSum_eq_double_integral_parabolic {d : ℕ} (hd : 2 ≤ d)
    {β : ℝ} (hβ : 0 < β) (γ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (n : ℕ)
    (p q : paraboloidSolid d) (u : ℝ) :
    solidZonalSum d β γ μ n p q u =
      Polynomial.jacobiWeightNormConst (μ + ((d : ℝ) - 1) / 2) (β - 1) *
        Polynomial.gegenbauerWeightConst β *
        ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
          ParabolicBiangle.parabolicReprodKernel γ (β + μ + ((d : ℝ) - 1) / 2) n
              (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ u, q.1.2) *
            (1 - z₁) ^ (μ + ((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
            (1 - z₂ ^ 2) ^ (β - 1 / 2) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  dsimp only [solidZonalSum]
  rw [sum_zonalGegenbauerPoly_eq_double_integral_solid (by linarith) hβ (solidXi0 d p q u) n
    (fun m ↦ solidKernelTerm d β γ μ m n p q)]
  congr 1; refine intervalIntegral.integral_congr fun z₁ _ ↦
    intervalIntegral.integral_congr fun z₂ _ ↦ ?_
  rw [parabolicReprodKernel_solid_eq_sum_zonal hd β γ μ hβ.le hμ n p.1.2 q.1.2
    (paraboloidSolid_snd_nonneg d p) (paraboloidSolid_snd_nonneg d q) (solidXi d p q z₁ z₂ u)]
  congr 3; refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [solidKernelTerm]
  rw [show μ + ((d : ℝ) - 1) / 2 + β = β + μ + ((d : ℝ) - 1) / 2 by ring, solidXi_apply]

/-- **Theorem 4.3** (`\label{eq:reprodSV1}`, `main.tex:1220-1227`), regime `0 < β`, `0 < μ`:
triple-integral representation of `solidReprodKernel d β γ μ n` in terms of
`ParabolicBiangle.parabolicReprodKernel γ (β + μ + (d - 1) / 2) n`. -/
theorem solidReprodKernel_pos_pos_eq {d : ℕ} (hd : 2 ≤ d) {β γ μ : ℝ} (hβ : 0 < β)
    (hγ : -1 < γ) (hμ : 0 < μ) (n : ℕ) (p q : paraboloidSolid d) :
    solidReprodKernel d β γ μ n p q =
      Polynomial.jacobiWeightNormConst (μ + ((d : ℝ) - 1) / 2) (β - 1) *
        Polynomial.gegenbauerWeightConst β * Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
        ∫ u in (-1 : ℝ)..1, ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
          ParabolicBiangle.parabolicReprodKernel γ (β + μ + ((d : ℝ) - 1) / 2) n
              (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ u, q.1.2) *
            (1 - z₁) ^ (μ + ((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
            (1 - z₂ ^ 2) ^ (β - 1 / 2) * (1 - u ^ 2) ^ (μ - 1) := by
  let _ := hγ
  rw [solidReprodKernel_eq_integral_zonalSum (by omega) β γ hμ n p q,
    mul_comm (Polynomial.jacobiWeightNormConst (μ + ((d : ℝ) - 1) / 2) (β - 1) *
      Polynomial.gegenbauerWeightConst β) (Polynomial.gegenbauerWeightConst (μ - 1 / 2)),
    mul_assoc (Polynomial.gegenbauerWeightConst (μ - 1 / 2))]
  congr 1; rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [solidZonalSum_eq_double_integral_parabolic hd hβ γ hμ.le n p q u, mul_assoc]
  congr 1; rw [← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_congr fun z₁ _ ↦
    (intervalIntegral.integral_mul_const _ _).symm

/-- **Theorem 4.3** (`\label{eq:reprodSV1}`, `main.tex:1239`), boundary regime `0 < β`, `μ = 0`:
symmetric `(u = 1) + (u = -1)` double-integral representation of `solidReprodKernel d β γ 0 n`. -/
theorem solidReprodKernel_pos_zero_eq {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ} (hβ : 0 < β)
    (hγ : -1 < γ) (n : ℕ) (p q : paraboloidSolid d) :
    solidReprodKernel d β γ 0 n p q =
      Polynomial.jacobiWeightNormConst (((d : ℝ) - 1) / 2) (β - 1) *
        Polynomial.gegenbauerWeightConst β *
        ((∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
            ParabolicBiangle.parabolicReprodKernel γ (β + ((d : ℝ) - 1) / 2) n
                (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ 1, q.1.2) *
              (1 - z₁) ^ (((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
              (1 - z₂ ^ 2) ^ (β - 1 / 2)) +
          (∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
            ParabolicBiangle.parabolicReprodKernel γ (β + ((d : ℝ) - 1) / 2) n
                (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ (-1), q.1.2) *
              (1 - z₁) ^ (((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
              (1 - z₂ ^ 2) ^ (β - 1 / 2))) / 2 := by
  let _ := hγ
  rw [solidReprodKernel_zero_mu_eq_sum_zonalGegenbauerPoly (by omega) β γ n p q]; dsimp only
  have hS_eq (u : ℝ) : (∑ m ∈ Finset.range (n + 1),
      ((Polynomial.jacobiPoly ℝ ((m : ℝ) + β + ((d : ℝ) - 1) / 2) γ (n - m)).eval
            (1 - 2 * p.1.2) *
          (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + ((d : ℝ) - 1) / 2) γ (n - m)).eval
            (1 - 2 * q.1.2) /
        solidBasisNormSq d β γ 0 m n) * p.1.2 ^ ((m : ℝ) / 2) * q.1.2 ^ ((m : ℝ) / 2) *
        (Polynomial.zonalGegenbauerPoly (((d : ℝ) - 1) / 2) m).eval (solidXi0 d p q u)) =
      solidZonalSum d β γ 0 n p q u := by
    dsimp only [solidZonalSum, solidKernelTerm]; simp only [add_zero, zero_add]
  have h1 := solidZonalSum_eq_double_integral_parabolic hd hβ γ le_rfl n p q 1
  have hm1 := solidZonalSum_eq_double_integral_parabolic hd hβ γ le_rfl n p q (-1)
  simp only [zero_add, add_zero] at h1 hm1
  rw [hS_eq 1, hS_eq (-1), h1, hm1]; ring

/-- **Theorem 4.3** (`\label{eq:reprodSV2}`, `main.tex:1233-1237`), regime `β = 0`, `0 < μ`:
single-integral representation of `solidReprodKernel d 0 γ μ n`. -/
theorem solidReprodKernel_zero_pos_eq {d : ℕ} (hd : 2 ≤ d) {γ μ : ℝ} (hγ : -1 < γ)
    (hμ : 0 < μ) (n : ℕ) (p q : paraboloidSolid d) :
    solidReprodKernel d 0 γ μ n p q =
      Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
        ∫ u in (-1 : ℝ)..1,
          ParabolicBiangle.parabolicReprodKernel γ (μ + ((d : ℝ) - 1) / 2) n
              (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi0 d p q u, q.1.2) *
            (1 - u ^ 2) ^ (μ - 1) := by
  let _ := hγ
  rw [solidReprodKernel_eq_integral_zonalGegenbauerPoly (by omega) 0 γ hμ n p q]
  congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hp := parabolicReprodKernel_solid_eq_sum_zonal hd 0 γ μ le_rfl hμ.le n p.1.2 q.1.2
    (paraboloidSolid_snd_nonneg d p) (paraboloidSolid_snd_nonneg d q) (solidXi0 d p q u)
  simp only [zero_add] at hp ⊢; rw [hp]

/-- **Theorem 4.3** (`\label{eq:reprodSV2}`, `main.tex:1239`), boundary regime `β = 0`, `μ = 0`:
symmetric `(u = 1) + (u = -1)` formula for `solidReprodKernel d 0 γ 0 n`. -/
theorem solidReprodKernel_zero_zero_eq {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : -1 < γ) (n : ℕ)
    (p q : paraboloidSolid d) :
    solidReprodKernel d 0 γ 0 n p q =
      (ParabolicBiangle.parabolicReprodKernel γ (((d : ℝ) - 1) / 2) n
          (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi0 d p q 1, q.1.2) +
        ParabolicBiangle.parabolicReprodKernel γ (((d : ℝ) - 1) / 2) n
          (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi0 d p q (-1), q.1.2)) / 2 := by
  let _ := hγ
  rw [solidReprodKernel_zero_mu_eq_sum_zonalGegenbauerPoly (by omega) 0 γ n p q]
  have h1 := parabolicReprodKernel_solid_eq_sum_zonal hd 0 γ 0 le_rfl le_rfl n p.1.2 q.1.2
    (paraboloidSolid_snd_nonneg d p) (paraboloidSolid_snd_nonneg d q) (solidXi0 d p q 1)
  have hm1 := parabolicReprodKernel_solid_eq_sum_zonal hd 0 γ 0 le_rfl le_rfl n p.1.2 q.1.2
    (paraboloidSolid_snd_nonneg d p) (paraboloidSolid_snd_nonneg d q) (solidXi0 d p q (-1))
  simp only [zero_add, add_zero] at h1 hm1 ⊢; rw [h1, hm1]

private lemma continuous_ring_choose_real (k : ℕ) :
    Continuous (fun r : ℝ ↦ Ring.choose r k) := by
  have heq : (fun r : ℝ ↦ Ring.choose r k) =
      fun r ↦ (ascPochhammer ℝ k).eval (r - (k : ℝ) + 1) / (k ! : ℝ) := by
    ext r
    have h : (k ! : ℝ) * Ring.multichoose (r - (k : ℝ) + 1) k =
        (ascPochhammer ℕ k).smeval (r - (k : ℝ) + 1) := by
      simpa [nsmul_eq_mul] using
        Ring.factorial_nsmul_multichoose_eq_ascPochhammer (r - (k : ℝ) + 1) k
    rw [Ring.multichoose_eq, Polynomial.ascPochhammer_smeval_eq_eval,
      show r - (k : ℝ) + 1 + (k : ℝ) - 1 = r by ring] at h
    rw [eq_div_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero), mul_comm, h]
  rw [heq]; fun_prop

private lemma continuous_jacobiPoly_eval_param {α β' : ℝ → ℝ} (hα : Continuous α)
    (hβ : Continuous β') (k : ℕ) (x : ℝ) :
    Continuous (fun μ : ℝ ↦ (Polynomial.jacobiPoly ℝ (α μ) (β' μ) k).eval x) := by
  simp only [Polynomial.jacobiPoly_def, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  refine continuous_finsetSum _ fun j _ ↦
    ((((continuous_ring_choose_real j).comp (hα.add continuous_const)).mul
      ((continuous_ring_choose_real (k - j)).comp (hβ.add continuous_const))).mul
      continuous_const).mul continuous_const

private lemma continuousWithinAt_normalizedJacobiNormSq {α β' : ℝ → ℝ}
    (hα : Continuous α) (hβ : Continuous β') (hα0 : -1 < α 0) (hβ0 : -1 < β' 0) (k : ℕ) :
    ContinuousWithinAt (fun μ : ℝ ↦ Polynomial.normalizedJacobiNormSq (α μ) (β' μ) k)
      (Set.Ici 0) 0 := by
  have hIoo : ∀ᶠ μ in nhds 0, -1 < α μ ∧ -1 < β' μ :=
    (hα.continuousAt.eventually (Ioi_mem_nhds hα0)).and
      (hβ.continuousAt.eventually (Ioi_mem_nhds hβ0))
  rcases eq_or_ne k 0 with rfl | hk
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_ |>.continuousWithinAt
    filter_upwards [hIoo] with μ hμ; exact (Polynomial.normalizedJacobiNormSq_zero hμ.1 hμ.2).symm
  · let num : ℝ → ℝ := fun μ ↦ (ascPochhammer ℝ k).eval (α μ + 1) *
      (ascPochhammer ℝ k).eval (β' μ + 1) * (α μ + β' μ + (k : ℝ) + 1)
    let den : ℝ → ℝ := fun μ ↦ (k ! : ℝ) * (ascPochhammer ℝ k).eval (α μ + β' μ + 2) *
      (α μ + β' μ + 2 * (k : ℝ) + 1)
    have hcont : ContinuousAt (fun μ ↦ num μ / den μ) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
        (ascPochhammer_pos k (α 0 + β' 0 + 2) (by linarith)).ne') (by linarith)
    refine (hcont.congr ?_).continuousWithinAt
    filter_upwards [hIoo] with μ hμ
    exact (Polynomial.normalizedJacobiNormSq_eq_pochhammer hμ.1 hμ.2 k (Or.inl hk)).symm

private lemma continuousWithinAt_solidBasisNormSq_inv {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ}
    (hβ : 0 ≤ β) (hγ : -1 < γ) (m n : ℕ) :
    ContinuousWithinAt (fun μ : ℝ ↦ (solidBasisNormSq d β γ μ m n)⁻¹) (Set.Ici 0) 0 := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have heq : Set.EqOn (fun μ : ℝ ↦ (solidBasisNormSq d β γ μ m n)⁻¹)
      (fun μ ↦ ((ascPochhammer ℝ m).eval (β + μ + ((d : ℝ) - 1) / 2 + γ + 2) /
          (ascPochhammer ℝ m).eval (β + μ + ((d : ℝ) - 1) / 2 + 1)) /
        Polynomial.normalizedJacobiNormSq
          ((m : ℝ) + β + ((d : ℝ) - 1) / 2 + μ) γ (n - m)) (Set.Ici 0) := by
    intro μ (hμ : 0 ≤ μ); dsimp only
    rw [solidBasisNormSq_inv_eq, ← inv_div (Polynomial.jacobiBetaConst _ γ),
      Polynomial.jacobiBetaConst_div_add_nat (by linarith) hγ m, inv_div,
      show β + μ + ((d : ℝ) - 1) / 2 + (m : ℝ) = (m : ℝ) + β + ((d : ℝ) - 1) / 2 + μ by ring]
  have hrat : ContinuousAt (fun μ : ℝ ↦
      (ascPochhammer ℝ m).eval (β + μ + ((d : ℝ) - 1) / 2 + γ + 2) /
        (ascPochhammer ℝ m).eval (β + μ + ((d : ℝ) - 1) / 2 + 1)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop)
      (ascPochhammer_pos m (β + 0 + ((d : ℝ) - 1) / 2 + 1) (by linarith)).ne'
  have hnorm := continuousWithinAt_normalizedJacobiNormSq
    (by fun_prop : Continuous fun μ : ℝ ↦ (m : ℝ) + β + ((d : ℝ) - 1) / 2 + μ)
    (continuous_const (y := γ)) (by linarith [Nat.cast_nonneg (α := ℝ) m]) hγ (n - m)
  have hnorm_ne := (Polynomial.normalizedJacobiNormSq_pos
    (by linarith [Nat.cast_nonneg (α := ℝ) m] : -1 < (m : ℝ) + β + ((d : ℝ) - 1) / 2 + 0)
    hγ (n - m)).ne'
  exact (hrat.continuousWithinAt.div hnorm hnorm_ne).congr heq (heq (le_refl 0))

private lemma tendsto_solidReprodKernel_mu_zero {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ} (hβ : 0 ≤ β)
    (hγ : -1 < γ) (n : ℕ) (p q : paraboloidSolid d) :
    Filter.Tendsto (fun μ : ℝ ↦ solidReprodKernel d β γ μ n p q)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (solidReprodKernel d β γ 0 n p q)) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let b₀ : ℝ := ((d : ℝ) - 1) / 2
  have hb₀ : 1 / 2 ≤ b₀ := by dsimp only [b₀]; linarith
  let c : ℕ → ℝ → ℝ := fun m μ ↦
    (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + b₀) γ (n - m)).eval (1 - 2 * p.1.2) *
      (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + b₀) γ (n - m)).eval (1 - 2 * q.1.2) *
      (solidBasisNormSq d β γ μ m n)⁻¹ * p.1.2 ^ ((m : ℝ) / 2) * q.1.2 ^ ((m : ℝ) / 2)
  let dz : ℕ → ℝ → ℝ := fun m μ ↦
    (Polynomial.jacobiPoly ℝ (μ + b₀ - 1 / 2) (μ + b₀ - 1 / 2) m).eval 1 /
      Polynomial.normalizedJacobiNormSq (μ + b₀ - 1 / 2) (μ + b₀ - 1 / 2) m
  let A : ℕ → ℕ → ℝ → ℝ := fun m k μ ↦ c m μ * dz m μ *
    (Ring.choose (μ + b₀ - 1 / 2 + (m : ℝ)) k * Ring.choose (μ + b₀ - 1 / 2 + (m : ℝ)) (m - k))
  let phi : ℕ → ℕ → ℝ → ℝ := fun m k x ↦ (2⁻¹ * (x - 1)) ^ (m - k) * (2⁻¹ * (x + 1)) ^ k
  let F : ℝ → ℝ → ℝ := fun μ u ↦
    ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1), A m k μ * phi m k (solidXi0 d p q u)
  have hF_eq (μ : ℝ) (hμ : 0 ≤ μ) (u : ℝ) : F μ u = solidZonalSum d β γ μ n p q u := by
    dsimp only [F, solidZonalSum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.zonalGegenbauerPoly_eq_jacobi_div (by linarith) m,
      Polynomial.eval_mul, Polynomial.eval_C]
    conv_rhs => rhs; rhs; rw [Polynomial.jacobiPoly_def]
    simp_rw [Polynomial.eval_finsetSum]
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    dsimp only [A, c, dz, phi, solidKernelTerm, b₀]; ring
  have hF_cont : ContinuousOn (F 0) (Set.Icc (-1 : ℝ) 1) :=
    (by dsimp only [F]; simp_rw [solidXi0_apply]; fun_prop : Continuous (F 0)).continuousOn
  have h0_eq : (F 0 1 + F 0 (-1)) / 2 = solidReprodKernel d β γ 0 n p q := by
    rw [hF_eq 0 le_rfl 1, hF_eq 0 le_rfl (-1),
      solidReprodKernel_zero_mu_eq_sum_zonalGegenbauerPoly (by omega) β γ n p q]
    simp only [solidZonalSum, solidKernelTerm, zero_add, add_zero]
  have hlim0 := h0_eq ▸ Polynomial.tendsto_gegenbauerWeightConst_integral_zero hF_cont
  have hA_lim (m k : ℕ) :
      Filter.Tendsto (A m k) (nhdsWithin 0 (Set.Ioi 0)) (nhds (A m k 0)) := by
    have hc_cont : ContinuousWithinAt (c m) (Set.Ici 0) 0 := by
      have hp1 (x : ℝ) : ContinuousWithinAt (fun μ : ℝ ↦
          (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + b₀) γ (n - m)).eval x) (Set.Ici 0) 0 :=
        (continuous_jacobiPoly_eval_param (α := fun μ : ℝ ↦ (m : ℝ) + β + μ + b₀)
          (β' := fun _ ↦ γ) (by fun_prop) continuous_const (n - m) x).continuousWithinAt
      exact ((((hp1 (1 - 2 * p.1.2)).mul (hp1 (1 - 2 * q.1.2))).mul
        (continuousWithinAt_solidBasisNormSq_inv hd hβ hγ m n)).mul
        continuousWithinAt_const).mul continuousWithinAt_const
    have hdz_cont : ContinuousWithinAt (dz m) (Set.Ici 0) 0 := by
      have hp1 : ContinuousWithinAt (fun μ : ℝ ↦
          (Polynomial.jacobiPoly ℝ (μ + b₀ - 1 / 2) (μ + b₀ - 1 / 2) m).eval 1) (Set.Ici 0) 0 :=
        (continuous_jacobiPoly_eval_param (α := fun μ : ℝ ↦ μ + b₀ - 1 / 2)
          (β' := fun μ : ℝ ↦ μ + b₀ - 1 / 2) (by fun_prop) (by fun_prop) m 1).continuousWithinAt
      have hnorm := continuousWithinAt_normalizedJacobiNormSq
        (by fun_prop : Continuous fun μ : ℝ ↦ μ + b₀ - 1 / 2)
        (by fun_prop : Continuous fun μ : ℝ ↦ μ + b₀ - 1 / 2) (by linarith) (by linarith) m
      exact hp1.div hnorm (Polynomial.normalizedJacobiNormSq_pos
        (by linarith : -1 < (0 : ℝ) + b₀ - 1 / 2) (by linarith : -1 < (0 : ℝ) + b₀ - 1 / 2) m).ne'
    have hch1 := (continuous_ring_choose_real k).comp
      (by fun_prop : Continuous fun μ : ℝ ↦ μ + b₀ - 1 / 2 + (m : ℝ))
    have hch2 := (continuous_ring_choose_real (m - k)).comp
      (by fun_prop : Continuous fun μ : ℝ ↦ μ + b₀ - 1 / 2 + (m : ℝ))
    exact ((hc_cont.mul hdz_cont).mul (hch1.mul hch2).continuousWithinAt).tendsto.mono_left
      (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  let B : ℝ → ℝ := fun μ ↦
    ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1), |A m k μ - A m k 0|
  have hB_lim : Filter.Tendsto B (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [show (0 : ℝ) = ∑ m ∈ Finset.range (n + 1), ∑ _k ∈ Finset.range (m + 1), 0 by simp]
    refine finset_sum_tendsto _ fun m _ ↦ finset_sum_tendsto _ fun k _ ↦ ?_
    simpa using ((hA_lim m k).sub_const (A m k 0)).abs
  have hphi_le (m k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |phi m k x| ≤ 1 := by
    have hx1 : |2⁻¹ * (x - 1)| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx2 : |2⁻¹ * (x + 1)| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    dsimp only [phi]; rw [abs_mul, abs_pow, abs_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hx1) (by positivity)).trans
      (by simpa using pow_le_one₀ (abs_nonneg _) hx2)
  have hF_diff_le (μ : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) : |F μ u - F 0 u| ≤ B μ := by
    have hsub : F μ u - F 0 u = ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (A m k μ - A m k 0) * phi m k (solidXi0 d p q u) := by
      dsimp only [F]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsub]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hphi_le m k (solidXi0_mem_Icc d p q hu))
  have hdiff_lim : Filter.Tendsto (fun μ : ℝ ↦
      Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
        (∫ u in (-1 : ℝ)..1, F μ u * (1 - u ^ 2) ^ (μ - 1)) -
      Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
        (∫ u in (-1 : ℝ)..1, F 0 u * (1 - u ^ 2) ^ (μ - 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine squeeze_zero_norm' ?_ hB_lim
    filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
    have hC_pos := Polynomial.gegenbauerWeightConst_pos (by linarith : -1 / 2 < μ - 1 / 2)
    have hiF (r : ℝ) : IntervalIntegrable (fun u ↦ F r u * (1 - u ^ 2) ^ (μ - 1)) volume (-1) 1 :=
      intervalIntegrable_mul_one_sub_sq hμ
        (by dsimp only [F]; simp_rw [solidXi0_apply]; fun_prop : Continuous (F r)).continuousOn
    have hiB : IntervalIntegrable (fun u : ℝ ↦ B μ * (1 - u ^ 2) ^ (μ - 1)) volume (-1) 1 :=
      intervalIntegrable_mul_one_sub_sq hμ (continuousOn_const (c := B μ))
    have hsub_int : Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
          (∫ u in (-1 : ℝ)..1, F μ u * (1 - u ^ 2) ^ (μ - 1)) -
        Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
          (∫ u in (-1 : ℝ)..1, F 0 u * (1 - u ^ 2) ^ (μ - 1)) =
        Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
          ∫ u in (-1 : ℝ)..1, (F μ u - F 0 u) * (1 - u ^ 2) ^ (μ - 1) := by
      rw [← mul_sub, ← intervalIntegral.integral_sub (hiF μ) (hiF 0)]
      exact congrArg _ (intervalIntegral.integral_congr fun _ _ ↦ by ring)
    have hae : ∀ᵐ u ∂volume, u ∈ Set.Ioc (-1 : ℝ) 1 →
        ‖(F μ u - F 0 u) * (1 - u ^ 2) ^ (μ - 1)‖ ≤ B μ * (1 - u ^ 2) ^ (μ - 1) := by
      filter_upwards with u hu
      have hw : 0 ≤ (1 - u ^ 2) ^ (μ - 1) := Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_right (hF_diff_le μ (Set.Ioc_subset_Icc_self hu)) hw
    have hbound_int := intervalIntegral.norm_integral_le_of_norm_le
      (by norm_num : (-1 : ℝ) ≤ 1) hae hiB
    have hB_val : ∫ u in (-1 : ℝ)..1, B μ * (1 - u ^ 2) ^ (μ - 1) =
        B μ * (Polynomial.gegenbauerWeightConst (μ - 1 / 2))⁻¹ := by
      rw [intervalIntegral.integral_const_mul]
      have h1 := Polynomial.intervalIntegral_one_sub_sq_rpow (lam := μ - 1 / 2) (by linarith)
      rw [show μ - 1 / 2 - 1 / 2 = μ - 1 by ring] at h1; rw [h1]
    rw [hsub_int, Real.norm_eq_abs, abs_mul, abs_of_pos hC_pos, ← Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hB_val ▸ hbound_int) hC_pos.le).trans_eq ?_
    rw [mul_comm (B μ), ← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul]
  have hsum : Filter.Tendsto (fun μ : ℝ ↦ Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
      (∫ u in (-1 : ℝ)..1, F μ u * (1 - u ^ 2) ^ (μ - 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (solidReprodKernel d β γ 0 n p q)) := by
    simpa [sub_add_cancel] using hdiff_lim.add hlim0
  refine hsum.congr' ?_; filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
  rw [solidReprodKernel_eq_integral_zonalSum (by omega) β γ hμ n p q]
  congr 1; exact intervalIntegral.integral_congr fun u _ ↦ by rw [hF_eq μ hμ.le u]

/-- Boundary limit `μ → 0⁺` of the `0 < β`, `0 < μ` triple-integral representation in Theorem 4.3
(`main.tex:1239`), converging to `solidReprodKernel d β γ 0 n p q`. -/
theorem tendsto_solidReprodKernel_pos_mu_zero {d : ℕ} (hd : 2 ≤ d) {β γ : ℝ} (hβ : 0 < β)
    (hγ : -1 < γ) (n : ℕ) (p q : paraboloidSolid d) :
    Filter.Tendsto (fun μ : ℝ ↦
        Polynomial.jacobiWeightNormConst (μ + ((d : ℝ) - 1) / 2) (β - 1) *
          Polynomial.gegenbauerWeightConst β * Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
          ∫ u in (-1 : ℝ)..1, ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
            ParabolicBiangle.parabolicReprodKernel γ (β + μ + ((d : ℝ) - 1) / 2) n
                (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ u, q.1.2) *
              (1 - z₁) ^ (μ + ((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
              (1 - z₂ ^ 2) ^ (β - 1 / 2) * (1 - u ^ 2) ^ (μ - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (solidReprodKernel d β γ 0 n p q)) := by
  refine (tendsto_solidReprodKernel_mu_zero hd hβ.le hγ n p q).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
  exact solidReprodKernel_pos_pos_eq hd hβ hγ hμ n p q

/-- Boundary limit `μ → 0⁺` of the `β = 0`, `0 < μ` integral representation in Theorem 4.3
(`main.tex:1239`), converging to `solidReprodKernel d 0 γ 0 n p q`. -/
theorem tendsto_solidReprodKernel_zero_mu_zero {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : -1 < γ)
    (n : ℕ) (p q : paraboloidSolid d) :
    Filter.Tendsto (fun μ : ℝ ↦
        Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
          ∫ u in (-1 : ℝ)..1,
            ParabolicBiangle.parabolicReprodKernel γ (μ + ((d : ℝ) - 1) / 2) n
                (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi0 d p q u, q.1.2) *
              (1 - u ^ 2) ^ (μ - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (solidReprodKernel d 0 γ 0 n p q)) := by
  refine (tendsto_solidReprodKernel_mu_zero hd le_rfl hγ n p q).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
  exact solidReprodKernel_zero_pos_eq hd hγ hμ n p q

/-! ## 3. Closed Cap Formula for the Partial-Sum Kernel (Corollary 4.4) -/

private lemma parabolicBiangle_mem_solid_slice {d : ℕ} (p₁ q : paraboloidSolid d) {u : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    (Real.sqrt q.1.2 * solidXi0 d p₁ q u, q.1.2) ∈ ParabolicBiangle.parabolicBiangle := by
  rw [ParabolicBiangle.mem_parabolicBiangle_iff]
  have hxi := solidXi0_mem_Icc d p₁ q hu
  have hxi2 : (solidXi0 d p₁ q u) ^ 2 ≤ 1 := by nlinarith [hxi.1, hxi.2]
  have hq0 := paraboloidSolid_snd_nonneg d q
  rw [mul_pow, Real.sq_sqrt hq0]
  exact ⟨mul_le_of_le_one_right hq0 hxi2, paraboloidSolid_snd_le_one d q⟩

private lemma intervalIntegrable_parabolicReprodKernel_solid {d : ℕ} (hd : 2 ≤ d)
    (γ : ℝ) {μ : ℝ} (hμ : 0 < μ) (m : ℕ) (p q : paraboloidSolid d) :
    IntervalIntegrable (fun u : ℝ ↦
      ParabolicBiangle.parabolicReprodKernel γ (μ + ((d : ℝ) - 1) / 2) m
          (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi0 d p q u, q.1.2) *
        (1 - u ^ 2) ^ (μ - 1)) volume (-1) 1 := by
  have heq (u : ℝ) : ParabolicBiangle.parabolicReprodKernel γ (μ + ((d : ℝ) - 1) / 2) m
      (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi0 d p q u, q.1.2) =
      solidZonalSum d 0 γ μ m p q u := by
    simpa only [solidZonalSum, solidKernelTerm, zero_add] using
      parabolicReprodKernel_solid_eq_sum_zonal hd 0 γ μ le_rfl hμ.le m p.1.2 q.1.2
        (paraboloidSolid_snd_nonneg d p) (paraboloidSolid_snd_nonneg d q) (solidXi0 d p q u)
  simp_rw [heq]
  exact intervalIntegrable_mul_one_sub_sq hμ (continuous_solidZonalSum d 0 γ μ m p q).continuousOn

/-- **Corollary 4.4** (`main.tex:1285-1298`), regime `0 < μ`: univariate-Jacobi-times-Gegenbauer
double-integral formula for `solidSumKernel d 0 γ μ n (x, 1) q` on the cap `t = 1`. -/
theorem solidSumKernel_cap_zero_pos_eq {d : ℕ} (hd : 2 ≤ d) {γ μ : ℝ} (hγ : -1 < γ)
    (hμ : 0 < μ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (q : paraboloidSolid d) :
    solidSumKernel d 0 γ μ n (paraboloidSolidMk d x hx 1 ⟨zero_le_one, le_rfl⟩) q =
      ((Polynomial.jacobiPoly ℝ (γ + (μ + ((d : ℝ) - 1) / 2) + 1)
            (μ + ((d : ℝ) - 1) / 2) n).eval 1 /
          Polynomial.normalizedJacobiNormSq (γ + (μ + ((d : ℝ) - 1) / 2) + 1)
            (μ + ((d : ℝ) - 1) / 2) n) *
        Polynomial.jacobiWeightNormConst (γ + (μ + ((d : ℝ) - 1) / 2) + 1)
          (μ + ((d : ℝ) - 1) / 2) * Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
        ∫ u in (-1 : ℝ)..1, ∫ v in (-1 : ℝ)..1,
          (Polynomial.jacobiPoly ℝ (γ + (μ + ((d : ℝ) - 1) / 2) + 1)
                (μ + ((d : ℝ) - 1) / 2) n).eval
              (ParabolicBiangle.parabolicCornerArg (Real.sqrt q.1.2 *
                solidXi0 d (paraboloidSolidMk d x hx 1 ⟨zero_le_one, le_rfl⟩) q u, q.1.2) v) *
            Polynomial.jacobiWeight (γ + (μ + ((d : ℝ) - 1) / 2) + 1)
              (μ + ((d : ℝ) - 1) / 2) v * (1 - u ^ 2) ^ (μ - 1) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let p₁ : paraboloidSolid d := paraboloidSolidMk d x hx 1 ⟨zero_le_one, le_rfl⟩
  have hp₁_snd : p₁.1.2 = 1 :=
    (congrArg Prod.snd (coe_paraboloidSolidMk d x hx 1 _)).trans (by simp)
  have hsum_step : solidSumKernel d 0 γ μ n p₁ q =
      Polynomial.gegenbauerWeightConst (μ - 1 / 2) * ∫ u in (-1 : ℝ)..1,
        ParabolicBiangle.parabolicSumKernel γ (μ + ((d : ℝ) - 1) / 2) n
            ParabolicBiangle.parabolicCorner (Real.sqrt q.1.2 * solidXi0 d p₁ q u, q.1.2) *
          (1 - u ^ 2) ^ (μ - 1) := by
    rw [solidSumKernel_def]
    simp_rw [solidReprodKernel_zero_pos_eq hd hγ hμ _ p₁ q, ← Finset.mul_sum,
      ← intervalIntegral.integral_finsetSum fun m _ ↦
        intervalIntegrable_parabolicReprodKernel_solid hd γ hμ m p₁ q]
    congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← Finset.sum_mul, hp₁_snd, Real.sqrt_one, ← ParabolicBiangle.parabolicCorner_def,
      ← ParabolicBiangle.parabolicSumKernel_def]
  rw [hsum_step]; set τ : ℝ := μ + ((d : ℝ) - 1) / 2
  set C_k : ℝ := ((Polynomial.jacobiPoly ℝ (γ + τ + 1) τ n).eval 1 /
      Polynomial.normalizedJacobiNormSq (γ + τ + 1) τ n) *
    Polynomial.jacobiWeightNormConst (γ + τ + 1) τ
  rw [mul_comm C_k (Polynomial.gegenbauerWeightConst (μ - 1 / 2)),
    mul_assoc (Polynomial.gegenbauerWeightConst (μ - 1 / 2))]
  congr 1; rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
  rw [ParabolicBiangle.parabolicSumKernel_corner_eq hγ (by dsimp only [τ]; linarith)
    (parabolicBiangle_mem_solid_slice p₁ q hu) n]
  change (C_k * ∫ v in (-1 : ℝ)..1, _) * (1 - u ^ 2) ^ (μ - 1) = _
  rw [mul_assoc, ← intervalIntegral.integral_mul_const]

/-- **Corollary 4.4** (`main.tex:1285-1298`), boundary regime `μ = 0`: symmetric
`(u = 1) + (u = -1)` univariate Jacobi integral formula on the cap `t = 1`. -/
theorem solidSumKernel_cap_zero_zero_eq {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : -1 < γ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (q : paraboloidSolid d) :
    solidSumKernel d 0 γ 0 n (paraboloidSolidMk d x hx 1 ⟨zero_le_one, le_rfl⟩) q =
      ((Polynomial.jacobiPoly ℝ (γ + ((d : ℝ) - 1) / 2 + 1) (((d : ℝ) - 1) / 2) n).eval 1 /
          Polynomial.normalizedJacobiNormSq (γ + ((d : ℝ) - 1) / 2 + 1)
            (((d : ℝ) - 1) / 2) n) *
        Polynomial.jacobiWeightNormConst (γ + ((d : ℝ) - 1) / 2 + 1) (((d : ℝ) - 1) / 2) *
        ((∫ v in (-1 : ℝ)..1,
            (Polynomial.jacobiPoly ℝ (γ + ((d : ℝ) - 1) / 2 + 1) (((d : ℝ) - 1) / 2) n).eval
                (ParabolicBiangle.parabolicCornerArg (Real.sqrt q.1.2 * solidXi0 d
                  (paraboloidSolidMk d x hx 1 ⟨zero_le_one, le_rfl⟩) q 1, q.1.2) v) *
              Polynomial.jacobiWeight (γ + ((d : ℝ) - 1) / 2 + 1) (((d : ℝ) - 1) / 2) v) +
          (∫ v in (-1 : ℝ)..1,
            (Polynomial.jacobiPoly ℝ (γ + ((d : ℝ) - 1) / 2 + 1) (((d : ℝ) - 1) / 2) n).eval
                (ParabolicBiangle.parabolicCornerArg (Real.sqrt q.1.2 * solidXi0 d
                  (paraboloidSolidMk d x hx 1 ⟨zero_le_one, le_rfl⟩) q (-1), q.1.2) v) *
              Polynomial.jacobiWeight (γ + ((d : ℝ) - 1) / 2 + 1)
                (((d : ℝ) - 1) / 2) v)) / 2 := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let p₁ : paraboloidSolid d := paraboloidSolidMk d x hx 1 ⟨zero_le_one, le_rfl⟩
  have hp₁_snd : p₁.1.2 = 1 :=
    (congrArg Prod.snd (coe_paraboloidSolidMk d x hx 1 _)).trans (by simp)
  have hsum_step : solidSumKernel d 0 γ 0 n p₁ q =
      (ParabolicBiangle.parabolicSumKernel γ (((d : ℝ) - 1) / 2) n
          ParabolicBiangle.parabolicCorner (Real.sqrt q.1.2 * solidXi0 d p₁ q 1, q.1.2) +
        ParabolicBiangle.parabolicSumKernel γ (((d : ℝ) - 1) / 2) n
          ParabolicBiangle.parabolicCorner
            (Real.sqrt q.1.2 * solidXi0 d p₁ q (-1), q.1.2)) / 2 := by
    rw [solidSumKernel_def]
    simp_rw [solidReprodKernel_zero_zero_eq hd hγ _ p₁ q, ← Finset.sum_div,
      Finset.sum_add_distrib, hp₁_snd, Real.sqrt_one, ← ParabolicBiangle.parabolicCorner_def,
      ← ParabolicBiangle.parabolicSumKernel_def]
  rw [hsum_step,
    ParabolicBiangle.parabolicSumKernel_corner_eq hγ (by linarith)
      (parabolicBiangle_mem_solid_slice p₁ q ⟨by norm_num, le_rfl⟩) n,
    ParabolicBiangle.parabolicSumKernel_corner_eq hγ (by linarith)
      (parabolicBiangle_mem_solid_slice p₁ q ⟨le_rfl, by norm_num⟩) n]; ring

/-! ## 4. Translation Operator, Pseudo-Convolution, and Kernel Bridges (Defs 4.5 & 4.7) -/

/-- **Definition 4.5** (`main.tex:1323-1341`): solid-paraboloid translation operator `T_{β, γ, μ}`
lifting kernels `g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ` from `parabolicBiangle` to `paraboloidSolid d`. -/
def solidTransOp (d : ℕ) (β _γ μ : ℝ) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (p q : paraboloidSolid d) : ℝ :=
  if β = 0 then
    if μ = 0 then
      (g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi0 d p q 1, q.1.2) +
        g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi0 d p q (-1), q.1.2)) / 2
    else
      Polynomial.gegenbauerWeightConst (μ - 1 / 2) * ∫ u in (-1 : ℝ)..1,
        g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi0 d p q u, q.1.2) *
          (1 - u ^ 2) ^ (μ - 1)
  else
    if μ = 0 then
      Polynomial.jacobiWeightNormConst (((d : ℝ) - 1) / 2) (β - 1) *
        Polynomial.gegenbauerWeightConst β *
        ((∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
            g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ 1, q.1.2) *
              (1 - z₁) ^ (((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) * (1 - z₂ ^ 2) ^ (β - 1 / 2)) +
          (∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
            g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ (-1), q.1.2) *
              (1 - z₁) ^ (((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
              (1 - z₂ ^ 2) ^ (β - 1 / 2))) / 2
    else
      Polynomial.jacobiWeightNormConst (μ + ((d : ℝ) - 1) / 2) (β - 1) *
        Polynomial.gegenbauerWeightConst β * Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
        ∫ u in (-1 : ℝ)..1, ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
          g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ u, q.1.2) *
            (1 - z₁) ^ (μ + ((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
            (1 - z₂ ^ 2) ^ (β - 1 / 2) * (1 - u ^ 2) ^ (μ - 1)

/-- Definitional unfolding of `solidTransOp`. -/
theorem solidTransOp_def (d : ℕ) (β γ μ : ℝ) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (p q : paraboloidSolid d) :
    solidTransOp d β γ μ g p q =
      if β = 0 then
        if μ = 0 then
          (g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi0 d p q 1, q.1.2) +
            g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi0 d p q (-1), q.1.2)) / 2
        else
          Polynomial.gegenbauerWeightConst (μ - 1 / 2) * ∫ u in (-1 : ℝ)..1,
            g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi0 d p q u, q.1.2) *
              (1 - u ^ 2) ^ (μ - 1)
      else
        if μ = 0 then
          Polynomial.jacobiWeightNormConst (((d : ℝ) - 1) / 2) (β - 1) *
            Polynomial.gegenbauerWeightConst β *
            ((∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
                g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ 1, q.1.2) *
                  (1 - z₁) ^ (((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
                  (1 - z₂ ^ 2) ^ (β - 1 / 2)) +
              (∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
                g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ (-1), q.1.2) *
                  (1 - z₁) ^ (((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
                  (1 - z₂ ^ 2) ^ (β - 1 / 2))) / 2
        else
          Polynomial.jacobiWeightNormConst (μ + ((d : ℝ) - 1) / 2) (β - 1) *
            Polynomial.gegenbauerWeightConst β * Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
            ∫ u in (-1 : ℝ)..1, ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
              g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ u, q.1.2) *
                (1 - z₁) ^ (μ + ((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
                (1 - z₂ ^ 2) ^ (β - 1 / 2) * (1 - u ^ 2) ^ (μ - 1) := by rfl

/-- Specialization of `solidTransOp` for `β ≠ 0`, `μ ≠ 0`. -/
theorem solidTransOp_pos_pos (d : ℕ) {β : ℝ} (hβ : β ≠ 0) (γ : ℝ) {μ : ℝ} (hμ : μ ≠ 0)
    (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (p q : paraboloidSolid d) :
    solidTransOp d β γ μ g p q =
      Polynomial.jacobiWeightNormConst (μ + ((d : ℝ) - 1) / 2) (β - 1) *
        Polynomial.gegenbauerWeightConst β * Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
        ∫ u in (-1 : ℝ)..1, ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
          g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ u, q.1.2) *
            (1 - z₁) ^ (μ + ((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
            (1 - z₂ ^ 2) ^ (β - 1 / 2) * (1 - u ^ 2) ^ (μ - 1) := by
  rw [solidTransOp_def, ite_eq_right_iff.mpr (fun h ↦ (hβ h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hμ h).elim)]

/-- Specialization of `solidTransOp` for `β ≠ 0`, `μ = 0`. -/
theorem solidTransOp_pos_zero (d : ℕ) {β : ℝ} (hβ : β ≠ 0) (γ : ℝ)
    (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (p q : paraboloidSolid d) :
    solidTransOp d β γ 0 g p q =
      Polynomial.jacobiWeightNormConst (((d : ℝ) - 1) / 2) (β - 1) *
        Polynomial.gegenbauerWeightConst β *
        ((∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
            g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ 1, q.1.2) *
              (1 - z₁) ^ (((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) * (1 - z₂ ^ 2) ^ (β - 1 / 2)) +
          (∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
            g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ (-1), q.1.2) *
              (1 - z₁) ^ (((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
              (1 - z₂ ^ 2) ^ (β - 1 / 2))) / 2 := by
  rw [solidTransOp_def, ite_eq_right_iff.mpr (fun h ↦ (hβ h).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

/-- Specialization of `solidTransOp` for `β = 0`, `μ ≠ 0`. -/
theorem solidTransOp_zero_pos (d : ℕ) (γ : ℝ) {μ : ℝ} (hμ : μ ≠ 0)
    (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (p q : paraboloidSolid d) :
    solidTransOp d 0 γ μ g p q = Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
      ∫ u in (-1 : ℝ)..1, g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi0 d p q u, q.1.2) *
        (1 - u ^ 2) ^ (μ - 1) := by
  rw [solidTransOp_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hμ h).elim)]

/-- Specialization of `solidTransOp` for `β = 0`, `μ = 0`. -/
theorem solidTransOp_zero_zero (d : ℕ) (γ : ℝ) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (p q : paraboloidSolid d) :
    solidTransOp d 0 γ 0 g p q =
      (g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi0 d p q 1, q.1.2) +
        g (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi0 d p q (-1), q.1.2)) / 2 := by
  rw [solidTransOp_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

/-- **Definition 4.7** (`main.tex:1415-1423`): solid-paraboloid pseudo-convolution
`(f *_{\mathbb{V}} g)(p)` against `paraboloidSolidMeasure d β γ μ`. -/
def solidPseudoConv (d : ℕ) (β γ μ : ℝ) (f : paraboloidSolid d → ℝ)
    (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (p : paraboloidSolid d) : ℝ :=
  ∫ q, f q * solidTransOp d β γ μ g q p ∂(paraboloidSolidMeasure d β γ μ)

/-- Definitional unfolding of `solidPseudoConv`. -/
theorem solidPseudoConv_def (d : ℕ) (β γ μ : ℝ) (f : paraboloidSolid d → ℝ)
    (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (p : paraboloidSolid d) :
    solidPseudoConv d β γ μ f g p =
      ∫ q, f q * solidTransOp d β γ μ g q p ∂(paraboloidSolidMeasure d β γ μ) := by rfl

/-- Kernel bridge `(4.9)` (`main.tex:1345`): `solidReprodKernel d β γ μ n` equals `solidTransOp`
applied to `ParabolicBiangle.parabolicReprodKernel γ (β + μ + (d - 1) / 2) n` for `2 ≤ d`,
`0 ≤ β`, `-1 < γ`, and `0 ≤ μ`. -/
theorem solidReprodKernel_eq_solidTransOp {d : ℕ} (hd : 2 ≤ d) {β γ μ : ℝ} (hβ : 0 ≤ β)
    (hγ : -1 < γ) (hμ : 0 ≤ μ) (n : ℕ) (p q : paraboloidSolid d) :
    solidReprodKernel d β γ μ n p q =
      solidTransOp d β γ μ
        (ParabolicBiangle.parabolicReprodKernel γ (β + μ + ((d : ℝ) - 1) / 2) n) p q := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos <;> rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · rw [solidTransOp_zero_zero, zero_add, zero_add]
    exact solidReprodKernel_zero_zero_eq hd hγ n p q
  · rw [solidTransOp_zero_pos d γ hμ_pos.ne', zero_add]
    exact solidReprodKernel_zero_pos_eq hd hγ hμ_pos n p q
  · rw [solidTransOp_pos_zero d hβ_pos.ne' γ, add_zero]
    exact solidReprodKernel_pos_zero_eq hd hβ_pos hγ n p q
  · rw [solidTransOp_pos_pos d hβ_pos.ne' γ hμ_pos.ne']
    exact solidReprodKernel_pos_pos_eq hd hβ_pos hγ hμ_pos n p q

/-- Projection bridge `(4.12)` (`main.tex:1428`): `solidProj d β γ μ n f` equals
`solidPseudoConv` with `ParabolicBiangle.parabolicReprodKernel γ (β + μ + (d - 1) / 2) n`. -/
theorem solidProj_eq_solidPseudoConv {d : ℕ} (hd : 2 ≤ d) {β γ μ : ℝ} (hβ : 0 ≤ β)
    (hγ : -1 < γ) (hμ : 0 ≤ μ) (n : ℕ) (f : paraboloidSolid d → ℝ) (p : paraboloidSolid d) :
    solidProj d β γ μ n f p =
      solidPseudoConv d β γ μ f
        (ParabolicBiangle.parabolicReprodKernel γ (β + μ + ((d : ℝ) - 1) / 2) n) p := by
  rw [solidProj_def, solidPseudoConv_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_); dsimp only
  rw [solidReprodKernel_symm d β γ μ n p q, solidReprodKernel_eq_solidTransOp hd hβ hγ hμ n q p]

private lemma sum_cesaro_solidReprod_double {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β)
    (γ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (δ : ℝ) (n : ℕ) (p q : paraboloidSolid d) (u : ℝ) :
    (Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) *
          (Polynomial.jacobiWeightNormConst (μ + ((d : ℝ) - 1) / 2) (β - 1) *
            Polynomial.gegenbauerWeightConst β * ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
              ParabolicBiangle.parabolicReprodKernel γ (β + μ + ((d : ℝ) - 1) / 2) k
                  (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ u, q.1.2) *
                (1 - z₁) ^ (μ + ((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
                (1 - z₂ ^ 2) ^ (β - 1 / 2)) =
      Polynomial.jacobiWeightNormConst (μ + ((d : ℝ) - 1) / 2) (β - 1) *
        Polynomial.gegenbauerWeightConst β * ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
          ParabolicBiangle.parabolicCesaroKernel γ (β + μ + ((d : ℝ) - 1) / 2) δ n
              (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ u, q.1.2) *
            (1 - z₁) ^ (μ + ((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
            (1 - z₂ ^ 2) ^ (β - 1 / 2) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let ck (k : ℕ) : ℝ :=
    (Ring.choose (δ + (n : ℝ)) n)⁻¹ * Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k)
  let P (k : ℕ) : ℝ[X] := ∑ m ∈ Finset.range (k + 1),
    Polynomial.C (solidKernelTerm d β γ μ m k p q) *
      Polynomial.zonalGegenbauerPoly (β + μ + ((d : ℝ) - 1) / 2) m
  have h_in (k : ℕ) (z₁ z₂ : ℝ) : ParabolicBiangle.parabolicReprodKernel γ
      (β + μ + ((d : ℝ) - 1) / 2) k (Real.sqrt p.1.2, p.1.2)
      (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ u, q.1.2) =
      (P k).eval ((1 - z₁) / 2 * solidXi0 d p q u + (1 + z₁) / 2 * z₂) := by
    rw [parabolicReprodKernel_solid_eq_sum_zonal hd β γ μ hβ.le hμ k p.1.2 q.1.2
      (paraboloidSolid_snd_nonneg d p) (paraboloidSolid_snd_nonneg d q),
      Polynomial.eval_finsetSum, solidXi_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [solidKernelTerm]
  have hterm (k : ℕ) : (Ring.choose (δ + (n : ℝ)) n)⁻¹ *
      (Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) *
        (Polynomial.jacobiWeightNormConst (μ + ((d : ℝ) - 1) / 2) (β - 1) *
          Polynomial.gegenbauerWeightConst β * ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
            ParabolicBiangle.parabolicReprodKernel γ (β + μ + ((d : ℝ) - 1) / 2) k
                (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi d p q z₁ z₂ u, q.1.2) *
              (1 - z₁) ^ (μ + ((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
              (1 - z₂ ^ 2) ^ (β - 1 / 2))) =
      Polynomial.jacobiWeightNormConst (μ + ((d : ℝ) - 1) / 2) (β - 1) *
        Polynomial.gegenbauerWeightConst β * (ck k * ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
          (P k).eval ((1 - z₁) / 2 * solidXi0 d p q u + (1 + z₁) / 2 * z₂) *
            (1 - z₁) ^ (μ + ((d : ℝ) - 1) / 2) * (1 + z₁) ^ (β - 1) *
            (1 - z₂ ^ 2) ^ (β - 1 / 2)) := by
    simp_rw [← h_in k]; dsimp only [ck]; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum,
    sum_double_integral_poly_eval (by linarith) hβ (solidXi0 d p q u) n P ck]
  congr 1; refine intervalIntegral.integral_congr fun z₁ _ ↦
    intervalIntegral.integral_congr fun z₂ _ ↦ ?_
  simp_rw [← h_in, ParabolicBiangle.parabolicCesaroKernel_eq_sum_reprodKernel, Finset.mul_sum]
  congr 3; exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [ck]; ring

/-- Cesàro kernel bridge `(4.13)` (`main.tex:1451`): `solidCesaroKernel d β γ μ δ n` equals
`solidTransOp` applied to `ParabolicBiangle.parabolicCesaroKernel γ (β + μ + (d - 1) / 2) δ n`
for `2 ≤ d`, `0 ≤ β`, `-1 < γ`, and `0 ≤ μ`. -/
theorem solidCesaroKernel_eq_solidTransOp {d : ℕ} (hd : 2 ≤ d) {β γ μ : ℝ} (hβ : 0 ≤ β)
    (hγ : -1 < γ) (hμ : 0 ≤ μ) (δ : ℝ) (n : ℕ) (p q : paraboloidSolid d) :
    solidCesaroKernel d β γ μ δ n p q =
      solidTransOp d β γ μ
        (ParabolicBiangle.parabolicCesaroKernel γ (β + μ + ((d : ℝ) - 1) / 2) δ n) p q := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos <;> rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · rw [solidTransOp_zero_zero, zero_add, zero_add, solidCesaroKernel_eq_sum_reprodKernel]
    simp_rw [ParabolicBiangle.parabolicCesaroKernel_eq_sum_reprodKernel,
      solidReprodKernel_zero_zero_eq hd hγ _ p q, mul_div_assoc', ← Finset.sum_div,
      mul_add, Finset.sum_add_distrib]; ring
  · rw [solidTransOp_zero_pos d γ hμ_pos.ne', zero_add, solidCesaroKernel_eq_sum_reprodKernel]
    have hint (m : ℕ) : IntervalIntegrable (fun u : ℝ ↦
        ((Ring.choose (δ + (n : ℝ)) n)⁻¹ * Ring.choose (δ + ((n - m : ℕ) : ℝ)) (n - m)) *
          (ParabolicBiangle.parabolicReprodKernel γ (μ + ((d : ℝ) - 1) / 2) m
              (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi0 d p q u, q.1.2) *
            (1 - u ^ 2) ^ (μ - 1))) volume (-1) 1 :=
      (intervalIntegrable_parabolicReprodKernel_solid hd γ hμ_pos m p q).const_mul _
    have hterm (m : ℕ) : (Ring.choose (δ + (n : ℝ)) n)⁻¹ *
          (Ring.choose (δ + ((n - m : ℕ) : ℝ)) (n - m) * solidReprodKernel d 0 γ μ m p q) =
        Polynomial.gegenbauerWeightConst (μ - 1 / 2) * ∫ u in (-1 : ℝ)..1,
          ((Ring.choose (δ + (n : ℝ)) n)⁻¹ * Ring.choose (δ + ((n - m : ℕ) : ℝ)) (n - m)) *
            (ParabolicBiangle.parabolicReprodKernel γ (μ + ((d : ℝ) - 1) / 2) m
                (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi0 d p q u, q.1.2) *
              (1 - u ^ 2) ^ (μ - 1)) := by
      rw [solidReprodKernel_zero_pos_eq hd hγ hμ_pos m p q, intervalIntegral.integral_const_mul]
      ring
    rw [Finset.mul_sum, Finset.sum_congr rfl fun m _ ↦ hterm m, ← Finset.mul_sum,
      ← intervalIntegral.integral_finsetSum fun m _ ↦ hint m]
    congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [ParabolicBiangle.parabolicCesaroKernel_eq_sum_reprodKernel,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  · rw [solidTransOp_pos_zero d hβ_pos.ne' γ, add_zero, solidCesaroKernel_eq_sum_reprodKernel]
    simp_rw [solidReprodKernel_pos_zero_eq hd hβ_pos hγ _ p q, mul_div_assoc', ← Finset.sum_div,
      mul_add, Finset.sum_add_distrib]
    rw [mul_div_assoc', mul_add]
    have h1 := sum_cesaro_solidReprod_double hd hβ_pos γ le_rfl δ n p q 1
    have hm1 := sum_cesaro_solidReprod_double hd hβ_pos γ le_rfl δ n p q (-1)
    simp only [zero_add, add_zero] at h1 hm1 ⊢; rw [h1, hm1]
  · rw [solidTransOp_pos_pos d hβ_pos.ne' γ hμ_pos.ne', solidCesaroKernel_eq_sum_reprodKernel]
    have hpull_u : (Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
          Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) * solidReprodKernel d β γ μ k p q =
        Polynomial.gegenbauerWeightConst (μ - 1 / 2) * ∫ u in (-1 : ℝ)..1,
          ((Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
            Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) * solidZonalSum d β γ μ k p q u) *
            (1 - u ^ 2) ^ (μ - 1) := by
      have hint (k : ℕ) : IntervalIntegrable (fun u : ℝ ↦
          ((Ring.choose (δ + (n : ℝ)) n)⁻¹ * Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k)) *
            solidZonalSum d β γ μ k p q u * (1 - u ^ 2) ^ (μ - 1)) volume (-1) 1 :=
        ((intervalIntegrable_mul_one_sub_sq hμ_pos
          (continuous_solidZonalSum d β γ μ k p q).continuousOn).const_mul
          ((Ring.choose (δ + (n : ℝ)) n)⁻¹ *
            Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k))).congr fun _ _ ↦ by ring
      have hterm (k : ℕ) : (Ring.choose (δ + (n : ℝ)) n)⁻¹ *
            (Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k) * solidReprodKernel d β γ μ k p q) =
          Polynomial.gegenbauerWeightConst (μ - 1 / 2) * ∫ u in (-1 : ℝ)..1,
            ((Ring.choose (δ + (n : ℝ)) n)⁻¹ * Ring.choose (δ + ((n - k : ℕ) : ℝ)) (n - k)) *
              solidZonalSum d β γ μ k p q u * (1 - u ^ 2) ^ (μ - 1) := by
        rw [solidReprodKernel_eq_integral_zonalSum (by omega) β γ hμ_pos k p q]
        simp_rw [mul_assoc]; rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]; ring
      rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum,
        ← intervalIntegral.integral_finsetSum fun k _ ↦ hint k]
      congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpull_u, mul_comm (Polynomial.jacobiWeightNormConst (μ + ((d : ℝ) - 1) / 2) (β - 1) *
        Polynomial.gegenbauerWeightConst β) (Polynomial.gegenbauerWeightConst (μ - 1 / 2)),
      mul_assoc (Polynomial.gegenbauerWeightConst (μ - 1 / 2))]
    congr 1; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp_rw [solidZonalSum_eq_double_integral_parabolic hd hβ_pos γ hμ_pos.le _ p q u]
    rw [sum_cesaro_solidReprod_double hd hβ_pos γ hμ_pos.le δ n p q u, mul_assoc]
    congr 1; rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun z₁ _ ↦
      (intervalIntegral.integral_mul_const _ _).symm

/-- Cesàro mean bridge (`main.tex:1456`): `solidCesaroMean d β γ μ δ n f` equals
`solidPseudoConv` with `ParabolicBiangle.parabolicCesaroKernel γ (β + μ + (d - 1) / 2) δ n`. -/
theorem solidCesaroMean_eq_solidPseudoConv {d : ℕ} (hd : 2 ≤ d) {β γ μ : ℝ} (hβ : 0 ≤ β)
    (hγ : -1 < γ) (hμ : 0 ≤ μ) (δ : ℝ) (n : ℕ) (f : paraboloidSolid d → ℝ)
    (p : paraboloidSolid d) :
    solidCesaroMean d β γ μ δ n f p =
      solidPseudoConv d β γ μ f
        (ParabolicBiangle.parabolicCesaroKernel γ (β + μ + ((d : ℝ) - 1) / 2) δ n) p := by
  rw [solidCesaroMean_def, solidPseudoConv_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_); dsimp only
  rw [solidCesaroKernel_symm d β γ μ δ n p q,
    solidCesaroKernel_eq_solidTransOp hd hβ hγ hμ δ n q p]

/-! ## 5. Compiled Normalization Discrepancy Witnesses (`d = 2, n = 0`) -/

private lemma gegenbauerWeightConst_zero_val :
    Polynomial.gegenbauerWeightConst 0 = (Real.pi)⁻¹ := by
  rw [Polynomial.gegenbauerWeightConst_def, zero_add, zero_add, Real.Gamma_one,
    Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le, one_div]

private lemma gegenbauerWeightConst_half_val :
    Polynomial.gegenbauerWeightConst (1 / 2 : ℝ) = 1 / 2 := by
  rw [Polynomial.gegenbauerWeightConst_def, Real.Gamma_add_one (by norm_num),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, mul_one]
  field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne']

private lemma integral_one_sub_sq_neg_half :
    ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ ((1 / 2 : ℝ) - 1) = Real.pi := by
  rw [show (1 / 2 : ℝ) - 1 = 0 - 1 / 2 by norm_num,
    Polynomial.intervalIntegral_one_sub_sq_rpow (lam := 0) (by norm_num),
    gegenbauerWeightConst_zero_val, inv_inv]

/-- Normalization discrepancy witness at `d = 2, β = 0, γ = 0, μ = 1 / 2, n = 0`:
`solidReprodKernel 2 0 0 (1 / 2) 0 p q = 1`, whereas replacing `gegenbauerWeightConst (μ - 1 / 2)`
by `gegenbauerWeightConst μ` in `(4.7)` (`main.tex:1235`) yields `Real.pi / 2 ≠ 1`. -/
theorem erratum_reprodSV2_gegenbauer_idx_ne (p q : paraboloidSolid 2) :
    Polynomial.gegenbauerWeightConst (1 / 2 : ℝ) *
        ∫ u in (-1 : ℝ)..1,
          ParabolicBiangle.parabolicReprodKernel 0 ((1 / 2 : ℝ) + ((2 : ℕ) - 1) / 2) 0
              (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi0 2 p q u, q.1.2) *
            (1 - u ^ 2) ^ ((1 / 2 : ℝ) - 1) = Real.pi / 2 ∧
      solidReprodKernel 2 0 0 (1 / 2) 0 p q = 1 ∧ Real.pi / 2 ≠ 1 := by
  have hker (u : ℝ) : ParabolicBiangle.parabolicReprodKernel 0
      ((1 / 2 : ℝ) + ((2 : ℕ) - 1) / 2) 0
      (Real.sqrt p.1.2, p.1.2) (Real.sqrt q.1.2 * solidXi0 2 p q u, q.1.2) = 1 :=
    ParabolicBiangle.parabolicReprodKernel_zero (by norm_num) (by norm_num) _ _
  refine ⟨?_, solidReprodKernel_zero (by norm_num) (by norm_num) (by norm_num) p q,
    by linarith [Real.pi_gt_three]⟩
  simp_rw [hker, one_mul, integral_one_sub_sq_neg_half, gegenbauerWeightConst_half_val]; ring

/-- Normalization discrepancy witness at `d = 2, γ = 0, μ = 1 / 2, n = 0`:
`solidSumKernel 2 0 0 (1 / 2) 0 (x, 1) q = 1`, whereas replacing `jacobiWeightNormConst` with
`jacobiBetaConst` and `gegenbauerWeightConst (μ - 1 / 2)` with `gegenbauerWeightConst μ` in
Corollary 4.4 (`main.tex:1290`) yields `8 * Real.pi ≠ 1`. -/
theorem erratum_cap_cor_unprimed_const_ne
    (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (q : paraboloidSolid 2) :
    ((Polynomial.jacobiPoly ℝ (0 + ((1 / 2 : ℝ) + ((2 : ℕ) - 1) / 2) + 1)
            ((1 / 2 : ℝ) + ((2 : ℕ) - 1) / 2) 0).eval 1 /
          Polynomial.normalizedJacobiNormSq (0 + ((1 / 2 : ℝ) + ((2 : ℕ) - 1) / 2) + 1)
            ((1 / 2 : ℝ) + ((2 : ℕ) - 1) / 2) 0) *
        Polynomial.jacobiBetaConst (0 + ((1 / 2 : ℝ) + ((2 : ℕ) - 1) / 2) + 1)
          ((1 / 2 : ℝ) + ((2 : ℕ) - 1) / 2) *
        Polynomial.gegenbauerWeightConst (1 / 2 : ℝ) *
        ∫ u in (-1 : ℝ)..1, ∫ v in (-1 : ℝ)..1,
          (Polynomial.jacobiPoly ℝ (0 + ((1 / 2 : ℝ) + ((2 : ℕ) - 1) / 2) + 1)
                ((1 / 2 : ℝ) + ((2 : ℕ) - 1) / 2) 0).eval
              (ParabolicBiangle.parabolicCornerArg (Real.sqrt q.1.2 * solidXi0 2
                (paraboloidSolidMk 2 x hx 1 ⟨zero_le_one, le_rfl⟩) q u, q.1.2) v) *
            Polynomial.jacobiWeight (0 + ((1 / 2 : ℝ) + ((2 : ℕ) - 1) / 2) + 1)
              ((1 / 2 : ℝ) + ((2 : ℕ) - 1) / 2) v *
            (1 - u ^ 2) ^ ((1 / 2 : ℝ) - 1) = 8 * Real.pi ∧
      solidSumKernel 2 0 0 (1 / 2) 0 (paraboloidSolidMk 2 x hx 1 ⟨zero_le_one, le_rfl⟩) q = 1 ∧
      8 * Real.pi ≠ 1 := by
  have hjw : ∫ v in (-1 : ℝ)..1, Polynomial.jacobiWeight 2 1 v =
      (Polynomial.jacobiWeightNormConst 2 1)⁻¹ :=
    Polynomial.intervalIntegral_jacobiWeight (by norm_num) (by norm_num)
  have hjc : Polynomial.jacobiWeightNormConst 2 1 =
      (2 : ℝ) ^ (-(4 : ℝ)) * Polynomial.jacobiBetaConst 2 1 := by
    rw [Polynomial.jacobiWeightNormConst_def]; norm_num
  have hjb_ne :=
    (Polynomial.jacobiBetaConst_pos (by norm_num : (-1 : ℝ) < 2) (by norm_num : (-1 : ℝ) < 1)).ne'
  refine ⟨?_, solidSumKernel_zero (by norm_num) (by norm_num) (by norm_num) _ q,
    by linarith [Real.pi_gt_three]⟩
  rw [show (0 : ℝ) + ((1 / 2 : ℝ) + (((2 : ℕ) : ℝ) - 1) / 2) + 1 = 2 by norm_num,
    show (1 / 2 : ℝ) + (((2 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num,
    Polynomial.jacobiPoly_zero, Polynomial.eval_one,
    Polynomial.normalizedJacobiNormSq_zero (by norm_num) (by norm_num), div_one, one_mul]
  simp_rw [Polynomial.eval_one, one_mul, intervalIntegral.integral_mul_const, hjw,
    intervalIntegral.integral_const_mul, integral_one_sub_sq_neg_half, hjc,
    gegenbauerWeightConst_half_val, show (2 : ℝ) ^ (-(4 : ℝ)) = (1 / 16 : ℝ) by norm_num]
  field_simp [hjb_ne]; ring

end Papers.arxiv_2108_00247
