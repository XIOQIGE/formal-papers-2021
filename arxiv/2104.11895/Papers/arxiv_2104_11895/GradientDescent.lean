module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiyu Liang, Ruoyu Sun, R. Srikant,
   "Achieving Small Test Error in Mildly Overparameterized Neural Networks", arXiv:2104.11895
   (v1), https://arxiv.org/abs/2104.11895. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11895.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# Gradient Descent Analysis on the Balanced Regularized Objective

Formalization of the balanced gradient formula, local Lipschitz continuity of the gradient,
and the repaired gradient-descent descent-rate lemma from Appendices C and F of
*Achieving Small Test Error in Mildly Overparameterized Neural Networks* (`arXiv:2104.11895v1`).

## Main declarations

- `Papers.arxiv_2104_11895.balancedGrad`: coordinate gradient `∇_{a_j} L_n(a; u, λ)`.
- `Papers.arxiv_2104_11895.hasFDerivAt_balancedEmpiricalLoss`,
  `Papers.arxiv_2104_11895.hasDerivAt_balancedEmpiricalLoss_update`,
  `Papers.arxiv_2104_11895.hasGradientAt_balancedEmpiricalLoss`: exact differentiability and
  gradient identification for `a ↦ balancedEmpiricalLoss ℓ φ x y lam u a`.
- `Papers.arxiv_2104_11895.balancedGrad_locally_lipschitz`: local Lipschitz bound on `∇_a L_n`
  in the neighborhood `|ã_j - a_j| ≤ |a_j| / 2` (Appendix C unlabelled lemma).
- `Papers.arxiv_2104_11895.gdStep`, `Papers.arxiv_2104_11895.gdIterate`: gradient descent
  iteration on second-layer weights `a`.
- `Papers.arxiv_2104_11895.gradient_descent_repaired`: repaired `lemma::gradient-descent`
  using step size `η = 1 / (72 max(√n · L_n(a₀; u, λ), 2n, λ₀))`.

## Source correspondence

- Appendix C (`text.tex:1316-1351`): gradient expression and unlabelled local Lipschitz lemma.
- Appendix F (`lemma::gradient-descent`, `text.tex:1558-1651`): sign invariance, step-size bound,
  objective decrease, and minimum gradient norm bound.

## Formalization Notes

- `lemma::gradient-descent` (`text.tex:1562-1573`): the paper sets
  `η_k = 1 / (72 max(L_n(Θ(k, 0)), 2n))` without `√n` on `L_n` and without `λ₀`, and its proof
  replaces `n² ‖a‖₂⁴ ≤ 4n L_n²` by `4 L_n²` (`text.tex:1625`) and `2η λ_j` by `2η n`
  (`text.tex:1604`). Including `√n · L_n(a₀; u, λ)` and `λ₀` in `max` restores all three claims.
-/

public section

noncomputable section

open scoped Real InnerProductSpace BigOperators
open Set Filter Topology

namespace Papers.arxiv_2104_11895

/-- Coordinate gradient `∇_{a_j} L_n(a; u, λ)` of the balanced regularized empirical loss
with respect to the second-layer weights `a` (`text.tex:1316, 1558`). -/
@[nolint defsWithUnderscore]
def balancedGrad {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ) (j : Fin m) : ℝ :=
  2 * (∑ i : Fin n, deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) *
    (-y i) * relu (a j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)) + 2 * lam j * a j

lemma balancedGrad_def {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ) (j : Fin m) :
    balancedGrad ℓ φ x y lam u a j =
      2 * (∑ i : Fin n, deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) *
        (-y i) * relu (a j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)) + 2 * lam j * a j := by
  rw [balancedGrad]

@[simp]
lemma balancedGrad_apply {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ) (j : Fin m) :
    balancedGrad ℓ φ x y lam u a j =
      2 * (∑ i : Fin n, deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) *
        (-y i) * relu (a j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)) + 2 * lam j * a j := by
  rw [balancedGrad]

private lemma balancedEmpiricalLoss_eq {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ) :
    balancedEmpiricalLoss ℓ φ x y lam u a =
      (∑ i : Fin n, ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i)))) +
        ∑ j : Fin m, lam j * a j ^ 2 := rfl

private lemma reluNet_mkBalancedParams_eq {d m : ℕ} (φ : ℕ → Fin d → ℝ) (a : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    reluNet φ (mkBalancedParams a u) x =
      ∑ j : Fin m, a j * relu (a j * ⟪u j, maskProd x (φ j.1)⟫_ℝ) := by
  rw [reluNet_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mkBalancedParams_a, mkBalancedParams_w, inner_smul_left, RCLike.conj_to_real]

private lemma hasDerivAt_mul_relu_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s * relu (s * c)) (2 * relu (t * c)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hnhds : Iio (0 : ℝ) ∈ 𝓝 t := Iio_mem_nhds ht
    rcases le_total c 0 with hc | hc
    · have heq : (fun s : ℝ ↦ s * relu (s * c)) =ᶠ[𝓝 t] fun s : ℝ ↦ c * s ^ 2 := by
        filter_upwards [hnhds] with s hs
        have hsc : 0 ≤ s * c := mul_nonneg_of_nonpos_of_nonpos (le_of_lt hs) hc
        rw [relu_eq_self_of_nonneg hsc]
        ring
      have hd : HasDerivAt (fun s : ℝ ↦ c * s ^ 2) (c * (2 * t ^ (2 - 1))) t :=
        (hasDerivAt_pow 2 t).const_mul c
      refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
      have htc : 0 ≤ t * c := mul_nonneg_of_nonpos_of_nonpos ht.le hc
      rw [relu_eq_self_of_nonneg htc]
      simp only [Nat.reduceSub, pow_one]
      ring
    · have heq : (fun s : ℝ ↦ s * relu (s * c)) =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
        filter_upwards [hnhds] with s hs
        have hsc : s * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs.le hc
        simp [relu_eq_zero_of_nonpos hsc]
      have htc : t * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht.le hc
      simpa [relu_eq_zero_of_nonpos htc] using
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
  · simp only [zero_mul, relu_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, zero_mul, relu_zero, sub_zero]
    have hcont : Continuous fun s : ℝ ↦ relu (s * c) :=
      (continuous_id.mul continuous_const).max continuous_const
    have h0 : relu ((0 : ℝ) * c) = 0 := by simp
    have htend : Tendsto (fun s : ℝ ↦ relu (s * c)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have ht : Tendsto (fun s : ℝ ↦ relu (s * c)) (𝓝[≠] (0 : ℝ)) (𝓝 (relu ((0 : ℝ) * c))) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rwa [h0] at ht
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs
    rw [smul_eq_mul, inv_mul_eq_div, mul_div_cancel_left₀ _ hs]
  · have hnhds : Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds ht
    rcases le_total c 0 with hc | hc
    · have heq : (fun s : ℝ ↦ s * relu (s * c)) =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
        filter_upwards [hnhds] with s hs
        have hsc : s * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le hc
        simp [relu_eq_zero_of_nonpos hsc]
      have htc : t * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le hc
      simpa [relu_eq_zero_of_nonpos htc] using
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
    · have heq : (fun s : ℝ ↦ s * relu (s * c)) =ᶠ[𝓝 t] fun s : ℝ ↦ c * s ^ 2 := by
        filter_upwards [hnhds] with s hs
        have hsc : 0 ≤ s * c := mul_nonneg hs.le hc
        rw [relu_eq_self_of_nonneg hsc]
        ring
      have hd : HasDerivAt (fun s : ℝ ↦ c * s ^ 2) (c * (2 * t ^ (2 - 1))) t :=
        (hasDerivAt_pow 2 t).const_mul c
      refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
      have htc : 0 ≤ t * c := mul_nonneg ht.le hc
      rw [relu_eq_self_of_nonneg htc]
      simp only [Nat.reduceSub, pow_one]
      ring

private lemma hasDerivAt_const_mul_sq (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * s ^ 2) (2 * c * t) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ c * s ^ 2) (c * (2 * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_mul c
  refine hd.congr_deriv ?_
  simp only [Nat.reduceSub, pow_one]
  ring

/-- Fréchet derivative of `a ↦ balancedEmpiricalLoss ℓ φ x y lam u a` on `Fin m → ℝ`. -/
theorem hasFDerivAt_balancedEmpiricalLoss {d n m : ℕ} {ℓ : ℝ → ℝ}
    (hℓ : Differentiable ℝ ℓ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ) :
    HasFDerivAt (balancedEmpiricalLoss ℓ φ x y lam u)
      (∑ j : Fin m, balancedGrad ℓ φ x y lam u a j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) a := by
  have hproj : ∀ j : Fin m, HasFDerivAt (fun w : Fin m → ℝ ↦ w j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) a :=
    fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt
  have hnet : ∀ i : Fin n, HasFDerivAt
      (fun w : Fin m → ℝ ↦ reluNet φ (mkBalancedParams w u) (x i))
      (∑ j : Fin m, (2 * relu (a j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) a := by
    intro i
    have hfun : (fun w : Fin m → ℝ ↦ reluNet φ (mkBalancedParams w u) (x i)) =
        fun w : Fin m → ℝ ↦
          ∑ j : Fin m, w j * relu (w j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ) := by
      ext w
      exact reluNet_mkBalancedParams_eq φ w u (x i)
    rw [hfun]
    have hterm_j : ∀ j : Fin m, HasFDerivAt
        (fun w : Fin m → ℝ ↦ w j * relu (w j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ))
        ((2 * relu (a j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) a := by
      intro j
      have hc := (hasDerivAt_mul_relu_mul ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ (a j)).comp_hasFDerivAt
        a (hproj j)
      exact hc
    have hsum : HasFDerivAt
        (∑ j ∈ Finset.univ, fun w : Fin m → ℝ ↦ w j * relu (w j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ))
        (∑ j : Fin m, (2 * relu (a j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) a :=
      HasFDerivAt.sum fun j _ ↦ hterm_j j
    convert hsum using 1
    ext w
    simp [Finset.sum_apply]
  have hloss_term : ∀ i : Fin n, HasFDerivAt
      (fun w : Fin m → ℝ ↦ ℓ (-(y i * reluNet φ (mkBalancedParams w u) (x i))))
      ((deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) * (-y i)) •
        ∑ j : Fin m, (2 * relu (a j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) a := by
    intro i
    have hlin : HasDerivAt (fun z : ℝ ↦ -(y i * z)) (-y i)
        (reluNet φ (mkBalancedParams a u) (x i)) := by
      have hd := ((hasDerivAt_id (reluNet φ (mkBalancedParams a u) (x i))).const_mul (y i)).neg
      exact hd.congr_deriv (by ring)
    have hcomp : HasDerivAt (fun z : ℝ ↦ ℓ (-(y i * z)))
        (deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) * (-y i))
        (reluNet φ (mkBalancedParams a u) (x i)) :=
      HasDerivAt.comp (reluNet φ (mkBalancedParams a u) (x i))
        hℓ.differentiableAt.hasDerivAt hlin
    exact HasDerivAt.comp_hasFDerivAt
      (f := fun w : Fin m → ℝ ↦ reluNet φ (mkBalancedParams w u) (x i)) a hcomp (hnet i)
  have hloss_sum : HasFDerivAt
      (fun w : Fin m → ℝ ↦ ∑ i : Fin n, ℓ (-(y i * reluNet φ (mkBalancedParams w u) (x i))))
      (∑ i : Fin n, (deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) * (-y i)) •
        ∑ j : Fin m, (2 * relu (a j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) a := by
    convert HasFDerivAt.sum fun i _ ↦ hloss_term i using 1
    ext w
    simp [Finset.sum_apply]
  have hreg : HasFDerivAt (fun w : Fin m → ℝ ↦ ∑ j : Fin m, lam j * w j ^ 2)
      (∑ j : Fin m, (2 * lam j * a j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) a := by
    have hsum := HasFDerivAt.sum (u := Finset.univ) fun j _ ↦
      (hasDerivAt_const_mul_sq (lam j) (a j)).comp_hasFDerivAt a (hproj j)
    convert hsum using 1
    ext w
    simp [Finset.sum_apply]
  have htot := hloss_sum.add hreg
  refine htot.congr_fderiv ?_
  ext v
  simp only [add_apply, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    balancedGrad_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Partial derivative of `balancedEmpiricalLoss ℓ φ x y lam u` along coordinate `j`. -/
theorem hasDerivAt_balancedEmpiricalLoss_update {d n m : ℕ} {ℓ : ℝ → ℝ}
    (hℓ : Differentiable ℝ ℓ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ) (j : Fin m) :
    HasDerivAt (fun s : ℝ ↦ balancedEmpiricalLoss ℓ φ x y lam u (Function.update a j s))
      (balancedGrad ℓ φ x y lam u a j) (a j) := by
  classical
  have hupd : HasFDerivAt (fun s : ℝ ↦ Function.update a j s)
      (ContinuousLinearMap.pi fun k : Fin m ↦
        if k = j then ContinuousLinearMap.id ℝ ℝ else 0) (a j) := by
    rw [hasFDerivAt_pi]
    intro k
    by_cases hk : k = j
    · subst hk
      have hid : HasFDerivAt (fun s : ℝ ↦ s) (ContinuousLinearMap.id ℝ ℝ) (a k) :=
        (hasDerivAt_id (a k)).hasFDerivAt.congr_fderiv (by ext; simp)
      simpa only [Function.update_self, ite_true] using hid
    · simpa [hk] using (hasFDerivAt_const (a k) (a j))
  have ha0 : Function.update a j (a j) = a := Function.update_eq_self j a
  have hf := hasFDerivAt_balancedEmpiricalLoss hℓ φ x y lam u a
  rw [← ha0] at hf
  have hcomp := hf.comp (a j) hupd
  rw [ha0] at hcomp
  refine (hcomp.hasDerivAt).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.pi_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Euclidean gradient of `w ↦ balancedEmpiricalLoss ℓ φ x y lam u w.ofLp` on
`EuclideanSpace ℝ (Fin m)` equals `WithLp.toLp 2 (balancedGrad ℓ φ x y lam u a.ofLp)`. -/
theorem hasGradientAt_balancedEmpiricalLoss {d n m : ℕ} {ℓ : ℝ → ℝ}
    (hℓ : Differentiable ℝ ℓ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin m) ↦ balancedEmpiricalLoss ℓ φ x y lam u w.ofLp)
      (WithLp.toLp 2 (balancedGrad ℓ φ x y lam u a.ofLp)) a := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hof : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) ↦ w.ofLp)
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).toContinuousLinearMap a :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).toContinuousLinearMap.hasFDerivAt
  have hcomp := (hasFDerivAt_balancedEmpiricalLoss hℓ φ x y lam u a.ofLp).comp a hof
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, mul_comm]

/-- `gradient` of `balancedEmpiricalLoss` on `EuclideanSpace ℝ (Fin m)`. -/
theorem gradient_balancedEmpiricalLoss {d n m : ℕ} {ℓ : ℝ → ℝ}
    (hℓ : Differentiable ℝ ℓ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin m)) :
    gradient (fun w : EuclideanSpace ℝ (Fin m) ↦ balancedEmpiricalLoss ℓ φ x y lam u w.ofLp) a =
      WithLp.toLp 2 (balancedGrad ℓ φ x y lam u a.ofLp) :=
  (hasGradientAt_balancedEmpiricalLoss hℓ φ x y lam u a).gradient

private lemma abs_inner_maskProd_le_one {d : ℕ} {φ : Fin d → ℝ}
    (hφ : ∀ k, φ k = 0 ∨ φ k = 1) {x u : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ 1) (hu : ‖u‖ = 1) :
    |⟪u, maskProd x φ⟫_ℝ| ≤ 1 := by
  have hcs : |⟪u, maskProd x φ⟫_ℝ| ≤ ‖u‖ * ‖maskProd x φ‖ :=
    abs_real_inner_le_norm u (maskProd x φ)
  have hm : ‖maskProd x φ‖ ≤ 1 := le_trans (norm_maskProd_le x φ hφ) hx
  rw [hu, one_mul] at hcs
  exact le_trans hcs hm

private lemma abs_reluNet_balanced_sub_le {d m : ℕ} {φ : ℕ → Fin d → ℝ}
    (hφ : ∀ j k, φ j k = 0 ∨ φ j k = 1) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1)
    {u : Fin m → EuclideanSpace ℝ (Fin d)} (hu : ∀ j, ‖u j‖ = 1)
    {a tildeA : Fin m → ℝ} (hlocal : ∀ j, |tildeA j - a j| ≤ |a j| / 2) :
    |reluNet φ (mkBalancedParams a u) x - reluNet φ (mkBalancedParams tildeA u) x| ≤
      3 * ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 tildeA - WithLp.toLp 2 a‖ := by
  rw [reluNet_mkBalancedParams_eq, reluNet_mkBalancedParams_eq, ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin m,
      |a j * relu (a j * ⟪u j, maskProd x (φ j.1)⟫_ℝ) -
        tildeA j * relu (tildeA j * ⟪u j, maskProd x (φ j.1)⟫_ℝ)| ≤
        3 * |a j| * |tildeA j - a j| := by
    intro j
    set c := ⟪u j, maskProd x (φ j.1)⟫_ℝ
    have hc : |c| ≤ 1 := abs_inner_maskProd_le_one (hφ j.1) hx (hu j)
    have htilde : |tildeA j| ≤ (3 / 2 : ℝ) * |a j| := by
      have htri : |tildeA j| ≤ |tildeA j - a j| + |a j| := by
        simpa [sub_add_cancel] using abs_add_le (tildeA j - a j) (a j)
      linarith [hlocal j]
    have hsplit : a j * relu (a j * c) - tildeA j * relu (tildeA j * c) =
        (a j - tildeA j) * relu (a j * c) + tildeA j * (relu (a j * c) - relu (tildeA j * c)) := by
      ring
    rw [hsplit]
    have h1 : |(a j - tildeA j) * relu (a j * c)| ≤ |a j| * |tildeA j - a j| := by
      have hr : relu (a j * c) ≤ |a j| := by
        have hr1 : relu (a j * c) ≤ |a j * c| := relu_le_abs _
        rw [abs_mul] at hr1
        calc relu (a j * c) ≤ |a j| * |c| := hr1
          _ ≤ |a j| * 1 := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
          _ = |a j| := mul_one _
      calc |(a j - tildeA j) * relu (a j * c)|
          = |tildeA j - a j| * relu (a j * c) := by
              rw [abs_mul, abs_sub_comm, abs_of_nonneg (relu_nonneg _)]
        _ ≤ |tildeA j - a j| * |a j| := mul_le_mul_of_nonneg_left hr (abs_nonneg _)
        _ = |a j| * |tildeA j - a j| := mul_comm _ _
    have h2 : |tildeA j * (relu (a j * c) - relu (tildeA j * c))| ≤
        (3 / 2 : ℝ) * |a j| * |tildeA j - a j| := by
      have hr : |relu (a j * c) - relu (tildeA j * c)| ≤ |tildeA j - a j| := by
        have hr1 : |relu (a j * c) - relu (tildeA j * c)| ≤ |a j * c - tildeA j * c| :=
          abs_relu_sub_relu_le _ _
        rw [← sub_mul, abs_mul, abs_sub_comm (a j)] at hr1
        calc |relu (a j * c) - relu (tildeA j * c)|
            ≤ |tildeA j - a j| * |c| := hr1
          _ ≤ |tildeA j - a j| * 1 := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
          _ = |tildeA j - a j| := mul_one _
      calc |tildeA j * (relu (a j * c) - relu (tildeA j * c))|
          = |tildeA j| * |relu (a j * c) - relu (tildeA j * c)| := abs_mul _ _
        _ ≤ ((3 / 2 : ℝ) * |a j|) * |tildeA j - a j| :=
            mul_le_mul htilde hr (abs_nonneg _) (by positivity)
        _ = (3 / 2 : ℝ) * |a j| * |tildeA j - a j| := by ring
    have hadd := abs_add_le ((a j - tildeA j) * relu (a j * c))
      (tildeA j * (relu (a j * c) - relu (tildeA j * c)))
    have hnn : 0 ≤ |a j| * |tildeA j - a j| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hcs : ∑ j : Fin m, |a j| * |tildeA j - a j| ≤
      ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 tildeA - WithLp.toLp 2 a‖ := by
    let v₁ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j : Fin m ↦ |a j|
    let v₂ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j : Fin m ↦ |tildeA j - a j|
    have hinner : ⟪v₁, v₂⟫_ℝ = ∑ j : Fin m, |a j| * |tildeA j - a j| := by
      simp [v₁, v₂, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have hv₁ : ‖v₁‖ = ‖WithLp.toLp 2 a‖ := by simp [v₁, EuclideanSpace.norm_eq]
    have hv₂ : ‖v₂‖ = ‖WithLp.toLp 2 tildeA - WithLp.toLp 2 a‖ := by
      simp [v₂, EuclideanSpace.norm_eq]
    rw [← hinner, ← hv₁, ← hv₂]
    exact real_inner_le_norm v₁ v₂
  have hs1 : |∑ j : Fin m, (a j * relu (a j * ⟪u j, maskProd x (φ j.1)⟫_ℝ) -
      tildeA j * relu (tildeA j * ⟪u j, maskProd x (φ j.1)⟫_ℝ))| ≤
      ∑ j : Fin m, |a j * relu (a j * ⟪u j, maskProd x (φ j.1)⟫_ℝ) -
        tildeA j * relu (tildeA j * ⟪u j, maskProd x (φ j.1)⟫_ℝ)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hs2 : ∑ j : Fin m, |a j * relu (a j * ⟪u j, maskProd x (φ j.1)⟫_ℝ) -
      tildeA j * relu (tildeA j * ⟪u j, maskProd x (φ j.1)⟫_ℝ)| ≤
      ∑ j : Fin m, 3 * |a j| * |tildeA j - a j| :=
    Finset.sum_le_sum fun j _ ↦ hterm j
  have hs3 : ∑ j : Fin m, 3 * |a j| * |tildeA j - a j| =
      3 * ∑ j : Fin m, |a j| * |tildeA j - a j| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Local Lipschitz continuity of `balancedGrad` in the neighborhood `|ã_j - a_j| ≤ |a_j| / 2`
(Appendix C unlabelled lemma, `text.tex:1319-1323`). -/
theorem balancedGrad_locally_lipschitz {d n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ}
    (hLoss : LossAssumptions ℓ a_loss) {φ : ℕ → Fin d → ℝ}
    (hφ : ∀ j k, φ j k = 0 ∨ φ j k = 1)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1)
    {u : Fin m → EuclideanSpace ℝ (Fin d)} (hu : ∀ j, ‖u j‖ = 1)
    {lambda0 : ℝ} {lam : Fin m → ℝ} (hlam : ∀ j, 0 ≤ lam j ∧ lam j ≤ lambda0)
    {a tildeA : Fin m → ℝ} (hlocal : ∀ j, |tildeA j - a j| ≤ |a j| / 2) :
    ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u tildeA) -
      WithLp.toLp 2 (balancedGrad ℓ φ x y lam u a)‖ ≤
      12 * ‖WithLp.toLp 2 tildeA - WithLp.toLp 2 a‖ *
        Real.sqrt ((n : ℝ) ^ 2 * ‖WithLp.toLp 2 a‖ ^ 4 + (n : ℝ) ^ 2 + lambda0 ^ 2) := by
  let aVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 a
  let daVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 tildeA - WithLp.toLp 2 a
  have hcoord : ∀ j : Fin m,
      |balancedGrad ℓ φ x y lam u tildeA j - balancedGrad ℓ φ x y lam u a j| ≤
        6 * (n : ℝ) * ‖aVec‖ * ‖daVec‖ * |a j| +
          2 * (n : ℝ) * |tildeA j - a j| + 2 * lambda0 * |tildeA j - a j| := by
    intro j
    rw [balancedGrad_apply, balancedGrad_apply]
    have hsum_sub :
        (∑ i : Fin n, deriv ℓ (-(y i * reluNet φ (mkBalancedParams tildeA u) (x i))) *
            (-y i) * relu (tildeA j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)) -
        (∑ i : Fin n, deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) *
            (-y i) * relu (a j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)) =
        ∑ i : Fin n,
          (deriv ℓ (-(y i * reluNet φ (mkBalancedParams tildeA u) (x i))) *
              (-y i) * relu (tildeA j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ) -
            deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) *
              (-y i) * relu (a j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)) :=
      (Finset.sum_sub_distrib _ _).symm
    have hdiff_eq :
        (2 * (∑ i : Fin n, deriv ℓ (-(y i * reluNet φ (mkBalancedParams tildeA u) (x i))) *
            (-y i) * relu (tildeA j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)) + 2 * lam j * tildeA j) -
        (2 * (∑ i : Fin n, deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) *
            (-y i) * relu (a j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)) + 2 * lam j * a j) =
        2 * ∑ i : Fin n,
          (deriv ℓ (-(y i * reluNet φ (mkBalancedParams tildeA u) (x i))) *
              (-y i) * relu (tildeA j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ) -
            deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) *
              (-y i) * relu (a j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)) +
        2 * lam j * (tildeA j - a j) := by
      rw [← hsum_sub]
      ring
    rw [hdiff_eq]
    have hsum_term : ∀ i : Fin n,
        |deriv ℓ (-(y i * reluNet φ (mkBalancedParams tildeA u) (x i))) *
            (-y i) * relu (tildeA j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ) -
          deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) *
            (-y i) * relu (a j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)| ≤
          3 * ‖aVec‖ * ‖daVec‖ * |a j| + |tildeA j - a j| := by
      intro i
      set c := ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ
      set z := -(y i * reluNet φ (mkBalancedParams a u) (x i))
      set tildeZ := -(y i * reluNet φ (mkBalancedParams tildeA u) (x i))
      have hc : |c| ≤ 1 := abs_inner_maskProd_le_one (hφ j.1) (hx i) (hu j)
      have hyi : |y i| = 1 := by
        rcases hy i with h1 | h1 <;> simp [h1]
      have hderiv_diff : |deriv ℓ tildeZ - deriv ℓ z| ≤ 3 * ‖aVec‖ * ‖daVec‖ := by
        have hlip := hLoss.deriv_lipschitz.norm_sub_le tildeZ z
        rw [NNReal.coe_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hlip
        have hzz : |tildeZ - z| =
            |reluNet φ (mkBalancedParams a u) (x i) -
              reluNet φ (mkBalancedParams tildeA u) (x i)| := by
          have heq : tildeZ - z =
              y i * (reluNet φ (mkBalancedParams a u) (x i) -
                reluNet φ (mkBalancedParams tildeA u) (x i)) := by
            dsimp [tildeZ, z]; ring
          rw [heq, abs_mul, hyi, one_mul]
        exact le_trans hlip (hzz ▸ abs_reluNet_balanced_sub_le hφ (hx i) hu hlocal)
      have hderiv_bound : |deriv ℓ tildeZ| ≤ 1 := by
        rw [abs_of_nonneg (hLoss.deriv_nonneg tildeZ)]
        exact hLoss.deriv_le_one tildeZ
      have hsplit : deriv ℓ tildeZ * (-y i) * relu (tildeA j * c) -
          deriv ℓ z * (-y i) * relu (a j * c) =
          (-y i) * ((deriv ℓ tildeZ - deriv ℓ z) * relu (a j * c) +
            deriv ℓ tildeZ * (relu (tildeA j * c) - relu (a j * c))) := by
        ring
      rw [hsplit, abs_mul, abs_neg, hyi, one_mul]
      have h1 : |(deriv ℓ tildeZ - deriv ℓ z) * relu (a j * c)| ≤
          3 * ‖aVec‖ * ‖daVec‖ * |a j| := by
        rw [abs_mul, abs_of_nonneg (relu_nonneg _)]
        have hr : relu (a j * c) ≤ |a j| := by
          have hr1 : relu (a j * c) ≤ |a j * c| := relu_le_abs _
          rw [abs_mul] at hr1
          nlinarith [abs_nonneg (a j), abs_nonneg c]
        nlinarith [abs_nonneg (deriv ℓ tildeZ - deriv ℓ z), relu_nonneg (a j * c)]
      have h2 : |deriv ℓ tildeZ * (relu (tildeA j * c) - relu (a j * c))| ≤ |tildeA j - a j| := by
        rw [abs_mul]
        have hr : |relu (tildeA j * c) - relu (a j * c)| ≤ |tildeA j - a j| := by
          have hr1 : |relu (tildeA j * c) - relu (a j * c)| ≤ |tildeA j * c - a j * c| :=
            abs_relu_sub_relu_le _ _
          rw [← sub_mul, abs_mul] at hr1
          nlinarith [abs_nonneg (tildeA j - a j), abs_nonneg c]
        nlinarith [abs_nonneg (deriv ℓ tildeZ), abs_nonneg (relu (tildeA j * c) - relu (a j * c))]
      have hadd := abs_add_le ((deriv ℓ tildeZ - deriv ℓ z) * relu (a j * c))
        (deriv ℓ tildeZ * (relu (tildeA j * c) - relu (a j * c)))
      linarith
    have hsum_le : |2 * ∑ i : Fin n,
        (deriv ℓ (-(y i * reluNet φ (mkBalancedParams tildeA u) (x i))) *
            (-y i) * relu (tildeA j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ) -
          deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) *
            (-y i) * relu (a j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ))| ≤
        6 * (n : ℝ) * ‖aVec‖ * ‖daVec‖ * |a j| + 2 * (n : ℝ) * |tildeA j - a j| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hs : |∑ i : Fin n,
          (deriv ℓ (-(y i * reluNet φ (mkBalancedParams tildeA u) (x i))) *
              (-y i) * relu (tildeA j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ) -
            deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) *
              (-y i) * relu (a j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ))| ≤
          ∑ i : Fin n, (3 * ‖aVec‖ * ‖daVec‖ * |a j| + |tildeA j - a j|) :=
        le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ hsum_term i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      linarith
    have hreg_le : |2 * lam j * (tildeA j - a j)| ≤ 2 * lambda0 * |tildeA j - a j| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (hlam j).1]
      nlinarith [(hlam j).2, abs_nonneg (tildeA j - a j)]
    have hadd := abs_add_le
      (2 * ∑ i : Fin n,
        (deriv ℓ (-(y i * reluNet φ (mkBalancedParams tildeA u) (x i))) *
            (-y i) * relu (tildeA j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ) -
          deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) *
            (-y i) * relu (a j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)))
      (2 * lam j * (tildeA j - a j))
    linarith
  have hsq : ∑ j : Fin m,
      ‖(WithLp.toLp 2 (balancedGrad ℓ φ x y lam u tildeA) -
        WithLp.toLp 2 (balancedGrad ℓ φ x y lam u a)) j‖ ^ 2 ≤
      (12 * ‖daVec‖) ^ 2 * ((n : ℝ) ^ 2 * ‖aVec‖ ^ 4 + (n : ℝ) ^ 2 + lambda0 ^ 2) := by
    have hcoord_sq : ∀ j : Fin m,
        ‖(WithLp.toLp 2 (balancedGrad ℓ φ x y lam u tildeA) -
          WithLp.toLp 2 (balancedGrad ℓ φ x y lam u a)) j‖ ^ 2 ≤
          108 * (n : ℝ) ^ 2 * ‖aVec‖ ^ 2 * ‖daVec‖ ^ 2 * ‖aVec j‖ ^ 2 +
            12 * ((n : ℝ) ^ 2 + lambda0 ^ 2) * ‖daVec j‖ ^ 2 := by
      intro j
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      set A := 6 * (n : ℝ) * ‖aVec‖ * ‖daVec‖ * |a j|
      set B := 2 * (n : ℝ) * |tildeA j - a j|
      set C := 2 * lambda0 * |tildeA j - a j|
      have h0 : 0 ≤ |balancedGrad ℓ φ x y lam u tildeA j - balancedGrad ℓ φ x y lam u a j| :=
        abs_nonneg _
      have hpow : (balancedGrad ℓ φ x y lam u tildeA j - balancedGrad ℓ φ x y lam u a j) ^ 2 ≤
          (A + B + C) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ h0 (hcoord j) 2
      have h3 : (A + B + C) ^ 2 ≤ 3 * (A ^ 2 + B ^ 2 + C ^ 2) := by
        nlinarith [sq_nonneg (A - B), sq_nonneg (B - C), sq_nonneg (C - A)]
      have heq : 3 * (A ^ 2 + B ^ 2 + C ^ 2) =
          108 * (n : ℝ) ^ 2 * ‖aVec‖ ^ 2 * ‖daVec‖ ^ 2 * (a j) ^ 2 +
            12 * ((n : ℝ) ^ 2 + lambda0 ^ 2) * (tildeA j - a j) ^ 2 := by
        dsimp [A, B, C]
        simp only [mul_pow, sq_abs]
        ring
      dsimp [aVec, daVec]
      linarith
    have ha_sum : ∑ j : Fin m, ‖aVec j‖ ^ 2 = ‖aVec‖ ^ 2 := (EuclideanSpace.norm_sq_eq aVec).symm
    have hda_sum : ∑ j : Fin m, ‖daVec j‖ ^ 2 = ‖daVec‖ ^ 2 :=
      (EuclideanSpace.norm_sq_eq daVec).symm
    have hs1 : ∑ j : Fin m,
          ‖(WithLp.toLp 2 (balancedGrad ℓ φ x y lam u tildeA) -
            WithLp.toLp 2 (balancedGrad ℓ φ x y lam u a)) j‖ ^ 2 ≤
        ∑ j : Fin m,
          (108 * (n : ℝ) ^ 2 * ‖aVec‖ ^ 2 * ‖daVec‖ ^ 2 * ‖aVec j‖ ^ 2 +
            12 * ((n : ℝ) ^ 2 + lambda0 ^ 2) * ‖daVec j‖ ^ 2) :=
      Finset.sum_le_sum fun j _ ↦ hcoord_sq j
    have hs2 : ∑ j : Fin m,
          (108 * (n : ℝ) ^ 2 * ‖aVec‖ ^ 2 * ‖daVec‖ ^ 2 * ‖aVec j‖ ^ 2 +
            12 * ((n : ℝ) ^ 2 + lambda0 ^ 2) * ‖daVec j‖ ^ 2) =
        108 * (n : ℝ) ^ 2 * ‖aVec‖ ^ 4 * ‖daVec‖ ^ 2 +
          12 * ((n : ℝ) ^ 2 + lambda0 ^ 2) * ‖daVec‖ ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha_sum, hda_sum]
      ring
    have h1 : 0 ≤ (n : ℝ) ^ 2 * ‖aVec‖ ^ 4 * ‖daVec‖ ^ 2 := by positivity
    have h2 : 0 ≤ ((n : ℝ) ^ 2 + lambda0 ^ 2) * ‖daVec‖ ^ 2 := by positivity
    nlinarith
  rw [EuclideanSpace.norm_eq]
  have hsqrt1 : Real.sqrt (∑ j : Fin m,
        ‖(WithLp.toLp 2 (balancedGrad ℓ φ x y lam u tildeA) -
          WithLp.toLp 2 (balancedGrad ℓ φ x y lam u a)) j‖ ^ 2) ≤
      Real.sqrt ((12 * ‖daVec‖) ^ 2 *
        ((n : ℝ) ^ 2 * ‖aVec‖ ^ 4 + (n : ℝ) ^ 2 + lambda0 ^ 2)) :=
    Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt1
  exact hsqrt1

/-- Quadratic descent upper bound on `L_n(ã) - L_n(a)` when `|ã_j - a_j| ≤ |a_j| / 2`, obtained
by integrating `balancedGrad_locally_lipschitz` along the line segment `a + s (ã - a)`. -/
theorem balancedEmpiricalLoss_sub_le_of_local {d n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ}
    (hLoss : LossAssumptions ℓ a_loss) {φ : ℕ → Fin d → ℝ}
    (hφ : ∀ j k, φ j k = 0 ∨ φ j k = 1)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1)
    {u : Fin m → EuclideanSpace ℝ (Fin d)} (hu : ∀ j, ‖u j‖ = 1)
    {lambda0 : ℝ} {lam : Fin m → ℝ} (hlam : ∀ j, 0 ≤ lam j ∧ lam j ≤ lambda0)
    {a tildeA : Fin m → ℝ} (hlocal : ∀ j, |tildeA j - a j| ≤ |a j| / 2) :
    balancedEmpiricalLoss ℓ φ x y lam u tildeA - balancedEmpiricalLoss ℓ φ x y lam u a ≤
      ⟪WithLp.toLp 2 (balancedGrad ℓ φ x y lam u a),
        WithLp.toLp 2 tildeA - WithLp.toLp 2 a⟫_ℝ +
      6 * ‖WithLp.toLp 2 tildeA - WithLp.toLp 2 a‖ ^ 2 *
        Real.sqrt ((n : ℝ) ^ 2 * ‖WithLp.toLp 2 a‖ ^ 4 + (n : ℝ) ^ 2 + lambda0 ^ 2) := by
  let aVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 a
  let daVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 tildeA - WithLp.toLp 2 a
  let g0 : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (balancedGrad ℓ φ x y lam u a)
  let Ka : ℝ := Real.sqrt ((n : ℝ) ^ 2 * ‖aVec‖ ^ 4 + (n : ℝ) ^ 2 + lambda0 ^ 2)
  let Lfn : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun w ↦ balancedEmpiricalLoss ℓ φ x y lam u w.ofLp
  let seg : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ aVec + s • daVec
  let Φ : ℝ → ℝ := fun s ↦
    Lfn (seg s) - Lfn aVec - s * ⟪g0, daVec⟫_ℝ - 6 * Ka * ‖daVec‖ ^ 2 * s ^ 2
  have hseg_deriv : ∀ s : ℝ, HasDerivAt seg daVec s := fun s ↦ by
    dsimp [seg]
    simpa using ((hasDerivAt_id s).smul_const daVec).const_add aVec
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ
      (⟪WithLp.toLp 2 (balancedGrad ℓ φ x y lam u (seg s).ofLp) - g0, daVec⟫_ℝ -
        12 * Ka * ‖daVec‖ ^ 2 * s) s := by
    intro s
    have hL : HasDerivAt (fun t ↦ Lfn (seg t))
        ⟪WithLp.toLp 2 (balancedGrad ℓ φ x y lam u (seg s).ofLp), daVec⟫_ℝ s := by
      have hg := (hasGradientAt_balancedEmpiricalLoss hLoss.differentiable φ x y lam u (seg s))
        |>.hasFDerivAt
      have hcomp := hg.comp_hasDerivAt s (hseg_deriv s)
      refine hcomp.congr_deriv ?_
      simp [InnerProductSpace.toDual_apply_apply]
    have hlin : HasDerivAt (fun t : ℝ ↦ t * ⟪g0, daVec⟫_ℝ) ⟪g0, daVec⟫_ℝ s := by
      simpa using (hasDerivAt_id s).mul_const ⟪g0, daVec⟫_ℝ
    have hquad : HasDerivAt (fun t : ℝ ↦ 6 * Ka * ‖daVec‖ ^ 2 * t ^ 2)
        (12 * Ka * ‖daVec‖ ^ 2 * s) s := by
      have hd := (hasDerivAt_pow 2 s).const_mul (6 * Ka * ‖daVec‖ ^ 2)
      refine hd.congr_deriv ?_
      simp only [Nat.reduceSub, pow_one]
      ring
    have hsub := ((hL.sub_const (Lfn aVec)).sub hlin).sub hquad
    refine hsub.congr_deriv ?_
    rw [inner_sub_left]
  have hΦ_cont : Continuous Φ :=
    continuous_iff_continuousAt.mpr fun s ↦ (hΦ_deriv s).differentiableAt.continuousAt
  have hΦ_anti : AntitoneOn Φ (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hΦ_cont.continuousOn
      (fun s _ ↦ (hΦ_deriv s).hasDerivWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hseg_local : ∀ j : Fin m, |(seg s).ofLp j - a j| ≤ |a j| / 2 := by
      intro j
      have hcoord : (seg s).ofLp j - a j = s * (tildeA j - a j) := by
        simp [seg, aVec, daVec]
      rw [hcoord, abs_mul, abs_of_pos hs.1]
      have h1 : s * |tildeA j - a j| ≤ |tildeA j - a j| := by
        nlinarith [hs.2, abs_nonneg (tildeA j - a j)]
      exact le_trans h1 (hlocal j)
    have hlip := balancedGrad_locally_lipschitz hLoss hφ hx hy hu hlam hseg_local
    have hseg_sub : WithLp.toLp 2 (seg s).ofLp - WithLp.toLp 2 a = s • daVec := by
      ext j
      simp [seg, aVec, daVec]
    rw [hseg_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1] at hlip
    have hcs := real_inner_le_norm
      (WithLp.toLp 2 (balancedGrad ℓ φ x y lam u (seg s).ofLp) - g0) daVec
    have hmul := mul_le_mul_of_nonneg_right hlip (norm_nonneg daVec)
    have hinner : ⟪WithLp.toLp 2 (balancedGrad ℓ φ x y lam u (seg s).ofLp) - g0, daVec⟫_ℝ ≤
        12 * Ka * ‖daVec‖ ^ 2 * s := by
      linarith [show (12 * (s * ‖daVec‖) * Ka) * ‖daVec‖ = 12 * Ka * ‖daVec‖ ^ 2 * s by ring]
    linarith
  have h10 := hΦ_anti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hseg1 : (seg 1).ofLp = tildeA := by
    ext j; simp [seg, aVec, daVec]
  have hseg0 : seg 0 = aVec := by
    ext j; simp [seg, aVec]
  dsimp [Φ, Lfn] at h10
  rw [hseg1, hseg0] at h10
  simp only [zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, one_mul, one_pow] at h10
  linarith

/-- One gradient-descent update `a ↦ a - η ∇_a L_n(a; u, λ)` on second-layer weights. -/
@[nolint defsWithUnderscore]
def gdStep {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (eta : ℝ) (a : Fin m → ℝ) (j : Fin m) : ℝ :=
  a j - eta * balancedGrad ℓ φ x y lam u a j

lemma gdStep_def {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (eta : ℝ) (a : Fin m → ℝ) (j : Fin m) :
    gdStep ℓ φ x y lam u eta a j = a j - eta * balancedGrad ℓ φ x y lam u a j := by
  rw [gdStep]

@[simp]
lemma gdStep_apply {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (eta : ℝ) (a : Fin m → ℝ) (j : Fin m) :
    gdStep ℓ φ x y lam u eta a j = a j - eta * balancedGrad ℓ φ x y lam u a j := by
  rw [gdStep]

/-- `t`-step gradient-descent trajectory `a(t)` starting from `a₀`. -/
@[nolint defsWithUnderscore]
def gdIterate {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (eta : ℝ) (a₀ : Fin m → ℝ) : ℕ → (Fin m → ℝ)
  | 0 => a₀
  | t + 1 => gdStep ℓ φ x y lam u eta (gdIterate ℓ φ x y lam u eta a₀ t)

@[simp]
lemma gdIterate_zero {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (eta : ℝ) (a₀ : Fin m → ℝ) :
    gdIterate ℓ φ x y lam u eta a₀ 0 = a₀ := by
  rw [gdIterate]

@[simp]
lemma gdIterate_succ {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (eta : ℝ) (a₀ : Fin m → ℝ) (t : ℕ) :
    gdIterate ℓ φ x y lam u eta a₀ (t + 1) =
      gdStep ℓ φ x y lam u eta (gdIterate ℓ φ x y lam u eta a₀ t) := by
  rw [gdIterate]

private lemma relu_mul_eq_sgn_mul_relu_mul_self (a c : ℝ) :
    relu (a * c) = sgn a * relu (sgn a * c) * a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [sgn_neg ha]
    calc relu (a * c) = relu ((-a) * (-c)) := by ring
      _ = (-a) * relu (-c) := relu_mul_nonneg (neg_nonneg.mpr ha.le) (-c)
      _ = -1 * relu (-1 * c) * a := by ring
  · simp
  · rw [sgn_pos ha, one_mul, relu_mul_nonneg ha.le]
    ring

/-- Multiplicative form of one gradient-descent coordinate update (`text.tex:1600`). -/
lemma gdStep_eq_mul_factor {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (eta : ℝ) (a : Fin m → ℝ) (j : Fin m) :
    gdStep ℓ φ x y lam u eta a j =
      (1 - 2 * eta * lam j +
        2 * eta * ∑ i : Fin n,
          deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) *
            y i * sgn (a j) * relu (sgn (a j) * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)) * a j := by
  rw [gdStep_apply, balancedGrad_apply]
  have hsum :
      (∑ i : Fin n, deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) *
        (-y i) * relu (a j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)) =
      -(∑ i : Fin n, deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) *
        y i * sgn (a j) * relu (sgn (a j) * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)) * a j := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [relu_mul_eq_sgn_mul_relu_mul_self (a j) ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ]
    ring
  rw [hsum]
  ring

/-- When `0 ≤ eta`, `2 * eta * lambda0 ≤ 1 / 36`, and `2 * eta * n ≤ 1 / 72`, the per-coordinate
gradient-descent multiplier lies in `[1 / 2, 3 / 2]` (`text.tex:1604-1610`). -/
lemma gdStep_factor_mem_Icc {d n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ}
    (hLoss : LossAssumptions ℓ a_loss) {φ : ℕ → Fin d → ℝ}
    (hφ : ∀ j k, φ j k = 0 ∨ φ j k = 1)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1)
    {u : Fin m → EuclideanSpace ℝ (Fin d)} (hu : ∀ j, ‖u j‖ = 1)
    {lambda0 : ℝ} {lam : Fin m → ℝ} (hlam : ∀ j, 0 ≤ lam j ∧ lam j ≤ lambda0)
    {eta : ℝ} (heta0 : 0 ≤ eta) (heta_lam : 2 * eta * lambda0 ≤ 1 / 36)
    (heta_n : 2 * eta * (n : ℝ) ≤ 1 / 72) (a : Fin m → ℝ) (j : Fin m) :
    (1 - 2 * eta * lam j +
      2 * eta * ∑ i : Fin n,
        deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) *
          y i * sgn (a j) * relu (sgn (a j) * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)) ∈
      Set.Icc (1 / 2 : ℝ) (3 / 2) := by
  have hsgn_abs : |sgn (a j)| ≤ 1 := by
    rw [sgn_def]
    split_ifs <;> norm_num
  let term : Fin n → ℝ := fun i ↦
    deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) *
      y i * sgn (a j) * relu (sgn (a j) * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)
  have hsum_abs : |∑ i : Fin n, term i| ≤ (n : ℝ) := by
    have hterm : ∀ i : Fin n, |term i| ≤ 1 := by
      intro i
      dsimp [term]
      set z := -(y i * reluNet φ (mkBalancedParams a u) (x i))
      set c := ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ
      have hd1 : |deriv ℓ z| ≤ 1 := by
        rw [abs_of_nonneg (hLoss.deriv_nonneg z)]
        exact hLoss.deriv_le_one z
      have hy1 : |y i| = 1 := by
        rcases hy i with h1 | h1 <;> simp [h1]
      have hc1 : |c| ≤ 1 := abs_inner_maskProd_le_one (hφ j.1) (hx i) (hu j)
      have hr1 : |relu (sgn (a j) * c)| ≤ 1 := by
        rw [abs_of_nonneg (relu_nonneg _)]
        have hr0 : relu (sgn (a j) * c) ≤ |sgn (a j) * c| := relu_le_abs _
        rw [abs_mul] at hr0
        calc relu (sgn (a j) * c) ≤ |sgn (a j)| * |c| := hr0
          _ ≤ 1 * 1 := mul_le_mul hsgn_abs hc1 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc |deriv ℓ z * y i * sgn (a j) * relu (sgn (a j) * c)|
          = |deriv ℓ z| * |y i| * |sgn (a j)| * |relu (sgn (a j) * c)| := by
            rw [abs_mul, abs_mul, abs_mul]
        _ = |deriv ℓ z| * |sgn (a j)| * |relu (sgn (a j) * c)| := by rw [hy1, mul_one]
        _ ≤ (1 * 1) * 1 :=
            mul_le_mul (mul_le_mul hd1 hsgn_abs (abs_nonneg _) zero_le_one) hr1
              (abs_nonneg _) (by positivity)
        _ = 1 := by norm_num
    have hs1 : |∑ i : Fin n, term i| ≤ ∑ i : Fin n, |term i| := Finset.abs_sum_le_sum_abs _ _
    have hs2 : ∑ i : Fin n, |term i| ≤ ∑ _i : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ hterm i
    have hs3 : ∑ _i : Fin n, (1 : ℝ) = (n : ℝ) := by simp
    linarith
  have hsum_bounds := abs_le.mp hsum_abs
  have h2eta_nn : 0 ≤ 2 * eta := by positivity
  have hlam_bound : 2 * eta * lam j ≤ 1 / 36 :=
    le_trans (mul_le_mul_of_nonneg_left (hlam j).2 h2eta_nn) heta_lam
  have hlam_nn : 0 ≤ 2 * eta * lam j := mul_nonneg h2eta_nn (hlam j).1
  have hterm_lo : -(1 / 72 : ℝ) ≤ 2 * eta * ∑ i : Fin n, term i := by
    have hm := mul_le_mul_of_nonneg_left hsum_bounds.1 h2eta_nn
    linarith [show 2 * eta * -(n : ℝ) = -(2 * eta * (n : ℝ)) by ring]
  have hterm_hi : 2 * eta * ∑ i : Fin n, term i ≤ (1 / 72 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hsum_bounds.2 h2eta_nn
    linarith
  change 1 - 2 * eta * lam j + 2 * eta * ∑ i : Fin n, term i ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)
  constructor <;> linarith

private lemma sgn_mul_of_pos {μ r : ℝ} (hμ : 0 < μ) : sgn (μ * r) = sgn r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [sgn_neg hr, sgn_neg (mul_neg_of_pos_of_neg hμ hr)]
  · simp
  · rw [sgn_pos hr, sgn_pos (mul_pos hμ hr)]

private lemma balancedEmpiricalLoss_nonneg {d n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ}
    (hLoss : LossAssumptions ℓ a_loss) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    {lam : Fin m → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ) :
    0 ≤ balancedEmpiricalLoss ℓ φ x y lam u a := by
  rw [balancedEmpiricalLoss_eq]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ hLoss.nonneg _)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j) (sq_nonneg _))

private lemma sq_n_mul_norm_pow_four_le {d n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ}
    (hLoss : LossAssumptions ℓ a_loss) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    {lambda0 : ℝ} (hlambda0 : Real.sqrt (n : ℝ) ≤ lambda0)
    {lam : Fin m → ℝ} (hlam : ∀ j, lam j ∈ Set.Icc (lambda0 / 2) lambda0)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ) :
    (n : ℝ) ^ 2 * ‖WithLp.toLp 2 a‖ ^ 4 ≤
      4 * (n : ℝ) * balancedEmpiricalLoss ℓ φ x y lam u a ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    by_cases ha : WithLp.toLp 2 a = 0
    · simp only [ha, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero]
      positivity
    · have hnorm_pos : 0 < ‖WithLp.toLp 2 a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
      have hprod : (Real.sqrt (n : ℝ) / 2) * ‖WithLp.toLp 2 a‖ ^ 2 ≤
          balancedEmpiricalLoss ℓ φ x y lam u a := by
        have hsum_norm : ‖WithLp.toLp 2 a‖ ^ 2 = ∑ j : Fin m, a j ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs, sq_abs]
        rw [hsum_norm, Finset.mul_sum, balancedEmpiricalLoss_eq]
        have hloss_nn : 0 ≤ ∑ i : Fin n, ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) :=
          Finset.sum_nonneg fun i _ ↦ hLoss.nonneg _
        have hreg_ge : ∑ j : Fin m, Real.sqrt (n : ℝ) / 2 * a j ^ 2 ≤
            ∑ j : Fin m, lam j * a j ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (by linarith [(hlam j).1]) (sq_nonneg _)
        linarith
      have hsq := pow_le_pow_left₀ (by positivity) hprod 2
      have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      calc (n : ℝ) ^ 2 * ‖WithLp.toLp 2 a‖ ^ 4
          = 4 * (n : ℝ) * (((Real.sqrt (n : ℝ)) ^ 2 / 4) * (‖WithLp.toLp 2 a‖ ^ 2) ^ 2) := by
            rw [hsq_n]; ring
        _ = 4 * (n : ℝ) * (((Real.sqrt (n : ℝ) / 2) * ‖WithLp.toLp 2 a‖ ^ 2) ^ 2) := by ring
        _ ≤ 4 * (n : ℝ) * balancedEmpiricalLoss ℓ φ x y lam u a ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)

private lemma gdStep_descent_of_le {d n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ}
    (hLoss : LossAssumptions ℓ a_loss) {φ : ℕ → Fin d → ℝ}
    (hφ : ∀ j k, φ j k = 0 ∨ φ j k = 1)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1)
    {u : Fin m → EuclideanSpace ℝ (Fin d)} (hu : ∀ j, ‖u j‖ = 1)
    {lambda0 : ℝ} (hlambda0 : Real.sqrt (n : ℝ) ≤ lambda0)
    {lam : Fin m → ℝ} (hlam : ∀ j, lam j ∈ Set.Icc (lambda0 / 2) lambda0)
    {L0 : ℝ} {b : Fin m → ℝ} (hb_le : balancedEmpiricalLoss ℓ φ x y lam u b ≤ L0)
    (hlocal : ∀ j, |gdStep ℓ φ x y lam u
      (1 / (72 * max (Real.sqrt (n : ℝ) * L0) (max (2 * (n : ℝ)) lambda0))) b j - b j| ≤
      |b j| / 2) :
    balancedEmpiricalLoss ℓ φ x y lam u
        (gdStep ℓ φ x y lam u
          (1 / (72 * max (Real.sqrt (n : ℝ) * L0) (max (2 * (n : ℝ)) lambda0))) b) ≤
      balancedEmpiricalLoss ℓ φ x y lam u b -
        ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u b)‖ ^ 2 /
          (144 * max (Real.sqrt (n : ℝ) * L0) (max (2 * (n : ℝ)) lambda0)) := by
  let M := max (Real.sqrt (n : ℝ) * L0) (max (2 * (n : ℝ)) lambda0)
  let eta := 1 / (72 * M)
  have hlambda0_nn : 0 ≤ lambda0 := le_trans (Real.sqrt_nonneg _) hlambda0
  have hlam_bound : ∀ j : Fin m, 0 ≤ lam j ∧ lam j ≤ lambda0 :=
    fun j ↦ ⟨by linarith [(hlam j).1], (hlam j).2⟩
  have hM_nn : 0 ≤ M := by
    have h2n : 0 ≤ 2 * (n : ℝ) := by positivity
    exact le_trans (le_trans h2n (le_max_left _ _)) (le_max_right _ _)
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · have h0 : M = 0 := hM0.symm
    have hl0 : lambda0 = 0 := le_antisymm
      (le_trans (le_max_right (2 * (n : ℝ)) lambda0) (le_trans (le_max_right _ _) h0.le))
      hlambda0_nn
    have hn0 : n = 0 := by
      have h2n : 2 * (n : ℝ) ≤ 0 :=
        le_trans (le_max_left (2 * (n : ℝ)) lambda0) (le_trans (le_max_right _ _) h0.le)
      have hn_real : (n : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact Nat.cast_eq_zero.mp hn_real
    have hgrad0 : balancedGrad ℓ φ x y lam u b = 0 := by
      ext j
      have hlj : lam j = 0 := le_antisymm (le_trans (hlam_bound j).2 hl0.le) (hlam_bound j).1
      rw [balancedGrad_apply, hlj]
      subst hn0
      simp
    have hb1 : gdStep ℓ φ x y lam u eta b = b := by
      ext j
      rw [gdStep_apply, hgrad0]
      simp
    change balancedEmpiricalLoss ℓ φ x y lam u (gdStep ℓ φ x y lam u eta b) ≤
      balancedEmpiricalLoss ℓ φ x y lam u b -
        ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u b)‖ ^ 2 / (144 * M)
    rw [hb1, hgrad0, h0]
    simp
  · have heta_nn : 0 ≤ eta := by positivity
    have hquad := balancedEmpiricalLoss_sub_le_of_local hLoss hφ hx hy hu hlam_bound hlocal
    let gVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (balancedGrad ℓ φ x y lam u b)
    have hda : WithLp.toLp 2 (gdStep ℓ φ x y lam u eta b) - WithLp.toLp 2 b =
        -(eta • gVec) := by
      ext j
      simp only [WithLp.ofLp_sub, Pi.sub_apply, gdStep_apply,
        WithLp.ofLp_neg, WithLp.ofLp_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, gVec]
      ring
    have hinner : ⟪gVec, WithLp.toLp 2 (gdStep ℓ φ x y lam u eta b) - WithLp.toLp 2 b⟫_ℝ =
        -eta * ‖gVec‖ ^ 2 := by
      rw [hda, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have hnorm_da : ‖WithLp.toLp 2 (gdStep ℓ φ x y lam u eta b) - WithLp.toLp 2 b‖ ^ 2 =
        eta ^ 2 * ‖gVec‖ ^ 2 := by
      rw [hda, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg heta_nn]
      ring
    have hsqrt_le :
        Real.sqrt ((n : ℝ) ^ 2 * ‖WithLp.toLp 2 b‖ ^ 4 + (n : ℝ) ^ 2 + lambda0 ^ 2) ≤ 3 * M := by
      have hn4 := sq_n_mul_norm_pow_four_le hLoss φ x y hlambda0 hlam u b
      have hb_nn : 0 ≤ balancedEmpiricalLoss ℓ φ x y lam u b :=
        balancedEmpiricalLoss_nonneg hLoss φ x y (fun j ↦ (hlam_bound j).1) u b
      have hb_sq : balancedEmpiricalLoss ℓ φ x y lam u b ^ 2 ≤ L0 ^ 2 :=
        pow_le_pow_left₀ hb_nn hb_le 2
      have h1 : 4 * (n : ℝ) * L0 ^ 2 = (2 * Real.sqrt (n : ℝ) * L0) ^ 2 := by
        have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        calc 4 * (n : ℝ) * L0 ^ 2 = 4 * Real.sqrt (n : ℝ) ^ 2 * L0 ^ 2 := by rw [hsqn]
          _ = (2 * Real.sqrt (n : ℝ) * L0) ^ 2 := by ring
      have hL0_nn : 0 ≤ L0 := hb_nn.trans hb_le
      have h2 : (2 * Real.sqrt (n : ℝ) * L0) ^ 2 ≤ (2 * M) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        have hle : Real.sqrt (n : ℝ) * L0 ≤ M := le_max_left _ _
        linarith
      have h3 : (n : ℝ) ^ 2 ≤ M ^ 2 := by
        refine pow_le_pow_left₀ (Nat.cast_nonneg n) ?_ 2
        have hle : 2 * (n : ℝ) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have h4 : lambda0 ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ hlambda0_nn (le_trans (le_max_right _ _) (le_max_right _ _)) 2
      have hinside : (n : ℝ) ^ 2 * ‖WithLp.toLp 2 b‖ ^ 4 + (n : ℝ) ^ 2 + lambda0 ^ 2 ≤
          (3 * M) ^ 2 := by
        have hn_nn : 0 ≤ 4 * (n : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hb_sq hn_nn]
      exact le_trans (Real.sqrt_le_sqrt hinside) (le_of_eq (Real.sqrt_sq (by positivity)))
    have hstep_le :
        balancedEmpiricalLoss ℓ φ x y lam u (gdStep ℓ φ x y lam u eta b) -
          balancedEmpiricalLoss ℓ φ x y lam u b ≤
          (-eta + 18 * eta ^ 2 * M) * ‖gVec‖ ^ 2 := by
      have hmul_sqrt :
          6 * ‖WithLp.toLp 2 (gdStep ℓ φ x y lam u eta b) - WithLp.toLp 2 b‖ ^ 2 *
            Real.sqrt ((n : ℝ) ^ 2 * ‖WithLp.toLp 2 b‖ ^ 4 + (n : ℝ) ^ 2 + lambda0 ^ 2) ≤
          6 * (eta ^ 2 * ‖gVec‖ ^ 2) * (3 * M) := by
        rw [hnorm_da]
        gcongr
      rw [hinner] at hquad
      linarith [show -eta * ‖gVec‖ ^ 2 + 6 * (eta ^ 2 * ‖gVec‖ ^ 2) * (3 * M) =
        (-eta + 18 * eta ^ 2 * M) * ‖gVec‖ ^ 2 by ring]
    have hcoef : -eta + 18 * eta ^ 2 * M ≤ -(1 / (144 * M)) := by
      dsimp [eta]
      have hMne : M ≠ 0 := hMpos.ne'
      field_simp [hMne]
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖gVec‖)
    have hdiv : -(1 / (144 * M)) * ‖gVec‖ ^ 2 = -(‖gVec‖ ^ 2 / (144 * M)) := by ring
    change balancedEmpiricalLoss ℓ φ x y lam u (gdStep ℓ φ x y lam u eta b) ≤
      balancedEmpiricalLoss ℓ φ x y lam u b - ‖gVec‖ ^ 2 / (144 * M)
    linarith

/-- **Repaired Gradient Descent Lemma (`lemma::gradient-descent`, `text.tex:1562-1573`)**:
with step size `η = 1 / (72 max(√n · L_n(a₀; u, λ), 2n, λ₀))`, gradient descent preserves
weight signs, keeps step increments within `|a(t)_j| / 2`, decreases the balanced objective by
at least `‖∇_a L_n(a(t))‖₂² / (144 max(√n · L_n(a₀; u, λ), 2n, λ₀))` per iteration, and
achieves minimum squared gradient norm `≤ 144 L_n(a₀; u, λ) max(√n · L_n(a₀; u, λ), 2n, λ₀) / T`. -/
theorem gradient_descent_repaired {d n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ}
    (hLoss : LossAssumptions ℓ a_loss) {φ : ℕ → Fin d → ℝ}
    (hφ : ∀ j k, φ j k = 0 ∨ φ j k = 1)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1)
    {u : Fin m → EuclideanSpace ℝ (Fin d)} (hu : ∀ j, ‖u j‖ = 1)
    {lambda0 : ℝ} (hlambda0 : Real.sqrt (n : ℝ) ≤ lambda0)
    {lam : Fin m → ℝ} (hlam : ∀ j, lam j ∈ Set.Icc (lambda0 / 2) lambda0)
    (a0 : Fin m → ℝ) :
    let L0 := balancedEmpiricalLoss ℓ φ x y lam u a0
    let M := max (Real.sqrt (n : ℝ) * L0) (max (2 * (n : ℝ)) lambda0)
    let eta := 1 / (72 * M)
    let a := gdIterate ℓ φ x y lam u eta a0
    (∀ t j, sgn (a t j) = sgn (a 0 j) ∧ |a (t + 1) j - a t j| ≤ |a t j| / 2) ∧
    (∀ T, balancedEmpiricalLoss ℓ φ x y lam u (a T) ≤
      L0 - ∑ t ∈ Finset.range T,
        ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u (a t))‖ ^ 2 / (144 * M)) ∧
    (∀ (T : ℕ) (hT : 0 < T),
      (Finset.univ : Finset (Fin T)).inf'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT))
        (fun t ↦ ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u (a t.1))‖ ^ 2) ≤
      144 * L0 * M / (T : ℝ)) := by
  intro L0 M eta a
  have hlambda0_nn : 0 ≤ lambda0 := le_trans (Real.sqrt_nonneg _) hlambda0
  have hlam_bound : ∀ j : Fin m, 0 ≤ lam j ∧ lam j ≤ lambda0 :=
    fun j ↦ ⟨by linarith [(hlam j).1], (hlam j).2⟩
  have hM_nn : 0 ≤ M := by
    have h2n : 0 ≤ 2 * (n : ℝ) := by positivity
    exact le_trans (le_trans h2n (le_max_left _ _)) (le_max_right _ _)
  have heta_nn : 0 ≤ eta := by positivity
  have heta_lam : 2 * eta * lambda0 ≤ 1 / 36 := by
    rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
    · have hl0 : lambda0 = 0 := le_antisymm
        (le_trans (le_max_right (2 * (n : ℝ)) lambda0) (le_trans (le_max_right _ _) hM0.symm.le))
        hlambda0_nn
      simp [hl0]
    · have hle : lambda0 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
      have h72 : 0 < 72 * M := by positivity
      calc 2 * eta * lambda0 = (2 * lambda0) / (72 * M) := by dsimp [eta]; ring
        _ ≤ (2 * M) / (72 * M) := div_le_div_of_nonneg_right (by linarith) h72.le
        _ = 1 / 36 := by
            rw [mul_div_mul_right _ _ hMpos.ne']
            norm_num
  have heta_n : 2 * eta * (n : ℝ) ≤ 1 / 72 := by
    rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
    · have hn0 : (n : ℝ) = 0 := by
        have h2n : 2 * (n : ℝ) ≤ 0 :=
          le_trans (le_max_left (2 * (n : ℝ)) lambda0) (le_trans (le_max_right _ _) hM0.symm.le)
        linarith [Nat.cast_nonneg (α := ℝ) n]
      simp [hn0]
    · have hle : 2 * (n : ℝ) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      have h72 : 0 < 72 * M := by positivity
      calc 2 * eta * (n : ℝ) = (2 * (n : ℝ)) / (72 * M) := by dsimp [eta]; ring
        _ ≤ M / (72 * M) := div_le_div_of_nonneg_right hle h72.le
        _ = 1 / 72 := by
            calc M / (72 * M) = (1 * M) / (72 * M) := by rw [one_mul]
              _ = 1 / 72 := mul_div_mul_right 1 72 hMpos.ne'
  have hstep_bounds : ∀ b : Fin m → ℝ, ∀ j : Fin m,
      sgn (gdStep ℓ φ x y lam u eta b j) = sgn (b j) ∧
        |gdStep ℓ φ x y lam u eta b j - b j| ≤ |b j| / 2 := by
    intro b j
    rw [gdStep_eq_mul_factor]
    set fac := 1 - 2 * eta * lam j +
      2 * eta * ∑ i : Fin n,
        deriv ℓ (-(y i * reluNet φ (mkBalancedParams b u) (x i))) *
          y i * sgn (b j) * relu (sgn (b j) * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)
    have hfac := gdStep_factor_mem_Icc hLoss hφ hx hy hu hlam_bound heta_nn heta_lam heta_n b j
    refine ⟨sgn_mul_of_pos (by linarith [hfac.1]), ?_⟩
    have hsub : fac * b j - b j = (fac - 1) * b j := by ring
    rw [hsub, abs_mul]
    have hfac_abs : |fac - 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hfac.1], by linarith [hfac.2]⟩
    calc |fac - 1| * |b j| ≤ (1 / 2) * |b j| := mul_le_mul_of_nonneg_right hfac_abs (abs_nonneg _)
      _ = |b j| / 2 := by ring
  have hpart1 : ∀ t j, sgn (a t j) = sgn (a 0 j) ∧ |a (t + 1) j - a t j| ≤ |a t j| / 2 := by
    intro t j
    have hsgn : ∀ k : ℕ, sgn (a k j) = sgn (a 0 j) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        dsimp [a] at ih ⊢
        rw [gdIterate_succ, (hstep_bounds _ j).1, ih]
    exact ⟨hsgn t, (hstep_bounds (a t) j).2⟩
  have hdescent_ind : ∀ t : ℕ,
      balancedEmpiricalLoss ℓ φ x y lam u (a t) ≤ L0 ∧
      balancedEmpiricalLoss ℓ φ x y lam u (a (t + 1)) ≤
        balancedEmpiricalLoss ℓ φ x y lam u (a t) -
          ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u (a t))‖ ^ 2 / (144 * M) := by
    intro t
    induction t with
    | zero =>
      exact ⟨le_rfl, gdStep_descent_of_le hLoss hφ hx hy hu hlambda0 hlam le_rfl
        (fun j ↦ (hpart1 0 j).2)⟩
    | succ t ih =>
      have hLat_le : balancedEmpiricalLoss ℓ φ x y lam u (a (t + 1)) ≤ L0 := by
        have hnn : 0 ≤ ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u (a t))‖ ^ 2 / (144 * M) := by
          positivity
        linarith [ih.1, ih.2]
      exact ⟨hLat_le, gdStep_descent_of_le hLoss hφ hx hy hu hlambda0 hlam hLat_le
        (fun j ↦ (hpart1 (t + 1) j).2)⟩
  have hpart2 : ∀ T : ℕ,
      balancedEmpiricalLoss ℓ φ x y lam u (a T) ≤
        L0 - ∑ t ∈ Finset.range T,
          ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u (a t))‖ ^ 2 / (144 * M) := by
    intro T
    induction T with
    | zero => simp [L0, a]
    | succ T ih =>
      rw [Finset.sum_range_succ]
      linarith [ih, (hdescent_ind T).2]
  refine ⟨hpart1, hpart2, ?_⟩
  intro T hT
  have hLT_nn : 0 ≤ balancedEmpiricalLoss ℓ φ x y lam u (a T) :=
    balancedEmpiricalLoss_nonneg hLoss φ x y (fun j ↦ (hlam_bound j).1) u (a T)
  have hsum_le : ∑ t ∈ Finset.range T,
      ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u (a t))‖ ^ 2 / (144 * M) ≤ L0 := by
    linarith [hpart2 T]
  have hsum_mul : ∑ t ∈ Finset.range T,
      ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u (a t))‖ ^ 2 ≤ 144 * L0 * M := by
    rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
    · have h0 : M = 0 := hM0.symm
      have hl0 : lambda0 = 0 := le_antisymm
        (le_trans (le_max_right (2 * (n : ℝ)) lambda0) (le_trans (le_max_right _ _) h0.le))
        hlambda0_nn
      have hn0 : n = 0 := by
        have h2n : 2 * (n : ℝ) ≤ 0 :=
          le_trans (le_max_left (2 * (n : ℝ)) lambda0) (le_trans (le_max_right _ _) h0.le)
        have hn_real : (n : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact Nat.cast_eq_zero.mp hn_real
      have hzero : ∀ t : ℕ, ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u (a t))‖ ^ 2 = 0 := by
        intro t
        have hgrad0 : balancedGrad ℓ φ x y lam u (a t) = 0 := by
          ext j
          have hlj : lam j = 0 := le_antisymm (le_trans (hlam_bound j).2 hl0.le) (hlam_bound j).1
          rw [balancedGrad_apply, hlj]
          subst hn0
          simp
        rw [hgrad0]
        simp
      simp [hzero, h0]
    · have h144 : 0 < 144 * M := by positivity
      have hm := mul_le_mul_of_nonneg_left hsum_le h144.le
      rw [Finset.mul_sum] at hm
      have hsimp : ∑ t ∈ Finset.range T,
          144 * M * (‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u (a t))‖ ^ 2 / (144 * M)) =
          ∑ t ∈ Finset.range T, ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u (a t))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        field_simp [h144.ne']
      rw [hsimp] at hm
      linarith
  let hne : (Finset.univ : Finset (Fin T)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT)
  let mmin := (Finset.univ : Finset (Fin T)).inf' hne
    (fun t ↦ ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u (a t.1))‖ ^ 2)
  have hTm : (T : ℝ) * mmin ≤ 144 * L0 * M := by
    calc (T : ℝ) * mmin
        = ∑ _t : Fin T, mmin := by simp
      _ ≤ ∑ t : Fin T, ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u (a t.1))‖ ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ Finset.inf'_le _ (Finset.mem_univ t)
      _ = ∑ t ∈ Finset.range T, ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u (a t))‖ ^ 2 :=
          Fin.sum_univ_eq_sum_range
            (fun t ↦ ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u (a t))‖ ^ 2) T
      _ ≤ 144 * L0 * M := hsum_mul
  rw [le_div_iff₀ (Nat.cast_pos.mpr hT)]
  linarith

end Papers.arxiv_2104_11895
