module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2104_11987.ModelResults

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Strong

/-!
# Infinite-Dimensional Intended-Domain Witnesses on `ℓ²(ℕ; ℝ)`

This module provides non-degenerate infinite-dimensional witnesses on `lp (fun _ : ℕ ↦ ℝ) 2`
(`ℓ²(ℕ; ℝ)`) verifying that all standing and local hypothesis bundles of the formalization of
Hedy Attouch and Szilárd Csaba László, *Convex optimization via inertial algorithms with vanishing
Tikhonov regularization: fast convergence to the minimum norm solution* (`arXiv:2104.11987v1`,
CC0 1.0) are jointly inhabited by non-strongly-convex smooth and non-smooth objectives with
non-singleton minimizer hyperplanes and nonzero minimum-norm minimizers.

## Main declarations

* `Papers.«arxiv-2104.11987».not_finiteDimensional_lp_nat`: proof that `lp (fun _ : ℕ ↦ ℝ) 2` is
  infinite-dimensional over `ℝ`.
* `Papers.«arxiv-2104.11987».lp_smooth_model_joint_witness`: smooth non-strongly-convex joint
  witness for critical and subcritical `(TRIGS)` well-posedness and convergence as well as
  `(IPATRE)`.
* `Papers.«arxiv-2104.11987».lp_nonsmooth_ipatre_ns_joint_witness`: non-smooth joint witness for
  `(IPATRE-NS)` convergence.
* `Papers.«arxiv-2104.11987».lp_heavyBall_and_desired_state_witness`: joint witness for strongly
  convex Polyak heavy-ball dynamics and desired-state shifted `(TRIGS)` convergence.
* `Papers.«arxiv-2104.11987».lp_critical_alpha_three_and_general_cd_witness`: joint witness for
  critical `α = 3`, general `(CD)_K` schedules, sharp `O(1 / t^r)` rates, and `Ioo (0, 1)`
  discrete rates.

## Source correspondence

* `main.tex` (`arXiv:2104.11987v1`, Sections 1–5): non-vacuity and
  non-degeneracy witnesses across all continuous and discrete theorems on `ℓ²(ℕ; ℝ)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_11987

open Asymptotics Bornology Filter Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

section InfiniteDimensionalWitnesses

private lemma orthonormal_lp_single :
    Orthonormal ℝ (fun n : ℕ ↦ (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) := by
  rw [orthonormal_iff_ite]; intro i j; rw [lp.inner_single_left]
  split_ifs with hij
  · subst hij; simp
  · rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ) hij, inner_zero_right]

/-- The real Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2` (`ℓ²(ℕ; ℝ)`) is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lp_nat : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro _
  have : Finite ℕ := orthonormal_lp_single.linearIndependent.finite
  exact not_finite ℕ

private lemma lp_e0_norm : ‖(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 := by
  rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) 0 (1 : ℝ), norm_one]

private lemma lp_e1_norm : ‖(lp.single 2 1 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 := by
  rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) 1 (1 : ℝ), norm_one]

private lemma lp_e0_inner_self :
    ⟪(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2), lp.single 2 0 (1 : ℝ)⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, lp_e0_norm, one_pow]

private lemma lp_e0_inner_e1 :
    ⟪(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2), lp.single 2 1 (1 : ℝ)⟫_ℝ = 0 := by
  rw [lp.inner_single_left, lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ) (by decide),
    inner_zero_right]

private lemma lp_e0_ne_add_e1 :
    (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) ≠
      lp.single 2 0 (1 : ℝ) + lp.single 2 1 (1 : ℝ) := by
  intro heq
  have he1 : (lp.single 2 1 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) = 0 := by
    have h := sub_eq_zero.mpr heq.symm; rwa [add_sub_cancel_left] at h
  have hnorm : ‖(lp.single 2 1 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 0 := by rw [he1, norm_zero]
  linarith [lp_e1_norm]

private lemma lp_norm_ge_one_of_inner_eq_one {y : lp (fun _ : ℕ ↦ ℝ) 2}
    (hy : ⟪(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2), y⟫_ℝ = 1) : 1 ≤ ‖y‖ := by
  have hcs := real_inner_le_norm (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) y
  rwa [hy, lp_e0_norm, one_mul] at hcs

private lemma lp_smooth_convex : ConvexOn ℝ univ
    (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (1 / 2 : ℝ) * (⟪lp.single 2 0 (1 : ℝ), u⟫_ℝ - 1) ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, smul_eq_mul, smul_eq_mul]
  set tu := ⟪(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2), u⟫_ℝ - 1
  set tv := ⟪(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2), v⟫_ℝ - 1
  have hlin : a * ⟪(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2), u⟫_ℝ +
      b * ⟪(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2), v⟫_ℝ - 1 = a * tu + b * tv := by
    dsimp only [tu, tv]; linarith
  have hb_eq : b = 1 - a := by linarith
  have hdiff : a * (1 / 2 * tu ^ 2) + b * (1 / 2 * tv ^ 2) - 1 / 2 * (a * tu + b * tv) ^ 2 =
      (1 / 2) * a * b * (tu - tv) ^ 2 := by rw [hb_eq]; ring
  rw [hlin]
  linarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) ha) hb)
    (sq_nonneg (tu - tv))]

private lemma lp_smooth_not_strongConvex {μ : ℝ} (hμ : 0 < μ) : ¬ StrongConvexOn univ μ
    (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (1 / 2 : ℝ) * (⟪lp.single 2 0 (1 : ℝ), u⟫_ℝ - 1) ^ 2) := by
  intro hsc
  have hineq := hsc.2 (mem_univ (lp.single 2 0 (1 : ℝ)))
    (mem_univ (lp.single 2 0 (1 : ℝ) + lp.single 2 1 (1 : ℝ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : ⟪(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2),
      (1 / 2 : ℝ) • lp.single 2 0 (1 : ℝ) +
        (1 / 2 : ℝ) • (lp.single 2 0 (1 : ℝ) + lp.single 2 1 (1 : ℝ))⟫_ℝ = 1 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_add_right,
      lp_e0_inner_self, lp_e0_inner_e1]; ring
  have h2 : ⟪(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2),
      lp.single 2 0 (1 : ℝ) + lp.single 2 1 (1 : ℝ)⟫_ℝ = 1 := by
    rw [inner_add_right, lp_e0_inner_self, lp_e0_inner_e1, add_zero]
  have hnorm : ‖(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) -
      (lp.single 2 0 (1 : ℝ) + lp.single 2 1 (1 : ℝ))‖ = 1 := by
    rw [show (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) -
      (lp.single 2 0 (1 : ℝ) + lp.single 2 1 (1 : ℝ)) = -lp.single 2 1 (1 : ℝ) by abel,
      norm_neg, lp_e1_norm]
  dsimp only at hineq; rw [hmid, lp_e0_inner_self, h2, hnorm] at hineq
  simp only [smul_eq_mul] at hineq; linarith

private lemma lp_smooth_hasGradientAt (u : lp (fun _ : ℕ ↦ ℝ) 2) : HasGradientAt
    (fun w : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (1 / 2 : ℝ) * (⟪lp.single 2 0 (1 : ℝ), w⟫_ℝ - 1) ^ 2)
    ((⟪lp.single 2 0 (1 : ℝ), u⟫_ℝ - 1) • lp.single 2 0 (1 : ℝ)) u := by
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let L : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ := innerSL ℝ e0
  have houter : HasDerivAt (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2) (L u - 1) (L u - 1) := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one,
      show (1 / 2 : ℝ) * (2 * (L u - 1)) = L u - 1 by ring] using
      (hasDerivAt_pow 2 (L u - 1)).const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (houter.comp_hasFDerivAt u (L.hasFDerivAt.sub_const 1)).congr_fderiv ?_
  ext w
  simp only [_root_.smul_apply, InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, L, e0]

private lemma lp_smooth_grad_lipschitz : LipschitzWith 1 (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦
    (⟪lp.single 2 0 (1 : ℝ), u⟫_ℝ - 1) • (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) := by
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hrew : (⟪e0, u⟫_ℝ - 1) • e0 - (⟪e0, v⟫_ℝ - 1) • e0 = ⟪e0, u - v⟫_ℝ • e0 := by
    rw [← sub_smul, inner_sub_right]; congr 1; ring
  rw [hrew, norm_smul, Real.norm_eq_abs, show ‖e0‖ = 1 from lp_e0_norm, mul_one]
  simpa only [show ‖e0‖ = 1 from lp_e0_norm, one_mul] using abs_real_inner_le_norm e0 (u - v)

private lemma lp_smooth_argminSet : argminSet (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦
    (1 / 2 : ℝ) * (⟪lp.single 2 0 (1 : ℝ), u⟫_ℝ - 1) ^ 2) =
    {u : lp (fun _ : ℕ ↦ ℝ) 2 | ⟪lp.single 2 0 (1 : ℝ), u⟫_ℝ = 1} := by
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  ext u; rw [mem_argminSet_iff, isMinOn_univ_iff, mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun hu _ ↦ by rw [hu, sub_self, zero_pow two_ne_zero, mul_zero]; positivity⟩
  have h0 := h e0
  rw [show ⟪e0, e0⟫_ℝ = 1 from lp_e0_inner_self, sub_self, zero_pow two_ne_zero, mul_zero] at h0
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (⟪e0, u⟫_ℝ - 1)]))

private lemma not_differentiableAt_abs_zero_aux : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  rintro ⟨f', hf'⟩
  have h := hf'.hasDerivAt
  have h1 : HasDerivWithinAt (abs : ℝ → ℝ) 1 (Ici (0 : ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun x hx ↦ abs_of_nonneg hx) (by simp)
  have h2 : HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Iic (0 : ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt.congr (fun x hx ↦ abs_of_nonpos hx) (by simp)
  have u1 : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici
  have u2 : UniqueDiffWithinAt ℝ (Iic (0 : ℝ)) 0 := uniqueDiffOn_Iic (0 : ℝ) 0 self_mem_Iic
  linarith [h.hasDerivWithinAt.derivWithin u1, h1.derivWithin u1,
    h.hasDerivWithinAt.derivWithin u2, h2.derivWithin u2]

private lemma lp_nonsmooth_not_differentiableAt : ¬ DifferentiableAt ℝ
    (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ |⟪lp.single 2 0 (1 : ℝ), u⟫_ℝ - 1|)
    (lp.single 2 0 (1 : ℝ)) := by
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  intro hdiff
  let γ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun t ↦ (1 + t) • e0
  have hγ : DifferentiableAt ℝ γ 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const e0).differentiableAt
  have hγ0 : γ 0 = e0 := by simp [γ]
  have hdiff' : DifferentiableAt ℝ (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ |⟪e0, u⟫_ℝ - 1|) (γ 0) := by
    simpa only [hγ0] using hdiff
  have hcomp := hdiff'.comp 0 hγ
  have hfn : ((fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ |⟪e0, u⟫_ℝ - 1|) ∘ γ) = abs := by
    ext t; simp only [Function.comp_def, γ, real_inner_smul_right]
    rw [show ⟪e0, e0⟫_ℝ = 1 from lp_e0_inner_self, mul_one, add_sub_cancel_left]
  rw [hfn] at hcomp; exact not_differentiableAt_abs_zero_aux hcomp

private lemma lp_nonsmooth_epigraph_convex : Convex ℝ {q : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ |
    ((|⟪lp.single 2 0 (1 : ℝ), q.1⟫_ℝ - 1| : ℝ) : EReal) ≤ q.2} := by
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul] at hp hq ⊢
  have hlin : ⟪e0, a • p.1 + b • q.1⟫_ℝ - 1 = a * (⟪e0, p.1⟫_ℝ - 1) + b * (⟪e0, q.1⟫_ℝ - 1) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; linarith
  rw [hlin]
  calc |a * (⟪e0, p.1⟫_ℝ - 1) + b * (⟪e0, q.1⟫_ℝ - 1)|
    _ ≤ |a * (⟪e0, p.1⟫_ℝ - 1)| + |b * (⟪e0, q.1⟫_ℝ - 1)| := abs_add_le _ _
    _ = a * |⟪e0, p.1⟫_ℝ - 1| + b * |⟪e0, q.1⟫_ℝ - 1| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * p.2 + b * q.2 :=
      add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)

private lemma lp_nonsmooth_minimizers :
    {u : lp (fun _ : ℕ ↦ ℝ) 2 | IsMinOn (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦
      ((|⟪lp.single 2 0 (1 : ℝ), z⟫_ℝ - 1| : ℝ) : EReal)) univ u} =
    {u : lp (fun _ : ℕ ↦ ℝ) 2 | ⟪lp.single 2 0 (1 : ℝ), u⟫_ℝ = 1} := by
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  ext u; simp only [mem_ofPred_eq, isMinOn_univ_iff, EReal.coe_le_coe_iff]
  refine ⟨fun h ↦ ?_, fun hu _ ↦ by rw [hu, sub_self, abs_zero]; exact abs_nonneg _⟩
  have h0 := h e0
  rw [show ⟪e0, e0⟫_ℝ = 1 from lp_e0_inner_self, sub_self, abs_zero] at h0
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- **Infinite-dimensional smooth non-strongly-convex joint witness on `ℓ²(ℕ; ℝ)`.** On the
infinite-dimensional real Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`, the smooth convex (nowhere
strongly convex) objective `f(u) = (1 / 2) * (⟪e₀, u⟫ - 1)^2` has non-singleton minimizer
hyperplane `{u | ⟪e₀, u⟫ = 1}` (`e₀ ≠ e₀ + e₁`) and nonzero minimum-norm minimizer
`minNormMinimizer f = e₀` (`‖e₀‖ = 1`), and jointly instantiates:
1. `critical_trigs_cauchy_well_posed` and `critical_trigs_model` (`α = 4`, `c = 1`, `t₀ = 1`);
2. `inv_rpow_trigs_cauchy_well_posed` and `inv_rpow_trigs_model` (`δ = 2`, `r = 1`, `t₀ = 1`);
3. `existsUnique_isIpatreSeq`, `ipatre_convergence_rates`, and `ipatre_strong_convergence`
   (`α = 4`, `c = 1`). -/
theorem lp_smooth_model_joint_witness :
    let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let e1 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
    let f : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun u ↦ (1 / 2 : ℝ) * (⟪e0, u⟫_ℝ - 1) ^ 2
    let g : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun u ↦ (⟪e0, u⟫_ℝ - 1) • e0
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      (∀ μ > 0, ¬ StrongConvexOn univ μ f) ∧
      argminSet f = {u | ⟪e0, u⟫_ℝ = 1} ∧
      (e0 ∈ argminSet f ∧ e0 + e1 ∈ argminSet f ∧ e0 ≠ e0 + e1) ∧
      (minNormMinimizer f = e0 ∧ ‖minNormMinimizer f‖ = 1) ∧
      (∀ x₀ v₀ : lp (fun _ : ℕ ↦ ℝ) 2, ∃ x v : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
        ContinuousOn v (Ici 1) ∧ x 1 = x₀ ∧ v 1 = v₀ ∧
        (∀ t ∈ Ici 1, HasDerivWithinAt x (v t) (Ici 1) t ∧
          HasDerivWithinAt v (-(4 / t) • v t - g (x t) - (1 / t ^ 2) • x t) (Ici 1) t) ∧
        IsCriticalTrigsSol g 4 1 1 x ∧
        (∀ x' v' : ℝ → lp (fun _ : ℕ ↦ ℝ) 2, ContinuousOn v' (Ici 1) → x' 1 = x₀ → v' 1 = v₀ →
          (∀ t ∈ Ici 1, HasDerivWithinAt x' (v' t) (Ici 1) t ∧
            HasDerivWithinAt v' (-(4 / t) • v' t - g (x' t) - (1 / t ^ 2) • x' t) (Ici 1) t) →
          EqOn x' x (Ici 1) ∧ EqOn v' v (Ici 1)) ∧
        ((fun t ↦ f (x t) - ⨅ y, f y) =O[atTop] (fun t ↦ 1 / t ^ 2)) ∧
        Bornology.IsBounded (x '' Ici 1) ∧ ((fun t ↦ ‖deriv x t‖) =O[atTop] (fun t ↦ 1 / t)) ∧
        IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ‖x t - e0‖) ∧
        Filter.liminf (fun t ↦ ‖x t - e0‖) atTop = 0 ∧
        (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n ↦ x (t n)) atTop (𝓝 e0)) ∧
        (((∃ T ≥ (1 : ℝ), ∀ t ≥ T, ‖x t‖ < 1) ∨ (∃ T ≥ (1 : ℝ), ∀ t ≥ T, 1 ≤ ‖x t‖)) →
          Tendsto x atTop (𝓝 e0))) ∧
      (∀ x₀ v₀ : lp (fun _ : ℕ ↦ ℝ) 2, ∃ x v : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
        IsTrigsCauchySol g 2 (fun t ↦ 1 / t ^ (1 : ℝ)) 1 x₀ v₀ x v ∧
        IsTrigsSol g 2 (fun t ↦ 1 / t ^ (1 : ℝ)) 1 x ∧
        (∀ x' v' : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
          IsTrigsCauchySol g 2 (fun t ↦ 1 / t ^ (1 : ℝ)) 1 x₀ v₀ x' v' →
          EqOn x' x (Ici 1) ∧ EqOn v' v (Ici 1)) ∧
        ((fun t ↦ f (x t) - ⨅ y, f y) =O[atTop] (fun t ↦ 1 / t ^ (3 * (1 : ℝ) / 2 - 1))) ∧
        IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ‖x t - e0‖) ∧
        Filter.liminf (fun t ↦ ‖x t - e0‖) atTop = 0 ∧
        (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n ↦ x (t n)) atTop (𝓝 e0)) ∧
        (((∃ T ≥ (1 : ℝ), ∀ t ≥ T, ‖x t‖ < 1) ∨ (∃ T ≥ (1 : ℝ), ∀ t ≥ T, 1 ≤ ‖x t‖)) →
          Tendsto x atTop (𝓝 e0))) ∧
      (∀ x₀ x₁ : lp (fun _ : ℕ ↦ ℝ) 2,
        (∃! x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2, x 0 = x₀ ∧ x 1 = x₁ ∧ IsIpatreSeq g 4 1 x) ∧
        ∀ x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2, IsIpatreSeq g 4 1 x →
          (∀ s ∈ Ico (1 / 2 : ℝ) 1,
            ((fun k : ℕ ↦ f (x k) - f e0) =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(2 * s)))) ∧
            ((fun k : ℕ ↦ ‖x k - x (k - 1)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-s))) ∧
            ((fun k : ℕ ↦ ‖g (x k)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-s))) ∧
            Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - 1) * (f (x k) - f e0)) ∧
            Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - 1) * ‖x k - x (k - 1)‖ ^ 2) ∧
            Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s) * ‖g (x k)‖ ^ 2)) ∧
          IsCoboundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ ‖x k - e0‖) ∧
          liminf (fun k : ℕ ↦ ‖x k - e0‖) atTop = 0 ∧
          (∃ l : ℕ → ℕ, StrictMono l ∧ Tendsto (fun n ↦ x (l n)) atTop (𝓝 e0)) ∧
          (((∃ K : ℕ, ∀ k ≥ K, ‖x k‖ < 1) ∨ (∃ K : ℕ, ∀ k ≥ K, 1 ≤ ‖x k‖)) →
            Tendsto x atTop (𝓝 e0))) := by
  intro e0 e1 f g
  have hf_conv : ConvexOn ℝ univ f := lp_smooth_convex
  have hg : ∀ u, HasGradientAt f (g u) u := lp_smooth_hasGradientAt
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun u ↦ (hg u).continuousAt
  have hg_lip : ∀ s : Set (lp (fun _ : ℕ ↦ ℝ) 2),
      Bornology.IsBounded s → ∃ L : ℝ≥0, LipschitzOnWith L g s :=
    fun _ _ ↦ ⟨1, lp_smooth_grad_lipschitz.lipschitzOnWith⟩
  have harg : argminSet f = {u | ⟪e0, u⟫_ℝ = 1} := lp_smooth_argminSet
  have he0_mem : e0 ∈ argminSet f := by rw [harg, mem_ofPred_eq]; exact lp_e0_inner_self
  have he01_mem : e0 + e1 ∈ argminSet f := by
    rw [harg, mem_ofPred_eq, inner_add_right]
    dsimp only [e0, e1]; rw [lp_e0_inner_self, lp_e0_inner_e1, add_zero]
  have hne : (argminSet f).Nonempty := ⟨e0, he0_mem⟩
  have he0_norm : ‖e0‖ = 1 := lp_e0_norm
  have hmin_norm : ∀ y ∈ argminSet f, ‖e0‖ ≤ ‖y‖ := fun y hy ↦ by
    rw [he0_norm]; rw [harg, mem_ofPred_eq] at hy; exact lp_norm_ge_one_of_inner_eq_one hy
  have hmin_eq : minNormMinimizer f = e0 :=
    (eq_minNormMinimizer_of_mem_of_norm_le hf_conv hf_cont he0_mem hmin_norm).symm
  refine ⟨not_finiteDimensional_lp_nat, fun _ hμ ↦ lp_smooth_not_strongConvex hμ, harg,
    ⟨he0_mem, he01_mem, lp_e0_ne_add_e1⟩, ⟨hmin_eq, by rw [hmin_eq, he0_norm]⟩, ?_, ?_, ?_⟩
  · intro x₀ v₀
    obtain ⟨x, v, hv_cont, hx0, hv0, hderiv, hcrit, huniq⟩ := critical_trigs_cauchy_well_posed
      (by norm_num : (0 : ℝ) ≤ 4) zero_lt_one zero_lt_one hg hg_lip hne x₀ v₀
    have hmod := (critical_trigs_model zero_lt_one zero_lt_one hf_conv hg hne hcrit).2
      (by norm_num : (3 : ℝ) < 4)
    rw [hmin_eq, he0_norm] at hmod
    exact ⟨x, v, hv_cont, hx0, hv0, hderiv, hcrit, huniq, hmod⟩
  · intro x₀ v₀
    have hε_anti : AntitoneOn (fun t : ℝ ↦ 1 / t ^ (1 : ℝ)) (Ici 1) := fun a ha _ _ hab ↦
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos (zero_lt_one.trans_le ha) 1)
        (Real.rpow_le_rpow (zero_lt_one.trans_le ha).le hab zero_le_one)
    have hε_diff : DifferentiableOn ℝ (fun t : ℝ ↦ 1 / t ^ (1 : ℝ)) (Ici 1) := fun t ht ↦
      ((hasDerivAt_inv (zero_lt_one.trans_le ht).ne').hasDerivWithinAt.congr
        (fun s _ ↦ by simp only [one_div, Real.rpow_one])
        (by simp only [one_div, Real.rpow_one])).differentiableWithinAt
    obtain ⟨x, v, hcauchy, huniq⟩ := trigs_cauchy_well_posed (by norm_num : (0 : ℝ) ≤ 2) hg hg_lip
      ⟨e0, mem_argminSet_iff.mp he0_mem⟩ hε_anti
      (fun _ ht ↦ one_div_nonneg.mpr (Real.rpow_nonneg (zero_lt_one.trans_le ht).le 1))
      hε_diff x₀ v₀
    have hsol : IsTrigsSol g 2 (fun t ↦ 1 / t ^ (1 : ℝ)) 1 x := hcauchy.isTrigsSol
    have hderiv := ((isTrigsSol_inv_rpow_iff zero_lt_one).mp hsol)
    have hmod := inv_rpow_trigs_model (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) / 3 < 1)
      (by norm_num : (1 : ℝ) < 2) zero_lt_one hf_conv hg hne hderiv
    rw [hmin_eq, he0_norm] at hmod
    exact ⟨x, v, hcauchy, hsol, huniq, hmod⟩
  · intro x₀ x₁
    refine ⟨existsUnique_isIpatreSeq 4 1 hf_conv hg x₀ x₁, fun x hx ↦ ?_⟩
    have he0_min : IsMinOn f univ e0 := mem_argminSet_iff.mp he0_mem
    have hstr := ipatre_strong_convergence (by norm_num : (3 : ℝ) < 4) zero_lt_one hf_conv hg
      he0_min (fun y hy ↦ hmin_norm y (mem_argminSet_iff.mpr hy)) hx
    rw [he0_norm] at hstr
    refine ⟨fun s hs ↦ ?_, hstr⟩
    exact ipatre_convergence_rates (by norm_num : (3 : ℝ) < 4) zero_lt_one
      hf_conv hg he0_min hx hs

/-- **Infinite-dimensional non-smooth joint witness on `ℓ²(ℕ; ℝ)`.** On the infinite-dimensional
real Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`, the proper convex lower semicontinuous objective
`φ(u) = (|⟪e₀, u⟫ - 1| : EReal)` is non-differentiable at `e₀`, has non-singleton minimizer
hyperplane `{u | ⟪e₀, u⟫ = 1}` (`e₀ ≠ e₀ + e₁`) with `minNormMinimizerEReal φ = e₀` (`‖e₀‖ = 1`),
and jointly instantiates `existsUnique_isIpatreNsSeq` and `ipatre_ns_convergence` (`lam = 1`,
`α = 4`, `c = 1`). -/
theorem lp_nonsmooth_ipatre_ns_joint_witness :
    let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let e1 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
    let φ : lp (fun _ : ℕ ↦ ℝ) 2 → EReal := fun u ↦ ((|⟪e0, u⟫_ℝ - 1| : ℝ) : EReal)
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ¬ DifferentiableAt ℝ (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ |⟪e0, u⟫_ℝ - 1|) e0 ∧
      {u | IsMinOn φ univ u} = {u | ⟪e0, u⟫_ℝ = 1} ∧
      (IsMinOn φ univ e0 ∧ IsMinOn φ univ (e0 + e1) ∧ e0 ≠ e0 + e1) ∧
      (minNormMinimizerEReal φ = e0 ∧ ‖minNormMinimizerEReal φ‖ = 1 ∧ (⨅ z, φ z).toReal = 0) ∧
      ∀ x₀ x₁ : lp (fun _ : ℕ ↦ ℝ) 2,
        (∃! x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2, x 0 = x₀ ∧ x 1 = x₁ ∧ IsIpatreNsSeq φ 1 4 1 x) ∧
        ∀ x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2, IsIpatreNsSeq φ 1 4 1 x →
          (∀ s ∈ Ico (1 / 2 : ℝ) 1,
            (((fun k : ℕ ↦ (φ (hilbertProx φ 1 (x k))).toReal - (⨅ z, φ z).toReal) =o[atTop]
                (fun k : ℕ ↦ (k : ℝ) ^ (-(2 * s)))) ∧
              ((fun k : ℕ ↦ ‖x k - x (k - 1)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-s))) ∧
              ((fun k : ℕ ↦ ‖x k - hilbertProx φ 1 (x k)‖) =o[atTop]
                (fun k : ℕ ↦ (k : ℝ) ^ (-s)))) ∧
            (Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - 1) *
                  ((φ (hilbertProx φ 1 (x k))).toReal - (⨅ z, φ z).toReal)) ∧
              Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - 1) * ‖x k - x (k - 1)‖ ^ 2) ∧
              Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s) * ‖x k - hilbertProx φ 1 (x k)‖ ^ 2))) ∧
          IsCoboundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ ‖x k - e0‖) ∧
          liminf (fun k : ℕ ↦ ‖x k - e0‖) atTop = 0 ∧
          (∃ l : ℕ → ℕ, StrictMono l ∧ Tendsto (fun n ↦ x (l n)) atTop (𝓝 e0)) ∧
          (((∃ K : ℕ, ∀ k ≥ K, ‖x k‖ < 1) ∨ (∃ K : ℕ, ∀ k ≥ K, 1 ≤ ‖x k‖)) →
            Tendsto x atTop (𝓝 e0)) := by
  intro e0 e1 φ
  have hbot : ∀ z, φ z ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hdom : ∃ z₀, φ z₀ ≠ ⊤ := ⟨0, EReal.coe_ne_top _⟩
  have hconv : Convex ℝ {q : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ | φ q.1 ≤ q.2} := lp_nonsmooth_epigraph_convex
  have hlsc : LowerSemicontinuous φ := (continuous_coe_real_ereal.comp
    (((innerSL ℝ e0).continuous.sub continuous_const).abs)).lowerSemicontinuous
  have hmins : {u | IsMinOn φ univ u} = {u | ⟪e0, u⟫_ℝ = 1} := lp_nonsmooth_minimizers
  have he0_min : IsMinOn φ univ e0 := by
    change e0 ∈ {u | IsMinOn φ univ u}; rw [hmins, mem_ofPred_eq]; exact lp_e0_inner_self
  have he01_min : IsMinOn φ univ (e0 + e1) := by
    change e0 + e1 ∈ {u | IsMinOn φ univ u}
    rw [hmins, mem_ofPred_eq, inner_add_right]; dsimp only [e0, e1]
    rw [lp_e0_inner_self, lp_e0_inner_e1, add_zero]
  have he0_norm : ‖e0‖ = 1 := lp_e0_norm
  have hnorm_le : ∀ y, IsMinOn φ univ y → ‖e0‖ ≤ ‖y‖ := fun y hy ↦ by
    have hmem : y ∈ {u | IsMinOn φ univ u} := hy
    rw [hmins, mem_ofPred_eq] at hmem; rw [he0_norm]; exact lp_norm_ge_one_of_inner_eq_one hmem
  have hmin_eq : minNormMinimizerEReal φ = e0 :=
    (eq_minNormMinimizerEReal_of_isMinOn_of_norm_le hbot hdom hconv hlsc he0_min hnorm_le).symm
  have hinf0 : (⨅ z, φ z).toReal = 0 := by
    rw [(iInf_eq_coe_toReal_of_isMinOn hbot hdom he0_min).2]; dsimp only [φ]
    rw [EReal.toReal_coe, show ⟪e0, e0⟫_ℝ = 1 from lp_e0_inner_self, sub_self, abs_zero]
  refine ⟨not_finiteDimensional_lp_nat, lp_nonsmooth_not_differentiableAt, hmins,
    ⟨he0_min, he01_min, lp_e0_ne_add_e1⟩, ⟨hmin_eq, by rw [hmin_eq, he0_norm], hinf0⟩, ?_⟩
  intro x₀ x₁
  refine ⟨existsUnique_isIpatreNsSeq φ 1 4 1 x₀ x₁, fun x hx ↦ ?_⟩
  have hconv_ns := ipatre_ns_convergence hbot hdom hconv hlsc ⟨e0, he0_min⟩
    zero_lt_one (by norm_num : (3 : ℝ) < 4) zero_lt_one hx
  rwa [hmin_eq, he0_norm] at hconv_ns

private lemma lp_quad_hasGradientAt (e0 u : lp (fun _ : ℕ ↦ ℝ) 2) :
    HasGradientAt (fun w : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (1 / 2 : ℝ) * ‖w - e0‖ ^ 2) (u - e0) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := (hasGradientAt_iff_hasFDerivAt.mp
    (TauCeti.hasGradientAt_norm_sq_sub e0 u)).const_mul (1 / 2 : ℝ)
  refine h1.congr_fderiv ?_
  ext w
  simp only [_root_.smul_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    smul_eq_mul]
  ring

private lemma lp_quad_strongConvexOn (e0 : lp (fun _ : ℕ ↦ ℝ) 2) :
    StrongConvexOn univ (1 : ℝ)
      (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (1 / 2 : ℝ) * ‖u - e0‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have hsub : (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦
      (1 / 2 : ℝ) * ‖u - e0‖ ^ 2 - (1 : ℝ) / 2 * ‖u‖ ^ 2) =
      fun u ↦ -⟪u, e0⟫_ℝ + (1 / 2 : ℝ) * ‖e0‖ ^ 2 := by
    ext u
    rw [norm_sub_sq_real]
    ring
  rw [hsub]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, smul_eq_mul, smul_eq_mul]
  linear_combination -((1 / 2 : ℝ) * ‖e0‖ ^ 2) * hab

/-- **Infinite-dimensional heavy-ball and desired-state `(TRIGS)` witness on `ℓ²(ℕ; ℝ)`.** On the
infinite-dimensional real Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`:
1. For the `1`-strongly convex quadratic `q(u) = (1 / 2) * ‖u - e₀‖^2`,
   `heavyBall_cauchy_well_posed` yields a unique global classical heavy-ball trajectory `(x, v)`
   from any initial state `(x₀, v₀)`, and `strong_conv_heavyBall_exp_rate_ciInf` yields
   `q(x(t)) - ⨅ y, q y = O(exp (-√1 * t))`.
2. For `f(u) = (1 / 2) * (⟪e₀, u⟫ - 1)^2` with desired state `xd = e₁`, we have
   `closestMinimizer f e₁ = e₀ + e₁ ≠ e₀ = minNormMinimizer f`, and shifted trajectories from
   any initial state `(x₀, v₀)` satisfy `critical_trigs_desired_state_model`
   (`α = 4`, `c = 1`, `t₀ = 1`) and `inv_rpow_trigs_desired_state_model`
   (`δ = 2`, `r = 1`, `t₀ = 1`). -/
theorem lp_heavyBall_and_desired_state_witness :
    let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let e1 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
    let q : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u - e0‖ ^ 2
    let gq : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun u ↦ u - e0
    let f : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun u ↦ (1 / 2 : ℝ) * (⟪e0, u⟫_ℝ - 1) ^ 2
    let g : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun u ↦ (⟪e0, u⟫_ℝ - 1) • e0
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      StrongConvexOn univ 1 q ∧
      (⨅ y, q y) = 0 ∧
      (∀ x₀ v₀ : lp (fun _ : ℕ ↦ ℝ) 2, ∃ x v : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
        ContinuousOn v (Ici 0) ∧ x 0 = x₀ ∧ v 0 = v₀ ∧
        (∀ t ∈ Ici 0, HasDerivWithinAt x (v t) (Ici 0) t ∧
          HasDerivWithinAt v (-(2 * Real.sqrt 1) • v t - gq (x t)) (Ici 0) t) ∧
        IsHeavyBallSol gq 1 0 x ∧
        (∀ x' v' : ℝ → lp (fun _ : ℕ ↦ ℝ) 2, ContinuousOn v' (Ici 0) → x' 0 = x₀ → v' 0 = v₀ →
          (∀ t ∈ Ici 0, HasDerivWithinAt x' (v' t) (Ici 0) t ∧
            HasDerivWithinAt v' (-(2 * Real.sqrt 1) • v' t - gq (x' t)) (Ici 0) t) →
          EqOn x' x (Ici 0) ∧ EqOn v' v (Ici 0)) ∧
        ((fun t ↦ q (x t) - ⨅ y, q y) =O[atTop] (fun t ↦ Real.exp (-Real.sqrt 1 * t)))) ∧
      closestMinimizer f e1 = e0 + e1 ∧
      closestMinimizer f e1 ≠ minNormMinimizer f ∧
      (∀ x₀ v₀ : lp (fun _ : ℕ ↦ ℝ) 2, ∃ x v : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
        ContinuousOn v (Ici 1) ∧ x 1 = x₀ ∧ v 1 = v₀ ∧
        (∀ t ∈ Ici 1, HasDerivWithinAt x (v t) (Ici 1) t ∧
          HasDerivWithinAt v
            (-(4 / t) • v t - g (x t) - (1 / t ^ 2) • (x t - e1)) (Ici 1) t) ∧
        ((fun t ↦ f (x t) - ⨅ y, f y) =O[atTop] (fun t ↦ 1 / t ^ 2)) ∧
        Bornology.IsBounded (x '' Ici 1) ∧ ((fun t ↦ ‖deriv x t‖) =O[atTop] (fun t ↦ 1 / t)) ∧
        IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ‖x t - (e0 + e1)‖) ∧
        Filter.liminf (fun t ↦ ‖x t - (e0 + e1)‖) atTop = 0 ∧
        (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
          Tendsto (fun n ↦ x (t n)) atTop (𝓝 (e0 + e1))) ∧
        (((∃ T ≥ (1 : ℝ), ∀ t ≥ T, ‖x t - e1‖ < 1) ∨
          (∃ T ≥ (1 : ℝ), ∀ t ≥ T, 1 ≤ ‖x t - e1‖)) →
          Tendsto x atTop (𝓝 (e0 + e1)))) ∧
      (∀ x₀ v₀ : lp (fun _ : ℕ ↦ ℝ) 2, ∃ x v : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
        ContinuousOn v (Ici 1) ∧ x 1 = x₀ ∧ v 1 = v₀ ∧
        (∀ t ∈ Ici 1, HasDerivWithinAt x (v t) (Ici 1) t ∧
          HasDerivWithinAt v
            (-(2 / t ^ ((1 : ℝ) / 2)) • v t - g (x t) - (1 / t ^ (1 : ℝ)) • (x t - e1))
            (Ici 1) t) ∧
        ((fun t ↦ f (x t) - ⨅ y, f y) =O[atTop] (fun t ↦ 1 / t ^ (3 * (1 : ℝ) / 2 - 1))) ∧
        IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ‖x t - (e0 + e1)‖) ∧
        Filter.liminf (fun t ↦ ‖x t - (e0 + e1)‖) atTop = 0 ∧
        (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
          Tendsto (fun n ↦ x (t n)) atTop (𝓝 (e0 + e1))) ∧
        (((∃ T ≥ (1 : ℝ), ∀ t ≥ T, ‖x t - e1‖ < 1) ∨
          (∃ T ≥ (1 : ℝ), ∀ t ≥ T, 1 ≤ ‖x t - e1‖)) →
          Tendsto x atTop (𝓝 (e0 + e1)))) := by
  intro e0 e1 q gq f g
  have hq_sc : StrongConvexOn univ (1 : ℝ) q := lp_quad_strongConvexOn e0
  have hgq : ∀ u, HasGradientAt q (gq u) u := lp_quad_hasGradientAt e0
  have hgq_lip : ∀ s : Set (lp (fun _ : ℕ ↦ ℝ) 2),
      Bornology.IsBounded s → ∃ L : ℝ≥0, LipschitzOnWith L gq s := by
    refine fun _ _ ↦ ⟨1, (LipschitzWith.of_dist_le_mul fun u v ↦ ?_).lipschitzOnWith⟩
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, gq]
    rw [show (u - e0) - (v - e0) = u - v by abel]
  have hq_min : e0 ∈ argminSet q := by
    rw [mem_argminSet_iff, isMinOn_univ_iff]
    intro y
    dsimp only [q]
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    positivity
  have hq_inf : (⨅ y, q y) = 0 := by
    rw [ciInf_eq_of_mem_argminSet hq_min]
    dsimp only [q]
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
  have hf_conv : ConvexOn ℝ univ f := lp_smooth_convex
  have hg : ∀ u, HasGradientAt f (g u) u := lp_smooth_hasGradientAt
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun u ↦ (hg u).continuousAt
  have harg : argminSet f = {u | ⟪e0, u⟫_ℝ = 1} := lp_smooth_argminSet
  have he0_mem : e0 ∈ argminSet f := by rw [harg, mem_ofPred_eq]; exact lp_e0_inner_self
  have he01_mem : e0 + e1 ∈ argminSet f := by
    rw [harg, mem_ofPred_eq, inner_add_right]
    dsimp only [e0, e1]
    rw [lp_e0_inner_self, lp_e0_inner_e1, add_zero]
  have hne : (argminSet f).Nonempty := ⟨e0, he0_mem⟩
  have he0_norm : ‖e0‖ = 1 := lp_e0_norm
  have hmin_norm : ∀ y ∈ argminSet f, ‖e0‖ ≤ ‖y‖ := fun y hy ↦ by
    rw [he0_norm]; rw [harg, mem_ofPred_eq] at hy; exact lp_norm_ge_one_of_inner_eq_one hy
  have hmin_eq : minNormMinimizer f = e0 :=
    (eq_minNormMinimizer_of_mem_of_norm_le hf_conv hf_cont he0_mem hmin_norm).symm
  have hclosest_norm_le : ∀ y ∈ argminSet f, ‖(e0 + e1) - e1‖ ≤ ‖y - e1‖ := fun y hy ↦ by
    rw [harg, mem_ofPred_eq] at hy
    rw [show (e0 + e1) - e1 = e0 by abel, he0_norm]
    refine lp_norm_ge_one_of_inner_eq_one ?_
    rw [inner_sub_right, hy]
    dsimp only [e0, e1]
    rw [lp_e0_inner_e1, sub_zero]
  have hclosest_eq : closestMinimizer f e1 = e0 + e1 :=
    (eq_closestMinimizer_of_mem_of_norm_sub_le hf_conv hf_cont he01_mem hclosest_norm_le).symm
  have hclosest_ne : closestMinimizer f e1 ≠ minNormMinimizer f := by
    rw [hclosest_eq, hmin_eq]
    exact lp_e0_ne_add_e1.symm
  have hclosest_dist : ‖closestMinimizer f e1 - e1‖ = 1 := by
    rw [hclosest_eq, show (e0 + e1) - e1 = e0 by abel, he0_norm]
  let f_shift : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun u ↦ f (u + e1)
  let g_shift : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun u ↦ g (u + e1)
  have hg_shift : ∀ w, HasGradientAt f_shift (g_shift w) w := fun w ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      (hasGradientAt_iff_hasFDerivAt.mp (hg (w + e1))).comp w ((hasFDerivAt_id w).add_const e1)
  have hg_shift_lip : ∀ s : Set (lp (fun _ : ℕ ↦ ℝ) 2),
      Bornology.IsBounded s → ∃ L : ℝ≥0, LipschitzOnWith L g_shift s := by
    refine fun _ _ ↦ ⟨1, (LipschitzWith.of_dist_le_mul fun u v ↦ ?_).lipschitzOnWith⟩
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, g_shift]
    have h1 := lp_smooth_grad_lipschitz.dist_le_mul (u + e1) (v + e1)
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_add_right_eq_sub, g] using h1
  have hne_shift : (argminSet f_shift).Nonempty := by
    refine ⟨e0, ?_⟩
    rw [mem_argminSet_iff, isMinOn_univ_iff]
    intro y
    exact (isMinOn_univ_iff.mp (mem_argminSet_iff.mp he01_mem)) (y + e1)
  refine ⟨not_finiteDimensional_lp_nat, hq_sc, hq_inf, ?_, hclosest_eq, hclosest_ne, ?_, ?_⟩
  · intro x₀ v₀
    obtain ⟨x, v, hv_cont, hx0, hv0, hderiv, hhb, huniq⟩ :=
      heavyBall_cauchy_well_posed zero_lt_one hq_sc hgq hgq_lip 0 x₀ v₀
    exact ⟨x, v, hv_cont, hx0, hv0, hderiv, hhb, huniq,
      strong_conv_heavyBall_exp_rate_ciInf zero_lt_one hq_sc hgq hhb⟩
  · intro x₀ v₀
    obtain ⟨u, v, hv_cont, hu0, hv0, hderiv_u, -, -⟩ := critical_trigs_cauchy_well_posed
      (by norm_num : (0 : ℝ) ≤ 4) zero_lt_one zero_lt_one hg_shift hg_shift_lip hne_shift
      (x₀ - e1) v₀
    let x : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun t ↦ u t + e1
    have hx0 : x 1 = x₀ := by dsimp only [x]; rw [hu0, sub_add_cancel]
    have hderiv_x : ∀ t ∈ Ici (1 : ℝ), HasDerivWithinAt x (v t) (Ici 1) t ∧
        HasDerivWithinAt v
          (-(4 / t) • v t - g (x t) - (1 / t ^ 2) • (x t - e1)) (Ici 1) t := by
      intro t ht
      refine ⟨(hderiv_u t ht).1.add_const e1, ?_⟩
      simpa only [x, g_shift, add_sub_cancel_right] using (hderiv_u t ht).2
    have hmod := (critical_trigs_desired_state_model
      zero_lt_one zero_lt_one hf_conv hg hne ⟨v, hv_cont, hderiv_x⟩).2 (by norm_num : (3 : ℝ) < 4)
    rw [hclosest_dist, hclosest_eq] at hmod
    exact ⟨x, v, hv_cont, hx0, hv0, hderiv_x, hmod⟩
  · intro x₀ v₀
    obtain ⟨u, v, hv_cont, hu0, hv0, hderiv_u, -, -⟩ := inv_rpow_trigs_cauchy_well_posed
      (by norm_num : (0 : ℝ) ≤ 2) zero_lt_one zero_lt_one hg_shift hg_shift_lip hne_shift
      (x₀ - e1) v₀
    let x : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun t ↦ u t + e1
    have hx0 : x 1 = x₀ := by dsimp only [x]; rw [hu0, sub_add_cancel]
    have hderiv_x : ∀ t ∈ Ici (1 : ℝ), HasDerivWithinAt x (v t) (Ici 1) t ∧
        HasDerivWithinAt v
          (-(2 / t ^ ((1 : ℝ) / 2)) • v t - g (x t) - (1 / t ^ (1 : ℝ)) • (x t - e1))
          (Ici 1) t := by
      intro t ht
      refine ⟨(hderiv_u t ht).1.add_const e1, ?_⟩
      simpa only [x, g_shift, add_sub_cancel_right] using (hderiv_u t ht).2
    have hmod := inv_rpow_trigs_desired_state_model (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) / 3 < 1) (by norm_num : (1 : ℝ) < 2)
      zero_lt_one hf_conv hg hne ⟨v, hv_cont, hderiv_x⟩
    rw [hclosest_dist, hclosest_eq] at hmod
    exact ⟨x, v, hv_cont, hx0, hv0, hderiv_x, hmod⟩

/-- **Infinite-dimensional witness for `α = 3`, general `(CD)_K` schedules, and `Ioo` rates on
`ℓ²(ℕ; ℝ)`.** Jointly instantiates `critical_trigs_model` (`α = 3`), `HasControlledDecay`,
`trigs_general_factor_tendsto_atTop`, `trigs_general_value_tendsto_min`,
`trigs_inv_rpow_value_rate_sharp`, `trigs_general_strong_convergence`, `ipatre_value_rate_Ioo`, and
`ipatre_ns_value_rate_Ioo` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem lp_critical_alpha_three_and_general_cd_witness :
    let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let f : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun u ↦ (1 / 2 : ℝ) * (⟪e0, u⟫_ℝ - 1) ^ 2
    let g : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun u ↦ (⟪e0, u⟫_ℝ - 1) • e0
    let φ : lp (fun _ : ℕ ↦ ℝ) 2 → EReal := fun u ↦ ((|⟪e0, u⟫_ℝ - 1| : ℝ) : EReal)
    (∀ x₀ v₀ : lp (fun _ : ℕ ↦ ℝ) 2, ∃ x v : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
      ContinuousOn v (Ici 1) ∧ x 1 = x₀ ∧ v 1 = v₀ ∧
      (∀ t ∈ Ici 1, HasDerivWithinAt x (v t) (Ici 1) t ∧
        HasDerivWithinAt v (-(3 / t) • v t - g (x t) - (1 / t ^ 2) • x t) (Ici 1) t) ∧
      IsCriticalTrigsSol g 3 1 1 x ∧
      ((fun t ↦ f (x t) - ⨅ y, f y) =O[atTop] (fun t ↦ Real.log t / t ^ 2))) ∧
    (∃ K t₁ : ℝ, 1 ≤ t₁ ∧
      HasControlledDecay 2 K 1 t₁ (fun t ↦ 1 / t ^ (1 : ℝ)) (fun t ↦ -(1 : ℝ) * t ^ (-(1 : ℝ) -
        1)) ∧
      Tendsto (trigsFactor 2 K t₁ (fun t ↦ 1 / t ^ (1 : ℝ))
        (fun t ↦ -(1 : ℝ) * t ^ (-(1 : ℝ) - 1))) atTop atTop ∧
      (∀ x₀ v₀ : lp (fun _ : ℕ ↦ ℝ) 2, ∃ x v : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
        IsTrigsCauchySol g 2 (fun t ↦ 1 / t ^ (1 : ℝ)) 1 x₀ v₀ x v ∧
        IsTrigsSol g 2 (fun t ↦ 1 / t ^ (1 : ℝ)) 1 x ∧
        (∀ x' v' : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
          IsTrigsCauchySol g 2 (fun t ↦ 1 / t ^ (1 : ℝ)) 1 x₀ v₀ x' v' →
          EqOn x' x (Ici 1) ∧ EqOn v' v (Ici 1)) ∧
        Tendsto (fun t ↦ f (x t)) atTop (𝓝 (f e0)) ∧
        ((fun t ↦ f (x t) - f e0) =O[atTop] (fun t ↦ 1 / t ^ (1 : ℝ))) ∧
        IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ‖x t - e0‖) ∧
        Filter.liminf (fun t ↦ ‖x t - e0‖) atTop = 0 ∧
        (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n ↦ x (t n)) atTop (𝓝 e0)))) ∧
    (∀ x₀ x₁ : lp (fun _ : ℕ ↦ ℝ) 2,
      (∃ x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2, x 0 = x₀ ∧ x 1 = x₁ ∧ IsIpatreSeq g 4 1 x ∧
        ((fun k : ℕ ↦ f (x k) - f e0) =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(2 * (1 / 4 : ℝ)))))) ∧
      (∃ x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2, x 0 = x₀ ∧ x 1 = x₁ ∧ IsIpatreNsSeq φ 1 4 1 x ∧
        ((fun k : ℕ ↦ (φ (hilbertProx φ 1 (x k))).toReal - (⨅ z, φ z).toReal) =o[atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ (-(2 * (1 / 4 : ℝ))))))) := by
  intro e0 f g φ
  have hf_conv := lp_smooth_convex; have hg := lp_smooth_hasGradientAt
  have hg_lip : ∀ s : Set (lp (fun _ : ℕ ↦ ℝ) 2),
      Bornology.IsBounded s → ∃ L : ℝ≥0, LipschitzOnWith L g s :=
    fun _ _ ↦ ⟨1, lp_smooth_grad_lipschitz.lipschitzOnWith⟩
  have he0_mem : e0 ∈ argminSet f := by
    rw [lp_smooth_argminSet, mem_ofPred_eq]; exact lp_e0_inner_self
  have hne : (argminSet f).Nonempty := ⟨e0, he0_mem⟩
  have hmin_norm : ∀ y ∈ argminSet f, ‖e0‖ ≤ ‖y‖ := fun y hy ↦ by
    rw [lp_e0_norm]; rw [lp_smooth_argminSet, mem_ofPred_eq] at hy
    exact lp_norm_ge_one_of_inner_eq_one hy
  refine ⟨fun x₀ v₀ ↦ ?_, ?_, fun x₀ x₁ ↦ ?_⟩
  · obtain ⟨x, v, hv_cont, hx0, hv0, hderiv, hcrit, -⟩ := critical_trigs_cauchy_well_posed
      (by norm_num : (0 : ℝ) ≤ 3) zero_lt_one zero_lt_one hg hg_lip hne x₀ v₀
    exact ⟨x, v, hv_cont, hx0, hv0, hderiv, hcrit,
      (critical_trigs_model zero_lt_one zero_lt_one hf_conv hg hne hcrit).1 rfl⟩
  · obtain ⟨K, hK⟩ := exists_isAdmissibleCDParam (by norm_num : (0 : ℝ) < 2)
    obtain ⟨t₁, ht₁, hcd⟩ := hasControlledDecay_inv_rpow hK zero_lt_one one_lt_two zero_lt_one
    have hε_int := integrableOn_inv_rpow_three_halves (by norm_num : (2 : ℝ) / 3 < 1) zero_lt_one
    have hε_lim := tendsto_zero_of_hasControlledDecay_of_integrableOn hcd hε_int
    have hfactor_lim :=
      tendsto_inv_sqrt_mul_exp_integral_inv_rpow hK.lt_delta one_lt_two zero_lt_one
    have hε_anti : AntitoneOn (fun t : ℝ ↦ 1 / t ^ (1 : ℝ)) (Ici 1) := fun a ha _ _ hab ↦
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos (zero_lt_one.trans_le ha) 1)
        (Real.rpow_le_rpow (zero_lt_one.trans_le ha).le hab zero_le_one)
    have hε_diff : DifferentiableOn ℝ (fun t : ℝ ↦ 1 / t ^ (1 : ℝ)) (Ici 1) := fun t ht ↦
      ((hasDerivAt_inv (zero_lt_one.trans_le ht).ne').hasDerivWithinAt.congr
        (fun s _ ↦ by simp only [one_div, Real.rpow_one])
        (by simp only [one_div, Real.rpow_one])).differentiableWithinAt
    refine ⟨K, t₁, (le_max_right (1 : ℝ) 1).trans ht₁, hcd,
      trigs_general_factor_tendsto_atTop hcd hε_lim, fun x₀ v₀ ↦ ?_⟩
    obtain ⟨x, v, hcauchy, huniq⟩ := trigs_cauchy_well_posed (by norm_num : (0 : ℝ) ≤ 2) hg hg_lip
      ⟨e0, mem_argminSet_iff.mp he0_mem⟩ hε_anti
      (fun _ ht ↦ one_div_nonneg.mpr (Real.rpow_nonneg (zero_lt_one.trans_le ht).le 1))
      hε_diff x₀ v₀
    have hsol : IsTrigsSol g 2 (fun t ↦ 1 / t ^ (1 : ℝ)) 1 x := hcauchy.isTrigsSol
    have hstr := trigs_general_strong_convergence (by norm_num) hf_conv hg he0_mem hmin_norm hcd
      hε_int hfactor_lim hsol
    exact ⟨x, v, hcauchy, hsol, huniq,
      trigs_general_value_tendsto_min (by norm_num) hf_conv hg he0_mem hcd hε_lim hε_int hsol,
      trigs_inv_rpow_value_rate_sharp (by norm_num) zero_lt_one one_lt_two zero_lt_one hf_conv hg
        he0_mem hsol,
      hstr.1, hstr.2.1, hstr.2.2.1⟩
  · have hlsc : LowerSemicontinuous φ := (continuous_coe_real_ereal.comp
      (((innerSL ℝ e0).continuous.sub continuous_const).abs)).lowerSemicontinuous
    have he0_ns : IsMinOn φ univ e0 := by
      change e0 ∈ {u | IsMinOn φ univ u}; rw [lp_nonsmooth_minimizers,
        mem_ofPred_eq]; exact lp_e0_inner_self
    obtain ⟨x1, ⟨hx10, hx11, hx1⟩, -⟩ := existsUnique_isIpatreSeq 4 1 hf_conv hg x₀ x₁
    obtain ⟨x2, ⟨hx20, hx21, hx2⟩, -⟩ := existsUnique_isIpatreNsSeq φ 1 4 1 x₀ x₁
    exact ⟨⟨x1, hx10, hx11, hx1, ipatre_value_rate_Ioo (by norm_num) zero_lt_one hf_conv hg
        (mem_argminSet_iff.mp he0_mem) hx1 (s := 1 / 4) (by norm_num)⟩,
      ⟨x2, hx20, hx21, hx2, ipatre_ns_value_rate_Ioo (fun _ ↦ EReal.coe_ne_bot _)
        ⟨0, EReal.coe_ne_top _⟩ lp_nonsmooth_epigraph_convex hlsc ⟨e0, he0_ns⟩
        zero_lt_one (by norm_num) zero_lt_one hx2 (s := 1 / 4) (by norm_num)⟩⟩

end InfiniteDimensionalWitnesses

end Papers.arxiv_2104_11987
