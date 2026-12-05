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

public import Papers.arxiv_2110_11119.SturmLiouvilleBasis

import PaperLib.Analysis.Sobolev.IntervalWirtinger
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2110_11119.SturmLiouvilleGroundState
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Weyl Eigenvalue Lower Bound and Quantitative Eigenfunction Estimates

This module proves the quantitative spectral bounds for the Neumann Sturm--Liouville problem
$A = -\partial_{xx}^2 + V(x)$ on `[0, 1]`, proved under standard Lean axioms:

1. **Weyl lower bound and reciprocal summability**: variational subinterval Wirtinger proof of
   $n^2 \pi^2 + \inf_{[0, 1]} V \le \mu_n$ and summability $\sum_{n=0}^\infty \mu_n^{-1} < \infty$.
2. **Eigenfunction and Fourier decay estimates**: $H^1(0, 1)$ gradient and norm bounds
   `‖e_n‖_{H¹} ≤ √(1 + μ_n)`, uniform supremum bound `|e_q(x)| ≤ 1 + √μ_q`, Fourier decay bound
   `|c_q(w)| ≤ (C_V / √μ_q) ‖w‖_{H¹}` and its centered form for $q \ne 0$, and the uniform
   derivative bound `|e_q'(x)| ≤ C_V (1 + μ_q)`.

## Main declarations

* `Papers.«arxiv-2110.11119».weyl_lower_bound`
* `Papers.«arxiv-2110.11119».summable_one_div_eigenval`
* `Papers.«arxiv-2110.11119».norm_gradient_eigenfuncH1_le`
* `Papers.«arxiv-2110.11119».norm_eigenfuncH1_le`
* `Papers.«arxiv-2110.11119».abs_eigenfunc_le`
* `Papers.«arxiv-2110.11119».abs_fourierCoeff_le`
* `Papers.«arxiv-2110.11119».fourierCoeff_sub_zero_mode`
* `Papers.«arxiv-2110.11119».abs_fourierCoeff_le_centered`
* `Papers.«arxiv-2110.11119».abs_derivWithin_eigenfunc_le`

## Source correspondence

`main.tex` (`arXiv:2110.11119v1`):
* Section 6.2 `\label{mu2}`, `\label{mu3}`: $H^1$ eigenfunction bound, Weyl eigenvalue lower
  bound, and reciprocal summability.
* Section 6.4 `\label{supeq}`, `\label{cq}`: uniform supremum bound on `e_q` and Fourier decay
  bound on `c_q`.
* Section 6.7 `\label{deq}`: uniform first-derivative bound on `e_q'`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2110_11119

section SpectralEstimates

private lemma sum_intervalIntegral_uniform {N : ℕ} (hN : 0 < N) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    ∑ j : Fin N, ∫ x in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), f x = ∫ x in (0 : ℝ)..1, f x := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrec : ∀ k : ℕ, k ≤ N →
      ∑ j ∈ Finset.range k, ∫ x in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), f x =
        ∫ x in (0 : ℝ)..((k : ℝ) / N), f x := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
      have h0 : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
      have h1 : (k : ℝ) / N ≤ ((k : ℝ) + 1) / N :=
        div_le_div_of_nonneg_right (by linarith) hN_pos.le
      have h2 : ((k : ℝ) + 1) / N ≤ 1 := by rw [div_le_one hN_pos]; exact_mod_cast hk
      have hi1 : IntervalIntegrable f volume 0 ((k : ℝ) / N) :=
        hf.mono_set (by
          rw [uIcc_of_le zero_le_one, uIcc_of_le h0]
          exact Icc_subset_Icc_right (h1.trans h2))
      have hi2 : IntervalIntegrable f volume ((k : ℝ) / N) (((k : ℝ) + 1) / N) :=
        hf.mono_set (by
          rw [uIcc_of_le zero_le_one, uIcc_of_le h1]
          exact Icc_subset_Icc h0 h2)
      rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      push_cast; rfl
  have hN_eq := hrec N le_rfl
  rw [div_self hN_pos.ne'] at hN_eq
  rw [← hN_eq, Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ ∫ x in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), f x) N]

/-- Sharp Weyl lower bound `n ^ 2 * π ^ 2 + infPot V ≤ eigenval V n` for every `n : ℕ`. -/
theorem weyl_lower_bound {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ) :
    (n : ℝ) ^ 2 * Real.pi ^ 2 + infPot V ≤ eigenval V n := by
  rcases n with _ | m
  · simp only [Nat.cast_zero, zero_pow two_ne_zero, zero_mul, zero_add]
    exact infPot_le_eigenval hV 0
  · set N : ℕ := m + 1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos m)
    let T : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
      { toFun := fun α j ↦
          ∑ k : Fin (N + 1), α k *
            ∫ x in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), eigenfunc V k.val x
        map_add' := fun α β ↦ by ext j; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c α ↦ by
          ext j
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
    have hker_nontriv : ∃ α : Fin (N + 1) → ℝ, α ≠ 0 ∧ T α = 0 := by
      by_contra htriv; push Not at htriv
      have hinj : Function.Injective T := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro α hα; by_contra hne; exact htriv α hne hα
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp at hle
    obtain ⟨α, hα_ne, hTα⟩ := hker_nontriv
    set w : H1UnitInterval := ∑ k : Fin (N + 1), α k • eigenfuncH1 V k.val
    have hw_val : TauCeti.W1p.value w = ∑ k : Fin (N + 1), α k • eigenfuncL2 V k.val := by
      rw [← TauCeti.W1p.valueL_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, TauCeti.W1p.valueL_apply, eigenfuncL2_def]
    have hw_l2_sq : ‖TauCeti.W1p.value w‖ ^ 2 = ∑ k : Fin (N + 1), (α k) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hw_val, sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single k]
      · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          norm_eigenfuncL2 hV k.val, one_pow, mul_one, sq]
      · intro l _ hlk
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          inner_eigenfuncL2_eq_zero hV (fun h ↦ hlk (Fin.ext h).symm), mul_zero, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hw_l2_pos : 0 < ‖TauCeti.W1p.value w‖ ^ 2 := by
      rw [hw_l2_sq]
      obtain ⟨k₀, hk₀⟩ : ∃ k : Fin (N + 1), α k ≠ 0 := by
        by_contra hall; push Not at hall; exact hα_ne (funext hall)
      exact Finset.sum_pos' (fun k _ ↦ sq_nonneg (α k))
        ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩
    have hupper : schrodingerForm V hV w w ≤ eigenval V N * ‖TauCeti.W1p.value w‖ ^ 2 := by
      have hself : schrodingerForm V hV w w = ∑ k : Fin (N + 1), eigenval V k.val * (α k) ^ 2 :=
        schrodingerForm_sum_eigen hV Finset.univ (fun k : Fin (N + 1) ↦ eigenval V k.val)
          (fun k : Fin (N + 1) ↦ eigenfuncH1 V k.val)
          (fun k _ ↦ schrodingerForm_eigenfuncH1_self hV k.val)
          (fun k _ l _ hkl ↦ schrodingerForm_eigenfuncH1_eq_zero hV (fun h ↦ hkl (Fin.ext h))) α
      rw [hself, hw_l2_sq, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (monotone_eigenval hV (Nat.le_of_lt_succ k.isLt)) (sq_nonneg _)
    let hw_fun : ℝ → ℝ := fun x ↦ ∑ k : Fin (N + 1), α k * eigenfunc V k.val x
    have hw_cd : ContDiffOn ℝ 1 hw_fun (Icc (0 : ℝ) 1) := by
      refine ContDiffOn.sum fun k _ ↦ ?_
      exact contDiffOn_const.mul ((contDiffOn_eigenfunc hV k.val).of_le (by simp))
    have hw_val_ae : (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] hw_fun := by
      filter_upwards [value_ae_eq_evalH1 w] with x hx
      rw [hx]
      simp only [hw_fun, w, map_sum, map_smul, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul, eigenfunc_apply]
    have hw_grad_ae : deriv hw_fun =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] TauCeti.W1p.gradient w :=
      TauCeti.W1p.deriv_ae_eq_gradient_of_continuousOn zero_lt_one w hw_cd.continuousOn hw_val_ae
    have hw_sub_wirt : ∀ j : Fin N,
        ∫ x in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), (TauCeti.W1p.value w x) ^ 2 ≤
          (1 / ((N : ℝ) * Real.pi)) ^ 2 *
            ∫ x in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), (TauCeti.W1p.gradient w x) ^ 2 := by
      intro j
      have hj0 : (0 : ℝ) ≤ (j : ℝ) / N := by positivity
      have hjlt : (j : ℝ) / N < ((j : ℝ) + 1) / N :=
        div_lt_div_of_pos_right (by linarith) hN_pos
      have hj1 : ((j : ℝ) + 1) / N ≤ 1 := by rw [div_le_one hN_pos]; exact_mod_cast j.isLt
      have hw_zero : ∫ x in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), hw_fun x = 0 := by
        rw [intervalIntegral.integral_finsetSum]
        · simpa only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
            intervalIntegral.integral_const_mul] using congrFun hTα j
        · intro k _
          exact (continuousOn_const.mul ((continuousOn_eigenfunc hV k.val).mono
            (Icc_subset_Icc hj0 hj1))).intervalIntegrable_of_Icc hjlt.le
      obtain ⟨uj, huj_val, _⟩ := TauCeti.W1p.exists_of_contDiffOn_Icc hjlt
        (hw_cd.mono (Icc_subset_Icc hj0 hj1))
      have hwirt := TauCeti.integral_sub_const_sq_le_wirtinger_of_integral_eq hjlt
        (hw_cd.continuousOn.mono (Icc_subset_Icc hj0 hj1)) ⟨uj, huj_val⟩ (c := 0)
        (hw_zero.trans (mul_zero _).symm)
      simp only [sub_zero] at hwirt
      have hL : ∫ x in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), hw_fun x ^ 2 =
          ∫ x in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), (TauCeti.W1p.value w x) ^ 2 := by
        rw [intervalIntegral.integral_of_le hjlt.le, intervalIntegral.integral_of_le hjlt.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hj0 hj1)
          hw_val_ae).mono fun x hx ↦ congrArg (· ^ 2) hx.symm)
      have hR : ∫ x in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), deriv hw_fun x ^ 2 =
          ∫ x in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), (TauCeti.W1p.gradient w x) ^ 2 := by
        rw [intervalIntegral.integral_of_le hjlt.le, intervalIntegral.integral_of_le hjlt.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hj0 hj1)
          hw_grad_ae).mono fun x hx ↦ congrArg (· ^ 2) hx)
      have hconst : ((((j : ℝ) + 1) / N - (j : ℝ) / N) / Real.pi) ^ 2 =
          (1 / ((N : ℝ) * Real.pi)) ^ 2 := by
        rw [show ((j : ℝ) + 1) / N - (j : ℝ) / N = 1 / N from by ring, div_div]
      rwa [hL, hR, hconst] at hwirt
    have hsum_wirt : ∫ x in (0 : ℝ)..1, (TauCeti.W1p.value w x) ^ 2 ≤
        (1 / ((N : ℝ) * Real.pi)) ^ 2 * ∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient w x) ^ 2 := by
      rw [← sum_intervalIntegral_uniform (Nat.succ_pos m)
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (integrable_value_sq w)),
        ← sum_intervalIntegral_uniform (Nat.succ_pos m)
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
            (integrable_gradient_sq w)),
        Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hw_sub_wirt j
    have hL2_eq : ∫ x in (0 : ℝ)..1, (TauCeti.W1p.value w x) ^ 2 = ‖TauCeti.W1p.value w‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← coe_unitOpenInterval, TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
    have hGrad_eq : ∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient w x) ^ 2 =
        ‖TauCeti.W1p.gradient w‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← coe_unitOpenInterval, ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
    rw [hL2_eq, hGrad_eq] at hsum_wirt
    have hgrad_lb : (N : ℝ) ^ 2 * Real.pi ^ 2 * ‖TauCeti.W1p.value w‖ ^ 2 ≤
        ‖TauCeti.W1p.gradient w‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsum_wirt (by positivity : 0 ≤ ((N : ℝ) * Real.pi) ^ 2)
      have hcancel : ((N : ℝ) * Real.pi) ^ 2 * (1 / ((N : ℝ) * Real.pi)) ^ 2 = 1 := by
        field_simp [hN_pos.ne', Real.pi_ne_zero]
      rwa [← mul_assoc, hcancel, one_mul, mul_pow] at hmul
    have hform_lb : ((N : ℝ) ^ 2 * Real.pi ^ 2 + infPot V) * ‖TauCeti.W1p.value w‖ ^ 2 ≤
        schrodingerForm V hV w w := by
      rw [schrodingerForm_self_eq]
      linarith [hgrad_lb, infPot_mul_norm_value_sq_le_pot_integral hV w]
    exact le_of_mul_le_mul_right (hform_lb.trans hupper) hw_l2_pos

/-- Summability of reciprocal eigenvalues `∑_{n=0}^∞ (1 / eigenval V n) < ∞`. -/
theorem summable_one_div_eigenval {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    Summable (fun n : ℕ ↦ 1 / eigenval V n) := by
  rw [← summable_nat_add_iff 1]
  have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) := by
    have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ 2)) := by
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    exact (((summable_nat_add_iff 1).mpr hnat).mul_left (1 / Real.pi ^ 2)).congr fun n ↦ by ring
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity [eigenval_pos hV (n + 1)]) (fun n ↦ ?_) hp
  exact one_div_le_one_div_of_le (by positivity)
    (by linarith [weyl_lower_bound hV (n + 1), hV.infPot_pos])

/-- Gradient `L²` norm bound `‖TauCeti.W1p.gradient (eigenfuncH1 V n)‖ ≤ √(eigenval V n)`. -/
theorem norm_gradient_eigenfuncH1_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ) :
    ‖TauCeti.W1p.gradient (eigenfuncH1 V n)‖ ≤ Real.sqrt (eigenval V n) := by
  have hsq : ‖TauCeti.W1p.gradient (eigenfuncH1 V n)‖ ^ 2 ≤ eigenval V n := by
    have hform := schrodingerForm_eigenfuncH1_self hV n
    rw [schrodingerForm_self_eq] at hform
    have hpot_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value (eigenfuncH1 V n) x ^ 2 :=
      integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
        mul_nonneg (hV.nonneg (Ioo_subset_Icc_self hx)) (sq_nonneg _))
    linarith
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

/-- Sobolev `H¹(0, 1)` norm bound `‖eigenfuncH1 V n‖ ≤ √(1 + eigenval V n)`. -/
theorem norm_eigenfuncH1_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (n : ℕ) :
    ‖eigenfuncH1 V n‖ ≤ Real.sqrt (1 + eigenval V n) := by
  have hsq : ‖eigenfuncH1 V n‖ ^ 2 ≤ 1 + eigenval V n := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, ← eigenfuncL2_def,
      norm_eigenfuncL2 hV n, one_pow]
    have hg := norm_gradient_eigenfuncH1_le hV n
    have hg_sq : ‖TauCeti.W1p.gradient (eigenfuncH1 V n)‖ ^ 2 ≤ eigenval V n :=
      (pow_le_pow_left₀ (norm_nonneg _) hg 2).trans_eq (Real.sq_sqrt (eigenval_pos hV n).le)
    linarith
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private lemma integral_abs_eigenfunc_le_one {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (q : ℕ) :
    ∫ y in (0 : ℝ)..1, |eigenfunc V q y| ≤ 1 := by
  have he_sq_int : IntervalIntegrable (fun y ↦ |eigenfunc V q y| ^ 2) volume 0 1 :=
    ((continuous_abs.comp_continuousOn (continuousOn_eigenfunc hV q)).pow
      2).intervalIntegrable_of_Icc zero_le_one
  have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq (g := fun y ↦ |eigenfunc V q y|)
    zero_le_one he_sq_int
  have hsq_eq : ∫ y in (0 : ℝ)..1, |eigenfunc V q y| ^ 2 = 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ y in Ioo (0 : ℝ) 1, |eigenfunc V q y| ^ 2 =
        ∫ y in Ioo (0 : ℝ) 1, TauCeti.W1p.value (eigenfuncH1 V q) y ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [value_ae_eq_evalH1 (eigenfuncH1 V q)] with y hy
      rw [hy, eigenfunc_apply, sq_abs]
    rw [hcongr, ← coe_unitOpenInterval, TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
      ← eigenfuncL2_def, norm_eigenfuncL2 hV q, one_pow]
  simpa only [sub_zero, Real.sqrt_one, mul_one, hsq_eq] using hcs

/-- Uniform supremum bound `|eigenfunc V q x| ≤ 1 + √(eigenval V q)` on `[0, 1]`. -/
theorem abs_eigenfunc_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (q : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |eigenfunc V q x| ≤ 1 + Real.sqrt (eigenval V q) := by
  have hgrad1 : IntervalIntegrable (fun s ↦ |TauCeti.W1p.gradient (eigenfuncH1 V q) s|)
      volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      ((Lp.memLp (TauCeti.W1p.gradient (eigenfuncH1 V q))).integrable one_le_two).norm
  have hgrad_l1 : ∫ s in (0 : ℝ)..1, |TauCeti.W1p.gradient (eigenfuncH1 V q) s| ≤
      Real.sqrt (eigenval V q) := by
    have hgrad_sq_int : IntervalIntegrable
        (fun s ↦ |TauCeti.W1p.gradient (eigenfuncH1 V q) s| ^ 2) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      exact (integrable_gradient_sq (eigenfuncH1 V q)).congr
        (Eventually.of_forall fun s ↦ (sq_abs _).symm)
    have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq
      (g := fun s ↦ |TauCeti.W1p.gradient (eigenfuncH1 V q) s|) zero_le_one hgrad_sq_int
    have hsq_eq : ∫ s in (0 : ℝ)..1, |TauCeti.W1p.gradient (eigenfuncH1 V q) s| ^ 2 =
        ‖TauCeti.W1p.gradient (eigenfuncH1 V q)‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← coe_unitOpenInterval, ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by simp [Real.norm_eq_abs])
    rw [sub_zero, Real.sqrt_one, one_mul, hsq_eq, Real.sqrt_sq (norm_nonneg _)] at hcs
    exact hcs.trans (norm_gradient_eigenfuncH1_le hV q)
  have hpt : ∀ y ∈ Icc (0 : ℝ) 1,
      |eigenfunc V q x| ≤ |eigenfunc V q y| + Real.sqrt (eigenval V q) := by
    intro y hy
    have hdiff : eigenfunc V q x - eigenfunc V q y =
        ∫ s in y..x, TauCeti.W1p.gradient (eigenfuncH1 V q) s := by
      rw [eigenfunc_apply, eigenfunc_apply, Set.projIcc_of_mem zero_le_one hx,
        Set.projIcc_of_mem zero_le_one hy,
        integral_gradient_eq_evalH1_sub (eigenfuncH1 V q) ⟨y, hy⟩ ⟨x, hx⟩]
    have habs_diff : |eigenfunc V q x - eigenfunc V q y| ≤
        ∫ s in (0 : ℝ)..1, |TauCeti.W1p.gradient (eigenfuncH1 V q) s| := by
      rw [hdiff, ← Real.norm_eq_abs]
      calc ‖∫ s in y..x, TauCeti.W1p.gradient (eigenfuncH1 V q) s‖
          ≤ ∫ s in Ι y x, ‖TauCeti.W1p.gradient (eigenfuncH1 V q) s‖ :=
            intervalIntegral.norm_integral_le_integral_norm_uIoc
        _ ≤ ∫ s in Ioc (0 : ℝ) 1, ‖TauCeti.W1p.gradient (eigenfuncH1 V q) s‖ :=
            setIntegral_mono_set
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hgrad1)
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall fun _ hs ↦
                Ioc_subset_Ioc (le_min hy.1 hx.1) (max_le hy.2 hx.2) hs)
        _ = ∫ s in (0 : ℝ)..1, |TauCeti.W1p.gradient (eigenfuncH1 V q) s| := by
            rw [intervalIntegral.integral_of_le zero_le_one]; simp [Real.norm_eq_abs]
    have htri : |eigenfunc V q x| ≤ |eigenfunc V q y| + |eigenfunc V q x - eigenfunc V q y| := by
      simpa only [add_sub_cancel] using
        abs_add_le (eigenfunc V q y) (eigenfunc V q x - eigenfunc V q y)
    linarith
  have he_abs_int : IntervalIntegrable (fun y ↦ |eigenfunc V q y|) volume 0 1 :=
    (continuous_abs.comp_continuousOn (continuousOn_eigenfunc hV q)).intervalIntegrable_of_Icc
      zero_le_one
  have hint_mono := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    (he_abs_int.add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add he_abs_int
    intervalIntegrable_const, intervalIntegral.integral_const] at hint_mono
  simp only [sub_zero, one_smul] at hint_mono
  linarith [integral_abs_eigenfunc_le_one hV q]

/-- Decay bound for Fourier coefficients of `H¹(0, 1)` functions:
`|fourierCoeff V q w| ≤ (potConst V / √(eigenval V q)) * ‖w‖`. -/
theorem abs_fourierCoeff_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (q : ℕ)
    (w : H1UnitInterval) :
    |fourierCoeff V q w| ≤ (potConst V / Real.sqrt (eigenval V q)) * ‖w‖ := by
  have hμ_pos : 0 < eigenval V q := eigenval_pos hV q
  have hsqrt_pos : 0 < Real.sqrt (eigenval V q) := Real.sqrt_pos.mpr hμ_pos
  have hcs := schrodingerForm_sq_le hV (eigenfuncH1 V q) w
  rw [schrodingerForm_eigenfuncH1 hV q w, ← fourierCoeff_apply,
    schrodingerForm_eigenfuncH1_self hV q] at hcs
  have hsq : (eigenval V q * fourierCoeff V q w) ^ 2 ≤
      (Real.sqrt (eigenval V q) * potConst V * ‖w‖) ^ 2 := by
    have hC_le : potConst V ≤ potConst V ^ 2 := by nlinarith [one_le_potConst V]
    have h1 := hcs.trans (mul_le_mul_of_nonneg_left (schrodingerForm_self_le hV w) hμ_pos.le)
    have h2 : eigenval V q * (potConst V * ‖w‖ ^ 2) ≤
        eigenval V q * (potConst V ^ 2 * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)) hμ_pos.le
    have hrhs : (Real.sqrt (eigenval V q) * potConst V * ‖w‖) ^ 2 =
        eigenval V q * (potConst V ^ 2 * ‖w‖ ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hμ_pos.le]; ring
    linarith
  have habs_mul : eigenval V q * |fourierCoeff V q w| ≤
      Real.sqrt (eigenval V q) * potConst V * ‖w‖ := by
    have hnn : 0 ≤ Real.sqrt (eigenval V q) * potConst V * ‖w‖ := by
      have := potConst_pos V; positivity
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hnn, abs_mul, abs_of_pos hμ_pos] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos]
  have hsq_eq : Real.sqrt (eigenval V q) * Real.sqrt (eigenval V q) = eigenval V q :=
    Real.mul_self_sqrt hμ_pos.le
  have hmul : Real.sqrt (eigenval V q) * (|fourierCoeff V q w| * Real.sqrt (eigenval V q)) ≤
      Real.sqrt (eigenval V q) * (potConst V * ‖w‖) := by
    have hL : Real.sqrt (eigenval V q) * (|fourierCoeff V q w| * Real.sqrt (eigenval V q)) =
        eigenval V q * |fourierCoeff V q w| := by
      calc Real.sqrt (eigenval V q) * (|fourierCoeff V q w| * Real.sqrt (eigenval V q))
          = (Real.sqrt (eigenval V q) * Real.sqrt (eigenval V q)) * |fourierCoeff V q w| := by ring
        _ = eigenval V q * |fourierCoeff V q w| := by rw [hsq_eq]
    have hR : Real.sqrt (eigenval V q) * (potConst V * ‖w‖) =
        Real.sqrt (eigenval V q) * potConst V * ‖w‖ := by ring
    linarith
  exact le_of_mul_le_mul_left hmul hsqrt_pos

/-- Subtracting the ground-state projection preserves the `q`-th Fourier coefficient (`q ≠ 0`). -/
theorem fourierCoeff_sub_zero_mode {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {q : ℕ}
    (hq : q ≠ 0) (v₀ : H1UnitInterval) :
    fourierCoeff V q v₀ = fourierCoeff V q (v₀ - fourierCoeff V 0 v₀ • eigenfuncH1 V 0) := by
  simp only [map_sub, map_smul, smul_eq_mul, fourierCoeff_eigenfuncH1 hV q 0, hq, ite_false,
    mul_zero, sub_zero]

/-- Centered Fourier decay bound for `q ≠ 0`. -/
theorem abs_fourierCoeff_le_centered {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {q : ℕ}
    (hq : q ≠ 0) (v₀ : H1UnitInterval) :
    |fourierCoeff V q v₀| ≤
      (potConst V / Real.sqrt (eigenval V q)) * ‖v₀ - fourierCoeff V 0 v₀ • eigenfuncH1 V 0‖ := by
  rw [fourierCoeff_sub_zero_mode hV hq v₀]
  exact abs_fourierCoeff_le hV q _

/-- Uniform first-derivative bound on `[0, 1]`:
`|derivWithin (eigenfunc V q) (Icc 0 1) x| ≤ potConst V * (1 + eigenval V q)`. -/
theorem abs_derivWithin_eigenfunc_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (q : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |derivWithin (eigenfunc V q) (Icc (0 : ℝ) 1) x| ≤ potConst V * (1 + eigenval V q) := by
  rw [derivWithin_eigenfunc_eq_integral hV q hx]
  have hcont : ContinuousOn (fun ξ ↦ (V ξ - eigenval V q) * eigenfunc V q ξ) (Icc (0 : ℝ) 1) :=
    (hV.continuousOn.sub continuousOn_const).mul (continuousOn_eigenfunc hV q)
  have h1 : |∫ ξ in (0 : ℝ)..x, (V ξ - eigenval V q) * eigenfunc V q ξ| ≤
      ∫ ξ in (0 : ℝ)..x, |(V ξ - eigenval V q) * eigenfunc V q ξ| := by
    rw [← Real.norm_eq_abs, intervalIntegral.integral_of_le hx.1,
      intervalIntegral.integral_of_le hx.1]
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun ξ ↦ (V ξ - eigenval V q) * eigenfunc V q ξ)
  have h2 : ∫ ξ in (0 : ℝ)..x, |(V ξ - eigenval V q) * eigenfunc V q ξ| ≤
      ∫ ξ in (0 : ℝ)..1, |(V ξ - eigenval V q) * eigenfunc V q ξ| := by
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set
      ((continuous_abs.comp_continuousOn hcont).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ hξ ↦ Ioc_subset_Ioc_right hx.2 hξ)
  have h3 : ∫ ξ in (0 : ℝ)..1, |(V ξ - eigenval V q) * eigenfunc V q ξ| ≤
      potConst V * (1 + eigenval V q) * ∫ ξ in (0 : ℝ)..1, |eigenfunc V q ξ| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_abs.comp_continuousOn hcont).intervalIntegrable_of_Icc zero_le_one)
      (((continuous_abs.comp_continuousOn (continuousOn_eigenfunc hV q)).intervalIntegrable_of_Icc
        zero_le_one).const_mul _) fun ξ hξ ↦ ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have htri : |V ξ - eigenval V q| ≤ V ξ + eigenval V q := by
      rw [abs_le]; constructor <;> linarith [hV.nonneg hξ, eigenval_pos hV q]
    nlinarith [hV.le_potConst hξ, one_le_potConst V, eigenval_pos hV q]
  have hCμ_nn : 0 ≤ potConst V * (1 + eigenval V q) := by
    have := potConst_pos V; have := eigenval_pos hV q; positivity
  calc |∫ ξ in (0 : ℝ)..x, (V ξ - eigenval V q) * eigenfunc V q ξ|
      ≤ potConst V * (1 + eigenval V q) * ∫ ξ in (0 : ℝ)..1, |eigenfunc V q ξ| :=
        (h1.trans h2).trans h3
    _ ≤ potConst V * (1 + eigenval V q) * 1 :=
        mul_le_mul_of_nonneg_left (integral_abs_eigenfunc_le_one hV q) hCμ_nn
    _ = potConst V * (1 + eigenval V q) := mul_one _

end SpectralEstimates

end Papers.arxiv_2110_11119
