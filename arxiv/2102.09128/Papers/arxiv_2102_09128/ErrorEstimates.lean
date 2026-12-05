module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Cheng, Jiantang Zhang, Min Zhong,
   "Extract the information from the big data with randomly distributed noise",
   arXiv:2102.09128 (v1), https://arxiv.org/abs/2102.09128v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09128.ExistenceUniqueness
public import Papers.arxiv_2102_09128.SobolevInterpolation

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deterministic A Priori Error Estimates (Lemma 3.4)

This module formalizes under standard Lean axioms the discrete-versus-integral cell-mean
approximation estimate, the Tikhonov minimizer energy bound, Lemma 3.4 (`\eqref{triangle}`,
`\eqref{estimate1}`, and repaired `\eqref{estimate2}`), a disproof of a global first-derivative
bound across all of `H^k(0, 1)`, and a concrete counterexample showing the literal fine-mesh
factor `h = 1 / (M * N)` in `\eqref{estimate2}` fails when `N > 1`:

1. **Discrete-to-integral cell average approximation (`\eqref{add}`)**: for `y ∈ H^k(0, 1)`
   (`1 ≤ k`), the difference between the discrete group average `Y_i` of `y` at the fine nodes
   and the continuous cell mean `M_i(y)` satisfies
   `|Y_i - M_i(y)| ≤ (√h_M / N) ‖y'‖_{L^2(0, 1)}` (`abs_groupExactMean_sub_cellAvgWkp_le`) and
   `(1 / M) ∑ i, (Y_i - M_i(y))^2 ≤ (h_M^2 / N^2) ‖y'‖_{L^2(0, 1)}^2`
   (`mean_sq_groupExactMean_sub_cellAvgWkp_le`).
2. **Tikhonov minimizer energy bound (`\eqref{minimality}`)**:
   `α ‖f_*^{(k)}‖_{L^2(0, 1)}^2 ≤ Φ(f_*) ≤ 2 Δ_M^2 + 2 Q^2 h_M^2 / N^2 + α ‖y^{(k)}‖_{L^2(0, 1)}^2`
   (`tikhonovFunctional_minimizer_le_noise`, `mul_norm_deriv_k_sq_le_noise`).
3. **Lemma 3.4 (`\eqref{estimate1}` and repaired `\eqref{estimate2}`)**: for `e = f_* - y`,
   `‖e^{(k)}‖_{L^2(0, 1)} ≤ √(2 Δ_M^2 / α + 2 Q^2 h_M^2 / (α N^2)) + 2 ‖y^{(k)}‖_{L^2(0, 1)}`
   (`norm_error_deriv_k_le`) and
   `‖e‖_{L^2} ≤ h_M ‖e'‖_{L^2} + √(8 Δ_M^2 + 8 Q^2 h_M^2 / N^2 + 2 α ‖y^{(k)}‖_{L^2}^2)`
   (`norm_error_value_le_coarseMesh`).
4. **Source discrepancy counterexamples**:
   - `not_exists_uniform_firstDeriv_bound_wkp`: `H^k(0, 1)` has no uniform `L^2` first-derivative
     bound `Q` valid for all `f ∈ H^k(0, 1)`.
   - `counterexample_literal_estimate2`: at `k = 2, M = 3, N = 1000000, α = 10^{-12}`,
     `y(x) = d/dx [x^2 (1 - x)^2 (3x - 1)(3x - 2)]` with zero noise violates literal
     `\eqref{estimate2}` when `h_M` is replaced by `h = 1 / (M N)`.

## Main declarations

* `Papers.«arxiv-2102.09128».abs_groupExactMean_sub_cellAvgWkp_le`,
  `Papers.«arxiv-2102.09128».mean_sq_groupExactMean_sub_cellAvgWkp_le`,
  `Papers.«arxiv-2102.09128».tikhonovFunctional_minimizer_le_noise`,
  `Papers.«arxiv-2102.09128».mul_norm_deriv_k_sq_le_noise`
* `Papers.«arxiv-2102.09128».norm_error_deriv_k_le`,
  `Papers.«arxiv-2102.09128».norm_error_value_le_coarseMesh`
* `Papers.«arxiv-2102.09128».not_exists_uniform_firstDeriv_bound_wkp`,
  `Papers.«arxiv-2102.09128».counterexample_literal_estimate2`

## Source correspondence

* `stochastic_submit.tex` (`arXiv:2102.09128v1`):
  * Section 3, Lemma 3.4 (`\label{triangle}`, `\eqref{estimate1}`–`\eqref{minimality}`, lines
    375–443): `abs_groupExactMean_sub_cellAvgWkp_le`, `mean_sq_groupExactMean_sub_cellAvgWkp_le`,
    `tikhonovFunctional_minimizer_le_noise`, `mul_norm_deriv_k_sq_le_noise`,
    `norm_error_deriv_k_le`, `norm_error_value_le_coarseMesh`.

## Formalization notes

* In `arXiv:2102.09128v1`, Lemma 3.4 (line 388) describes `Q` as an upper bound on
  `‖f'‖_{L^2(0, 1)}` for *all* `f ∈ H^k(0, 1)` (`not_exists_uniform_firstDeriv_bound_wkp` shows
  no such global constant exists; `Q` bounds `‖y'‖_{L^2(0, 1)}` for the target function `y`), and
  `\eqref{estimate2}` (line 386) writes the fine mesh `h = 1 / (M N)` in place of the coarse mesh
  `h_M = 1 / M` (`counterexample_literal_estimate2` disproves the literal fine-mesh constant).
-/

public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2102_09128

private lemma integrableOn_sq_of_lp2
    (f : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    IntegrableOn (fun x ↦ (f x) ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
  simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using (Lp.memLp f).norm.integrable_sq

private lemma sq_integral_Ioo_le_length_mul_integral_sq {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioo a b) volume)
    (hg2 : IntegrableOn (fun x ↦ g x ^ 2) (Set.Ioo a b) volume) :
    (∫ x in Set.Ioo a b, g x) ^ 2 ≤ (b - a) * ∫ x in Set.Ioo a b, g x ^ 2 := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hmeas : volume.real (Set.Ioo a b) = b - a := Real.volume_real_Ioo_of_le hab.le
  let m : ℝ := (∫ x in Set.Ioo a b, g x) / (b - a)
  have hconst : IntegrableOn (fun _ : ℝ ↦ m ^ 2) (Set.Ioo a b) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hnn : 0 ≤ ∫ x in Set.Ioo a b, (g x - m) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ x in Set.Ioo a b, (g x - m) ^ 2 =
      ∫ x in Set.Ioo a b, (g x ^ 2 - 2 * m * g x + m ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  have hsub : ∫ x in Set.Ioo a b, ((fun t ↦ g t ^ 2) x - (fun t ↦ 2 * m * g t) x) =
      (∫ x in Set.Ioo a b, g x ^ 2) - 2 * m * ∫ x in Set.Ioo a b, g x := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_sub hg2 (hg.const_mul (2 * m))
  have hsplit : ∫ x in Set.Ioo a b, (g x ^ 2 - 2 * m * g x + m ^ 2) =
      (∫ x in Set.Ioo a b, g x ^ 2) - 2 * m * (∫ x in Set.Ioo a b, g x) + (b - a) * m ^ 2 := by
    have hadd := MeasureTheory.integral_add (hg2.sub (hg.const_mul (2 * m))) hconst
    change ∫ x in Set.Ioo a b, (g x ^ 2 - 2 * m * g x + m ^ 2) =
      (∫ x in Set.Ioo a b, ((fun t ↦ g t ^ 2) x - (fun t ↦ 2 * m * g t) x)) +
        ∫ _ in Set.Ioo a b, m ^ 2 at hadd
    rw [hadd, hsub, setIntegral_const, smul_eq_mul, hmeas]
  rw [hexp, hsplit] at hnn
  have hclear : (b - a) *
      ((∫ x in Set.Ioo a b, g x ^ 2) - 2 * m * (∫ x in Set.Ioo a b, g x) + (b - a) * m ^ 2) =
      (b - a) * (∫ x in Set.Ioo a b, g x ^ 2) - (∫ x in Set.Ioo a b, g x) ^ 2 := by
    dsimp only [m]; field_simp [hlen.ne']; ring
  have hprod_nn : 0 ≤ (b - a) *
      ((∫ x in Set.Ioo a b, g x ^ 2) - 2 * m * (∫ x in Set.Ioo a b, g x) + (b - a) * m ^ 2) :=
    mul_nonneg hlen.le hnn
  linarith

private lemma abs_contRep1DL_sub_le_integral_abs_deriv {k : ℕ} (hk : 1 ≤ k)
    (y : TauCeti.Wkp volume unitIntervalOpen 2 k) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    |contRep1DL 0 k hk y ⟨a, ha⟩ - contRep1DL 0 k hk y ⟨b, hb⟩| ≤
      ∫ τ in Set.Ioo a b, |weakDerivLpL 1 k hk y τ| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  let w : TauCeti.W1p volume unitIntervalOpen 2 := TauCeti.Wkp.firstOrder m y
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub
    (zero_lt_one : (0 : ℝ) < 1) w ⟨a, ha⟩ ⟨b, hb⟩
  have hca : contRep1DL 0 (m + 1) hk y ⟨a, ha⟩ =
      TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) w ⟨a, ha⟩ :=
    DFunLike.congr_fun (contRep1DL_zero_succ m y hk) ⟨a, ha⟩
  have hcb : contRep1DL 0 (m + 1) hk y ⟨b, hb⟩ =
      TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) w ⟨b, hb⟩ :=
    DFunLike.congr_fun (contRep1DL_zero_succ m y hk) ⟨b, hb⟩
  have hgrad : TauCeti.W1p.gradient w = weakDerivLpL 1 (m + 1) hk y :=
    (weakDerivLpL_one_succ m y hk).symm
  rw [hca, hcb, ← neg_sub, abs_neg, ← hftc, hgrad, ← Real.norm_eq_abs]
  have hnorm := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := weakDerivLpL 1 (m + 1) hk y) hab
  have hab_sub : (⟨a, ha⟩ : Set.Icc (0 : ℝ) 1).val = a := rfl
  have hbb_sub : (⟨b, hb⟩ : Set.Icc (0 : ℝ) 1).val = b := rfl
  rw [hab_sub, hbb_sub]
  simpa only [Real.norm_eq_abs, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo] using hnorm

/-- Pointwise cellwise discrepancy between the exact discrete group mean `Y_i` of `y ∈ H^k(0, 1)`
and its continuous cell mean `M_i(y)`:
`|Y_i - M_i(y)| ≤ (√h_M / N) ‖y'‖_{L^2(0, 1)}`. -/
theorem abs_groupExactMean_sub_cellAvgWkp_le {M N k : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hk : 1 ≤ k)
    (y : TauCeti.Wkp volume unitIntervalOpen 2 k) (i : Fin M) :
    |groupExactMean M N
        (fun x ↦ contRep1DL 0 k hk y (Set.projIcc (0 : ℝ) 1 zero_le_one x)) i -
      cellAvgWkp M k i y| ≤
      (√(coarseMesh M) / (N : ℝ)) * ‖weakDerivLpL 1 k hk y‖ := by
  let yCont : ℝ → ℝ := fun x ↦ contRep1DL 0 k hk y (Set.projIcc (0 : ℝ) 1 zero_le_one x)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hhM : 0 < coarseMesh M := coarseMesh_pos hM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hLpos : 0 < M * N := Nat.mul_pos hM hN
  have hcont_y : Continuous yCont := (contRep1DL 0 k hk y).continuous.comp continuous_projIcc
  have hcell_eq : cellAvgWkp M k i y =
      (1 / coarseMesh M) * ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1), yCont x :=
    cellAvgWkp_eq_integral_contRep1DL M k hk i y
  have hsplit_int : ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1), yCont x =
      ∑ r : Fin N,
        ∫ x in fineGrid (M * N) (i.val * N + r.val)..fineGrid (M * N) (i.val * N + r.val + 1),
          yCont x :=
    integral_coarseGrid_eq_sum_fineGrid M hN i (hcont_y.intervalIntegrable _ _)
  have hdiff_eq : groupExactMean M N yCont i - cellAvgWkp M k i y =
      (1 / coarseMesh M) *
        ∑ r : Fin N,
          ∫ x in fineGrid (M * N) (i.val * N + r.val)..fineGrid (M * N) (i.val * N + r.val + 1),
            (yCont (fineSamplePoint M N (groupSampleIdx M N i r)) - yCont x) := by
    rw [hcell_eq, hsplit_int, groupExactMean_def, groupSampleMean_def, Finset.mul_sum]
    have hterm : ∀ r : Fin N,
        yCont (fineSamplePoint M N (groupSampleIdx M N i r)) / (N : ℝ) -
          (1 / coarseMesh M) *
            ∫ x in fineGrid (M * N) (i.val * N + r.val)..fineGrid (M * N) (i.val * N + r.val + 1),
              yCont x =
        (1 / coarseMesh M) *
          ∫ x in fineGrid (M * N) (i.val * N + r.val)..fineGrid (M * N) (i.val * N + r.val + 1),
            (yCont (fineSamplePoint M N (groupSampleIdx M N i r)) - yCont x) := fun r ↦ by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const)
          (hcont_y.intervalIntegrable _ _), intervalIntegral.integral_const,
        fineGrid_group_sub_eq, smul_eq_mul]
      field_simp [hhM.ne', hNpos.ne']
    rw [Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact hterm r
  have hsub_bound : ∀ r : Fin N,
      |∫ x in fineGrid (M * N) (i.val * N + r.val)..fineGrid (M * N) (i.val * N + r.val + 1),
          (yCont (fineSamplePoint M N (groupSampleIdx M N i r)) - yCont x)| ≤
        (coarseMesh M / (N : ℝ)) *
          ∫ τ in Set.Ioo (fineGrid (M * N) (i.val * N + r.val))
            (fineGrid (M * N) (i.val * N + r.val + 1)), |weakDerivLpL 1 k hk y τ| := by
    intro r
    let a := fineGrid (M * N) (i.val * N + r.val)
    let b := fineGrid (M * N) (i.val * N + r.val + 1)
    have hab : a ≤ b := fineGrid_mono (M * N) (Nat.le_succ _)
    have hba : b - a = coarseMesh M / (N : ℝ) := fineGrid_group_sub_eq M N i r
    have hpt_b : fineSamplePoint M N (groupSampleIdx M N i r) = b :=
      fineSamplePoint_groupSampleIdx_eq M N i r
    have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← hpt_b]; exact fineSamplePoint_mem_Icc M N (groupSampleIdx M N i r)
    have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(coarseGrid_mem_Icc i.isLt.le).1.trans (coarseGrid_le_fineGrid_group M N i r),
        hab.trans hb_mem.2⟩
    let C := ∫ τ in Set.Ioo a b, |weakDerivLpL 1 k hk y τ|
    rw [← Real.norm_eq_abs, hpt_b]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
      (a := a) (b := b) (f := fun x ↦ yCont b - yCont x) fun x hx ↦ by
      rw [Set.uIoc_of_le hab] at hx
      have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨ha_mem.1.trans hx.1.le, hx.2.trans hb_mem.2⟩
      rw [Real.norm_eq_abs, abs_sub_comm]
      dsimp only [yCont]
      rw [Set.projIcc_of_mem zero_le_one hx_mem, Set.projIcc_of_mem zero_le_one hb_mem]
      refine (abs_contRep1DL_sub_le_integral_abs_deriv hk y hx_mem hb_mem hx.2).trans ?_
      exact setIntegral_mono_set
        (((integrableOn_Ioo_of_lp2 (weakDerivLpL 1 k hk y)).mono_set
          (Set.Ioo_subset_Ioo ha_mem.1 hb_mem.2)).norm)
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Set.Ioo_subset_Ioo hx.1.le le_rfl).eventuallySubset
    rw [hba, abs_of_pos (div_pos hhM hNpos), mul_comm] at h1
    exact h1
  have hsum_deriv : ∑ r : Fin N,
      ∫ τ in Set.Ioo (fineGrid (M * N) (i.val * N + r.val))
        (fineGrid (M * N) (i.val * N + r.val + 1)), |weakDerivLpL 1 k hk y τ| ≤
      ∫ τ in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
        |weakDerivLpL 1 k hk y τ| := by
    have hint_y' : IntegrableOn (fun τ ↦ |weakDerivLpL 1 k hk y τ|) (Set.Ioo (0 : ℝ) 1) volume :=
      (integrableOn_Ioo_of_lp2 (weakDerivLpL 1 k hk y)).norm
    have hint_cell : IntervalIntegrable (fun τ ↦ |weakDerivLpL 1 k hk y τ|) volume
        (coarseGrid M i.val) (coarseGrid M (i.val + 1)) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (coarseGrid_lt_succ hM i.val).le]
      exact hint_y'.mono_set (Ioo_coarseGrid_subset M i)
    have hpart := integral_coarseGrid_eq_sum_fineGrid M hN i hint_cell
    rw [intervalIntegral.integral_of_le (coarseGrid_lt_succ hM i.val).le,
      integral_Ioc_eq_integral_Ioo] at hpart
    rw [hpart]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [intervalIntegral.integral_of_le (fineGrid_mono (M * N) (Nat.le_succ _)),
      integral_Ioc_eq_integral_Ioo]
  have hcell_le : |groupExactMean M N yCont i - cellAvgWkp M k i y| ≤
      (1 / (N : ℝ)) *
        ∫ τ in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
          |weakDerivLpL 1 k hk y τ| := by
    rw [hdiff_eq, abs_mul, abs_of_pos (one_div_pos.mpr hhM)]
    calc (1 / coarseMesh M) *
          |∑ r : Fin N,
            ∫ x in fineGrid (M * N) (i.val * N + r.val)..
              fineGrid (M * N) (i.val * N + r.val + 1),
              (yCont (fineSamplePoint M N (groupSampleIdx M N i r)) - yCont x)|
        ≤ (1 / coarseMesh M) *
            ∑ r : Fin N,
              |∫ x in fineGrid (M * N) (i.val * N + r.val)..
                fineGrid (M * N) (i.val * N + r.val + 1),
                (yCont (fineSamplePoint M N (groupSampleIdx M N i r)) - yCont x)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_nonneg.mpr hhM.le)
      _ ≤ (1 / coarseMesh M) *
            ∑ r : Fin N,
              ((coarseMesh M / (N : ℝ)) *
                ∫ τ in Set.Ioo (fineGrid (M * N) (i.val * N + r.val))
                  (fineGrid (M * N) (i.val * N + r.val + 1)), |weakDerivLpL 1 k hk y τ|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hsub_bound r)
            (one_div_nonneg.mpr hhM.le)
      _ = (1 / (N : ℝ)) *
            ∑ r : Fin N,
              ∫ τ in Set.Ioo (fineGrid (M * N) (i.val * N + r.val))
                (fineGrid (M * N) (i.val * N + r.val + 1)), |weakDerivLpL 1 k hk y τ| := by
          rw [← Finset.mul_sum]; field_simp [hhM.ne', hNpos.ne']
      _ ≤ (1 / (N : ℝ)) *
            ∫ τ in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
              |weakDerivLpL 1 k hk y τ| :=
          mul_le_mul_of_nonneg_left hsum_deriv (one_div_nonneg.mpr hNpos.le)
  have hint_sq : (∫ τ in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
      |weakDerivLpL 1 k hk y τ|) ^ 2 ≤
      coarseMesh M * ‖weakDerivLpL 1 k hk y‖ ^ 2 := by
    have hsub := Ioo_coarseGrid_subset M i
    have hint1 : IntegrableOn (fun τ ↦ |weakDerivLpL 1 k hk y τ|)
        (Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1))) volume :=
      ((integrableOn_Ioo_of_lp2 (weakDerivLpL 1 k hk y)).mono_set hsub).norm
    have hint2 : IntegrableOn (fun τ ↦ |weakDerivLpL 1 k hk y τ| ^ 2)
        (Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1))) volume := by
      simpa only [sq_abs] using
        (integrableOn_sq_of_lp2 (weakDerivLpL 1 k hk y)).mono_set hsub
    have hcs := sq_integral_Ioo_le_length_mul_integral_sq (coarseGrid_lt_succ hM i.val) hint1 hint2
    rw [coarseGrid_succ_sub] at hcs
    have hmono : ∫ τ in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
        |weakDerivLpL 1 k hk y τ| ^ 2 ≤ ‖weakDerivLpL 1 k hk y‖ ^ 2 := by
      rw [l2_norm_sq_eq_setIntegral]
      simp_rw [sq_abs]
      exact setIntegral_mono_set (integrableOn_sq_of_lp2 _)
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset
    exact hcs.trans (mul_le_mul_of_nonneg_left hmono hhM.le)
  have hsq : |groupExactMean M N yCont i - cellAvgWkp M k i y| ^ 2 ≤
      ((√(coarseMesh M) / (N : ℝ)) * ‖weakDerivLpL 1 k hk y‖) ^ 2 := by
    calc |groupExactMean M N yCont i - cellAvgWkp M k i y| ^ 2
        ≤ ((1 / (N : ℝ)) *
            ∫ τ in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
              |weakDerivLpL 1 k hk y τ|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcell_le 2
      _ = (1 / (N : ℝ) ^ 2) *
            (∫ τ in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
              |weakDerivLpL 1 k hk y τ|) ^ 2 := by ring
      _ ≤ (1 / (N : ℝ) ^ 2) * (coarseMesh M * ‖weakDerivLpL 1 k hk y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hint_sq (by positivity)
      _ = ((√(coarseMesh M) / (N : ℝ)) * ‖weakDerivLpL 1 k hk y‖) ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt hhM.le]; ring
  have hle := sq_le_sq.mp hsq
  have hrhs_nn : 0 ≤ (√(coarseMesh M) / (N : ℝ)) * ‖weakDerivLpL 1 k hk y‖ :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hNpos.le) (norm_nonneg _)
  rw [abs_abs, abs_of_nonneg hrhs_nn] at hle
  exact hle

/-- Mean-square cell discretization estimate `\eqref{add}`:
`(1 / M) ∑ i, (Y_i - M_i(y))^2 ≤ (h_M^2 / N^2) ‖y'‖_{L^2(0, 1)}^2 ≤ Q^2 h_M^2 / N^2`
whenever `‖y'‖_{L^2(0, 1)} ≤ Q`. -/
theorem mean_sq_groupExactMean_sub_cellAvgWkp_le {M N k : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hk : 1 ≤ k)
    (y : TauCeti.Wkp volume unitIntervalOpen 2 k) {Q : ℝ}
    (hQ : ‖weakDerivLpL 1 k hk y‖ ≤ Q) :
    (1 / (M : ℝ)) *
        ∑ i : Fin M,
          (groupExactMean M N
              (fun x ↦ contRep1DL 0 k hk y (Set.projIcc (0 : ℝ) 1 zero_le_one x)) i -
            cellAvgWkp M k i y) ^ 2 ≤
      Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 := by
  have hhM : 0 < coarseMesh M := coarseMesh_pos hM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let yCont : ℝ → ℝ := fun x ↦ contRep1DL 0 k hk y (Set.projIcc (0 : ℝ) 1 zero_le_one x)
  have hcont_y : Continuous yCont := (contRep1DL 0 k hk y).continuous.comp continuous_projIcc
  have hcell_sq : ∀ i : Fin M,
      (groupExactMean M N yCont i - cellAvgWkp M k i y) ^ 2 ≤
        (coarseMesh M / (N : ℝ) ^ 2) *
          ∫ τ in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
            (weakDerivLpL 1 k hk y τ) ^ 2 := fun i ↦ by
    have hcell_eq : cellAvgWkp M k i y =
        (1 / coarseMesh M) * ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1), yCont x :=
      cellAvgWkp_eq_integral_contRep1DL M k hk i y
    have hsplit_int : ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1), yCont x =
        ∑ r : Fin N,
          ∫ x in fineGrid (M * N) (i.val * N + r.val)..fineGrid (M * N) (i.val * N + r.val + 1),
            yCont x :=
      integral_coarseGrid_eq_sum_fineGrid M hN i (hcont_y.intervalIntegrable _ _)
    have hdiff_eq : groupExactMean M N yCont i - cellAvgWkp M k i y =
        (1 / coarseMesh M) *
          ∑ r : Fin N,
            ∫ x in fineGrid (M * N) (i.val * N + r.val)..fineGrid (M * N) (i.val * N + r.val + 1),
              (yCont (fineSamplePoint M N (groupSampleIdx M N i r)) - yCont x) := by
      rw [hcell_eq, hsplit_int, groupExactMean_def, groupSampleMean_def,
        Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [intervalIntegral.integral_sub intervalIntegrable_const
          (hcont_y.intervalIntegrable _ _), intervalIntegral.integral_const,
        fineGrid_group_sub_eq, smul_eq_mul]
      field_simp [hhM.ne', hNpos.ne']
    have hsub_bound : ∀ r : Fin N,
        |∫ x in fineGrid (M * N) (i.val * N + r.val)..fineGrid (M * N) (i.val * N + r.val + 1),
            (yCont (fineSamplePoint M N (groupSampleIdx M N i r)) - yCont x)| ≤
          (coarseMesh M / (N : ℝ)) *
            ∫ τ in Set.Ioo (fineGrid (M * N) (i.val * N + r.val))
              (fineGrid (M * N) (i.val * N + r.val + 1)), |weakDerivLpL 1 k hk y τ| := fun r ↦ by
      let a := fineGrid (M * N) (i.val * N + r.val)
      let b := fineGrid (M * N) (i.val * N + r.val + 1)
      have hab : a ≤ b := fineGrid_mono (M * N) (Nat.le_succ _)
      have hba : b - a = coarseMesh M / (N : ℝ) := fineGrid_group_sub_eq M N i r
      have hpt_b : fineSamplePoint M N (groupSampleIdx M N i r) = b :=
        fineSamplePoint_groupSampleIdx_eq M N i r
      have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := by
        rw [← hpt_b]; exact fineSamplePoint_mem_Icc M N (groupSampleIdx M N i r)
      have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(coarseGrid_mem_Icc i.isLt.le).1.trans (coarseGrid_le_fineGrid_group M N i r),
          hab.trans hb_mem.2⟩
      let C := ∫ τ in Set.Ioo a b, |weakDerivLpL 1 k hk y τ|
      rw [← Real.norm_eq_abs, hpt_b]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
        (a := a) (b := b) (f := fun x ↦ yCont b - yCont x) fun x hx ↦ by
        rw [Set.uIoc_of_le hab] at hx
        have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨ha_mem.1.trans hx.1.le, hx.2.trans hb_mem.2⟩
        rw [Real.norm_eq_abs, abs_sub_comm]
        dsimp only [yCont]
        rw [Set.projIcc_of_mem zero_le_one hx_mem, Set.projIcc_of_mem zero_le_one hb_mem]
        refine (abs_contRep1DL_sub_le_integral_abs_deriv hk y hx_mem hb_mem hx.2).trans ?_
        exact setIntegral_mono_set
          (((integrableOn_Ioo_of_lp2 (weakDerivLpL 1 k hk y)).mono_set
            (Set.Ioo_subset_Ioo ha_mem.1 hb_mem.2)).norm)
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Set.Ioo_subset_Ioo hx.1.le le_rfl).eventuallySubset
      rw [hba, abs_of_pos (div_pos hhM hNpos), mul_comm] at h1
      exact h1
    have hsum_deriv : ∑ r : Fin N,
        ∫ τ in Set.Ioo (fineGrid (M * N) (i.val * N + r.val))
          (fineGrid (M * N) (i.val * N + r.val + 1)), |weakDerivLpL 1 k hk y τ| =
        ∫ τ in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
          |weakDerivLpL 1 k hk y τ| := by
      have hint_cell : IntervalIntegrable (fun τ ↦ |weakDerivLpL 1 k hk y τ|) volume
          (coarseGrid M i.val) (coarseGrid M (i.val + 1)) := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (coarseGrid_lt_succ hM i.val).le]
        exact ((integrableOn_Ioo_of_lp2 (weakDerivLpL 1 k hk y)).mono_set
          (Ioo_coarseGrid_subset M i)).norm
      have hpart := (integral_coarseGrid_eq_sum_fineGrid M hN i hint_cell).symm
      rw [intervalIntegral.integral_of_le (coarseGrid_lt_succ hM i.val).le,
        integral_Ioc_eq_integral_Ioo] at hpart
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hpart
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (fineGrid_mono (M * N) (Nat.le_succ _))]
    have hcell_le : |groupExactMean M N yCont i - cellAvgWkp M k i y| ≤
        (1 / (N : ℝ)) *
          ∫ τ in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
            |weakDerivLpL 1 k hk y τ| := by
      rw [hdiff_eq, abs_mul, abs_of_pos (one_div_pos.mpr hhM)]
      calc (1 / coarseMesh M) *
            |∑ r : Fin N,
              ∫ x in fineGrid (M * N) (i.val * N + r.val)..
                fineGrid (M * N) (i.val * N + r.val + 1),
                (yCont (fineSamplePoint M N (groupSampleIdx M N i r)) - yCont x)|
          ≤ (1 / coarseMesh M) *
              ∑ r : Fin N,
                ((coarseMesh M / (N : ℝ)) *
                  ∫ τ in Set.Ioo (fineGrid (M * N) (i.val * N + r.val))
                    (fineGrid (M * N) (i.val * N + r.val + 1)), |weakDerivLpL 1 k hk y τ|) :=
            mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ hsub_bound r))
              (one_div_nonneg.mpr hhM.le)
        _ = (1 / (N : ℝ)) *
              ∫ τ in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
                |weakDerivLpL 1 k hk y τ| := by
            rw [← Finset.mul_sum, hsum_deriv]; field_simp [hhM.ne', hNpos.ne']
    have hsub := Ioo_coarseGrid_subset M i
    have hint1 : IntegrableOn (fun τ ↦ |weakDerivLpL 1 k hk y τ|)
        (Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1))) volume :=
      ((integrableOn_Ioo_of_lp2 (weakDerivLpL 1 k hk y)).mono_set hsub).norm
    have hint2 : IntegrableOn (fun τ ↦ |weakDerivLpL 1 k hk y τ| ^ 2)
        (Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1))) volume := by
      simpa only [sq_abs] using
        (integrableOn_sq_of_lp2 (weakDerivLpL 1 k hk y)).mono_set hsub
    have hcs := sq_integral_Ioo_le_length_mul_integral_sq (coarseGrid_lt_succ hM i.val) hint1 hint2
    rw [coarseGrid_succ_sub] at hcs
    simp_rw [sq_abs] at hcs
    calc (groupExactMean M N yCont i - cellAvgWkp M k i y) ^ 2
        = |groupExactMean M N yCont i - cellAvgWkp M k i y| ^ 2 := (sq_abs _).symm
      _ ≤ ((1 / (N : ℝ)) *
            ∫ τ in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
              |weakDerivLpL 1 k hk y τ|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcell_le 2
      _ = (1 / (N : ℝ) ^ 2) *
            (∫ τ in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
              |weakDerivLpL 1 k hk y τ|) ^ 2 := by ring
      _ ≤ (1 / (N : ℝ) ^ 2) *
            (coarseMesh M * ∫ τ in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
              (weakDerivLpL 1 k hk y τ) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (coarseMesh M / (N : ℝ) ^ 2) *
            ∫ τ in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
              (weakDerivLpL 1 k hk y τ) ^ 2 := by ring
  have hsum_cells : ∑ i : Fin M,
      ∫ τ in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
        (weakDerivLpL 1 k hk y τ) ^ 2 = ‖weakDerivLpL 1 k hk y‖ ^ 2 := by
    rw [l2_norm_sq_eq_setIntegral,
      setIntegral_Ioo_eq_sum_coarseGrid hM (integrableOn_sq_of_lp2 (weakDerivLpL 1 k hk y))]
  have hQsq : ‖weakDerivLpL 1 k hk y‖ ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hQ 2
  calc (1 / (M : ℝ)) * ∑ i : Fin M, (groupExactMean M N yCont i - cellAvgWkp M k i y) ^ 2
      ≤ (1 / (M : ℝ)) * ∑ i : Fin M, ((coarseMesh M / (N : ℝ) ^ 2) *
          ∫ τ in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)),
            (weakDerivLpL 1 k hk y τ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcell_sq i) (by positivity)
    _ = (1 / (M : ℝ)) * ((coarseMesh M / (N : ℝ) ^ 2) * ‖weakDerivLpL 1 k hk y‖ ^ 2) := by
        rw [← Finset.mul_sum, hsum_cells]
    _ = (coarseMesh M ^ 2 / (N : ℝ) ^ 2) * ‖weakDerivLpL 1 k hk y‖ ^ 2 := by
        rw [coarseMesh_def]; field_simp [hMpos.ne', hNpos.ne']
    _ ≤ (coarseMesh M ^ 2 / (N : ℝ) ^ 2) * Q ^ 2 :=
        mul_le_mul_of_nonneg_left hQsq (by positivity)
    _ = Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 := by ring

/-- Tikhonov functional energy bound `\eqref{minimality}` at the unique minimizer `f_*`:
`Φ(f_*) ≤ 2 Δ_M^2 + 2 Q^2 h_M^2 / N^2 + α ‖y^{(k)}‖_{L^2(0, 1)}^2`. -/
theorem tikhonovFunctional_minimizer_le_noise {M N k : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hMk : k < M) {α : ℝ} (hα : 0 < α) (y : TauCeti.Wkp volume unitIntervalOpen 2 k)
    (yTilde : Fin M → ℝ) {Q : ℝ} (hQ : ‖weakDerivLpL 1 k hk y‖ ≤ Q) :
    let yCont : ℝ → ℝ := fun x ↦ contRep1DL 0 k hk y (Set.projIcc (0 : ℝ) 1 zero_le_one x)
    let Y : Fin M → ℝ := fun i ↦ groupExactMean M N yCont i
    let fStar := tikhonovMinimizer hM hk hMk hα (endpointVal0 k hk y) (endpointVal1 k hk y) yTilde
    tikhonovFunctional M k α yTilde fStar ≤
      2 * noiseGroupStatSq M yTilde Y + 2 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 +
        α * ‖weakDerivLpL k k le_rfl y‖ ^ 2 := by
  intro yCont Y fStar
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hmin := tikhonovMinimizer_le hM hk hMk hα (endpointVal0 k hk y) (endpointVal1 k hk y) yTilde
    (self_mem_admissibleForTarget k hk y)
  have hsplit : ∀ i : Fin M,
      (yTilde i - cellAvgLp M i (TauCeti.Wkp.value k y)) ^ 2 ≤
        2 * ((yTilde i - Y i) ^ 2 + (Y i - cellAvgWkp M k i y) ^ 2) := fun i ↦ by
    rw [cellAvgWkp_def]
    nlinarith [sq_nonneg ((yTilde i - Y i) - (Y i - cellAvgLp M i (TauCeti.Wkp.value k y)))]
  have hsum_le : (1 / (M : ℝ)) *
      ∑ i : Fin M, (yTilde i - cellAvgLp M i (TauCeti.Wkp.value k y)) ^ 2 ≤
      2 * noiseGroupStatSq M yTilde Y + 2 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 := by
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsplit i
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
    have hdisc := mean_sq_groupExactMean_sub_cellAvgWkp_le hM hN hk y hQ
    rw [noiseGroupStatSq_def]
    calc (1 / (M : ℝ)) * ∑ i : Fin M, (yTilde i - cellAvgLp M i (TauCeti.Wkp.value k y)) ^ 2
        ≤ (1 / (M : ℝ)) * (2 * ((∑ i : Fin M, (yTilde i - Y i) ^ 2) +
            ∑ i : Fin M, (Y i - cellAvgWkp M k i y) ^ 2)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 2 * ((∑ i : Fin M, (yTilde i - Y i) ^ 2) / (M : ℝ)) +
            2 * ((1 / (M : ℝ)) * ∑ i : Fin M, (Y i - cellAvgWkp M k i y) ^ 2) := by
          field_simp [hMpos.ne']
      _ ≤ 2 * ((∑ i : Fin M, (yTilde i - Y i) ^ 2) / (M : ℝ)) +
            2 * (Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2) := by linarith
      _ = _ := by ring
  calc tikhonovFunctional M k α yTilde fStar
      ≤ tikhonovFunctional M k α yTilde y := hmin
    _ = (1 / (M : ℝ)) * ∑ i : Fin M, (yTilde i - cellAvgLp M i (TauCeti.Wkp.value k y)) ^ 2 +
          α * ‖weakDerivLpL k k le_rfl y‖ ^ 2 := tikhonovFunctional_def _ _ _ _ _
    _ ≤ 2 * noiseGroupStatSq M yTilde Y + 2 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 +
          α * ‖weakDerivLpL k k le_rfl y‖ ^ 2 := by linarith

/-- Penalty bound `\eqref{minimality}` for the `k`-th derivative of the minimizer `f_*`:
`α ‖f_*^{(k)}‖_{L^2(0, 1)}^2 ≤ 2 Δ_M^2 + 2 Q^2 h_M^2 / N^2 + α ‖y^{(k)}‖_{L^2(0, 1)}^2`. -/
theorem mul_norm_deriv_k_sq_le_noise {M N k : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hMk : k < M) {α : ℝ} (hα : 0 < α) (y : TauCeti.Wkp volume unitIntervalOpen 2 k)
    (yTilde : Fin M → ℝ) {Q : ℝ} (hQ : ‖weakDerivLpL 1 k hk y‖ ≤ Q) :
    let yCont : ℝ → ℝ := fun x ↦ contRep1DL 0 k hk y (Set.projIcc (0 : ℝ) 1 zero_le_one x)
    let Y : Fin M → ℝ := fun i ↦ groupExactMean M N yCont i
    let fStar := tikhonovMinimizer hM hk hMk hα (endpointVal0 k hk y) (endpointVal1 k hk y) yTilde
    α * ‖weakDerivLpL k k le_rfl fStar‖ ^ 2 ≤
      2 * noiseGroupStatSq M yTilde Y + 2 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 +
        α * ‖weakDerivLpL k k le_rfl y‖ ^ 2 :=
  (mul_norm_weakDerivLpL_sq_le_tikhonovFunctional M k α yTilde _).trans
    (tikhonovFunctional_minimizer_le_noise hM hN hk hMk hα y yTilde hQ)

/-- **Lemma 3.4, estimate `\eqref{estimate1}`**: for `e = f_* - y` and `‖y'‖_{L^2(0, 1)} ≤ Q`,
`‖e^{(k)}‖_{L^2(0, 1)} ≤ √(2 Δ_M^2 / α + 2 Q^2 h_M^2 / (α N^2)) + 2 ‖y^{(k)}‖_{L^2(0, 1)}`. -/
theorem norm_error_deriv_k_le {M N k : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hMk : k < M) {α : ℝ} (hα : 0 < α) (y : TauCeti.Wkp volume unitIntervalOpen 2 k)
    (yTilde : Fin M → ℝ) {Q : ℝ} (hQ : ‖weakDerivLpL 1 k hk y‖ ≤ Q) :
    let yCont : ℝ → ℝ := fun x ↦ contRep1DL 0 k hk y (Set.projIcc (0 : ℝ) 1 zero_le_one x)
    let Y : Fin M → ℝ := fun i ↦ groupExactMean M N yCont i
    let fStar := tikhonovMinimizer hM hk hMk hα (endpointVal0 k hk y) (endpointVal1 k hk y) yTilde
    let e := fStar - y
    ‖weakDerivLpL k k le_rfl e‖ ≤
      √(2 * noiseGroupStatSq M yTilde Y / α + 2 * Q ^ 2 * coarseMesh M ^ 2 / (α * (N : ℝ) ^ 2)) +
        2 * ‖weakDerivLpL k k le_rfl y‖ := by
  intro yCont Y fStar e
  have hpen := mul_norm_deriv_k_sq_le_noise hM hN hk hMk hα y yTilde hQ
  dsimp only [yCont, Y, fStar] at hpen
  have hdiv : ‖weakDerivLpL k k le_rfl fStar‖ ^ 2 ≤
      (2 * noiseGroupStatSq M yTilde Y / α + 2 * Q ^ 2 * coarseMesh M ^ 2 / (α * (N : ℝ) ^ 2)) +
        ‖weakDerivLpL k k le_rfl y‖ ^ 2 := by
    have hmul : ‖weakDerivLpL k k le_rfl fStar‖ ^ 2 * α ≤
        (2 * noiseGroupStatSq M yTilde Y / α + 2 * Q ^ 2 * coarseMesh M ^ 2 / (α * (N : ℝ) ^ 2) +
          ‖weakDerivLpL k k le_rfl y‖ ^ 2) * α := by
      have h_rhs : (2 * noiseGroupStatSq M yTilde Y / α +
            2 * Q ^ 2 * coarseMesh M ^ 2 / (α * (N : ℝ) ^ 2) +
            ‖weakDerivLpL k k le_rfl y‖ ^ 2) * α =
          2 * noiseGroupStatSq M yTilde Y + 2 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 +
            α * ‖weakDerivLpL k k le_rfl y‖ ^ 2 := by
        field_simp [hα.ne']
      linarith
    exact le_of_mul_le_mul_right hmul hα
  have hA_nn : 0 ≤ 2 * noiseGroupStatSq M yTilde Y / α +
      2 * Q ^ 2 * coarseMesh M ^ 2 / (α * (N : ℝ) ^ 2) := by
    have hΔ := noiseGroupStatSq_nonneg M yTilde Y
    positivity
  have hfStar_le : ‖weakDerivLpL k k le_rfl fStar‖ ≤
      √(2 * noiseGroupStatSq M yTilde Y / α + 2 * Q ^ 2 * coarseMesh M ^ 2 / (α * (N : ℝ) ^ 2)) +
        ‖weakDerivLpL k k le_rfl y‖ := by
    have hsq : ‖weakDerivLpL k k le_rfl fStar‖ ^ 2 ≤
        (√(2 * noiseGroupStatSq M yTilde Y / α + 2 * Q ^ 2 * coarseMesh M ^ 2 / (α * (N : ℝ) ^ 2)) +
          ‖weakDerivLpL k k le_rfl y‖) ^ 2 := by
      have hcross : 0 ≤ 2 *
          √(2 * noiseGroupStatSq M yTilde Y / α +
            2 * Q ^ 2 * coarseMesh M ^ 2 / (α * (N : ℝ) ^ 2)) *
          ‖weakDerivLpL k k le_rfl y‖ := by positivity
      calc ‖weakDerivLpL k k le_rfl fStar‖ ^ 2
          ≤ (2 * noiseGroupStatSq M yTilde Y / α +
              2 * Q ^ 2 * coarseMesh M ^ 2 / (α * (N : ℝ) ^ 2)) +
              ‖weakDerivLpL k k le_rfl y‖ ^ 2 := hdiv
        _ ≤ (2 * noiseGroupStatSq M yTilde Y / α +
              2 * Q ^ 2 * coarseMesh M ^ 2 / (α * (N : ℝ) ^ 2)) +
              ‖weakDerivLpL k k le_rfl y‖ ^ 2 +
              2 * √(2 * noiseGroupStatSq M yTilde Y / α +
                2 * Q ^ 2 * coarseMesh M ^ 2 / (α * (N : ℝ) ^ 2)) *
                ‖weakDerivLpL k k le_rfl y‖ := by linarith
        _ = (√(2 * noiseGroupStatSq M yTilde Y / α +
              2 * Q ^ 2 * coarseMesh M ^ 2 / (α * (N : ℝ) ^ 2)) +
              ‖weakDerivLpL k k le_rfl y‖) ^ 2 := by
            rw [add_sq, Real.sq_sqrt hA_nn]; ring
    have hle := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at hle
  have htri : ‖weakDerivLpL k k le_rfl e‖ ≤
      ‖weakDerivLpL k k le_rfl fStar‖ + ‖weakDerivLpL k k le_rfl y‖ := by
    dsimp only [e]; rw [map_sub]; exact norm_sub_le _ _
  linarith

/-- **Lemma 3.4, repaired estimate `\eqref{estimate2}`**: for `e = f_* - y` and
`‖y'‖_{L^2(0, 1)} ≤ Q`,
`‖e‖_{L^2} ≤ h_M ‖e'‖_{L^2} + √(8 Δ_M^2 + 8 Q^2 h_M^2 / N^2 + 2 α ‖y^{(k)}‖_{L^2}^2)`. -/
theorem norm_error_value_le_coarseMesh {M N k : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hMk : k < M) {α : ℝ} (hα : 0 < α) (y : TauCeti.Wkp volume unitIntervalOpen 2 k)
    (yTilde : Fin M → ℝ) {Q : ℝ} (hQ : ‖weakDerivLpL 1 k hk y‖ ≤ Q) :
    let yCont : ℝ → ℝ := fun x ↦ contRep1DL 0 k hk y (Set.projIcc (0 : ℝ) 1 zero_le_one x)
    let Y : Fin M → ℝ := fun i ↦ groupExactMean M N yCont i
    let fStar := tikhonovMinimizer hM hk hMk hα (endpointVal0 k hk y) (endpointVal1 k hk y) yTilde
    let e := fStar - y
    ‖TauCeti.Wkp.value k e‖ ≤
      coarseMesh M * ‖weakDerivLpL 1 k hk e‖ +
        √(8 * noiseGroupStatSq M yTilde Y + 8 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 +
          2 * α * ‖weakDerivLpL k k le_rfl y‖ ^ 2) := by
  intro yCont Y fStar e
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hhM : 0 < coarseMesh M := coarseMesh_pos hM
  let ve := TauCeti.Wkp.value k e
  have horth := norm_sq_eq_integral_mul_sub_stepProjL_add M ve
  have hI1_le : ∫ x in Set.Ioo (0 : ℝ) 1, ve x * (ve x - stepProjL M ve x) ≤
      ‖ve‖ * ‖ve - stepProjL M ve‖ := by
    let g := ve - stepProjL M ve
    have hg_ae : (fun x ↦ ve x * (ve x - stepProjL M ve x)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun x ↦ ve x * g x :=
      (Lp.coeFn_sub ve (stepProjL M ve)).symm.mono fun _ hx ↦ by
        dsimp only [g]; rw [← Pi.sub_apply, hx]
    rw [MeasureTheory.integral_congr_ae hg_ae]
    change ∫ x in Set.Ioo (0 : ℝ) 1, ve x * g x ≤ ‖ve‖ * ‖g‖
    have hprod_int : IntegrableOn (fun x ↦ ve x * g x) (Set.Ioo (0 : ℝ) 1) volume :=
      integrableOn_mul_of_lp2 ve g
    rcases eq_or_lt_of_le (norm_nonneg ve) with hve0 | hve_pos
    · have hve_eq0 : ve = 0 := norm_eq_zero.mp hve0.symm
      have hae0 : (fun x ↦ ve x * g x) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) :=
        (Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).mono fun x hx ↦ by
          dsimp only; rw [hve_eq0, hx, Pi.zero_apply, zero_mul]
      rw [MeasureTheory.integral_congr_ae hae0, MeasureTheory.integral_zero, ← hve0, zero_mul]
    · rcases eq_or_lt_of_le (norm_nonneg g) with hg0 | hg_pos
      · have hg_eq0 : g = 0 := norm_eq_zero.mp hg0.symm
        have hae0 : (fun x ↦ ve x * g x) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) :=
          (Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).mono fun x hx ↦ by
            dsimp only; rw [hg_eq0, hx, Pi.zero_apply, mul_zero]
        rw [MeasureTheory.integral_congr_ae hae0, MeasureTheory.integral_zero, ← hg0, mul_zero]
      · let a := ‖g‖
        let b := ‖ve‖
        have hab_pos : 0 < a * b := mul_pos hg_pos hve_pos
        have hnn : 0 ≤ ∫ x in Set.Ioo (0 : ℝ) 1, (a * ve x - b * g x) ^ 2 :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hexp : ∫ x in Set.Ioo (0 : ℝ) 1, (a * ve x - b * g x) ^ 2 =
            a ^ 2 * ‖ve‖ ^ 2 - 2 * (a * b) * (∫ x in Set.Ioo (0 : ℝ) 1, ve x * g x) +
              b ^ 2 * ‖g‖ ^ 2 := by
          have h1 : ∫ x in Set.Ioo (0 : ℝ) 1, (a * ve x - b * g x) ^ 2 =
              ∫ x in Set.Ioo (0 : ℝ) 1,
                (a ^ 2 * ve x ^ 2 - 2 * a * b * (ve x * g x) + b ^ 2 * g x ^ 2) :=
            setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
          have ha2 : IntegrableOn (fun x ↦ a ^ 2 * ve x ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
            have h := (integrableOn_mul_of_lp2 ve ve).const_mul (a ^ 2)
            simp_rw [← sq] at h
            exact h
          have h2ab : IntegrableOn (fun x ↦ 2 * a * b * (ve x * g x)) (Set.Ioo (0 : ℝ) 1) volume :=
            hprod_int.const_mul (2 * a * b)
          have hb2 : IntegrableOn (fun x ↦ b ^ 2 * g x ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
            have h := (integrableOn_mul_of_lp2 g g).const_mul (b ^ 2)
            simp_rw [← sq] at h
            exact h
          have hsub : ∫ x in Set.Ioo (0 : ℝ) 1,
              ((fun t ↦ a ^ 2 * ve t ^ 2) x - (fun t ↦ 2 * a * b * (ve t * g t)) x) =
              a ^ 2 * (∫ x in Set.Ioo (0 : ℝ) 1, ve x ^ 2) -
                2 * a * b * ∫ x in Set.Ioo (0 : ℝ) 1, ve x * g x := by
            rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
            exact MeasureTheory.integral_sub ha2 h2ab
          have hadd := MeasureTheory.integral_add (ha2.sub h2ab) hb2
          change ∫ x in Set.Ioo (0 : ℝ) 1,
              (a ^ 2 * ve x ^ 2 - 2 * a * b * (ve x * g x) + b ^ 2 * g x ^ 2) =
            (∫ x in Set.Ioo (0 : ℝ) 1,
              ((fun t ↦ a ^ 2 * ve t ^ 2) x - (fun t ↦ 2 * a * b * (ve t * g t)) x)) +
              ∫ x in Set.Ioo (0 : ℝ) 1, b ^ 2 * g x ^ 2 at hadd
          rw [h1, hadd, hsub, MeasureTheory.integral_const_mul, ← l2_norm_sq_eq_setIntegral ve,
            ← l2_norm_sq_eq_setIntegral g]
          ring
        rw [hexp] at hnn
        have hfac : a ^ 2 * ‖ve‖ ^ 2 - 2 * (a * b) * (∫ x in Set.Ioo (0 : ℝ) 1, ve x * g x) +
            b ^ 2 * ‖g‖ ^ 2 =
            2 * (a * b) * (‖ve‖ * ‖g‖ - ∫ x in Set.Ioo (0 : ℝ) 1, ve x * g x) := by
          dsimp only [a, b]; ring
        rw [hfac] at hnn
        have hdiff_nn : 0 ≤ ‖ve‖ * ‖g‖ - ∫ x in Set.Ioo (0 : ℝ) 1, ve x * g x := by
          by_contra hlt
          have : 2 * (a * b) * (‖ve‖ * ‖g‖ - ∫ x in Set.Ioo (0 : ℝ) 1, ve x * g x) < 0 :=
            mul_neg_of_pos_of_neg (by positivity) (not_le.mp hlt)
          linarith
        linarith
  have hI1_bound : ∫ x in Set.Ioo (0 : ℝ) 1, ve x * (ve x - stepProjL M ve x) ≤
      ‖ve‖ * (coarseMesh M * ‖weakDerivLpL 1 k hk e‖) :=
    hI1_le.trans (mul_le_mul_of_nonneg_left (norm_sub_stepProjL_wkp_le_coarseMesh hM hk e)
      (norm_nonneg _))
  have hI2_bound : ‖stepProjL M ve‖ ^ 2 ≤
      8 * noiseGroupStatSq M yTilde Y + 8 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 +
        2 * α * ‖weakDerivLpL k k le_rfl y‖ ^ 2 := by
    have hproj_sq := norm_stepProjL_sq hM ve
    have hcell_e : ∀ i : Fin M,
        (cellAvgLp M i ve) ^ 2 ≤
          2 * ((cellAvgWkp M k i y - yTilde i) ^ 2 + (yTilde i - cellAvgWkp M k i fStar) ^ 2) :=
      fun i ↦ by
        have he_avg : cellAvgLp M i ve = cellAvgWkp M k i fStar - cellAvgWkp M k i y := by
          dsimp only [ve, e]; rw [← cellAvgWkp_def, cellAvgWkp_sub]
        rw [he_avg]
        nlinarith [
          sq_nonneg ((cellAvgWkp M k i y - yTilde i) + (yTilde i - cellAvgWkp M k i fStar)),
          sq_nonneg ((cellAvgWkp M k i y - yTilde i) - (yTilde i - cellAvgWkp M k i fStar))]
    have hsum_e : ∑ i : Fin M, (cellAvgLp M i ve) ^ 2 ≤
        2 * ((∑ i : Fin M, (yTilde i - cellAvgWkp M k i y) ^ 2) +
          ∑ i : Fin M, (yTilde i - cellAvgWkp M k i fStar) ^ 2) := by
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcell_e i
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
      refine hs.trans_eq ?_
      congr 2
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hfit_fStar : (1 / (M : ℝ)) * ∑ i : Fin M, (yTilde i - cellAvgWkp M k i fStar) ^ 2 ≤
        2 * noiseGroupStatSq M yTilde Y + 2 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 +
          α * ‖weakDerivLpL k k le_rfl y‖ ^ 2 := by
      have hpen_nn : 0 ≤ α * ‖weakDerivLpL k k le_rfl fStar‖ ^ 2 :=
        mul_nonneg hα.le (sq_nonneg _)
      have hphi := tikhonovFunctional_minimizer_le_noise hM hN hk hMk hα y yTilde hQ
      dsimp only [yCont, Y, fStar] at hphi
      rw [tikhonovFunctional_def] at hphi
      simp_rw [cellAvgWkp_def]
      linarith
    have hfit_y : (1 / (M : ℝ)) * ∑ i : Fin M, (yTilde i - cellAvgWkp M k i y) ^ 2 ≤
        2 * noiseGroupStatSq M yTilde Y + 2 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 := by
      have hsplit_y : ∀ i : Fin M,
          (yTilde i - cellAvgWkp M k i y) ^ 2 ≤
            2 * ((yTilde i - Y i) ^ 2 + (Y i - cellAvgWkp M k i y) ^ 2) := fun i ↦ by
        nlinarith [sq_nonneg ((yTilde i - Y i) - (Y i - cellAvgWkp M k i y))]
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsplit_y i
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
      have hdisc := mean_sq_groupExactMean_sub_cellAvgWkp_le hM hN hk y hQ
      rw [noiseGroupStatSq_def]
      calc (1 / (M : ℝ)) * ∑ i : Fin M, (yTilde i - cellAvgWkp M k i y) ^ 2
          ≤ (1 / (M : ℝ)) * (2 * ((∑ i : Fin M, (yTilde i - Y i) ^ 2) +
              ∑ i : Fin M, (Y i - cellAvgWkp M k i y) ^ 2)) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 2 * ((∑ i : Fin M, (yTilde i - Y i) ^ 2) / (M : ℝ)) +
              2 * ((1 / (M : ℝ)) * ∑ i : Fin M, (Y i - cellAvgWkp M k i y) ^ 2) := by
            field_simp [hMpos.ne']
        _ ≤ 2 * ((∑ i : Fin M, (yTilde i - Y i) ^ 2) / (M : ℝ)) +
              2 * (Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2) := by linarith
        _ = _ := by ring
    calc ‖stepProjL M ve‖ ^ 2
        = (1 / (M : ℝ)) * ∑ i : Fin M, (cellAvgLp M i ve) ^ 2 := by
          rw [hproj_sq, coarseMesh_def]
      _ ≤ (1 / (M : ℝ)) * (2 * ((∑ i : Fin M, (yTilde i - cellAvgWkp M k i y) ^ 2) +
            ∑ i : Fin M, (yTilde i - cellAvgWkp M k i fStar) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_e (by positivity)
      _ = 2 * ((1 / (M : ℝ)) * ∑ i : Fin M, (yTilde i - cellAvgWkp M k i y) ^ 2) +
            2 * ((1 / (M : ℝ)) * ∑ i : Fin M, (yTilde i - cellAvgWkp M k i fStar) ^ 2) := by ring
      _ ≤ 2 * (2 * noiseGroupStatSq M yTilde Y + 2 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2) +
            2 * (2 * noiseGroupStatSq M yTilde Y + 2 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 +
              α * ‖weakDerivLpL k k le_rfl y‖ ^ 2) := by linarith
      _ = _ := by ring
  let B := √(8 * noiseGroupStatSq M yTilde Y + 8 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 +
    2 * α * ‖weakDerivLpL k k le_rfl y‖ ^ 2)
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hB_sq : B ^ 2 = 8 * noiseGroupStatSq M yTilde Y +
      8 * Q ^ 2 * coarseMesh M ^ 2 / (N : ℝ) ^ 2 + 2 * α * ‖weakDerivLpL k k le_rfl y‖ ^ 2 := by
    apply Real.sq_sqrt
    have hΔ := noiseGroupStatSq_nonneg M yTilde Y
    positivity
  have hquad : ‖ve‖ ^ 2 ≤ ‖ve‖ * (coarseMesh M * ‖weakDerivLpL 1 k hk e‖) + B ^ 2 := by
    linarith [horth, hI1_bound, hI2_bound, hB_sq]
  by_contra hgt
  push Not at hgt
  have hX_nn : 0 ≤ coarseMesh M * ‖weakDerivLpL 1 k hk e‖ := by positivity
  nlinarith [sq_nonneg (‖ve‖ - B)]

/-- Disproof of a global first-derivative bound across all of `H^k(0, 1)` (`arXiv:2102.09128v1`,
line 388): for every `k : ℕ`, there is no constant `Q : ℝ` such that `‖f'‖_{L^2(0, 1)} ≤ Q` for all
`f ∈ H^k(0, 1)`. -/
theorem not_exists_uniform_firstDeriv_bound_wkp (k : ℕ) (hk : 1 ≤ k) :
    ¬ ∃ Q : ℝ, ∀ f : TauCeti.Wkp volume unitIntervalOpen 2 k,
      ‖weakDerivLpL 1 k hk f‖ ≤ Q := by
  rintro ⟨Q, hQ⟩
  let g : TauCeti.Wkp volume unitIntervalOpen 2 k :=
    wkpOfContDiffOn k (fun x : ℝ ↦ x) contDiff_id.contDiffOn
  have hg1 : ‖weakDerivLpL 1 k hk g‖ = 1 := by
    have hae : (weakDerivLpL 1 k hk g : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun _ ↦ (1 : ℝ) := by
      refine (weakDerivLpL_wkpOfContDiffOn_ae (p := 2) 1 k hk (fun x : ℝ ↦ x)
        contDiff_id.contDiffOn).trans ?_
      filter_upwards with _; simp [iteratedDeriv_one]
    have hsq : ‖weakDerivLpL 1 k hk g‖ ^ 2 = 1 ^ 2 := by
      rw [l2_norm_sq_eq_setIntegral,
        MeasureTheory.integral_congr_ae (hae.mono fun _ hx ↦ congrArg (· ^ 2) hx)]
      simp [Real.volume_real_Ioo_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hle := sq_le_sq.mp hsq.le
    have hge := sq_le_sq.mp hsq.ge
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg zero_le_one] at hle hge
    linarith
  let c : ℝ := max 0 Q + 1
  have hc_pos : 0 < c := by positivity
  have hbound := hQ (c • g)
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hg1, mul_one] at hbound
  linarith [le_max_right (0 : ℝ) Q]

/-- Counterexample showing literal `\eqref{estimate2}` (`arXiv:2102.09128v1`, line 386) fails
when `h_M` is replaced by the fine mesh `h = fineMesh (M * N)`: at `k = 2, M = 3, N = 1000000`,
`α = 10^{-12}`, `y(x) = d/dx [x^2 (1 - x)^2 (3x - 1)(3x - 2)]`, `Q = 2000`, and zero noisy
observations (`yTilde = 0`), the unique minimizer is `f_* = 0` while `‖y‖_{L^2(0, 1)} > 1 / 32`,
strictly violating the literal fine-mesh bound. -/
theorem counterexample_literal_estimate2 :
    let P : ℝ → ℝ := fun x ↦ x ^ 2 * (1 - x) ^ 2 * (3 * x - 1) * (3 * x - 2)
    let y : TauCeti.Wkp volume unitIntervalOpen 2 2 :=
      wkpOfContDiffOn 2 (deriv P) (by fun_prop)
    let yCont : ℝ → ℝ := fun x ↦
      contRep1DL 0 2 (by decide) y (Set.projIcc (0 : ℝ) 1 zero_le_one x)
    let Y : Fin 3 → ℝ := fun i ↦ groupExactMean 3 1000000 yCont i
    let fStar := tikhonovMinimizer (by decide : 1 ≤ 3) (by decide : 1 ≤ 2) (by decide : 2 < 3)
      (by norm_num : (0 : ℝ) < 1 / 1000000000000) (endpointVal0 2 (by decide) y)
      (endpointVal1 2 (by decide) y) (fun _ ↦ 0)
    let e := fStar - y
    ‖weakDerivLpL 1 2 (by decide) y‖ ≤ 2000 ∧
      fineMesh (3 * 1000000) * ‖weakDerivLpL 1 2 (by decide) e‖ +
        √(8 * noiseGroupStatSq 3 (fun _ ↦ 0) Y +
          8 * (2000 : ℝ) ^ 2 * coarseMesh 3 ^ 2 / (1000000 : ℝ) ^ 2 +
          2 * (1 / 1000000000000 : ℝ) * ‖weakDerivLpL 2 2 le_rfl y‖ ^ 2) <
        ‖TauCeti.Wkp.value 2 e‖ := by
  intro P y yCont Y fStar e
  have hP_exp : P = fun s : ℝ ↦
      9 * s ^ 6 - 27 * s ^ 5 + 29 * s ^ 4 - 13 * s ^ 3 + 2 * s ^ 2 := by
    ext s; dsimp only [P]; ring
  have hP_cd : ContDiff ℝ 5 P := by fun_prop
  have hy_fun_cd : ContDiff ℝ 2 (deriv P) := by fun_prop
  have hd1_eq : deriv P = fun s : ℝ ↦
      54 * s ^ 5 - 135 * s ^ 4 + 116 * s ^ 3 - 39 * s ^ 2 + 4 * s := by
    ext s
    have hd : HasDerivAt P (54 * s ^ 5 - 135 * s ^ 4 + 116 * s ^ 3 - 39 * s ^ 2 + 4 * s) s := by
      rw [hP_exp]
      convert (((((hasDerivAt_pow 6 s).const_mul 9).sub ((hasDerivAt_pow 5 s).const_mul 27)).add
        ((hasDerivAt_pow 4 s).const_mul 29)).sub ((hasDerivAt_pow 3 s).const_mul 13)).add
        ((hasDerivAt_pow 2 s).const_mul 2) using 1
      norm_num; ring
    exact hd.deriv
  have hd2_eq : deriv (deriv P) = fun s : ℝ ↦
      270 * s ^ 4 - 540 * s ^ 3 + 348 * s ^ 2 - 78 * s + 4 := by
    ext s
    have hd : HasDerivAt (deriv P) (270 * s ^ 4 - 540 * s ^ 3 + 348 * s ^ 2 - 78 * s + 4) s := by
      rw [hd1_eq]
      have hbase := (((((hasDerivAt_pow 5 s).const_mul 54).sub
        ((hasDerivAt_pow 4 s).const_mul 135)).add
        ((hasDerivAt_pow 3 s).const_mul 116)).sub
        ((hasDerivAt_pow 2 s).const_mul 39)).add
        ((hasDerivAt_id s).const_mul 4)
      exact (hbase.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply, id_eq])).congr_deriv (by norm_num; ring)
    exact hd.deriv
  have hd3_eq : deriv (deriv (deriv P)) = fun s : ℝ ↦
      1080 * s ^ 3 - 1620 * s ^ 2 + 696 * s - 78 := by
    ext s
    have hd : HasDerivAt (deriv (deriv P)) (1080 * s ^ 3 - 1620 * s ^ 2 + 696 * s - 78) s := by
      rw [hd2_eq]
      have hbase := (((((hasDerivAt_pow 4 s).const_mul 270).sub
        ((hasDerivAt_pow 3 s).const_mul 540)).add
        ((hasDerivAt_pow 2 s).const_mul 348)).sub
        ((hasDerivAt_id s).const_mul 78)).add
        (hasDerivAt_const s 4)
      exact (hbase.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply, id_eq])).congr_deriv (by norm_num; ring)
    exact hd.deriv
  have hy_val : (TauCeti.Wkp.value 2 y : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      deriv P :=
    value_wkpOfContDiffOn_ae (p := 2) 2 (deriv P) hy_fun_cd.contDiffOn
  have hy1_ae : (weakDerivLpL 1 2 (by decide) y : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      deriv (deriv P) := by
    refine (weakDerivLpL_wkpOfContDiffOn_ae (p := 2) 1 2 (by decide) (deriv P)
      hy_fun_cd.contDiffOn).trans ?_
    filter_upwards with x; rw [iteratedDeriv_one]
  have hy2_ae : (weakDerivLpL 2 2 le_rfl y : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      deriv (deriv (deriv P)) := by
    refine (weakDerivLpL_wkpOfContDiffOn_ae (p := 2) 2 2 le_rfl (deriv P)
      hy_fun_cd.contDiffOn).trans ?_
    filter_upwards with x; rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hy_end0 : endpointVal0 2 (by decide) y = 0 := by
    rw [endpointVal0_def, contRep1DL_wkpOfContDiff_apply 0 2 (by decide) (deriv P) hy_fun_cd]
    simp only [iteratedDeriv_zero, hd1_eq]; norm_num
  have hy_end1 : endpointVal1 2 (by decide) y = 0 := by
    rw [endpointVal1_def, contRep1DL_wkpOfContDiff_apply 0 2 (by decide) (deriv P) hy_fun_cd]
    simp only [iteratedDeriv_zero, hd1_eq]; norm_num
  have hfStar0 : fStar = 0 := by
    symm
    refine tikhonovMinimizer_unique (by decide : 1 ≤ 3) (by decide : 1 ≤ 2) (by decide : 2 < 3)
      (by norm_num : (0 : ℝ) < 1 / 1000000000000) (endpointVal0 2 (by decide) y)
      (endpointVal1 2 (by decide) y) (fun _ ↦ 0)
      ⟨by simp [hy_end0], by simp [hy_end1]⟩ fun g _ ↦ ?_
    have h0 : tikhonovFunctional 3 2 (1 / 1000000000000) (fun _ ↦ 0) 0 = 0 := by
      have hv0 : TauCeti.Wkp.value 2 (0 : TauCeti.Wkp volume unitIntervalOpen 2 2) = 0 := by
        rw [← TauCeti.Wkp.valueL_apply, map_zero]
      rw [tikhonovFunctional_def, hv0]
      simp only [cellAvgLp_zero, map_zero, norm_zero]; norm_num
    rw [h0]
    exact tikhonovFunctional_nonneg (by norm_num) _ g
  have he_eq : e = -y := by dsimp only [e]; rw [hfStar0, zero_sub]
  have hd2_cont : Continuous (deriv (deriv P)) := by rw [hd2_eq]; fun_prop
  have hy1_le : ‖weakDerivLpL 1 2 (by decide) y‖ ≤ 2000 := by
    have hsq : ‖weakDerivLpL 1 2 (by decide) y‖ ^ 2 ≤ 2000 ^ 2 := by
      rw [l2_norm_sq_eq_setIntegral,
        MeasureTheory.integral_congr_ae (hy1_ae.mono fun _ hx ↦ congrArg (· ^ 2) hx)]
      have hmono : ∫ x in Set.Ioo (0 : ℝ) 1, (deriv (deriv P) x) ^ 2 ≤
          ∫ _ in Set.Ioo (0 : ℝ) 1, (2000 : ℝ) ^ 2 := by
        refine setIntegral_mono_on
          ((hd2_cont.pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo fun x hx ↦ ?_
        have h1 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
        have h3 : x ^ 3 ≤ 1 := by nlinarith [hx.1, hx.2]
        have h4 : x ^ 4 ≤ 1 := by nlinarith [hx.1, hx.2]
        have hnn2 : 0 ≤ x ^ 2 := sq_nonneg x
        have hnn3 : 0 ≤ x ^ 3 := pow_nonneg hx.1.le 3
        have hnn4 : 0 ≤ x ^ 4 := pow_nonneg hx.1.le 4
        rw [hd2_eq, ← sq_abs]
        have habs : |270 * x ^ 4 - 540 * x ^ 3 + 348 * x ^ 2 - 78 * x + 4| ≤ 2000 := by
          rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [Real.volume_real_Ioo_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hmono
    have hle := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by norm_num)] at hle
  have hd3_cont : Continuous (deriv (deriv (deriv P))) := by rw [hd3_eq]; fun_prop
  have hy2_le : ‖weakDerivLpL 2 2 le_rfl y‖ ≤ 4000 := by
    have hsq : ‖weakDerivLpL 2 2 le_rfl y‖ ^ 2 ≤ 4000 ^ 2 := by
      rw [l2_norm_sq_eq_setIntegral,
        MeasureTheory.integral_congr_ae (hy2_ae.mono fun _ hx ↦ congrArg (· ^ 2) hx)]
      have hmono : ∫ x in Set.Ioo (0 : ℝ) 1, (deriv (deriv (deriv P))) x ^ 2 ≤
          ∫ _ in Set.Ioo (0 : ℝ) 1, (4000 : ℝ) ^ 2 := by
        refine setIntegral_mono_on
          ((hd3_cont.pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo fun x hx ↦ ?_
        have h2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
        have h3 : x ^ 3 ≤ 1 := by nlinarith [hx.1, hx.2]
        have hnn2 : 0 ≤ x ^ 2 := sq_nonneg x
        have hnn3 : 0 ≤ x ^ 3 := pow_nonneg hx.1.le 3
        rw [hd3_eq, ← sq_abs]
        have habs : |1080 * x ^ 3 - 1620 * x ^ 2 + 696 * x - 78| ≤ 4000 := by
          rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [Real.volume_real_Ioo_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hmono
    have hle := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by norm_num)] at hle
  have hY_bound : noiseGroupStatSq 3 (fun _ ↦ 0) Y ≤
      (2000 : ℝ) ^ 2 * coarseMesh 3 ^ 2 / (1000000 : ℝ) ^ 2 := by
    have hcell_y0 : ∀ i : Fin 3, cellAvgWkp 3 2 i y = 0 := fun i ↦ by
      have hab : coarseGrid 3 i.val ≤ coarseGrid 3 (i.val + 1) :=
        (coarseGrid_lt_succ (by decide) i.val).le
      have hsub_ae := ae_restrict_of_ae_restrict_of_subset (Ioo_coarseGrid_subset 3 i) hy_val
      rw [cellAvgWkp_def, cellAvgLp_eq_setIntegral, MeasureTheory.integral_congr_ae hsub_ae,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := P) (f' := deriv P) (a := coarseGrid 3 i.val) (b := coarseGrid 3 (i.val + 1))
        (fun x _ ↦ ((hP_cd.differentiable (by norm_num)).differentiableAt).hasDerivAt)
        (hy_fun_cd.continuous.intervalIntegrable _ _)
      rw [hftc]
      fin_cases i <;> simp only [coarseGrid_def, coarseMesh_def, hP_exp] <;> norm_num
    have hdisc := mean_sq_groupExactMean_sub_cellAvgWkp_le (by decide : 1 ≤ 3)
      (by decide : 1 ≤ 1000000) (by decide : 1 ≤ 2) y hy1_le
    rw [noiseGroupStatSq_def]
    have hsum_eq : (∑ i : Fin 3, ((0 : ℝ) - Y i) ^ 2) / ((3 : ℕ) : ℝ) =
        1 / ((3 : ℕ) : ℝ) * ∑ i : Fin 3, (Y i - cellAvgWkp 3 2 i y) ^ 2 := by
      rw [one_div_mul_eq_div]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcell_y0 i]; simp
    rw [hsum_eq]; exact hdisc
  have hy0_ge : 1 / 32 ≤ ‖TauCeti.Wkp.value 2 y‖ := by
    have hsq : (1 / 32 : ℝ) ^ 2 ≤ ‖TauCeti.Wkp.value 2 y‖ ^ 2 := by
      rw [l2_norm_sq_eq_setIntegral,
        MeasureTheory.integral_congr_ae (hy_val.mono fun _ hx ↦ congrArg (· ^ 2) hx)]
      have hsub : Set.Ioo (0 : ℝ) (1 / 6) ⊆ Set.Ioo 0 1 :=
        Set.Ioo_subset_Ioo le_rfl (by norm_num)
      have hsub_int : ∫ x in Set.Ioo (0 : ℝ) (1 / 6), (deriv P x) ^ 2 ≤
          ∫ x in Set.Ioo (0 : ℝ) 1, (deriv P x) ^ 2 :=
        setIntegral_mono_set
          ((hy_fun_cd.continuous.pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          (Eventually.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset
      have hcs := sq_integral_Ioo_le_length_mul_integral_sq (by norm_num : (0 : ℝ) < 1 / 6)
        ((hy_fun_cd.continuous.integrableOn_Icc).mono_set
          (hsub.trans Set.Ioo_subset_Icc_self))
        (((hy_fun_cd.continuous.pow 2).integrableOn_Icc).mono_set
          (hsub.trans Set.Ioo_subset_Icc_self))
      have hint_val : ∫ x in Set.Ioo (0 : ℝ) (1 / 6), deriv P x = 25 / 1728 := by
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 6)]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := P) (f' := deriv P) (a := (0 : ℝ)) (b := 1 / 6)
          (fun x _ ↦ ((hP_cd.differentiable (by norm_num)).differentiableAt).hasDerivAt)
          (hy_fun_cd.continuous.intervalIntegrable _ _)
        rw [hftc, hP_exp]; dsimp only; norm_num
      rw [hint_val] at hcs
      linarith
    have hle := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (by norm_num), abs_of_nonneg (norm_nonneg _)] at hle
  have he1_eq : ‖weakDerivLpL 1 2 (by decide) e‖ = ‖weakDerivLpL 1 2 (by decide) y‖ := by
    rw [he_eq, map_neg, norm_neg]
  have he0_eq : ‖TauCeti.Wkp.value 2 e‖ = ‖TauCeti.Wkp.value 2 y‖ := by
    rw [he_eq, ← TauCeti.Wkp.valueL_apply, map_neg, norm_neg, TauCeti.Wkp.valueL_apply]
  have hsqrt_le : √(8 * noiseGroupStatSq 3 (fun _ ↦ 0) Y +
      8 * (2000 : ℝ) ^ 2 * coarseMesh 3 ^ 2 / (1000000 : ℝ) ^ 2 +
      2 * (1 / 1000000000000 : ℝ) * ‖weakDerivLpL 2 2 le_rfl y‖ ^ 2) ≤ 1 / 100 := by
    have hy2_sq : ‖weakDerivLpL 2 2 le_rfl y‖ ^ 2 ≤ 4000 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hy2_le 2
    have hinside : 8 * noiseGroupStatSq 3 (fun _ ↦ 0) Y +
        8 * (2000 : ℝ) ^ 2 * coarseMesh 3 ^ 2 / (1000000 : ℝ) ^ 2 +
        2 * (1 / 1000000000000 : ℝ) * ‖weakDerivLpL 2 2 le_rfl y‖ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      rw [coarseMesh_def] at hY_bound ⊢
      linarith
    have hsq := Real.sqrt_le_sqrt hinside
    rwa [Real.sqrt_sq (by norm_num)] at hsq
  refine ⟨hy1_le, ?_⟩
  rw [he1_eq, he0_eq, fineMesh_def]
  linarith [mul_le_mul_of_nonneg_left hy1_le
    (show 0 ≤ 1 / ((3 * 1000000 : ℕ) : ℝ) by positivity)]

end Papers.arxiv_2102_09128

end
