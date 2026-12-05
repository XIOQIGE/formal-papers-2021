module

/- Source paper attribution (adapted work):
   Adapted from: Tobias Harz, "On smoothing of plurisubharmonic functions on
   unbounded domains", arXiv:2104.14448, https://arxiv.org/abs/2104.14448
   (DOI: https://doi.org/10.1090/proc/16237). Copyright (c) Tobias Harz,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided
   without warranties (Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original author is implied.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Locality
import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Euclidean Splitting, Outer Circle Approximation, and Weighted Logarithmic Potentials

This module provides three shared analytic building blocks for Sections 2 and 3 of Tobias Harz,
"On smoothing of plurisubharmonic functions on unbounded domains" (`arXiv:2104.14448`):

1. **Euclidean coordinate splitting (`ℂⁿ ≃ ℂ × ℂⁿ⁻¹`)**: continuous linear projections
   `Papers.arxiv_2104_14448.fstCoordCLM` and `Papers.arxiv_2104_14448.tailCoordsCLM`, the
   continuous linear equivalence `Papers.arxiv_2104_14448.prodToEuclideanCLE`, its `L²`
   norm-squared identity, and existence of vectors of prescribed norm in the tail factor.
2. **Dense outer circle approximation**: the sequence `a_j = (1 + (j + 1)⁻¹) e^{i θ_j}`
   (`Papers.arxiv_2104_14448.circleApproxPt`), its basic modulus and injectivity properties, and
   density of every tail `{a_j : j ≥ N}` on the unit circle `sphere 0 1` when `θ` is dense in
   `[0, 2π]`.
3. **Weighted logarithmic potential series**: the `EReal`-valued series
   `σ(z) = ∑' j, δ_j log ‖z - a_j‖` (`Papers.arxiv_2104_14448.logPotentialSeries`) split cleanly
   into positive real and extended-nonnegative negative parts, global plurisubharmonicity on `ℂ`
   via locality and antitone infima, pointwise upper/lower/positivity/convergent-sum bounds, and
   explicit weight constructions for Sections 2 and 3.

## Main declarations

* `Papers.arxiv_2104_14448.fstCoordCLM`, `Papers.arxiv_2104_14448.tailCoordsCLM`,
  `Papers.arxiv_2104_14448.prodToEuclideanCLE`,
  `Papers.arxiv_2104_14448.fstCoordCLM_prodToEuclideanCLE`,
  `Papers.arxiv_2104_14448.tailCoordsCLM_prodToEuclideanCLE`,
  `Papers.arxiv_2104_14448.prodToEuclideanCLE_fst_tail`,
  `Papers.arxiv_2104_14448.norm_sq_eq_fst_add_tail`,
  `Papers.arxiv_2104_14448.exists_norm_eq_in_tail`: splitting `EuclideanSpace ℂ (Fin n)` into
  `ℂ × EuclideanSpace ℂ (Fin (n - 1))` for `2 ≤ n`.
* `Papers.arxiv_2104_14448.circleApproxPt`, `Papers.arxiv_2104_14448.circleApproxPt_def`,
  `Papers.arxiv_2104_14448.norm_circleApproxPt`,
  `Papers.arxiv_2104_14448.one_lt_norm_circleApproxPt`,
  `Papers.arxiv_2104_14448.norm_circleApproxPt_le_two`,
  `Papers.arxiv_2104_14448.circleApproxPt_injective`,
  `Papers.arxiv_2104_14448.sphere_subset_closure_circleApproxPt_tail`,
  `Papers.arxiv_2104_14448.sphere_subset_closure_range_circleApproxPt`,
  `Papers.arxiv_2104_14448.exists_dense_seq_Icc_two_pi`: dense outer circle approximation
  sequence.
* `Papers.arxiv_2104_14448.logPotentialPos`, `Papers.arxiv_2104_14448.logPotentialNeg`,
  `Papers.arxiv_2104_14448.logPotentialSeries`,
  `Papers.arxiv_2104_14448.logPotentialSeries_lt_top`,
  `Papers.arxiv_2104_14448.logPotentialSeries_eq_bot_of_eq`,
  `Papers.arxiv_2104_14448.isPlurisubharmonicOn_logPotentialSeries`,
  `Papers.arxiv_2104_14448.logPotentialSeries_le_of_norm_sub_le`,
  `Papers.arxiv_2104_14448.le_logPotentialSeries_of_norm_sub_ge`,
  `Papers.arxiv_2104_14448.logPotentialSeries_pos_of_one_lt_norm_sub`,
  `Papers.arxiv_2104_14448.logPotentialSeries_eq_tsum_of_norm_sub_ge`,
  `Papers.arxiv_2104_14448.exists_weights_logPotential_abs_lt_one`,
  `Papers.arxiv_2104_14448.exists_weights_logPotential_sec3`: weighted logarithmic potential
  series and weight constructors.

## Source correspondence

In `main.tex`:

* Section 2 (lines 261–285): coordinate splitting `ℂ × ℂⁿ⁻¹`, points `a_j = (1 + 1/j) e^{i θ_j}`,
  and subharmonic logarithmic series `σ` with `|σ| < 1` on `closedBall 0 1`
  (`Papers.arxiv_2104_14448.prodToEuclideanCLE`, `Papers.arxiv_2104_14448.circleApproxPt`,
  `Papers.arxiv_2104_14448.exists_weights_logPotential_abs_lt_one`).
* Section 3 (lines 351–376): subharmonic logarithmic series `σ` with `σ < 1/4` on `closedBall 0 1`
  and `σ ≥ -1` outside discs around `a_j`
  (`Papers.arxiv_2104_14448.exists_weights_logPotential_sec3`,
  `Papers.arxiv_2104_14448.logPotentialSeries_pos_of_one_lt_norm_sub`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14448

open Complex Filter Metric Set
open scoped ENNReal Topology

/-! ### Euclidean splitting `ℂ × ℂⁿ⁻¹ ≃L[ℂ] ℂⁿ` -/

section EuclideanSplitting

/-- Continuous `ℂ`-linear projection of `EuclideanSpace ℂ (Fin n)` (`2 ≤ n`) onto its `0`-th
coordinate in `ℂ`. -/
noncomputable def fstCoordCLM {n : ℕ} (hn : 2 ≤ n) : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ :=
  EuclideanSpace.proj (⟨0, by omega⟩ : Fin n)

/-- Continuous `ℂ`-linear projection of `EuclideanSpace ℂ (Fin n)` (`2 ≤ n`) onto its last `n - 1`
coordinates in `EuclideanSpace ℂ (Fin (n - 1))`. -/
noncomputable def tailCoordsCLM {n : ℕ} (hn : 2 ≤ n) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin (n - 1)) where
  toFun p := WithLp.toLp 2 (fun i : Fin (n - 1) ↦ p ⟨i.1 + 1, by omega⟩)
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

/-- Evaluation of `Papers.arxiv_2104_14448.fstCoordCLM`. -/
theorem fstCoordCLM_apply {n : ℕ} (hn : 2 ≤ n) (p : EuclideanSpace ℂ (Fin n)) :
    fstCoordCLM hn p = p ⟨0, by omega⟩ := by
  rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2104_14448.tailCoordsCLM`. -/
theorem tailCoordsCLM_apply {n : ℕ} (hn : 2 ≤ n) (p : EuclideanSpace ℂ (Fin n))
    (i : Fin (n - 1)) :
    tailCoordsCLM hn p i = p ⟨i.1 + 1, by omega⟩ := by
  rfl

/-- Continuous `ℂ`-linear equivalence identifying `ℂ × EuclideanSpace ℂ (Fin (n - 1))` with
`EuclideanSpace ℂ (Fin n)` for `2 ≤ n`. -/
noncomputable def prodToEuclideanCLE {n : ℕ} (hn : 2 ≤ n) :
    (ℂ × EuclideanSpace ℂ (Fin (n - 1))) ≃L[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun zw := WithLp.toLp 2 (fun i : Fin n ↦
    if h : i.1 = 0 then zw.1 else zw.2 ⟨i.1 - 1, by omega⟩)
  map_add' x y := by
    ext i
    change (if h : i.1 = 0 then x.1 + y.1 else (x.2 + y.2) ⟨i.1 - 1, by omega⟩) =
      (if h : i.1 = 0 then x.1 else x.2 ⟨i.1 - 1, by omega⟩) +
        (if h : i.1 = 0 then y.1 else y.2 ⟨i.1 - 1, by omega⟩)
    split_ifs <;> rfl
  map_smul' c x := by
    ext i
    change (if h : i.1 = 0 then c * x.1 else (c • x.2) ⟨i.1 - 1, by omega⟩) =
      c * (if h : i.1 = 0 then x.1 else x.2 ⟨i.1 - 1, by omega⟩)
    split_ifs <;> rfl
  invFun p := (fstCoordCLM hn p, tailCoordsCLM hn p)
  left_inv zw := by
    rcases zw with ⟨z, w⟩
    refine Prod.ext ?_ ?_
    · change (if h : (0 : ℕ) = 0 then z else w ⟨0 - 1, by omega⟩) = z; simp
    · ext i
      change (if h : i.1 + 1 = 0 then z else w ⟨i.1 + 1 - 1, by omega⟩) = w i
      rw [dite_eq_right (Nat.succ_ne_zero i.1)]
      exact congrArg (fun j ↦ w j) (Fin.ext (Nat.add_sub_cancel _ _))
  right_inv p := by
    ext i
    change (if h : i.1 = 0 then p ⟨0, by omega⟩ else p ⟨i.1 - 1 + 1, by omega⟩) = p i
    split_ifs with h <;> exact congrArg (fun j ↦ p j) (Fin.ext (by dsimp; omega))
  continuous_toFun :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm.continuous.comp
      (continuous_pi fun i ↦ by
        split_ifs
        · exact continuous_fst
        · exact (EuclideanSpace.proj (⟨i.1 - 1, by omega⟩ : Fin (n - 1))).continuous.comp
            continuous_snd)
  continuous_invFun := (fstCoordCLM hn).continuous.prodMk (tailCoordsCLM hn).continuous

/-- Evaluating `(Papers.arxiv_2104_14448.prodToEuclideanCLE hn).symm` splits a point into its
first and tail coordinates. -/
@[simp]
theorem prodToEuclideanCLE_symm_apply {n : ℕ} (hn : 2 ≤ n) (p : EuclideanSpace ℂ (Fin n)) :
    (prodToEuclideanCLE hn).symm p = (fstCoordCLM hn p, tailCoordsCLM hn p) := by
  rfl

/-- Projecting `Papers.arxiv_2104_14448.prodToEuclideanCLE hn (z, w)` to its first coordinate
recovers `z`. -/
@[simp]
theorem fstCoordCLM_prodToEuclideanCLE {n : ℕ} (hn : 2 ≤ n) (z : ℂ)
    (w : EuclideanSpace ℂ (Fin (n - 1))) :
    fstCoordCLM hn (prodToEuclideanCLE hn (z, w)) = z := by
  have h := congrArg Prod.fst ((prodToEuclideanCLE hn).symm_apply_apply (z, w))
  simpa only [prodToEuclideanCLE_symm_apply] using h

/-- Projecting `Papers.arxiv_2104_14448.prodToEuclideanCLE hn (z, w)` to its tail coordinates
recovers `w`. -/
@[simp]
theorem tailCoordsCLM_prodToEuclideanCLE {n : ℕ} (hn : 2 ≤ n) (z : ℂ)
    (w : EuclideanSpace ℂ (Fin (n - 1))) :
    tailCoordsCLM hn (prodToEuclideanCLE hn (z, w)) = w := by
  have h := congrArg Prod.snd ((prodToEuclideanCLE hn).symm_apply_apply (z, w))
  simpa only [prodToEuclideanCLE_symm_apply] using h

/-- Reassembling the first and tail coordinates of `p` via
`Papers.arxiv_2104_14448.prodToEuclideanCLE` recovers `p`. -/
@[simp]
theorem prodToEuclideanCLE_fst_tail {n : ℕ} (hn : 2 ≤ n) (p : EuclideanSpace ℂ (Fin n)) :
    prodToEuclideanCLE hn (fstCoordCLM hn p, tailCoordsCLM hn p) = p :=
  (prodToEuclideanCLE hn).apply_symm_apply p

/-- Pythagorean identity splitting `‖p‖ ^ 2` into the first coordinate and tail coordinates. -/
theorem norm_sq_eq_fst_add_tail {n : ℕ} (hn : 2 ≤ n) (p : EuclideanSpace ℂ (Fin n)) :
    ‖p‖ ^ 2 = ‖fstCoordCLM hn p‖ ^ 2 + ‖tailCoordsCLM hn p‖ ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
  rfl

/-- Norm-squared formula for `Papers.arxiv_2104_14448.prodToEuclideanCLE hn (z, w)`. -/
theorem norm_sq_prodToEuclideanCLE {n : ℕ} (hn : 2 ≤ n) (z : ℂ)
    (w : EuclideanSpace ℂ (Fin (n - 1))) :
    ‖prodToEuclideanCLE hn (z, w)‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_sq_eq_fst_add_tail hn, fstCoordCLM_prodToEuclideanCLE, tailCoordsCLM_prodToEuclideanCLE]

/-- For `2 ≤ n` and any `0 ≤ r`, there exists a vector `w₀` in `EuclideanSpace ℂ (Fin (n - 1))`
of Euclidean norm `r`. -/
theorem exists_norm_eq_in_tail {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    ∃ w₀ : EuclideanSpace ℂ (Fin (n - 1)), ‖w₀‖ = r := by
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  refine ⟨EuclideanSpace.single i₀ (r : ℂ), ?_⟩
  have hsq : ‖EuclideanSpace.single i₀ (r : ℂ)‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i₀ (fun _ _ hji ↦ by simp [hji])
      (fun hi ↦ (hi (Finset.mem_univ _)).elim)]
    simp
  nlinarith [norm_nonneg (EuclideanSpace.single i₀ (r : ℂ))]

end EuclideanSplitting

/-! ### Dense outer circle approximation sequence -/

section CircleApprox

/-- The outer circle approximation point `(1 + (j + 1)⁻¹) * exp (I * θ j)` in `ℂ`. -/
noncomputable def circleApproxPt (θ : ℕ → ℝ) (j : ℕ) : ℂ :=
  ((1 + ((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))

/-- Unfolding formula for `Papers.arxiv_2104_14448.circleApproxPt`. -/
theorem circleApproxPt_def (θ : ℕ → ℝ) (j : ℕ) :
    circleApproxPt θ j =
      ((1 + ((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)) := by
  rfl

/-- The modulus of `Papers.arxiv_2104_14448.circleApproxPt θ j` equals `1 + (j + 1)⁻¹`. -/
@[simp]
theorem norm_circleApproxPt (θ : ℕ → ℝ) (j : ℕ) :
    ‖circleApproxPt θ j‖ = 1 + ((j : ℝ) + 1)⁻¹ := by
  rw [circleApproxPt_def, norm_mul, Complex.norm_of_nonneg (by positivity), mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Every point `Papers.arxiv_2104_14448.circleApproxPt θ j` lies strictly outside the closed
unit disc. -/
theorem one_lt_norm_circleApproxPt (θ : ℕ → ℝ) (j : ℕ) : 1 < ‖circleApproxPt θ j‖ := by
  rw [norm_circleApproxPt]
  have hpos : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ := by positivity
  linarith

/-- Every point `Papers.arxiv_2104_14448.circleApproxPt θ j` has modulus at most `2`. -/
theorem norm_circleApproxPt_le_two (θ : ℕ → ℝ) (j : ℕ) : ‖circleApproxPt θ j‖ ≤ 2 := by
  rw [norm_circleApproxPt]
  have hle : ((j : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
  linarith

/-- For any angle sequence `θ : ℕ → ℝ`, `Papers.arxiv_2104_14448.circleApproxPt θ` is injective
because the moduli `1 + (j + 1)⁻¹` are strictly decreasing. -/
theorem circleApproxPt_injective (θ : ℕ → ℝ) : Function.Injective (circleApproxPt θ) := by
  intro j k hjk
  have hnorm : ‖circleApproxPt θ j‖ = ‖circleApproxPt θ k‖ := congrArg norm hjk
  rw [norm_circleApproxPt, norm_circleApproxPt] at hnorm
  have hinv : ((j : ℝ) + 1)⁻¹ = ((k : ℝ) + 1)⁻¹ := by linarith
  have hcast : (j : ℝ) + 1 = (k : ℝ) + 1 := inv_injective hinv
  exact Nat.cast_injective (by linarith : (j : ℝ) = (k : ℝ))

private lemma exists_angle_Icc_two_pi_of_mem_sphere {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ∃ φ ∈ Icc (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * (φ : ℂ)) = ζ := by
  have hnorm : ‖ζ‖ = 1 := by simpa using hζ
  have harg := Complex.arg_mem_Ioc ζ
  by_cases hnn : 0 ≤ Complex.arg ζ
  · refine ⟨Complex.arg ζ, ⟨hnn, by linarith [harg.2, Real.pi_pos]⟩, ?_⟩
    rw [mul_comm Complex.I]
    simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I ζ
  · refine ⟨Complex.arg ζ + 2 * Real.pi, ⟨by linarith [harg.1, Real.pi_pos], by linarith⟩, ?_⟩
    rw [mul_comm Complex.I, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I ζ

private lemma norm_exp_I_mul_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have hfac : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) *
        (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfac, norm_mul, mul_comm Complex.I (b : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

/-- If the angle sequence `θ : ℕ → ℝ` is dense in `[0, 2π]`, then for every cutoff `N : ℕ`, the
unit circle `sphere 0 1` lies in the closure of the tail `{circleApproxPt θ j | j ≥ N}`. -/
theorem sphere_subset_closure_circleApproxPt_tail {θ : ℕ → ℝ}
    (hθ_dense : Icc (0 : ℝ) (2 * Real.pi) ⊆ closure (Set.range θ)) (N : ℕ) :
    sphere (0 : ℂ) 1 ⊆ closure {z | ∃ j ≥ N, circleApproxPt θ j = z} := by
  intro ζ hζ
  obtain ⟨φ, hφ_mem, hφ_eq⟩ := exists_angle_Icc_two_pi_of_mem_sphere hζ
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  let N' : ℕ := max N M
  have hN'_inv : ((N' : ℝ) + 1)⁻¹ < ε / 2 := by
    have hN'_pos : (0 : ℝ) < (N' : ℝ) + 1 := by positivity
    have hgt : 2 / ε < (N' : ℝ) + 1 := by
      have hMN' : (M : ℝ) ≤ (N' : ℝ) := Nat.cast_le.2 (le_max_right N M)
      linarith
    rw [inv_lt_iff_one_lt_mul₀ hN'_pos]
    have hmul := mul_lt_mul_of_pos_right hgt (half_pos hε)
    have hsimp : 2 / ε * (ε / 2) = 1 := by field_simp [hε.ne']
    linarith
  let r : ℝ := min (ε / 2) Real.pi
  have hr_pos : 0 < r := lt_min (half_pos hε) Real.pi_pos
  have hr_le_eps : r ≤ ε / 2 := min_le_left _ _
  have hr_le_pi : r ≤ Real.pi := min_le_right _ _
  have hex_Ioo : ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ Icc (0 : ℝ) (2 * Real.pi) ∧
      Ioo a b ⊆ ball φ (ε / 2) := by
    by_cases hφ_le : φ ≤ Real.pi
    · refine ⟨φ, φ + r, by linarith, fun x hx ↦ ⟨by linarith [hφ_mem.1, hx.1], by linarith [hx.2]⟩,
        fun x hx ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hx.1)]
      linarith [hx.2]
    · refine ⟨φ - r, φ, by linarith, fun x hx ↦ ⟨by linarith [hx.1], by linarith [hφ_mem.2, hx.2]⟩,
        fun x hx ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 hx.2)]
      linarith [hx.1]
  obtain ⟨a, b, hab, hIoo_Icc, hIoo_ball⟩ := hex_Ioo
  let F : Finset ℝ := (Finset.range N').image θ
  obtain ⟨x, hx⟩ := ((Set.Ioo_infinite hab).sdiff F.finite_toSet).nonempty
  have hopen : IsOpen (Ioo a b \ (F : Set ℝ)) := isOpen_Ioo.sdiff F.finite_toSet.isClosed
  obtain ⟨y, hy_open, j, rfl⟩ := mem_closure_iff.1 (hθ_dense (hIoo_Icc hx.1)) _ hopen hx
  have hj_ge_N' : N' ≤ j := by
    by_contra! hlt
    exact hy_open.2 (Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hlt, rfl⟩))
  refine ⟨circleApproxPt θ j, ⟨j, (le_max_left N M).trans hj_ge_N', rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, ← hφ_eq]
  have hstep1 : ‖circleApproxPt θ j - Complex.exp (Complex.I * (θ j : ℂ))‖ =
      ((j : ℝ) + 1)⁻¹ := by
    have hsub : circleApproxPt θ j - Complex.exp (Complex.I * (θ j : ℂ)) =
        ((((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)) := by
      rw [circleApproxPt_def, Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul,
        add_sub_cancel_left]
    rw [hsub, norm_mul, Complex.norm_of_nonneg (by positivity), mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hj_inv : ((j : ℝ) + 1)⁻¹ ≤ ((N' : ℝ) + 1)⁻¹ :=
    inv_anti₀ (by positivity) (by have : (N' : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 hj_ge_N'; linarith)
  have hstep2 : ‖Complex.exp (Complex.I * (θ j : ℂ)) - Complex.exp (Complex.I * (φ : ℂ))‖ <
      ε / 2 :=
    (norm_exp_I_mul_sub_le (θ j) φ).trans_lt
      (by simpa [Metric.mem_ball, Real.dist_eq] using hIoo_ball hy_open.1)
  have htri := norm_sub_le_norm_sub_add_norm_sub (circleApproxPt θ j)
    (Complex.exp (Complex.I * (θ j : ℂ))) (Complex.exp (Complex.I * (φ : ℂ)))
  linarith

/-- If `θ : ℕ → ℝ` is dense in `[0, 2π]`, then the unit circle `sphere 0 1` lies in the closure
of `Set.range (Papers.arxiv_2104_14448.circleApproxPt θ)`. -/
theorem sphere_subset_closure_range_circleApproxPt {θ : ℕ → ℝ}
    (hθ_dense : Icc (0 : ℝ) (2 * Real.pi) ⊆ closure (Set.range θ)) :
    sphere (0 : ℂ) 1 ⊆ closure (Set.range (circleApproxPt θ)) := by
  have h := sphere_subset_closure_circleApproxPt_tail hθ_dense 0
  have heq : {z | ∃ j ≥ 0, circleApproxPt θ j = z} = Set.range (circleApproxPt θ) := by
    ext z; simp
  rwa [heq] at h

/-- There exists a sequence `θ : ℕ → ℝ` taking values in `[0, 2π]` whose range is dense in
`[0, 2π]`. -/
theorem exists_dense_seq_Icc_two_pi :
    ∃ θ : ℕ → ℝ, (∀ j, θ j ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      Icc (0 : ℝ) (2 * Real.pi) ⊆ closure (Set.range θ) := by
  let S := Icc (0 : ℝ) (2 * Real.pi)
  have : Nonempty S := ⟨⟨0, left_mem_Icc.2 Real.two_pi_pos.le⟩⟩
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq S
  refine ⟨fun j ↦ (s j : ℝ), fun j ↦ (s j).2, fun x hx ↦ ?_⟩
  have hrange : (Subtype.val : S → ℝ) '' Set.range s = Set.range (fun j ↦ (s j : ℝ)) := by
    ext y; simp
  rw [← hrange]
  exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨x, hx⟩, hs ⟨x, hx⟩, rfl⟩

end CircleApprox

/-! ### Weighted logarithmic potential series on `ℂ` -/

section LogPotential

/-- Positive part of the weighted logarithmic potential series `∑' j, δ j * max (log ‖z - a j‖) 0`.
-/
noncomputable def logPotentialPos (a : ℕ → ℂ) (δ : ℕ → ℝ) (z : ℂ) : ℝ :=
  ∑' j : ℕ, δ j * max (Real.log ‖z - a j‖) 0

/-- Negative part of the weighted logarithmic potential series in `ℝ≥0∞`,
`∑' j, ofReal (δ j) * (-ENNReal.log (ofReal ‖z - a j‖)).toENNReal`. -/
noncomputable def logPotentialNeg (a : ℕ → ℂ) (δ : ℕ → ℝ) (z : ℂ) : ℝ≥0∞ :=
  ∑' j : ℕ, ENNReal.ofReal (δ j) * (-ENNReal.log (ENNReal.ofReal ‖z - a j‖)).toENNReal

/-- The `EReal`-valued weighted logarithmic potential series
`σ(z) = (logPotentialPos a δ z : EReal) - (logPotentialNeg a δ z : EReal)`. -/
noncomputable def logPotentialSeries (a : ℕ → ℂ) (δ : ℕ → ℝ) (z : ℂ) : EReal :=
  (logPotentialPos a δ z : EReal) - (logPotentialNeg a δ z : EReal)

/-- `Papers.arxiv_2104_14448.logPotentialSeries a δ z` is always strictly less than `⊤`. -/
theorem logPotentialSeries_lt_top (a : ℕ → ℂ) (δ : ℕ → ℝ) (z : ℂ) :
    logPotentialSeries a δ z < ⊤ := by
  unfold logPotentialSeries
  induction h : logPotentialNeg a δ z using ENNReal.recTopCoe with
  | top => simp
  | coe x =>
    rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub]
    exact EReal.coe_lt_top _

/-- At any pole `z = a k` with positive weight `0 < δ k`,
`Papers.arxiv_2104_14448.logPotentialSeries a δ z = ⊥`. -/
theorem logPotentialSeries_eq_bot_of_eq {a : ℕ → ℂ} {δ : ℕ → ℝ} {z : ℂ} {k : ℕ}
    (hδk : 0 < δ k) (hz : z = a k) :
    logPotentialSeries a δ z = ⊥ := by
  have hneg : logPotentialNeg a δ z = ⊤ := by
    refine top_unique ?_
    have hk : ENNReal.ofReal (δ k) * (-ENNReal.log (ENNReal.ofReal ‖z - a k‖)).toENNReal = ⊤ := by
      rw [hz, sub_self, norm_zero, ENNReal.ofReal_zero, ENNReal.log_zero, EReal.neg_bot,
        EReal.toENNReal_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hδk).ne']
    exact hk ▸ le_tsum (fun j ↦
      ENNReal.ofReal (δ j) * (-ENNReal.log (ENNReal.ofReal ‖z - a j‖)).toENNReal) k
  unfold logPotentialSeries
  rw [hneg]
  simp

private lemma neg_coe_ennreal_add (x y : ℝ≥0∞) :
    -(((x + y : ℝ≥0∞) : EReal)) = -(x : EReal) + -(y : EReal) := by
  induction x using ENNReal.recTopCoe with
  | top => simp
  | coe a =>
    induction y using ENNReal.recTopCoe with
    | top => simp
    | coe b =>
      rw [← ENNReal.coe_add, EReal.coe_nnreal_eq_coe_real, EReal.coe_nnreal_eq_coe_real,
        EReal.coe_nnreal_eq_coe_real, NNReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg,
        ← EReal.coe_neg, ← EReal.coe_add]
      congr 1; ring

private lemma neg_coe_ennreal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    -(((∑ i ∈ s, f i : ℝ≥0∞) : EReal)) = ∑ i ∈ s, -(f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, neg_coe_ennreal_add, ih]

private lemma coe_add_neg_ofReal_sub_add (A B : ℝ) (hBA : B ≤ A) (e : ℝ≥0∞) :
    (A : EReal) + -(((ENNReal.ofReal (A - B) + e : ℝ≥0∞) : EReal)) =
      (B : EReal) - (e : EReal) := by
  induction e using ENNReal.recTopCoe with
  | top => simp
  | coe t =>
    rw [neg_coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left (sub_nonneg.2 hBA),
      EReal.coe_nnreal_eq_coe_real, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add,
      ← EReal.coe_add, ← EReal.coe_sub]
    congr 1; ring

private lemma neg_shifted_term_eq {d x C : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (hC : 1 ≤ C)
    (hxC : x ≤ C) :
    -(((ENNReal.ofReal (d * (Real.log C - max (Real.log x) 0)) +
          ENNReal.ofReal d * (-ENNReal.log (ENNReal.ofReal x)).toENNReal : ℝ≥0∞) : EReal)) =
      (d : EReal) * (ENNReal.log (ENNReal.ofReal x) - (Real.log C : EReal)) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [Real.log_zero, max_self, sub_zero, ENNReal.ofReal_zero, ENNReal.log_zero, EReal.neg_bot,
      EReal.toENNReal_top, show (⊥ : EReal) - (Real.log C : EReal) = ⊥ by simp [sub_eq_add_neg]]
    rcases hd.eq_or_lt with rfl | hd_pos
    · simp
    · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hd_pos).ne', add_top, EReal.coe_ennreal_top,
        EReal.neg_top, EReal.coe_mul_bot_of_pos hd_pos]
  · have hlogC_nn : 0 ≤ Real.log C := Real.log_nonneg hC
    have hlog_le : Real.log x ≤ Real.log C := Real.log_le_log hx_pos hxC
    have hdiff_nn : 0 ≤ d * (Real.log C - Real.log x) := mul_nonneg hd (sub_nonneg.2 hlog_le)
    rw [ENNReal.log_ofReal_of_pos hx_pos, ← EReal.coe_neg, EReal.real_coe_toENNReal]
    have hsum_eq : ENNReal.ofReal (d * (Real.log C - max (Real.log x) 0)) +
        ENNReal.ofReal d * ENNReal.ofReal (-Real.log x) =
        ENNReal.ofReal (d * (Real.log C - Real.log x)) := by
      rcases le_total (Real.log x) 0 with h | h
      · rw [max_eq_right h, sub_zero, ← ENNReal.ofReal_mul hd,
          ← ENNReal.ofReal_add (mul_nonneg hd hlogC_nn) (mul_nonneg hd (neg_nonneg.2 h))]
        congr 1; ring
      · rw [max_eq_left h, ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), mul_zero, add_zero]
    rw [hsum_eq, EReal.coe_ennreal_ofReal, max_eq_left hdiff_nn, ← EReal.coe_neg, ← EReal.coe_sub,
      ← EReal.coe_mul]
    congr 1; ring

private lemma summable_logPotentialPos_terms {a : ℕ → ℂ} {δ : ℕ → ℝ} {z : ℂ} {B : ℝ}
    (hδ_nn : ∀ j, 0 ≤ δ j) (hδ_sum : Summable δ) (hB : 1 ≤ B) (hle : ∀ j, ‖z - a j‖ ≤ B) :
    Summable fun j : ℕ ↦ δ j * max (Real.log ‖z - a j‖) 0 := by
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hδ_nn j) (le_max_right _ _))
    (fun j ↦ mul_le_mul_of_nonneg_left ?_ (hδ_nn j)) (hδ_sum.mul_right (Real.log B))
  refine max_le ?_ (Real.log_nonneg hB)
  rcases eq_or_lt_of_le (norm_nonneg (z - a j)) with h0 | hpos
  · rw [← h0, Real.log_zero]; exact Real.log_nonneg hB
  · exact Real.log_le_log hpos (hle j)

private lemma isPlurisubharmonicOn_logPotentialSeries_ball {a : ℕ → ℂ} {δ : ℕ → ℝ} {R R₀ : ℝ}
    (ha : ∀ j, ‖a j‖ ≤ R) (hδ_nn : ∀ j, 0 ≤ δ j) (hδ_sum : Summable δ) :
    IsPlurisubharmonicOn (logPotentialSeries a δ) (ball (0 : ℂ) R₀) := by
  let C : ℝ := max 2 (R₀ + |R| + 1)
  have hC_ge_one : 1 ≤ C := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  have hlogC_nn : 0 ≤ Real.log C := Real.log_nonneg hC_ge_one
  have hbound : ∀ z ∈ ball (0 : ℂ) R₀, ∀ j : ℕ, ‖z - a j‖ ≤ C := fun z hz j ↦ by
    have hz_lt : ‖z‖ < R₀ := by simpa [Metric.mem_ball] using hz
    linarith [norm_sub_le z (a j), ha j, le_abs_self R, le_max_right (2 : ℝ) (R₀ + |R| + 1)]
  let term : ℕ → ℂ → EReal := fun j z ↦
    (δ j : EReal) * (ENNReal.log (ENNReal.ofReal ‖z - a j‖) - (Real.log C : EReal))
  have hterm_psh : ∀ j : ℕ, IsPlurisubharmonicOn (term j) (ball (0 : ℂ) R₀) := fun j ↦ by
    have hlog_psh : IsPlurisubharmonicOn (fun z : ℂ ↦ ENNReal.log (ENNReal.ofReal ‖z - a j‖))
        (ball (0 : ℂ) R₀) :=
      isPlurisubharmonicOn_log_ofReal_norm isOpen_ball
        (differentiableOn_id.sub (differentiableOn_const (a j)))
    have hsub_psh : IsPlurisubharmonicOn
        (fun z : ℂ ↦ ENNReal.log (ENNReal.ofReal ‖z - a j‖) - (Real.log C : EReal))
        (ball (0 : ℂ) R₀) :=
      (hlog_psh.add (isPlurisubharmonicOn_coe_const (-Real.log C) (ball (0 : ℂ) R₀))).congr
        fun z _ ↦ by simp [sub_eq_add_neg, EReal.coe_neg]
    exact hsub_psh.const_mul (hδ_nn j)
  have hterm_nonpos : ∀ j : ℕ, ∀ z ∈ ball (0 : ℂ) R₀, term j z ≤ 0 := fun j z hz ↦ by
    have hlog_le : ENNReal.log (ENNReal.ofReal ‖z - a j‖) ≤ (Real.log C : EReal) := by
      rw [← ENNReal.log_ofReal_of_pos (by linarith : 0 < C)]
      exact ENNReal.log_le_log (ENNReal.ofReal_le_ofReal (hbound z hz j))
    have hsub_le : ENNReal.log (ENNReal.ofReal ‖z - a j‖) - (Real.log C : EReal) ≤ 0 := by
      rw [sub_eq_add_neg, ← EReal.coe_neg]
      have h1 := add_le_add hlog_le (le_refl ((-Real.log C : ℝ) : EReal))
      rwa [← EReal.coe_add, add_neg_cancel, EReal.coe_zero] at h1
    exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (hδ_nn j)) hsub_le
  let u : ℕ → ℂ → EReal := fun N z ↦ ∑ j ∈ Finset.range N, term j z
  have hu_psh : ∀ N : ℕ, IsPlurisubharmonicOn (u N) (ball (0 : ℂ) R₀) := fun N ↦ by
    induction N with
    | zero => simpa [u] using isPlurisubharmonicOn_coe_const 0 (ball (0 : ℂ) R₀)
    | succ N ih =>
      exact (ih.add (hterm_psh N)).congr fun z _ ↦ by
        simp only [u, Pi.add_apply, Finset.sum_range_succ]
  have hu_anti : ∀ N : ℕ, ∀ z ∈ ball (0 : ℂ) R₀, u (N + 1) z ≤ u N z := fun N z hz ↦ by
    simp only [u, Finset.sum_range_succ]
    exact add_le_of_nonpos_right (hterm_nonpos N z hz)
  let A : ℝ := (∑' j, δ j) * Real.log C
  have hshift_psh : IsPlurisubharmonicOn (fun z : ℂ ↦ (A : EReal) + ⨅ N : ℕ, u N z)
      (ball (0 : ℂ) R₀) :=
    ((isPlurisubharmonicOn_coe_const A (ball (0 : ℂ) R₀)).add
      (isPlurisubharmonicOn_iInf_of_antitone hu_psh hu_anti)).congr fun _ _ ↦ rfl
  refine hshift_psh.congr fun z hz ↦ ?_
  let g : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (δ j * (Real.log C - max (Real.log ‖z - a j‖) 0))
  let h : ℕ → ℝ≥0∞ := fun j ↦
    ENNReal.ofReal (δ j) * (-ENNReal.log (ENNReal.ofReal ‖z - a j‖)).toENNReal
  have hu_eq : ∀ N : ℕ, u N z = -(((∑ j ∈ Finset.range N, (g j + h j) : ℝ≥0∞) : EReal)) := by
    intro N
    rw [neg_coe_ennreal_finset_sum]
    exact Finset.sum_congr rfl fun j _ ↦
      (neg_shifted_term_eq (hδ_nn j) (norm_nonneg _) hC_ge_one (hbound z hz j)).symm
  have hinf_eq : (⨅ N : ℕ, u N z) = -(((∑' j, (g j + h j) : ℝ≥0∞) : EReal)) := by
    simp_rw [hu_eq]
    rw [← EReal.neg_iSup, ← EReal.coe_ennreal_iSup, ← ENNReal.tsum_eq_iSup_nat]
  have hpos_sum : Summable fun j : ℕ ↦ δ j * max (Real.log ‖z - a j‖) 0 :=
    summable_logPotentialPos_terms hδ_nn hδ_sum hC_ge_one (hbound z hz)
  have hdiff_nn : ∀ j : ℕ, 0 ≤ δ j * (Real.log C - max (Real.log ‖z - a j‖) 0) := fun j ↦ by
    refine mul_nonneg (hδ_nn j) (sub_nonneg.2 (max_le ?_ hlogC_nn))
    rcases eq_or_lt_of_le (norm_nonneg (z - a j)) with h0 | hpos
    · rw [← h0, Real.log_zero]; exact hlogC_nn
    · exact Real.log_le_log hpos (hbound z hz j)
  have hfun : (fun j : ℕ ↦ δ j * (Real.log C - max (Real.log ‖z - a j‖) 0)) =
      fun j ↦ δ j * Real.log C - δ j * max (Real.log ‖z - a j‖) 0 := funext fun _ ↦ by ring
  have hdiff_sum : Summable fun j : ℕ ↦ δ j * (Real.log C - max (Real.log ‖z - a j‖) 0) :=
    hfun ▸ (hδ_sum.mul_right (Real.log C)).sub hpos_sum
  have hdiff_tsum : (∑' j, δ j * (Real.log C - max (Real.log ‖z - a j‖) 0)) =
      A - logPotentialPos a δ z := by
    rw [hfun, (hδ_sum.mul_right (Real.log C)).tsum_sub hpos_sum, tsum_mul_right]; rfl
  have hg_tsum : (∑' j, g j) = ENNReal.ofReal (A - logPotentialPos a δ z) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hdiff_nn hdiff_sum, hdiff_tsum]
  have hB_le_A : logPotentialPos a δ z ≤ A := by
    have : 0 ≤ A - logPotentialPos a δ z := hdiff_tsum ▸ tsum_nonneg hdiff_nn
    linarith
  dsimp only
  rw [hinf_eq, tsum_add, hg_tsum]
  exact coe_add_neg_ofReal_sub_add A (logPotentialPos a δ z) hB_le_A (logPotentialNeg a δ z)

/-- If the centers `a : ℕ → ℂ` are bounded and `δ : ℕ → ℝ` is nonnegative and summable, then
`Papers.arxiv_2104_14448.logPotentialSeries a δ` is plurisubharmonic on all of `ℂ`. -/
theorem isPlurisubharmonicOn_logPotentialSeries {a : ℕ → ℂ} {δ : ℕ → ℝ}
    (ha : ∃ R : ℝ, ∀ j, ‖a j‖ ≤ R) (hδ_nn : ∀ j, 0 ≤ δ j) (hδ_sum : Summable δ) :
    IsPlurisubharmonicOn (logPotentialSeries a δ) univ := by
  obtain ⟨R, hR⟩ := ha
  refine isPlurisubharmonicOn_of_locally isOpen_univ fun z _ ↦ ?_
  refine ⟨ball (0 : ℂ) (‖z‖ + 1), isOpen_ball, ?_, subset_univ _,
    isPlurisubharmonicOn_logPotentialSeries_ball hR hδ_nn hδ_sum⟩
  simp [Metric.mem_ball]

/-- Upper bound for `Papers.arxiv_2104_14448.logPotentialSeries a δ z` when `‖z - a j‖ ≤ B`
(`1 ≤ B`) for all `j`. -/
theorem logPotentialSeries_le_of_norm_sub_le {a : ℕ → ℂ} {δ : ℕ → ℝ} {z : ℂ} {B : ℝ}
    (hδ_nn : ∀ j, 0 ≤ δ j) (hδ_sum : Summable δ) (hB : 1 ≤ B) (hle : ∀ j, ‖z - a j‖ ≤ B) :
    logPotentialSeries a δ z ≤ (((∑' j, δ j) * Real.log B : ℝ) : EReal) := by
  have hpos_sum : Summable fun j : ℕ ↦ δ j * max (Real.log ‖z - a j‖) 0 :=
    summable_logPotentialPos_terms hδ_nn hδ_sum hB hle
  have hpos_le : logPotentialPos a δ z ≤ (∑' j, δ j) * Real.log B := by
    rw [← tsum_mul_right]
    refine hpos_sum.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left ?_ (hδ_nn j))
      (hδ_sum.mul_right (Real.log B))
    refine max_le ?_ (Real.log_nonneg hB)
    rcases eq_or_lt_of_le (norm_nonneg (z - a j)) with h0 | hpos
    · rw [← h0, Real.log_zero]; exact Real.log_nonneg hB
    · exact Real.log_le_log hpos (hle j)
  have hsub_le : logPotentialSeries a δ z ≤ (logPotentialPos a δ z : EReal) := by
    unfold logPotentialSeries
    exact (EReal.sub_le_sub le_rfl (EReal.coe_ennreal_nonneg _)).trans_eq (sub_zero _)
  exact hsub_le.trans (EReal.coe_le_coe_iff.2 hpos_le)

/-- Lower bound for `Papers.arxiv_2104_14448.logPotentialSeries a δ z` when
`0 < ρ j ≤ min 1 ‖z - a j‖` and `∑' j, δ j * (-Real.log (ρ j))` converges. -/
theorem le_logPotentialSeries_of_norm_sub_ge {a : ℕ → ℂ} {δ : ℕ → ℝ} {z : ℂ} {ρ : ℕ → ℝ}
    (hδ_nn : ∀ j, 0 ≤ δ j) (hρ_pos : ∀ j, 0 < ρ j) (hρ_le : ∀ j, ρ j ≤ 1)
    (hsum : Summable fun j : ℕ ↦ δ j * (-Real.log (ρ j)))
    (hge : ∀ j, ρ j ≤ ‖z - a j‖) :
    ((-(∑' j, δ j * (-Real.log (ρ j))) : ℝ) : EReal) ≤ logPotentialSeries a δ z := by
  have hpos_nn : 0 ≤ logPotentialPos a δ z :=
    tsum_nonneg fun j ↦ mul_nonneg (hδ_nn j) (le_max_right _ _)
  have hneg_term_nn : ∀ j : ℕ, 0 ≤ δ j * (-Real.log (ρ j)) := fun j ↦
    mul_nonneg (hδ_nn j) (neg_nonneg.2 (Real.log_nonpos (hρ_pos j).le (hρ_le j)))
  have hneg_le : logPotentialNeg a δ z ≤ ENNReal.ofReal (∑' j, δ j * (-Real.log (ρ j))) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hneg_term_nn hsum]
    refine tsum_le_tsum fun j ↦ ?_
    have hz_pos : 0 < ‖z - a j‖ := (hρ_pos j).trans_le (hge j)
    rw [ENNReal.log_ofReal_of_pos hz_pos, ← EReal.coe_neg, EReal.real_coe_toENNReal,
      ← ENNReal.ofReal_mul (hδ_nn j)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (neg_le_neg (Real.log_le_log (hρ_pos j) (hge j))) (hδ_nn j))
  have htsum_nn : 0 ≤ ∑' j, δ j * (-Real.log (ρ j)) := tsum_nonneg hneg_term_nn
  unfold logPotentialSeries
  calc
    ((-(∑' j, δ j * (-Real.log (ρ j))) : ℝ) : EReal)
        = (0 : EReal) - ((∑' j, δ j * (-Real.log (ρ j)) : ℝ) : EReal) := by
          rw [EReal.coe_neg, zero_sub]
    _ = (0 : EReal) - (ENNReal.ofReal (∑' j, δ j * (-Real.log (ρ j))) : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left htsum_nn]
    _ ≤ (logPotentialPos a δ z : EReal) - (logPotentialNeg a δ z : EReal) :=
          EReal.sub_le_sub (EReal.coe_nonneg.2 hpos_nn)
            (EReal.coe_ennreal_le_coe_ennreal_iff.2 hneg_le)

/-- Strict positivity of `Papers.arxiv_2104_14448.logPotentialSeries a δ z` when every
`‖z - a j‖ > 1` and at least one weight `δ j₀` is positive. -/
theorem logPotentialSeries_pos_of_one_lt_norm_sub {a : ℕ → ℂ} {δ : ℕ → ℝ} {z : ℂ}
    (hδ_nn : ∀ j, 0 ≤ δ j) (hδ_sum : Summable δ) (ha : ∃ R : ℝ, ∀ j, ‖a j‖ ≤ R)
    (hδ_pos : ∃ j₀, 0 < δ j₀) (hgt : ∀ j, 1 < ‖z - a j‖) :
    (0 : EReal) < logPotentialSeries a δ z := by
  obtain ⟨R, hR⟩ := ha
  obtain ⟨j₀, hj₀⟩ := hδ_pos
  have hneg_zero : logPotentialNeg a δ z = 0 := by
    refine tsum_eq_zero_iff.2 fun j ↦ ?_
    have hpos : 0 < ‖z - a j‖ := zero_lt_one.trans (hgt j)
    have hneg_le : -Real.log ‖z - a j‖ ≤ 0 := by linarith [Real.log_pos (hgt j)]
    rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_neg, EReal.real_coe_toENNReal,
      ENNReal.ofReal_of_nonpos hneg_le, mul_zero]
  have hpos_sum : Summable fun j : ℕ ↦ δ j * max (Real.log ‖z - a j‖) 0 :=
    summable_logPotentialPos_terms (B := max 1 (‖z‖ + |R|)) hδ_nn hδ_sum (le_max_left _ _)
      fun j ↦ ((norm_sub_le z (a j)).trans (by linarith [hR j, le_abs_self R])).trans
        (le_max_right _ _)
  have hpos_gt : 0 < logPotentialPos a δ z :=
    hpos_sum.tsum_pos (fun j ↦ mul_nonneg (hδ_nn j) (le_max_right _ _)) j₀
      (mul_pos hj₀ ((Real.log_pos (hgt j₀)).trans_le (le_max_left _ _)))
  unfold logPotentialSeries
  rw [hneg_zero, EReal.coe_ennreal_zero, sub_zero]
  exact EReal.coe_pos.2 hpos_gt

/-- When `a` is bounded and `‖z - a j‖ ≥ ρ j` with `0 < ρ j ≤ 1` and summable
`δ j * (-Real.log (ρ j))`, `Papers.arxiv_2104_14448.logPotentialSeries a δ z` equals the coerced
real `tsum`. -/
theorem logPotentialSeries_eq_tsum_of_norm_sub_ge {a : ℕ → ℂ} {δ : ℕ → ℝ} {z : ℂ} {ρ : ℕ → ℝ}
    (hδ_nn : ∀ j, 0 ≤ δ j) (hδ_sum : Summable δ) (hρ_pos : ∀ j, 0 < ρ j) (hρ_le : ∀ j, ρ j ≤ 1)
    (hsum : Summable fun j : ℕ ↦ δ j * (-Real.log (ρ j)))
    (ha : ∃ R : ℝ, ∀ j, ‖a j‖ ≤ R) (hge : ∀ j, ρ j ≤ ‖z - a j‖) :
    logPotentialSeries a δ z = ((∑' j, δ j * Real.log ‖z - a j‖ : ℝ) : EReal) := by
  obtain ⟨R, hR⟩ := ha
  have hpos_sum : Summable fun j : ℕ ↦ δ j * max (Real.log ‖z - a j‖) 0 :=
    summable_logPotentialPos_terms (B := max 1 (‖z‖ + |R|)) hδ_nn hδ_sum (le_max_left _ _)
      fun j ↦ ((norm_sub_le z (a j)).trans (by linarith [hR j, le_abs_self R])).trans
        (le_max_right _ _)
  let fNeg : ℕ → ℝ := fun j ↦ δ j * max (-Real.log ‖z - a j‖) 0
  have hfNeg_nn : ∀ j, 0 ≤ fNeg j := fun j ↦ mul_nonneg (hδ_nn j) (le_max_right _ _)
  have hfNeg_sum : Summable fNeg :=
    Summable.of_nonneg_of_le hfNeg_nn (fun j ↦ mul_le_mul_of_nonneg_left
      (max_le (neg_le_neg (Real.log_le_log (hρ_pos j) (hge j)))
        (neg_nonneg.2 (Real.log_nonpos (hρ_pos j).le (hρ_le j)))) (hδ_nn j)) hsum
  have hneg_eq : logPotentialNeg a δ z = ENNReal.ofReal (∑' j, fNeg j) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hfNeg_nn hfNeg_sum]
    refine tsum_congr fun j ↦ ?_
    have hz_pos : 0 < ‖z - a j‖ := (hρ_pos j).trans_le (hge j)
    rw [ENNReal.log_ofReal_of_pos hz_pos, ← EReal.coe_neg, EReal.real_coe_toENNReal,
      ← ENNReal.ofReal_mul (hδ_nn j)]
    dsimp only [fNeg]
    rcases le_total (-Real.log ‖z - a j‖) 0 with h | h
    · rw [max_eq_right h, mul_zero, ENNReal.ofReal_zero,
        ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hδ_nn j) h)]
    · rw [max_eq_left h]
  unfold logPotentialSeries
  rw [hneg_eq, EReal.coe_ennreal_ofReal, max_eq_left (tsum_nonneg hfNeg_nn), ← EReal.coe_sub]
  congr 1
  unfold logPotentialPos
  rw [← hpos_sum.tsum_sub hfNeg_sum]
  refine tsum_congr fun j ↦ ?_
  dsimp only [fNeg]
  rcases le_total (Real.log ‖z - a j‖) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring

private lemma exists_weights_logPotential_of_radii (θ : ℕ → ℝ) {ρ : ℕ → ℝ}
    (hρ_pos : ∀ j, 0 < ρ j) (hρ_le : ∀ j, ρ j ≤ 1) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℕ → ℝ, (∀ j, 0 < δ j) ∧ Summable δ ∧
      IsPlurisubharmonicOn (logPotentialSeries (circleApproxPt θ) δ) univ ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        logPotentialSeries (circleApproxPt θ) δ z ≤ ((4 * c : ℝ) : EReal)) ∧
      (∀ z : ℂ, (∀ j, ρ j ≤ ‖z - circleApproxPt θ j‖) →
        ((-(2 * c) : ℝ) : EReal) ≤ logPotentialSeries (circleApproxPt θ) δ z) := by
  let δ : ℕ → ℝ := fun j ↦ c * (1 / 2 : ℝ) ^ j / (1 + (-Real.log (ρ j)))
  have hneg_log_nn : ∀ j : ℕ, 0 ≤ -Real.log (ρ j) := fun j ↦
    neg_nonneg.2 (Real.log_nonpos (hρ_pos j).le (hρ_le j))
  have hden_ge : ∀ j : ℕ, 1 ≤ 1 + (-Real.log (ρ j)) := fun j ↦ by linarith [hneg_log_nn j]
  have hδ_pos : ∀ j : ℕ, 0 < δ j := fun j ↦ by
    have hden_pos : 0 < 1 + (-Real.log (ρ j)) := by linarith [hden_ge j]
    dsimp only [δ]
    positivity
  have hgeom : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htsum_half : (∑' j : ℕ, (1 / 2 : ℝ) ^ j) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hδ_le : ∀ j : ℕ, δ j ≤ c * (1 / 2 : ℝ) ^ j := fun j ↦
    div_le_self (by positivity) (hden_ge j)
  have hδ_sum : Summable δ :=
    Summable.of_nonneg_of_le (fun j ↦ (hδ_pos j).le) hδ_le (hgeom.mul_left c)
  refine ⟨δ, hδ_pos, hδ_sum,
    isPlurisubharmonicOn_logPotentialSeries ⟨2, norm_circleApproxPt_le_two θ⟩
      (fun j ↦ (hδ_pos j).le) hδ_sum,
    fun z hz ↦ ?_, fun z hge ↦ ?_⟩
  · have hz_le : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hz
    have hsum_le : (∑' j, δ j) ≤ 2 * c := by
      have hle := hδ_sum.tsum_le_tsum hδ_le (hgeom.mul_left c)
      rw [tsum_mul_left, htsum_half] at hle; linarith
    have hprod_le : (∑' j, δ j) * Real.log 3 ≤ 4 * c := by
      have hlog3_le : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      have htsum_nn : 0 ≤ ∑' j, δ j := tsum_nonneg fun j ↦ (hδ_pos j).le
      have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      nlinarith
    exact (logPotentialSeries_le_of_norm_sub_le (fun j ↦ (hδ_pos j).le) hδ_sum (by norm_num)
      fun j ↦ (norm_sub_le z (circleApproxPt θ j)).trans
        (by linarith [norm_circleApproxPt_le_two θ j])).trans (EReal.coe_le_coe_iff.2 hprod_le)
  · have hterm_le : ∀ j, δ j * (-Real.log (ρ j)) ≤ c * (1 / 2 : ℝ) ^ j := fun j ↦ by
      dsimp only [δ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hden_ge j])]
      exact mul_le_mul_of_nonneg_left (by linarith [hneg_log_nn j]) (by positivity)
    have hterm_nn : ∀ j, 0 ≤ δ j * (-Real.log (ρ j)) := fun j ↦
      mul_nonneg (hδ_pos j).le (hneg_log_nn j)
    have hsum_neg : Summable fun j ↦ δ j * (-Real.log (ρ j)) :=
      Summable.of_nonneg_of_le hterm_nn hterm_le (hgeom.mul_left c)
    have hsum_le : (∑' j, δ j * (-Real.log (ρ j))) ≤ 2 * c := by
      have hle := hsum_neg.tsum_le_tsum hterm_le (hgeom.mul_left c)
      rw [tsum_mul_left, htsum_half] at hle; linarith
    exact (EReal.coe_le_coe_iff.2 (by linarith)).trans
      (le_logPotentialSeries_of_norm_sub_ge (fun j ↦ (hδ_pos j).le) hρ_pos hρ_le hsum_neg hge)

/-- Weight constructor for Section 2: for any angle sequence `θ : ℕ → ℝ`, there exist positive
summable weights `δ` such that `σ = logPotentialSeries (circleApproxPt θ) δ` is plurisubharmonic
on `ℂ` and satisfies `-1 < σ(z) < 1` on `closedBall 0 1`. -/
theorem exists_weights_logPotential_abs_lt_one (θ : ℕ → ℝ) :
    ∃ δ : ℕ → ℝ, (∀ j, 0 < δ j) ∧ Summable δ ∧
      IsPlurisubharmonicOn (logPotentialSeries (circleApproxPt θ) δ) univ ∧
      ∀ z ∈ closedBall (0 : ℂ) 1,
        ((-1 : ℝ) : EReal) < logPotentialSeries (circleApproxPt θ) δ z ∧
          logPotentialSeries (circleApproxPt θ) δ z < (1 : EReal) := by
  let ρ : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
  obtain ⟨δ, hδ_pos, hδ_sum, hpsh, hupper, hlower⟩ := exists_weights_logPotential_of_radii θ
    (ρ := ρ) (fun j ↦ by dsimp only [ρ]; positivity)
    (fun j ↦ inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]))
    (c := 1 / 8) (by norm_num)
  refine ⟨δ, hδ_pos, hδ_sum, hpsh, fun z hz ↦ ⟨?_, ?_⟩⟩
  · have hz_le : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hz
    refine (EReal.coe_lt_coe_iff.2 (by norm_num : (-1 : ℝ) < -(2 * (1 / 8)))).trans_le
      (hlower z fun j ↦ ?_)
    have hrev := norm_sub_norm_le (circleApproxPt θ j) z
    rw [norm_sub_rev, norm_circleApproxPt] at hrev
    dsimp only [ρ]; linarith
  · refine (hupper z hz).trans_lt ?_
    simpa only [EReal.coe_one] using EReal.coe_lt_coe_iff.2 (by norm_num : 4 * (1 / 8 : ℝ) < 1)

/-- Weight constructor for Section 3: given `θ : ℕ → ℝ` and radii `ρ j ∈ (0, 1)`, there exist
positive summable weights `δ` such that `σ = logPotentialSeries (circleApproxPt θ) δ` is
plurisubharmonic on `ℂ`, satisfies `σ(z) < 1 / 4` on `closedBall 0 1`, and satisfies
`-1 ≤ σ(z)` whenever `ρ j ≤ ‖z - circleApproxPt θ j‖` for all `j`. -/
theorem exists_weights_logPotential_sec3 (θ : ℕ → ℝ) {ρ : ℕ → ℝ}
    (hρ : ∀ j, 0 < ρ j ∧ ρ j < 1) :
    ∃ δ : ℕ → ℝ, (∀ j, 0 < δ j) ∧ Summable δ ∧
      IsPlurisubharmonicOn (logPotentialSeries (circleApproxPt θ) δ) univ ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        logPotentialSeries (circleApproxPt θ) δ z < ((1 / 4 : ℝ) : EReal)) ∧
      (∀ z : ℂ, (∀ j, ρ j ≤ ‖z - circleApproxPt θ j‖) →
        ((-1 : ℝ) : EReal) ≤ logPotentialSeries (circleApproxPt θ) δ z) := by
  obtain ⟨δ, hδ_pos, hδ_sum, hpsh, hupper, hlower⟩ :=
    exists_weights_logPotential_of_radii θ (fun j ↦ (hρ j).1) (fun j ↦ (hρ j).2.le)
      (c := 1 / 32) (by norm_num)
  exact ⟨δ, hδ_pos, hδ_sum, hpsh,
    fun z hz ↦ (hupper z hz).trans_lt
      (EReal.coe_lt_coe_iff.2 (by norm_num : 4 * (1 / 32 : ℝ) < 1 / 4)),
    fun z hge ↦ (EReal.coe_le_coe_iff.2 (by norm_num : (-1 : ℝ) ≤ -(2 * (1 / 32)))).trans
      (hlower z hge)⟩

end LogPotential

end Papers.arxiv_2104_14448
