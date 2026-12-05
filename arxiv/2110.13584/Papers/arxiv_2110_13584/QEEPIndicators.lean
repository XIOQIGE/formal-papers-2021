module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Clinton, Johannes Bausch, Joel
   Klassen, Toby Cubitt, "Phase Estimation of Local Hamiltonians on NISQ Hardware",
   arXiv:2110.13584, https://arxiv.org/abs/2110.13584. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13584.PhaseKickback
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QEEP Indicator Functions and Fourier Series Truncation

This module formalizes Section 2.3 (`subsec:qeep`, Problem 1 `prob:qeep`) of
Laura Clinton, Johannes Bausch, Joel Klassen, and Toby Cubitt,
*Phase Estimation of Local Hamiltonians on NISQ Hardware* (`arXiv:2110.13584`).

## Main definitions

* `Papers.arxiv_2110_13584.QEEPIndicator`: indicator function `f : ℝ → [0, 1]` with open
  support in `(-η, η)` satisfying `f(w) + f(w - η) = 1` on `[0, η]` (`prob:qeep`, `main.tex:456`).
* `Papers.arxiv_2110_13584.qeepBinCenter`, `qeepIdealProb`, `qeepTruncatedProb`: bin centers
  `w_j = j η - 1/2`, ideal probabilities `p_j` (`prob:qeep`, `main.tex:461-463`), and Fourier
  truncations `p'_j` (`eq:pApprox`, `main.tex:510`).
* `Papers.arxiv_2110_13584.rectIndicator`, `convIndicator`: rectangular indicator and
  smoothing-kernel convolution (`eq:fConv`, `main.tex:477-483`).

## Main results

* `Papers.arxiv_2110_13584.QEEPIndicator.sum_range_eq_one`: partition of unity
  `∑_{j=0}^M f(λ - w_j) = 1` for `λ ∈ [-1/2, 1/2]` when `M η ≥ 1`, paired with
  `counterexample_closed_support_sum_gt_one`.
* `Papers.arxiv_2110_13584.convIndicator_isQEEPIndicator`: `rect_η * h` is a QEEP indicator
  (`eq:fConv`).
* `Papers.arxiv_2110_13584.qeepIdealProb_hasSum_fourier`, `qeep_truncation_error_le_tail`,
  and `qeep_combined_l1_error_le`: exact Fourier series `p_j = ∑_t F_t^j g(-t)` (`eq:pExact`),
  truncation error bound `‖p_j - p'_j‖ ≤ ∑_{|t|>T} ‖F_t‖` (`eq:fourier-bound1`), and combined
  `ℓ₁` error bound (`eq:qApprox`).
-/

public section

namespace Papers.arxiv_2110_13584

open Matrix Cslib.Quantum MeasureTheory Filter
open scoped Topology ComplexOrder InnerProductSpace

/-! ### QEEP indicator functions and Problem 1 (`prob:qeep`, `main.tex:451-483`) -/

/-- A QEEP bin indicator function `f : ℝ → [0, 1]` of width `η > 0` (`prob:qeep`, `main.tex:456`):
supported inside `(-η, η)` and forming a partition of unity `f(w) + f(w - η) = 1` on `[0, η]`. -/
structure QEEPIndicator (η : ℝ) (f : ℝ → ℝ) : Prop where
  /-- Bin width is strictly positive. -/
  eta_pos : 0 < η
  /-- Values lie in `[0, 1]`. -/
  range_mem : ∀ w, 0 ≤ f w ∧ f w ≤ 1
  /-- Support is contained in `(-η, η)`. -/
  support_open : ∀ w, w ∉ Set.Ioo (-η) η → f w = 0
  /-- Partition of unity on `[0, η]`. -/
  partition : ∀ w ∈ Set.Icc (0 : ℝ) η, f w + f (w - η) = 1

/-- Every QEEP indicator satisfies `f(0) = 1`. -/
theorem QEEPIndicator.apply_zero {η : ℝ} {f : ℝ → ℝ} (hf : QEEPIndicator η f) : f 0 = 1 := by
  have hpart := hf.partition 0 ⟨le_rfl, hf.eta_pos.le⟩
  have hneg : f (0 - η) = 0 := hf.support_open (0 - η) (by simp [Set.mem_Ioo])
  linarith

/-- Bin center `w_j = j η - 1 / 2` (`prob:qeep`, `main.tex:463`). -/
noncomputable def qeepBinCenter (η : ℝ) (j : ℕ) : ℝ := (j : ℝ) * η - 1 / 2

/-- Unfolding identity for `qeepBinCenter`. -/
theorem qeepBinCenter_eq (η : ℝ) (j : ℕ) : qeepBinCenter η j = (j : ℝ) * η - 1 / 2 := by
  rfl

/-- For any `λ ∈ [-1/2, 1/2]` and any `M : ℕ` with `1 ≤ M η` (i.e. `M ≥ ⌈1/η⌉`), the shifted
QEEP indicators over `j = 0, …, M` sum to `1`. -/
theorem QEEPIndicator.sum_range_eq_one {η : ℝ} {f : ℝ → ℝ} (hf : QEEPIndicator η f)
    {M : ℕ} (hM : 1 ≤ (M : ℝ) * η) {lam : ℝ} (hlo : -1 / 2 ≤ lam) (hhi : lam ≤ 1 / 2) :
    ∑ j ∈ Finset.range (M + 1), f (lam - qeepBinCenter η j) = 1 := by
  have hη : 0 < η := hf.eta_pos
  have hnonneg : 0 ≤ (lam + 1 / 2) / η := div_nonneg (by linarith) hη.le
  set k : ℕ := Nat.floor ((lam + 1 / 2) / η)
  have hk_le : (k : ℝ) * η ≤ lam + 1 / 2 := by
    have := Nat.floor_le hnonneg
    exact (le_div_iff₀ hη).mp this
  have hk_lt : lam + 1 / 2 < ((k : ℝ) + 1) * η := by
    have := Nat.lt_floor_add_one ((lam + 1 / 2) / η)
    exact (div_lt_iff₀ hη).mp this
  have hdiff_lo : 0 ≤ lam - qeepBinCenter η k := by
    simp only [qeepBinCenter]; linarith
  have hdiff_hi : lam - qeepBinCenter η k < η := by
    simp only [qeepBinCenter]; linarith
  by_cases hkM : k < M
  · -- Both `k` and `k + 1` lie in `Finset.range (M + 1)`.
    have hmem_k : k ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    have hmem_k1 : k + 1 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    have hother : ∀ j ∈ Finset.range (M + 1), j ≠ k → j ≠ k + 1 →
        f (lam - qeepBinCenter η j) = 0 := by
      intro j _ hjk hjk1
      apply hf.support_open
      simp only [Set.mem_Ioo, qeepBinCenter, not_and_or, not_lt]
      by_cases hjlt : j < k
      · right
        have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjlt
        nlinarith
      · left
        have h1 : (k : ℝ) + 2 ≤ (j : ℝ) := by
          have : k + 2 ≤ j := by omega
          exact_mod_cast this
        nlinarith
    have hsum :
        ∑ j ∈ Finset.range (M + 1), f (lam - qeepBinCenter η j) =
          f (lam - qeepBinCenter η k) + f (lam - qeepBinCenter η (k + 1)) := by
      rw [← Finset.add_sum_erase _ _ hmem_k,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hmem_k1⟩)]
      have hzero :
          ∑ x ∈ (Finset.range (M + 1)).erase k |>.erase (k + 1),
            f (lam - qeepBinCenter η x) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have h1 := Finset.mem_erase.mp hj
        have h2 := Finset.mem_erase.mp h1.2
        exact hother j h2.2 h2.1 h1.1
      rw [hzero, add_zero]
    rw [hsum]
    have hshift : lam - qeepBinCenter η (k + 1) = (lam - qeepBinCenter η k) - η := by
      simp only [qeepBinCenter, Nat.cast_add, Nat.cast_one]; ring
    rw [hshift]
    exact hf.partition _ ⟨hdiff_lo, hdiff_hi.le⟩
  · -- `k = M`, which forces `lam = 1 / 2` and `M * η = 1`, so `lam = qeepBinCenter η M`.
    have hk_eq_M : k = M := by
      have hk_le_M : (k : ℝ) ≤ (M : ℝ) := by nlinarith
      have : k ≤ M := by exact_mod_cast hk_le_M
      omega
    subst hk_eq_M
    have hlam_eq : lam = qeepBinCenter η k := by
      simp only [qeepBinCenter]; linarith
    rw [Finset.sum_eq_single k]
    · rw [hlam_eq, sub_self]
      exact hf.apply_zero
    · intro j hj hjk
      apply hf.support_open
      simp only [Set.mem_Ioo, qeepBinCenter, not_and_or, not_lt]
      have hjlt : j < k := by
        have := Finset.mem_range.mp hj
        omega
      right
      have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjlt
      simp only [qeepBinCenter] at hlam_eq
      nlinarith
    · intro hk'
      exact (hk' (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim

/-- Counterexample showing that if the support condition in `prob:qeep` (`main.tex:456`) only
requires `f(w) = 0` outside the *closed* interval `[-η, η]` (allowing `f(±η) > 0`), then
`f(w) = 1 / 2` on `[-η, η]` satisfies both literal conditions yet
`f(0) + f(η) + f(-η) = 3 / 2 > 1`. -/
theorem counterexample_closed_support_sum_gt_one {η : ℝ} (hη : 0 < η) :
    let f : ℝ → ℝ := fun w ↦ if w ∈ Set.Icc (-η) η then 1 / 2 else 0
    (∀ w, 0 ≤ f w ∧ f w ≤ 1) ∧
    (∀ w, w ∉ Set.Icc (-η) η → f w = 0) ∧
    (∀ w ∈ Set.Icc 0 η, f w + f (w - η) = 1) ∧
    f 0 + f η + f (-η) = 3 / 2 := by
  intro f
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w; dsimp [f]; split_ifs <;> constructor <;> norm_num
  · intro w hw; simp only [f, hw, ite_false]
  · intro w ⟨hw0, hwη⟩
    have h1 : w ∈ Set.Icc (-η) η := ⟨by linarith, hwη⟩
    have h2 : w - η ∈ Set.Icc (-η) η := ⟨by linarith, by linarith⟩
    simp only [f, h1, h2, ite_true]
    norm_num
  · have h0 : (0 : ℝ) ∈ Set.Icc (-η) η := ⟨by linarith, hη.le⟩
    have hp : η ∈ Set.Icc (-η) η := ⟨by linarith, le_rfl⟩
    have hm : -η ∈ Set.Icc (-η) η := ⟨le_rfl, by linarith⟩
    simp only [f, h0, hp, hm, ite_true]
    norm_num

/-- Ideal QEEP probability `p_j = ∑_i f(λ_i - w_j) ⟨λ_i | ρ | λ_i⟩` (`prob:qeep`,
`main.tex:461`). -/
noncomputable def qeepIdealProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H ρ : Matrix ι ι ℂ) (hH : H.IsHermitian) (f : ℝ → ℝ) (η : ℝ) (j : ℕ) : ℝ :=
  ∑ i : ι, f (hH.eigenvalues i - qeepBinCenter η j) *
    (⟪hH.eigenvectorBasis i, ρ.toEuclideanLin (hH.eigenvectorBasis i)⟫_ℂ).re

/-- Unfolding identity for `qeepIdealProb`. -/
theorem qeepIdealProb_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H ρ : Matrix ι ι ℂ) (hH : H.IsHermitian) (f : ℝ → ℝ) (η : ℝ) (j : ℕ) :
    qeepIdealProb H ρ hH f η j =
      ∑ i : ι, f (hH.eigenvalues i - qeepBinCenter η j) *
        (⟪hH.eigenvectorBasis i, ρ.toEuclideanLin (hH.eigenvectorBasis i)⟫_ℂ).re := by
  rfl

/-- For the maximally mixed state `ρ = I / 2^Q`, `p_j = 2^{-Q} ∑_i f(λ_i - w_j)`
(`main.tex:466`). -/
theorem qeepIdealProb_maximallyMixed {Q : ℕ}
    {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ} (hH : H.IsHermitian)
    (f : ℝ → ℝ) (η : ℝ) (j : ℕ) :
    qeepIdealProb H (maximallyMixed Q) hH f η j =
      ((2 ^ Q : ℝ)⁻¹) *
        ∑ i : Fin Q → Bool, f (hH.eigenvalues i - qeepBinCenter η j) := by
  rw [qeepIdealProb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (maximallyMixed Q).toEuclideanLin (hH.eigenvectorBasis i) =
      ((2 ^ Q : ℂ)⁻¹) • (hH.eigenvectorBasis i) := by
    ext x
    change (maximallyMixed Q *ᵥ (hH.eigenvectorBasis i).ofLp) x = _
    rw [maximallyMixed_eq]
    simp [Matrix.smul_mulVec]
  have hnorm1 : ⟪hH.eigenvectorBasis i, hH.eigenvectorBasis i⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 i]
    simp
  rw [h1, inner_smul_right, hnorm1, mul_one]
  have hre : (((2 ^ Q : ℂ)⁻¹)).re = ((2 ^ Q : ℝ)⁻¹) := by
    have : ((2 ^ Q : ℂ)⁻¹) = (((2 ^ Q : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hre, mul_comm]

/-- Rectangular indicator `rect_η` on `[-η/2, η/2]` (`main.tex:478`, correcting the print typo
`[-η/2, -η/2]`). -/
noncomputable def rectIndicator (η w : ℝ) : ℝ :=
  if w ∈ Set.Icc (-η / 2) (η / 2) then 1 else 0

/-- Smoothed QEEP indicator obtained by convolving `rect_η` with a kernel `h` (`eq:fConv`,
`main.tex:482`). -/
noncomputable def convIndicator (η : ℝ) (h : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ u : ℝ, rectIndicator η (w - u) * h u

/-- Convolving `rect_η` with any nonnegative integrable kernel `h` supported in `(-η/2, η/2)`
with `∫ h = 1` produces a valid `QEEPIndicator η` (`eq:fConv`, `main.tex:480-483`). -/
theorem convIndicator_isQEEPIndicator {η : ℝ} (hη : 0 < η) {h : ℝ → ℝ}
    (hh_int : Integrable h volume) (hh_nn : ∀ u, 0 ≤ h u)
    (hh_supp : ∀ u, u ∉ Set.Ioo (-η / 2) (η / 2) → h u = 0)
    (hh_norm : ∫ u : ℝ, h u = 1) :
    QEEPIndicator η (convIndicator η h) := by
  have hint_prod : ∀ w : ℝ, Integrable (fun u : ℝ ↦ rectIndicator η (w - u) * h u) volume := by
    intro w
    have hmeas : Measurable (fun u : ℝ ↦ rectIndicator η (w - u)) := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact measurableSet_Icc.preimage (measurable_const.sub measurable_id)
    refine hh_int.mono' (hmeas.aestronglyMeasurable.mul hh_int.aestronglyMeasurable) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nn u)]
    have hr : |rectIndicator η (w - u)| ≤ 1 := by
      dsimp [rectIndicator]; split_ifs <;> norm_num
    nlinarith [hh_nn u]
  refine ⟨hη, ?_, ?_, ?_⟩
  · intro w
    constructor
    · refine integral_nonneg fun u ↦ mul_nonneg ?_ (hh_nn u)
      dsimp [rectIndicator]; split_ifs <;> norm_num
    · calc
        convIndicator η h w = ∫ u : ℝ, rectIndicator η (w - u) * h u := rfl
        _ ≤ ∫ u : ℝ, h u := by
          refine integral_mono (hint_prod w) hh_int fun u ↦ ?_
          dsimp [rectIndicator]
          split_ifs
          · linarith
          · simp [hh_nn u]
        _ = 1 := hh_norm
  · intro w hw
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hw
    have hzero : (fun u : ℝ ↦ rectIndicator η (w - u) * h u) = fun _ ↦ 0 := by
      ext u
      by_cases hu : u ∈ Set.Ioo (-η / 2) (η / 2)
      · have hrect : rectIndicator η (w - u) = 0 := by
          simp only [rectIndicator, Set.mem_Icc, ite_eq_right_iff, one_ne_zero, imp_false,
            not_and_or, not_le]
          rcases hw with hw1 | hw2
          · left; linarith [hu.1]
          · right; linarith [hu.2]
        rw [hrect, zero_mul]
      · rw [hh_supp u hu, mul_zero]
    simp [convIndicator, hzero]
  · intro w ⟨hw0, hwη⟩
    rw [convIndicator, convIndicator, ← integral_add (hint_prod w) (hint_prod (w - η))]
    have hae :
        (fun u : ℝ ↦ rectIndicator η (w - u) * h u + rectIndicator η (w - η - u) * h u) =ᵐ[volume]
          h := by
      have hne : ∀ᵐ u : ℝ ∂volume, u ≠ w - η / 2 := by
        rw [ae_iff]
        simp
      filter_upwards [hne] with u hu_ne
      by_cases hu : u ∈ Set.Ioo (-η / 2) (η / 2)
      · rcases lt_or_gt_of_ne hu_ne with hlt | hgt
        · -- `u < w - η/2`, so `w - u > η/2` and `w - η - u ∈ (-η/2, η/2)`.
          have h1 : rectIndicator η (w - u) = 0 := by
            simp only [rectIndicator, Set.mem_Icc, ite_eq_right_iff, one_ne_zero, imp_false,
              not_and_or, not_le]
            right; linarith
          have h2 : rectIndicator η (w - η - u) = 1 := by
            simp only [rectIndicator, Set.mem_Icc, ite_eq_left_iff, zero_ne_one, imp_false,
              not_not]
            exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
          rw [h1, h2]; ring
        · -- `u > w - η/2`, so `w - u ∈ (-η/2, η/2)` and `w - η - u < -η/2`.
          have h1 : rectIndicator η (w - u) = 1 := by
            simp only [rectIndicator, Set.mem_Icc, ite_eq_left_iff, zero_ne_one, imp_false,
              not_not]
            exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
          have h2 : rectIndicator η (w - η - u) = 0 := by
            simp only [rectIndicator, Set.mem_Icc, ite_eq_right_iff, one_ne_zero, imp_false,
              not_and_or, not_le]
            left; linarith
          rw [h1, h2]; ring
      · rw [hh_supp u hu]; ring
    rw [integral_congr_ae hae, hh_norm]

/-! ### Fourier series expansion of `p_j` and truncation error (`eq:pExact`, `eq:pApprox`) -/

/-- Truncated Fourier approximation `p'_j = ∑_{t=-T}^T e^{i t w_j} F_t g(-t)` (`eq:pApprox`,
`main.tex:510`). -/
noncomputable def qeepTruncatedProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H ρ : Matrix ι ι ℂ) (F : ℤ → ℂ) (η : ℝ) (T : ℕ) (j : ℕ) : ℂ :=
  ∑ t ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
    (Complex.exp (Complex.I * (t : ℂ) * (qeepBinCenter η j : ℂ)) * F t) *
      timeSeries H ρ (-(t : ℝ))

/-- Unfolding identity for `qeepTruncatedProb`. -/
theorem qeepTruncatedProb_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H ρ : Matrix ι ι ℂ) (F : ℤ → ℂ) (η : ℝ) (T : ℕ) (j : ℕ) :
    qeepTruncatedProb H ρ F η T j =
      ∑ t ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
        (Complex.exp (Complex.I * (t : ℂ) * (qeepBinCenter η j : ℂ)) * F t) *
          timeSeries H ρ (-(t : ℝ)) := by
  rfl

/-- Exact Fourier series expansion of `p_j` (`eq:pExact`, `main.tex:501`): for a continuous even
function `f` supported in `(-π, π)` with summable Fourier coefficients `F_t = ℱ[f](t)`, and any
Hermitian `H` with spectrum in `[-1/2, 1/2]` and bin center `w_j ∈ [-1/2, 1/2]`,
`∑' t : ℤ, e^{i t w_j} F_t g(-t) = p_j`. -/
theorem qeepIdealProb_hasSum_fourier {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H ρ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hρ : IsDensityMatrix ρ)
    (hspec : ∀ i, |hH.eigenvalues i| ≤ 1 / 2)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_even : ∀ w, f (-w) = f w)
    (hf_supp : ∀ w, w ∉ Set.Ioo (-Real.pi) Real.pi → f w = 0)
    (hF_sum : Summable fun t : ℤ ↦ paperFourier (fun w ↦ (f w : ℂ)) (t : ℝ))
    {η : ℝ} {j : ℕ} (hw : |qeepBinCenter η j| ≤ 1 / 2) :
    HasSum
      (fun t : ℤ ↦
        (Complex.exp (Complex.I * (t : ℂ) * (qeepBinCenter η j : ℂ)) *
            paperFourier (fun w ↦ (f w : ℂ)) (t : ℝ)) *
          timeSeries H ρ (-(t : ℝ)))
      (qeepIdealProb H ρ hH f η j : ℂ) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let g : ℝ → ℂ := fun w ↦ (f w : ℂ)
  have hg_end : g (-Real.pi) = g (-Real.pi + 2 * Real.pi) := by
    have h1 : f (-Real.pi) = 0 := hf_supp (-Real.pi) (by simp [Set.mem_Ioo])
    have h2 : f (-Real.pi + 2 * Real.pi) = 0 :=
      hf_supp (-Real.pi + 2 * Real.pi)
        (by simp only [Set.mem_Ioo, not_and_or, not_lt]; right; linarith)
    simp [g, h1, h2]
  have hg_cont : Continuous (AddCircle.liftIoc (2 * Real.pi) (-Real.pi) g) :=
    AddCircle.liftIoc_continuous hg_end (Complex.continuous_ofReal.comp hf_cont).continuousOn
  let G : C(AddCircle (2 * Real.pi), ℂ) := ⟨AddCircle.liftIoc (2 * Real.pi) (-Real.pi) g, hg_cont⟩
  have hcoeff : ∀ t : ℤ, fourierCoeff G t = paperFourier g (t : ℝ) := by
    intro t
    rw [fourierCoeff_eq_intervalIntegral G t (-Real.pi), paperFourier_eq, one_div,
      Complex.real_smul]
    rw [show (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ by push_cast; rfl]
    congr 1
    have htop : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [htop]
    have hsplit :
        ∫ x : ℝ, g x * Complex.exp (-Complex.I * ((t : ℝ) : ℂ) * (x : ℂ)) =
          ∫ x in Set.Ioc (-Real.pi) Real.pi,
            g x * Complex.exp (-Complex.I * ((t : ℝ) : ℂ) * (x : ℂ)) := by
      rw [← integral_indicator measurableSet_Ioc]
      congr 1
      ext x
      by_cases hx : x ∈ Set.Ioc (-Real.pi) Real.pi
      · simp [Set.indicator_of_mem hx]
      · simp only [Set.indicator_of_notMem hx]
        have hx' : x ∉ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hx ⟨h.1, h.2.le⟩
        simp [g, hf_supp x hx']
    rw [hsplit, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hx
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hx
    have hG_eq : G (x : AddCircle (2 * Real.pi)) = g x := by
      change AddCircle.liftIoc (2 * Real.pi) (-Real.pi) g (x : AddCircle (2 * Real.pi)) = g x
      exact AddCircle.liftIoc_coe_apply (by rw [htop]; exact hx)
    rw [hG_eq, fourier_coe_apply]
    have hexp :
        2 * Real.pi * Complex.I * (↑(-t) : ℂ) * (x : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
          -Complex.I * ((t : ℝ) : ℂ) * (x : ℂ) := by
      have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      field_simp [hpi]
      push_cast
      ring
    rw [hexp, smul_eq_mul, mul_comm]
  have hG_sum : Summable (fourierCoeff G) := by
    have hfun : fourierCoeff (⇑G) = fun t : ℤ ↦ paperFourier (fun w ↦ (f w : ℂ)) (t : ℝ) :=
      funext hcoeff
    rw [hfun]
    exact hF_sum
  have hpoint : ∀ x : ℝ, x ∈ Set.Ioc (-Real.pi) Real.pi →
      HasSum (fun t : ℤ ↦ paperFourier g (t : ℝ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))
        (f x : ℂ) := by
    intro x hx
    have hs := hasSum_fourier_series_of_summable hG_sum
    have hpt := (ContinuousMap.evalCLM ℂ (x : AddCircle (2 * Real.pi))).hasSum hs
    have hG_eq : G (x : AddCircle (2 * Real.pi)) = (f x : ℂ) := by
      change AddCircle.liftIoc (2 * Real.pi) (-Real.pi) g (x : AddCircle (2 * Real.pi)) = _
      exact AddCircle.liftIoc_coe_apply
        (by simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hx)
    rw [ContinuousMap.evalCLM_apply, hG_eq] at hpt
    refine hpt.congr_fun fun t ↦ ?_
    simp only [ContinuousMap.evalCLM_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      hcoeff t, fourier_coe_apply]
    congr 1
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    congr 1
    field_simp [hpi]
    push_cast
    ring
  -- Sum over all eigenstates `i : ι`.
  have hterm : ∀ i : ι,
      HasSum
        (fun t : ℤ ↦
          (Complex.exp (Complex.I * (t : ℂ) * (qeepBinCenter η j : ℂ)) *
              paperFourier g (t : ℝ)) *
            (Complex.exp (Complex.I * (hH.eigenvalues i : ℂ) * (-(t : ℝ) : ℂ)) *
              ⟪hH.eigenvectorBasis i, ρ.toEuclideanLin (hH.eigenvectorBasis i)⟫_ℂ))
        ((f (hH.eigenvalues i - qeepBinCenter η j) : ℂ) *
          ⟪hH.eigenvectorBasis i, ρ.toEuclideanLin (hH.eigenvectorBasis i)⟫_ℂ) := by
    intro i
    have hdiff_in : qeepBinCenter η j - hH.eigenvalues i ∈ Set.Ioc (-Real.pi) Real.pi := by
      have h1 := abs_le.mp hw
      have h2 := abs_le.mp (hspec i)
      exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hpt := (hpoint _ hdiff_in).mul_right
      ⟪hH.eigenvectorBasis i, ρ.toEuclideanLin (hH.eigenvectorBasis i)⟫_ℂ
    rw [show f (qeepBinCenter η j - hH.eigenvalues i) =
        f (hH.eigenvalues i - qeepBinCenter η j) by
      rw [← hf_even]; congr 1; ring] at hpt
    refine hpt.congr_fun fun t ↦ ?_
    have hexp :
        Complex.exp (Complex.I * (t : ℂ) * ((qeepBinCenter η j - hH.eigenvalues i : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (t : ℂ) * (qeepBinCenter η j : ℂ)) *
            Complex.exp (Complex.I * (hH.eigenvalues i : ℂ) * (-(t : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring
  have hsum_all := hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦ hterm i
  have hrhs :
      (∑ i : ι, (f (hH.eigenvalues i - qeepBinCenter η j) : ℂ) *
          ⟪hH.eigenvectorBasis i, ρ.toEuclideanLin (hH.eigenvectorBasis i)⟫_ℂ) =
        (qeepIdealProb H ρ hH f η j : ℂ) := by
    rw [qeepIdealProb, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.ofReal_mul]
    congr 1
    have hnn : 0 ≤ ⟪hH.eigenvectorBasis i, ρ.toEuclideanLin (hH.eigenvectorBasis i)⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      change 0 ≤ dotProduct (star (hH.eigenvectorBasis i).ofLp)
        (ρ *ᵥ (hH.eigenvectorBasis i).ofLp)
      exact hρ.posSemidef.dotProduct_mulVec_nonneg (hH.eigenvectorBasis i).ofLp
    have him : (⟪hH.eigenvectorBasis i, ρ.toEuclideanLin (hH.eigenvectorBasis i)⟫_ℂ).im = 0 :=
      (Complex.le_def.mp hnn).2.symm
    exact Complex.ext (by simp) (by simp [him])
  rw [hrhs] at hsum_all
  refine hsum_all.congr_fun fun t ↦ ?_
  rw [timeSeries_eq_spectral_sum hH ρ (-(t : ℝ)), Finset.mul_sum]
  push_cast
  rfl

/-- Truncation error bound (`eq:fourier-bound1`, `main.tex:991`): under the Fourier expansion of
`p_j`, `‖(p_j : ℂ) - p'_j‖ ≤ ∑' t : {t : ℤ // (T : ℤ) < |t|}, ‖F t.1‖`. -/
theorem qeep_truncation_error_le_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H ρ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hρ : IsDensityMatrix ρ)
    {f : ℝ → ℝ} {F : ℤ → ℂ} {η : ℝ} {T j : ℕ}
    (hF_norm : Summable fun t : ℤ ↦ ‖F t‖)
    (hhas : HasSum
      (fun t : ℤ ↦
        (Complex.exp (Complex.I * (t : ℂ) * (qeepBinCenter η j : ℂ)) * F t) *
          timeSeries H ρ (-(t : ℝ)))
      (qeepIdealProb H ρ hH f η j : ℂ)) :
    ‖(qeepIdealProb H ρ hH f η j : ℂ) - qeepTruncatedProb H ρ F η T j‖ ≤
      ∑' t : {t : ℤ // (T : ℤ) < |t|}, ‖F t.1‖ := by
  let a : ℤ → ℂ := fun t ↦
    (Complex.exp (Complex.I * (t : ℂ) * (qeepBinCenter η j : ℂ)) * F t) *
      timeSeries H ρ (-(t : ℝ))
  have ha_le : ∀ t : ℤ, ‖a t‖ ≤ ‖F t‖ := by
    intro t
    dsimp [a]
    rw [norm_mul, norm_mul]
    have hexp1 : ‖Complex.exp (Complex.I * (t : ℂ) * (qeepBinCenter η j : ℂ))‖ = 1 := by
      rw [show Complex.I * (t : ℂ) * (qeepBinCenter η j : ℂ) =
          (((t : ℝ) * qeepBinCenter η j : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp1, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_timeSeries_le_one hH hρ _)
  have ha_norm_sum : Summable fun t : ℤ ↦ ‖a t‖ :=
    hF_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ha_le
  have htail :
      HasSum (fun t : {t : ℤ // (T : ℤ) < |t|} ↦ a t.1)
        ((qeepIdealProb H ρ hH f η j : ℂ) - qeepTruncatedProb H ρ F η T j) := by
    let S : Finset ℤ := Finset.Icc (-(T : ℤ)) (T : ℤ)
    have hcomp : ∀ t : ℤ, t ∉ S ↔ (T : ℤ) < |t| := by
      intro t
      simp only [S, Finset.mem_Icc, not_and_or, not_le, lt_abs]
      omega
    have hsplit := (Finset.hasSum_iff_compl S).mp hhas
    have hts : qeepTruncatedProb H ρ F η T j = ∑ t ∈ S, a t := rfl
    rw [hts]
    exact (Equiv.subtypeEquivRight hcomp).hasSum_iff.mp hsplit
  calc
    ‖(qeepIdealProb H ρ hH f η j : ℂ) - qeepTruncatedProb H ρ F η T j‖
      = ‖∑' t : {t : ℤ // (T : ℤ) < |t|}, a t.1‖ := by rw [htail.tsum_eq]
    _ ≤ ∑' t : {t : ℤ // (T : ℤ) < |t|}, ‖a t.1‖ :=
      norm_tsum_le_tsum_norm (ha_norm_sum.subtype _)
    _ ≤ ∑' t : {t : ℤ // (T : ℤ) < |t|}, ‖F t.1‖ :=
      (ha_norm_sum.subtype _).tsum_le_tsum (fun t ↦ ha_le t.1) (hF_norm.subtype _)

/-- Combined truncation and measurement triangle inequality (`eq:qApprox`, `main.tex:516-521`). -/
theorem qeep_combined_l1_error_le {M : ℕ} {p p' q : ℕ → ℂ} {ε : ℝ}
    (htrunc : ∑ j ∈ Finset.range (M + 1), ‖p j - p' j‖ ≤ ε / 2)
    (hmeas : ∑ j ∈ Finset.range (M + 1), ‖q j - p' j‖ ≤ ε / 2) :
    ∑ j ∈ Finset.range (M + 1), ‖q j - p j‖ ≤ ε := by
  calc
    ∑ j ∈ Finset.range (M + 1), ‖q j - p j‖
      ≤ ∑ j ∈ Finset.range (M + 1), (‖q j - p' j‖ + ‖p j - p' j‖) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have := norm_sub_le (q j - p' j) (p j - p' j)
        simpa [sub_sub_sub_cancel_right] using this
    _ = (∑ j ∈ Finset.range (M + 1), ‖q j - p' j‖) +
          (∑ j ∈ Finset.range (M + 1), ‖p j - p' j‖) := Finset.sum_add_distrib
    _ ≤ ε / 2 + ε / 2 := add_le_add hmeas htrunc
    _ = ε := add_halves ε


end Papers.arxiv_2110_13584
