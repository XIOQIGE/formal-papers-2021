module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Bale, Amneet Pal Singh Bhalla, Boyce
   E. Griffith, Makoto Tsubokura, "A one-sided direct forcing immersed boundary method using
   moving least squares", arXiv:2104.07738, https://arxiv.org/abs/2104.07738, DOI:
   https://doi.org/10.1016/j.jcp.2021.110359. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Regularized Immersed Boundary and Spline Kernels (Appendix A)
Formalizes the 1D regularized immersed boundary (IB) and B-spline kernels from Appendix A and
Section 3.1 (`MLSTheory.tex`, line 120) of Bale, Bhalla,
Griffith, and Tsubokura (`arXiv:2104.07738v1`), plus their Cartesian tensor-product extensions
(`ContinuousEqns.tex`, line 28).

## Main declarations

- **Three-point IB kernel $\delta_3$**: `Papers.arxiv_2104_07738.delta3Kernel`,
  `Papers.arxiv_2104_07738.delta3Kernel_pos_iff`,
  `Papers.arxiv_2104_07738.delta3Kernel_antitoneOn`,
  `Papers.arxiv_2104_07738.continuous_delta3Kernel`,
  `Papers.arxiv_2104_07738.sum_delta3Kernel_eq_one`,
  `Papers.arxiv_2104_07738.tsum_delta3Kernel_eq_one`,
  `Papers.arxiv_2104_07738.sum_mul_delta3Kernel_eq_zero`,
  `Papers.arxiv_2104_07738.tsum_mul_delta3Kernel_eq_zero`.
- **Peskin's four-point IB kernel $\delta_4$**: `Papers.arxiv_2104_07738.peskin4Kernel`,
  `Papers.arxiv_2104_07738.peskin4Kernel_pos_iff`,
  `Papers.arxiv_2104_07738.peskin4Kernel_strictAntiOn`,
  `Papers.arxiv_2104_07738.peskin4Kernel_antitoneOn`,
  `Papers.arxiv_2104_07738.continuous_peskin4Kernel`,
  `Papers.arxiv_2104_07738.peskin4Kernel_subgrid_odd_sum`,
  `Papers.arxiv_2104_07738.peskin4Kernel_subgrid_even_sum`,
  `Papers.arxiv_2104_07738.sum_peskin4Kernel_eq_one`,
  `Papers.arxiv_2104_07738.tsum_peskin4Kernel_eq_one`,
  `Papers.arxiv_2104_07738.sum_mul_peskin4Kernel_eq_zero`,
  `Papers.arxiv_2104_07738.tsum_mul_peskin4Kernel_eq_zero`,
  `Papers.arxiv_2104_07738.sum_sq_peskin4Kernel_eq`,
  `Papers.arxiv_2104_07738.tsum_sq_peskin4Kernel_eq`.
- **Non-reproducing kernels ($\mathrm{RBF}$, $\varphi_2$)**: `Papers.arxiv_2104_07738.rbfKernel`,
  `Papers.arxiv_2104_07738.rbfKernel_pos_iff`,
  `Papers.arxiv_2104_07738.tsum_rbfKernel_zero_ne_one`,
  `Papers.arxiv_2104_07738.tsum_mul_rbfKernel_one_fifth_ne_zero`,
  `Papers.arxiv_2104_07738.phi2SplineKernel`,
  `Papers.arxiv_2104_07738.phi2SplineKernel_pos_iff`,
  `Papers.arxiv_2104_07738.continuous_phi2SplineKernel`,
  `Papers.arxiv_2104_07738.tsum_phi2SplineKernel_zero_ne_one`,
  `Papers.arxiv_2104_07738.tsum_mul_phi2SplineKernel_one_fifth_ne_zero`.
- **Five- and six-point splines ($\varphi_5$, $\varphi_6$)**:
  `Papers.arxiv_2104_07738.appendixPhi5Printed`, `Papers.arxiv_2104_07738.phi5SplineKernel`,
  `Papers.arxiv_2104_07738.not_continuousAt_appendixPhi5Printed_half`,
  `Papers.arxiv_2104_07738.tsum_appendixPhi5Printed_zero_ne_one`,
  `Papers.arxiv_2104_07738.tsum_mul_appendixPhi5Printed_one_fifth_ne_zero`,
  `Papers.arxiv_2104_07738.phi5SplineKernel_pos_iff`,
  `Papers.arxiv_2104_07738.phi5SplineKernel_antitoneOn`,
  `Papers.arxiv_2104_07738.continuous_phi5SplineKernel`,
  `Papers.arxiv_2104_07738.sum_phi5SplineKernel_eq_one`,
  `Papers.arxiv_2104_07738.sum_mul_phi5SplineKernel_eq_zero`,
  `Papers.arxiv_2104_07738.appendixPhi6Printed`,
  `Papers.arxiv_2104_07738.phi6SplineKernel`,
  `Papers.arxiv_2104_07738.appendixPhi6Printed_zero_lt_zero`,
  `Papers.arxiv_2104_07738.tsum_appendixPhi6Printed_zero_ne_one`,
  `Papers.arxiv_2104_07738.tsum_mul_appendixPhi6Printed_one_fifth_ne_zero`,
  `Papers.arxiv_2104_07738.phi6SplineKernel_pos_iff`,
  `Papers.arxiv_2104_07738.phi6SplineKernel_antitoneOn`,
  `Papers.arxiv_2104_07738.continuous_phi6SplineKernel`,
  `Papers.arxiv_2104_07738.sum_phi6SplineKernel_eq_one`,
  `Papers.arxiv_2104_07738.sum_mul_phi6SplineKernel_eq_zero`.
- **Tensor-product kernels**: `Papers.arxiv_2104_07738.tensorKernelWeight`,
  `Papers.arxiv_2104_07738.tensorIBDelta`, `Papers.arxiv_2104_07738.uniformGridCenter`,
  `Papers.arxiv_2104_07738.sum_tensorKernelWeight_eq_one`,
  `Papers.arxiv_2104_07738.sum_coord_mul_tensorKernelWeight_eq_zero`, and instantiations for
  `delta3Kernel`, `peskin4Kernel`, `phi5SplineKernel`, and `phi6SplineKernel`.

## Source correspondence

- `Appendix.tex` (`\label{sec_kernel_appendix}`, lines 1–39),
  `ContinuousEqns.tex` (line 28), and `MLSTheory.tex` (line 120).

## Formalization Notes

Two typographical coefficient transcription discrepancies appear in `Appendix.tex`
(`arXiv:2104.07738v1`):
1. On $0.5 \le |r| < 1.5$ ($\kappa = |r| + 2.5$), line 28 prints `+ 655` instead of `- 655` for
   $\varphi_5$ (`Papers.arxiv_2104_07738.appendixPhi5Printed`), causing a jump discontinuity at
   $|r| = 1/2$ and violating both discrete moment conditions.
2. On $0 \le |r| < 1$ ($\kappa = |r| + 3$), line 33 prints `- 3645\kappa` instead of `- 3465\kappa`
   for $\varphi_6$ (`Papers.arxiv_2104_07738.appendixPhi6Printed`), yielding negative values near
   $0$
   and violating both discrete moment conditions.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2104_07738

/-! ### 1. Generic helpers -/

section Helpers
private lemma strictAntiOn_Icc_union {f : ℝ → ℝ} {a : ℝ} (b : ℝ) {c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (h1 : StrictAntiOn f (Set.Icc a b))
    (h2 : StrictAntiOn f (Set.Icc b c)) : StrictAntiOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  rcases le_total y b with hyb | hby
  · exact h1 ⟨hx.1, hxy.le.trans hyb⟩ ⟨hx.1.trans hxy.le, hyb⟩ hxy
  · rcases le_total b x with hbx | hxb
    · exact h2 ⟨hbx, hxy.le.trans hy.2⟩ ⟨hby, hy.2⟩ hxy
    · rcases eq_or_lt_of_le hxb with rfl | hxb_lt
      · exact h2 ⟨le_rfl, hbc⟩ ⟨hby, hy.2⟩ hxy
      · exact (h2.antitoneOn ⟨le_rfl, hbc⟩ ⟨hby, hy.2⟩ hby).trans_lt
          (h1 ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ hxb_lt)
private lemma antitoneOn_Ici_of_strictAntiOn_Icc {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (h_anti : StrictAntiOn f (Set.Icc 0 R)) (h_zero : ∀ r, R ≤ r → f r = 0) :
    AntitoneOn f (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases le_total y R with hyR | hRy
  · exact h_anti.antitoneOn ⟨hx, hxy.trans hyR⟩ ⟨hy, hyR⟩ hxy
  · rw [h_zero y hRy]
    rcases le_total R x with hRx | hxR
    · rw [h_zero x hRx]
    · exact (h_zero R le_rfl).symm ▸ h_anti.antitoneOn ⟨hx, hxR⟩ ⟨hR, le_rfl⟩ hxR
private lemma nonneg_of_pos_iff_abs_lt {φ : ℝ → ℝ} {R : ℝ}
    (hpos : ∀ r, 0 < φ r ↔ |r| < R) (hzero : ∀ r, R ≤ |r| → φ r = 0) (r : ℝ) : 0 ≤ φ r := by
  by_cases hr : |r| < R
  · exact ((hpos r).mpr hr).le
  · rw [hzero r (not_lt.mp hr)]
private lemma ite_lt_to_le2 {s a b p1 p2 p3 : ℝ} (hab : a ≤ b)
    (h1 : s = a → p1 = p2) (h2 : s = b → p2 = p3) :
    (if s < a then p1 else if s < b then p2 else p3) =
      if s ≤ a then p1 else if s ≤ b then p2 else p3 := by
  rcases lt_trichotomy s a with ha | rfl | ha
  · rw [ite_eq_left ha, ite_eq_left ha.le]
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left le_rfl, h1 rfl]
    split_ifs with hsb
    · rfl
    · exact (h2 (le_antisymm hab (not_lt.mp hsb))).symm
  · rw [ite_eq_right ha.not_gt, ite_eq_right ha.not_ge]
    rcases lt_trichotomy s b with hb | rfl | hb
    · rw [ite_eq_left hb, ite_eq_left hb.le]
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left le_rfl, h2 rfl]
    · rw [ite_eq_right hb.not_gt, ite_eq_right hb.not_ge]
private lemma ite_lt_to_le3 {s a b c p1 p2 p3 p4 : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : s = a → p1 = p2) (h2 : s = b → p2 = p3) (h3 : s = c → p3 = p4) :
    (if s < a then p1 else if s < b then p2 else if s < c then p3 else p4) =
      if s ≤ a then p1 else if s ≤ b then p2 else if s ≤ c then p3 else p4 := by
  rcases lt_trichotomy s a with ha | rfl | ha
  · rw [ite_eq_left ha, ite_eq_left ha.le]
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left le_rfl, h1 rfl]
    split_ifs with hb hc
    · rfl
    · exact (h2 (le_antisymm hab (not_lt.mp hb))).symm
    · exact ((h2 (le_antisymm hab (not_lt.mp hb))).trans
        (h3 (le_antisymm (hab.trans hbc) (not_lt.mp hc)))).symm
  · rw [ite_eq_right ha.not_gt, ite_eq_right ha.not_ge]
    exact ite_lt_to_le2 hbc h2 h3
private lemma continuous_piecewise2_abs {a b : ℝ} (hab : a ≤ b) (f1 f2 : ℝ → ℝ)
    (hf1 : Continuous f1) (hf2 : Continuous f2) (h12 : f1 a = f2 a) (h20 : f2 b = 0) :
    Continuous (fun r : ℝ ↦ if |r| ≤ a then f1 |r| else if |r| ≤ b then f2 |r| else 0) :=
  (Continuous.if_le hf1 (Continuous.if_le hf2 continuous_const continuous_id continuous_const
    fun s hs ↦ by simp only [id_eq] at hs ⊢; rw [hs, h20]) continuous_id continuous_const
    fun s hs ↦ by simp only [id_eq] at hs ⊢; rw [hs, ite_eq_left hab, h12]).comp continuous_abs
private lemma continuous_piecewise3_abs {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (f1 f2 f3 : ℝ → ℝ) (hf1 : Continuous f1) (hf2 : Continuous f2) (hf3 : Continuous f3)
    (h12 : f1 a = f2 a) (h23 : f2 b = f3 b) (h30 : f3 c = 0) :
    Continuous (fun r : ℝ ↦
      if |r| ≤ a then f1 |r| else if |r| ≤ b then f2 |r| else if |r| ≤ c then f3 |r| else 0) :=
  (Continuous.if_le hf1 (Continuous.if_le hf2 (Continuous.if_le hf3 continuous_const
    continuous_id continuous_const fun s hs ↦ by simp only [id_eq] at hs ⊢; rw [hs, h30])
    continuous_id continuous_const fun s hs ↦ by
      simp only [id_eq] at hs ⊢; rw [hs, ite_eq_left hbc, h23]) continuous_id continuous_const
    fun s hs ↦ by simp only [id_eq] at hs ⊢; rw [hs, ite_eq_left hab, h12]).comp continuous_abs
private lemma mem_Icc_of_abs_sub_lt {lo hi k : ℤ} {x0 R : ℝ}
    (hlo : (lo : ℝ) - 1 ≤ x0 - R) (hhi : x0 + R ≤ (hi : ℝ) + 1)
    (hk : |(k : ℝ) - x0| < R) : k ∈ Finset.Icc lo hi := by
  have habs := abs_lt.mp hk
  have h1 : ((lo - 1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
  have h2 : (k : ℝ) < ((hi + 1 : ℤ) : ℝ) := by push_cast; linarith
  exact Finset.mem_Icc.mpr
    ⟨by have := Int.cast_lt.mp h1; omega, Int.lt_add_one_iff.mp (Int.cast_lt.mp h2)⟩
private lemma sum_kernel_eq_stencil {φ : ℝ → ℝ} {x0 R : ℝ} {s₀ s : Finset ℤ}
    (hzero : ∀ r, R ≤ |r| → φ r = 0) (hs : ∀ k : ℤ, |(k : ℝ) - x0| < R → k ∈ s)
    (hs₀ : ∀ k : ℤ, k ∉ s₀ → φ ((k : ℝ) - x0) = 0) :
    ∑ k ∈ s, φ ((k : ℝ) - x0) = ∑ k ∈ s₀, φ ((k : ℝ) - x0) :=
  (Finset.sum_subset Finset.subset_union_left fun k _ hk ↦
    hzero _ (le_of_not_gt fun hlt ↦ hk (hs k hlt))).trans
    (Finset.sum_subset Finset.subset_union_right fun k _ hk ↦ hs₀ k hk).symm
private lemma sum_mul_kernel_eq_stencil {φ : ℝ → ℝ} {x0 R : ℝ} {s₀ s : Finset ℤ}
    (hzero : ∀ r, R ≤ |r| → φ r = 0) (hs : ∀ k : ℤ, |(k : ℝ) - x0| < R → k ∈ s)
    (hs₀ : ∀ k : ℤ, k ∉ s₀ → φ ((k : ℝ) - x0) = 0) :
    ∑ k ∈ s, ((k : ℝ) - x0) * φ ((k : ℝ) - x0) = ∑ k ∈ s₀, ((k : ℝ) - x0) * φ ((k : ℝ) - x0) :=
  (Finset.sum_subset Finset.subset_union_left fun k _ hk ↦ by
    rw [hzero _ (le_of_not_gt fun hlt ↦ hk (hs k hlt)), mul_zero]).trans
    (Finset.sum_subset Finset.subset_union_right fun k _ hk ↦ by rw [hs₀ k hk, mul_zero]).symm
private lemma summable_of_finset_support {f : ℤ → ℝ} {s₀ : Finset ℤ}
    (hs₀ : ∀ k : ℤ, k ∉ s₀ → f k = 0) : Summable f :=
  ⟨∑ k ∈ s₀, f k, hasSum_sum_of_ne_finset_zero hs₀⟩
private lemma sum_Icc_three (a : ℤ) (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (a - 1) (a + 1), f k = f (a - 1) + f a + f (a + 1) := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega), Finset.sum_insert (by simp),
    show a - 1 + 1 = a by omega, ← Finset.insert_Icc_add_one_left_eq_Icc (by omega),
    Finset.sum_insert (by simp), Finset.Icc_self, Finset.sum_singleton]; ring
private lemma sum_Icc_four (a : ℤ) (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (a - 1) (a + 2), f k = f (a - 1) + f a + f (a + 1) + f (a + 2) := by
  rw [← Finset.insert_Icc_sub_one_right_eq_Icc (by omega), Finset.sum_insert (by simp),
    show a + 2 - 1 = a + 1 by omega, sum_Icc_three]; ring
private lemma sum_Icc_five (a : ℤ) (f : ℤ → ℝ) : ∑ k ∈ Finset.Icc (a - 2) (a + 2), f k =
    f (a - 2) + f (a - 1) + f a + f (a + 1) + f (a + 2) := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega), Finset.sum_insert (by simp),
    show a - 2 + 1 = a - 1 by omega, sum_Icc_four]; ring
private lemma sum_Icc_six (a : ℤ) (f : ℤ → ℝ) : ∑ k ∈ Finset.Icc (a - 2) (a + 3), f k =
    f (a - 2) + f (a - 1) + f a + f (a + 1) + f (a + 2) + f (a + 3) := by
  rw [← Finset.insert_Icc_sub_one_right_eq_Icc (by omega), Finset.sum_insert (by simp),
    show a + 3 - 1 = a + 2 by omega, sum_Icc_five]; ring
private lemma floor_half_bounds (x0 : ℝ) :
    -(1 / 2 : ℝ) ≤ x0 - ⌊x0 + 1 / 2⌋ ∧ x0 - ⌊x0 + 1 / 2⌋ < 1 / 2 :=
  ⟨by linarith [Int.floor_le (x0 + 1 / 2)], by linarith [Int.lt_floor_add_one (x0 + 1 / 2)]⟩
private lemma floor_bounds (x0 : ℝ) : 0 ≤ x0 - ⌊x0⌋ ∧ x0 - ⌊x0⌋ < 1 :=
  ⟨by linarith [Int.floor_le x0], by linarith [Int.lt_floor_add_one x0]⟩
private lemma mul_le_one_of_nonneg_le_one {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy1 : y ≤ 1) : x * y ≤ 1 := by nlinarith

end Helpers

/-! ### 2. Smoothed three-point IB kernel `delta3Kernel` -/

section Delta3
/-- Smoothed three-point immersed boundary kernel $\delta_3(r)$ (`Appendix.tex` lines 7–11). -/
noncomputable def delta3Kernel (r : ℝ) : ℝ :=
  if |r| < 1 / 2 then 3 / 4 - r ^ 2
  else if |r| < 3 / 2 then (1 / 2) * (9 / 4 - 3 * |r| + r ^ 2) else 0
theorem delta3Kernel_def (r : ℝ) : delta3Kernel r = if |r| < 1 / 2 then 3 / 4 - r ^ 2
    else if |r| < 3 / 2 then (1 / 2) * (9 / 4 - 3 * |r| + r ^ 2) else 0 := rfl
@[simp, grind =] theorem delta3Kernel_neg (r : ℝ) : delta3Kernel (-r) = delta3Kernel r := by
  simp only [delta3Kernel_def, abs_neg, neg_sq]
@[simp, grind =] theorem delta3Kernel_abs (r : ℝ) : delta3Kernel |r| = delta3Kernel r := by
  simp only [delta3Kernel_def, abs_abs, sq_abs]
/-- `delta3Kernel r` vanishes for `3 / 2 ≤ |r|`. -/
theorem delta3Kernel_eq_zero_of_le_abs {r : ℝ} (hr : 3 / 2 ≤ |r|) : delta3Kernel r = 0 := by
  rw [delta3Kernel_def, ite_eq_right (by linarith), ite_eq_right (not_lt_of_ge hr)]
private lemma delta3Kernel_eq_le_form (r : ℝ) :
    delta3Kernel r = if |r| ≤ 1 / 2 then 3 / 4 - |r| ^ 2
      else if |r| ≤ 3 / 2 then (1 / 2) * (3 / 2 - |r|) ^ 2 else 0 := by
  rw [delta3Kernel_def, ← sq_abs r,
    show (1 / 2 : ℝ) * (9 / 4 - 3 * |r| + |r| ^ 2) = (1 / 2) * (3 / 2 - |r|) ^ 2 by ring]
  exact ite_lt_to_le2 (by norm_num) (fun h ↦ by rw [h]; norm_num) fun h ↦ by rw [h]; norm_num
private lemma delta3_Icc1 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    delta3Kernel x = 3 / 4 - x ^ 2 := by
  rw [delta3Kernel_eq_le_form, abs_of_nonneg hx0, ite_eq_left hx1]
private lemma delta3_Icc2 {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 3 / 2) :
    delta3Kernel x = (1 / 2) * (3 / 2 - x) ^ 2 := by
  rw [delta3Kernel_eq_le_form, abs_of_nonneg (by linarith)]
  rcases eq_or_lt_of_le hx1 with rfl | hgt
  · rw [ite_eq_left le_rfl]; norm_num
  · rw [ite_eq_right hgt.not_ge, ite_eq_left hx2]
/-- `delta3Kernel r` is strictly positive if and only if `|r| < 3 / 2`. -/
theorem delta3Kernel_pos_iff {r : ℝ} : 0 < delta3Kernel r ↔ |r| < 3 / 2 := by
  rw [delta3Kernel_eq_le_form]; split_ifs with h1 h2
  · have : |r| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq' (by linarith [abs_nonneg r]) h1
    exact iff_of_true (by linarith) (by linarith)
  · refine ⟨fun h ↦ lt_of_le_of_ne h2 ?_, fun hlt ↦ ?_⟩
    · rintro hEq; rw [hEq] at h; norm_num at h
    · have : 0 < 3 / 2 - |r| := sub_pos.mpr hlt; positivity
  · exact iff_of_false (lt_irrefl 0) (not_lt.mpr (le_of_not_ge h2))
/-- `delta3Kernel` is globally nonnegative. -/
theorem delta3Kernel_nonneg (r : ℝ) : 0 ≤ delta3Kernel r :=
  nonneg_of_pos_iff_abs_lt (fun _ ↦ delta3Kernel_pos_iff) (fun _ ↦ delta3Kernel_eq_zero_of_le_abs) r
/-- `delta3Kernel` is strictly decreasing on `[0, 3 / 2]`. -/
theorem delta3Kernel_strictAntiOn : StrictAntiOn delta3Kernel (Set.Icc 0 (3 / 2)) :=
  strictAntiOn_Icc_union (1 / 2) (by norm_num) (by norm_num)
    (fun _ hx _ hy _ ↦ by rw [delta3_Icc1 hx.1 hx.2, delta3_Icc1 hy.1 hy.2]; nlinarith [hx.1, hy.1])
    (fun _ hx _ hy _ ↦ by rw [delta3_Icc2 hx.1 hx.2, delta3_Icc2 hy.1 hy.2]; nlinarith [hx.2, hy.2])
/-- `delta3Kernel` is antitone on `[0, ∞)`. -/
theorem delta3Kernel_antitoneOn : AntitoneOn delta3Kernel (Set.Ici 0) :=
  antitoneOn_Ici_of_strictAntiOn_Icc (by norm_num) delta3Kernel_strictAntiOn fun r hr ↦
    delta3Kernel_eq_zero_of_le_abs (by rwa [abs_of_nonneg (by linarith)])
/-- `delta3Kernel` is globally continuous on `ℝ`. -/
theorem continuous_delta3Kernel : Continuous delta3Kernel := by
  rw [show delta3Kernel = _ from funext delta3Kernel_eq_le_form]
  exact continuous_piecewise2_abs (by norm_num) (fun s ↦ 3 / 4 - s ^ 2)
    (fun s ↦ (1 / 2) * (3 / 2 - s) ^ 2) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
private lemma delta3Kernel_shift_eq_zero_of_notMem {x0 : ℝ} {k : ℤ}
    (hk : k ∉ Finset.Icc (⌊x0 + 1 / 2⌋ - 1) (⌊x0 + 1 / 2⌋ + 1)) :
    delta3Kernel ((k : ℝ) - x0) = 0 := by
  apply delta3Kernel_eq_zero_of_le_abs; by_contra! hlt; have hv := floor_half_bounds x0
  exact hk (mem_Icc_of_abs_sub_lt (by push_cast; linarith [hv.1])
    (by push_cast; linarith [hv.2]) hlt)
/-- Shifted values of `delta3Kernel` are summable over `ℤ`. -/
theorem summable_delta3Kernel_shift (x0 : ℝ) : Summable (fun k : ℤ ↦ delta3Kernel ((k : ℝ) - x0)) :=
  summable_of_finset_support fun _ hk ↦ delta3Kernel_shift_eq_zero_of_notMem hk
/-- First-moment summands of `delta3Kernel` are summable over `ℤ`. -/
theorem summable_mul_delta3Kernel_shift (x0 : ℝ) :
    Summable (fun k : ℤ ↦ ((k : ℝ) - x0) * delta3Kernel ((k : ℝ) - x0)) :=
  summable_of_finset_support fun k hk ↦ by rw [delta3Kernel_shift_eq_zero_of_notMem hk, mul_zero]
private lemma delta3_stencil_moments (x0 : ℝ) :
    (∑ k ∈ Finset.Icc (⌊x0 + 1 / 2⌋ - 1) (⌊x0 + 1 / 2⌋ + 1), delta3Kernel ((k : ℝ) - x0) = 1) ∧
      (∑ k ∈ Finset.Icc (⌊x0 + 1 / 2⌋ - 1) (⌊x0 + 1 / 2⌋ + 1),
        ((k : ℝ) - x0) * delta3Kernel ((k : ℝ) - x0) = 0) := by
  set m0 : ℤ := ⌊x0 + 1 / 2⌋; set v : ℝ := x0 - m0; have hv := floor_half_bounds x0
  have h1 : delta3Kernel (((m0 - 1 : ℤ) : ℝ) - x0) = (1 / 2) * (1 / 2 - v) ^ 2 := by
    rw [show ((m0 - 1 : ℤ) : ℝ) - x0 = -(1 + v) by push_cast; dsimp [v]; ring,
      delta3Kernel_neg, delta3_Icc2 (by linarith [hv.1]) (by linarith [hv.2])]; ring_nf
  have h2 : delta3Kernel ((m0 : ℝ) - x0) = 3 / 4 - v ^ 2 := by
    rw [show (m0 : ℝ) - x0 = -v by dsimp [v]; ring, delta3Kernel_neg, ← delta3Kernel_abs,
      delta3_Icc1 (abs_nonneg v) (abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩), sq_abs]
  have h3 : delta3Kernel (((m0 + 1 : ℤ) : ℝ) - x0) = (1 / 2) * (1 / 2 + v) ^ 2 := by
    rw [show ((m0 + 1 : ℤ) : ℝ) - x0 = 1 - v by push_cast; dsimp [v]; ring,
      delta3_Icc2 (by linarith [hv.2]) (by linarith [hv.1])]; ring_nf
  refine ⟨by rw [sum_Icc_three, h1, h2, h3]; ring, ?_⟩
  rw [sum_Icc_three, h1, h2, h3,
    show ((m0 - 1 : ℤ) : ℝ) - x0 = -1 - v by push_cast; dsimp [v]; ring,
    show (m0 : ℝ) - x0 = -v by dsimp [v]; ring,
    show ((m0 + 1 : ℤ) : ℝ) - x0 = 1 - v by push_cast; dsimp [v]; ring]; ring
/-- Exact zeroth discrete moment (`= 1`) of `delta3Kernel` on any full-support finite stencil. -/
theorem sum_delta3Kernel_eq_one (x0 : ℝ) {s : Finset ℤ}
    (hs : ∀ k : ℤ, |(k : ℝ) - x0| < 3 / 2 → k ∈ s) :
    ∑ k ∈ s, delta3Kernel ((k : ℝ) - x0) = 1 :=
  (sum_kernel_eq_stencil (fun _ ↦ delta3Kernel_eq_zero_of_le_abs) hs
    fun _ ↦ delta3Kernel_shift_eq_zero_of_notMem).trans (delta3_stencil_moments x0).1
/-- Exact zeroth discrete moment (`= 1`) of `delta3Kernel` over `ℤ`. -/
theorem tsum_delta3Kernel_eq_one (x0 : ℝ) : ∑' k : ℤ, delta3Kernel ((k : ℝ) - x0) = 1 :=
  (tsum_eq_sum fun _ hk ↦ delta3Kernel_shift_eq_zero_of_notMem hk).trans
    (delta3_stencil_moments x0).1
/-- Exact first discrete moment (`= 0`) of `delta3Kernel` on any full-support finite stencil. -/
theorem sum_mul_delta3Kernel_eq_zero (x0 : ℝ) {s : Finset ℤ}
    (hs : ∀ k : ℤ, |(k : ℝ) - x0| < 3 / 2 → k ∈ s) :
    ∑ k ∈ s, ((k : ℝ) - x0) * delta3Kernel ((k : ℝ) - x0) = 0 :=
  (sum_mul_kernel_eq_stencil (fun _ ↦ delta3Kernel_eq_zero_of_le_abs) hs
    fun _ ↦ delta3Kernel_shift_eq_zero_of_notMem).trans (delta3_stencil_moments x0).2
/-- Exact first discrete moment (`= 0`) of `delta3Kernel` over `ℤ`. -/
theorem tsum_mul_delta3Kernel_eq_zero (x0 : ℝ) :
    ∑' k : ℤ, ((k : ℝ) - x0) * delta3Kernel ((k : ℝ) - x0) = 0 :=
  (tsum_eq_sum fun k hk ↦ by rw [delta3Kernel_shift_eq_zero_of_notMem hk, mul_zero]).trans
    (delta3_stencil_moments x0).2

end Delta3

/-! ### 3. Peskin's four-point IB kernel `peskin4Kernel` -/

section Peskin4
/-- Peskin's four-point regularized immersed boundary kernel $\delta_4(r)$
(`Appendix.tex` lines 12–16). -/
noncomputable def peskin4Kernel (r : ℝ) : ℝ :=
  if |r| < 1 then (1 / 8) * (3 - 2 * |r| + Real.sqrt (1 + 4 * |r| - 4 * r ^ 2))
  else if |r| < 2 then (1 / 8) * (5 - 2 * |r| - Real.sqrt (-7 + 12 * |r| - 4 * r ^ 2)) else 0
theorem peskin4Kernel_def (r : ℝ) : peskin4Kernel r =
    if |r| < 1 then (1 / 8) * (3 - 2 * |r| + Real.sqrt (1 + 4 * |r| - 4 * r ^ 2))
    else if |r| < 2 then (1 / 8) * (5 - 2 * |r| - Real.sqrt (-7 + 12 * |r| - 4 * r ^ 2)) else 0 :=
  rfl
@[simp, grind =] theorem peskin4Kernel_neg (r : ℝ) : peskin4Kernel (-r) = peskin4Kernel r := by
  simp only [peskin4Kernel_def, abs_neg, neg_sq]
@[simp, grind =] theorem peskin4Kernel_abs (r : ℝ) : peskin4Kernel |r| = peskin4Kernel r := by
  simp only [peskin4Kernel_def, abs_abs, sq_abs]
/-- `peskin4Kernel r` vanishes for `2 ≤ |r|`. -/
theorem peskin4Kernel_eq_zero_of_le_abs {r : ℝ} (hr : 2 ≤ |r|) : peskin4Kernel r = 0 := by
  rw [peskin4Kernel_def, ite_eq_right (by linarith), ite_eq_right (not_lt_of_ge hr)]
private lemma peskin4Kernel_eq_le_form (r : ℝ) :
    peskin4Kernel r =
      if |r| ≤ 1 then (1 / 8) * (3 - 2 * |r| + Real.sqrt (1 + 4 * |r| - 4 * |r| ^ 2))
      else if |r| ≤ 2 then (1 / 8) * (5 - 2 * |r| - Real.sqrt (-7 + 12 * |r| - 4 * |r| ^ 2))
      else 0 := by
  rw [peskin4Kernel_def, ← sq_abs r]
  exact ite_lt_to_le2 (by norm_num) (fun h ↦ by rw [h]; norm_num) fun h ↦ by rw [h]; norm_num
private lemma peskin4_Icc1 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    peskin4Kernel x = (1 / 8) * (3 - 2 * x + Real.sqrt (1 + 4 * x - 4 * x ^ 2)) := by
  rw [peskin4Kernel_eq_le_form, abs_of_nonneg hx0, ite_eq_left hx1]
private lemma peskin4_Icc2 {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    peskin4Kernel x = (1 / 8) * (5 - 2 * x - Real.sqrt (-7 + 12 * x - 4 * x ^ 2)) := by
  rw [peskin4Kernel_eq_le_form, abs_of_nonneg (by linarith)]
  rcases eq_or_lt_of_le hx1 with rfl | hgt
  · rw [ite_eq_left le_rfl]; norm_num
  · rw [ite_eq_right hgt.not_ge, ite_eq_left hx2]
/-- `peskin4Kernel r` is strictly positive if and only if `|r| < 2`. -/
theorem peskin4Kernel_pos_iff {r : ℝ} : 0 < peskin4Kernel r ↔ |r| < 2 := by
  rw [peskin4Kernel_eq_le_form]; split_ifs with h1 h2
  · exact iff_of_true (by have := Real.sqrt_nonneg (1 + 4 * |r| - 4 * |r| ^ 2); linarith)
      (by linarith)
  · refine ⟨fun h ↦ lt_of_le_of_ne h2 ?_, fun hlt ↦ ?_⟩
    · rintro hEq; rw [hEq] at h; norm_num at h
    · have hsq : -7 + 12 * |r| - 4 * |r| ^ 2 < (5 - 2 * |r|) ^ 2 := by nlinarith
      linarith [(Real.sqrt_lt' (by linarith)).mpr hsq]
  · exact iff_of_false (lt_irrefl 0) (not_lt.mpr (le_of_not_ge h2))
/-- `peskin4Kernel` is globally nonnegative. -/
theorem peskin4Kernel_nonneg (r : ℝ) : 0 ≤ peskin4Kernel r :=
  nonneg_of_pos_iff_abs_lt (fun _ ↦ peskin4Kernel_pos_iff)
    (fun _ ↦ peskin4Kernel_eq_zero_of_le_abs) r
/-- `peskin4Kernel r` is bounded above by `1 / 2`. -/
theorem peskin4Kernel_le_half (r : ℝ) : peskin4Kernel r ≤ 1 / 2 := by
  rw [peskin4Kernel_eq_le_form]; split_ifs with h1 h2
  · have hsq : 1 + 4 * |r| - 4 * |r| ^ 2 ≤ (1 + 2 * |r|) ^ 2 := by nlinarith [abs_nonneg r]
    have hsqrt := Real.sqrt_le_iff.mpr ⟨by linarith [abs_nonneg r], hsq⟩; linarith
  · have := Real.sqrt_nonneg (-7 + 12 * |r| - 4 * |r| ^ 2); linarith
  · norm_num
/-- `peskin4Kernel` is strictly decreasing on `[0, 2]`. -/
theorem peskin4Kernel_strictAntiOn : StrictAntiOn peskin4Kernel (Set.Icc 0 2) := by
  have h1 : StrictAntiOn peskin4Kernel (Set.Icc 0 1) := fun a ha b hb hab ↦ by
    rw [peskin4_Icc1 ha.1 ha.2, peskin4_Icc1 hb.1 hb.2]
    set sa := Real.sqrt (1 + 4 * a - 4 * a ^ 2); set sb := Real.sqrt (1 + 4 * b - 4 * b ^ 2)
    have hsa : 1 ≤ sa := Real.one_le_sqrt.mpr (by nlinarith [ha.1, ha.2])
    have hsa2 : sa ^ 2 = 1 + 4 * a - 4 * a ^ 2 := Real.sq_sqrt (by nlinarith [ha.1, ha.2])
    have hsb2 : sb ^ 2 = 1 + 4 * b - 4 * b ^ 2 := Real.sq_sqrt (by nlinarith [hb.1, hb.2])
    have hsq_diff : sb ^ 2 < (2 * (b - a) + sa) ^ 2 := by nlinarith [ha.1, hsa, hsa2, hsb2]
    have hnonneg : 0 ≤ 2 * (b - a) + sa := by linarith [hab, hsa]
    have hlt : sb < 2 * (b - a) + sa := by nlinarith [sq_nonneg (sb - (2 * (b - a) + sa))]
    linarith
  have h2 : StrictAntiOn peskin4Kernel (Set.Icc 1 2) := fun a ha b hb hab ↦ by
    rw [peskin4_Icc2 ha.1 ha.2, peskin4_Icc2 hb.1 hb.2]
    set sa := Real.sqrt (-7 + 12 * a - 4 * a ^ 2); set sb := Real.sqrt (-7 + 12 * b - 4 * b ^ 2)
    have hsb : 1 ≤ sb := Real.one_le_sqrt.mpr (by nlinarith [hb.1, hb.2])
    have hsa2 : sa ^ 2 = -7 + 12 * a - 4 * a ^ 2 := Real.sq_sqrt (by nlinarith [ha.1, ha.2])
    have hsb2 : sb ^ 2 = -7 + 12 * b - 4 * b ^ 2 := Real.sq_sqrt (by nlinarith [hb.1, hb.2])
    have hsq_diff : sa ^ 2 < (2 * (b - a) + sb) ^ 2 := by nlinarith [hb.2, hsb, hsa2, hsb2]
    have hnonneg : 0 ≤ 2 * (b - a) + sb := by linarith [hab, hsb]
    have hlt : sa < 2 * (b - a) + sb := by nlinarith [sq_nonneg (sa - (2 * (b - a) + sb))]
    linarith
  exact strictAntiOn_Icc_union 1 (by norm_num) (by norm_num) h1 h2
/-- `peskin4Kernel` is antitone on `[0, ∞)`. -/
theorem peskin4Kernel_antitoneOn : AntitoneOn peskin4Kernel (Set.Ici 0) :=
  antitoneOn_Ici_of_strictAntiOn_Icc (by norm_num) peskin4Kernel_strictAntiOn fun r hr ↦
    peskin4Kernel_eq_zero_of_le_abs (by rwa [abs_of_nonneg (by linarith)])
/-- `peskin4Kernel` is globally continuous on `ℝ`. -/
theorem continuous_peskin4Kernel : Continuous peskin4Kernel := by
  rw [show peskin4Kernel = _ from funext peskin4Kernel_eq_le_form]
  exact continuous_piecewise2_abs (by norm_num)
    (fun s ↦ (1 / 8) * (3 - 2 * s + Real.sqrt (1 + 4 * s - 4 * s ^ 2)))
    (fun s ↦ (1 / 8) * (5 - 2 * s - Real.sqrt (-7 + 12 * s - 4 * s ^ 2)))
    (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
private lemma peskin4Kernel_shift_eq_zero_of_notMem {x0 : ℝ} {k : ℤ}
    (hk : k ∉ Finset.Icc (⌊x0⌋ - 1) (⌊x0⌋ + 2)) : peskin4Kernel ((k : ℝ) - x0) = 0 := by
  apply peskin4Kernel_eq_zero_of_le_abs; by_contra! hlt; have hu := floor_bounds x0
  exact hk (mem_Icc_of_abs_sub_lt (by push_cast; linarith [hu.1])
    (by push_cast; linarith [hu.2]) hlt)
private lemma peskin4Kernel_stencil_vals (x0 : ℝ) :
    let m0 : ℤ := ⌊x0⌋; let u : ℝ := x0 - m0; let sqr : ℝ := Real.sqrt (1 + 4 * u - 4 * u ^ 2)
    peskin4Kernel (((m0 - 1 : ℤ) : ℝ) - x0) = (1 / 8) * (3 - 2 * u - sqr) ∧
      peskin4Kernel ((m0 : ℝ) - x0) = (1 / 8) * (3 - 2 * u + sqr) ∧
      peskin4Kernel (((m0 + 1 : ℤ) : ℝ) - x0) = (1 / 8) * (1 + 2 * u + sqr) ∧
      peskin4Kernel (((m0 + 2 : ℤ) : ℝ) - x0) = (1 / 8) * (1 + 2 * u - sqr) := by
  intro m0 u sqr; have hu := floor_bounds x0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show ((m0 - 1 : ℤ) : ℝ) - x0 = -(1 + u) by push_cast; dsimp [u]; ring, peskin4Kernel_neg,
      peskin4_Icc2 (by linarith [hu.1]) (by linarith [hu.2]),
      show -7 + 12 * (1 + u) - 4 * (1 + u) ^ 2 = 1 + 4 * u - 4 * u ^ 2 by ring]; dsimp [sqr]; ring
  · rw [show (m0 : ℝ) - x0 = -u by dsimp [u]; ring, peskin4Kernel_neg,
      peskin4_Icc1 hu.1 (by linarith [hu.2])]
  · rw [show ((m0 + 1 : ℤ) : ℝ) - x0 = 1 - u by push_cast; dsimp [u]; ring,
      peskin4_Icc1 (by linarith [hu.2]) (by linarith [hu.1]),
      show 1 + 4 * (1 - u) - 4 * (1 - u) ^ 2 = 1 + 4 * u - 4 * u ^ 2 by ring]; dsimp [sqr]; ring
  · rw [show ((m0 + 2 : ℤ) : ℝ) - x0 = 2 - u by push_cast; dsimp [u]; ring,
      peskin4_Icc2 (by linarith [hu.2]) (by linarith [hu.1]),
      show -7 + 12 * (2 - u) - 4 * (2 - u) ^ 2 = 1 + 4 * u - 4 * u ^ 2 by ring]; dsimp [sqr]; ring
/-- Shifted values of `peskin4Kernel` are summable over `ℤ`. -/
theorem summable_peskin4Kernel_shift (x0 : ℝ) :
    Summable (fun k : ℤ ↦ peskin4Kernel ((k : ℝ) - x0)) :=
  summable_of_finset_support fun _ hk ↦ peskin4Kernel_shift_eq_zero_of_notMem hk
/-- First-moment summands of `peskin4Kernel` are summable over `ℤ`. -/
theorem summable_mul_peskin4Kernel_shift (x0 : ℝ) :
    Summable (fun k : ℤ ↦ ((k : ℝ) - x0) * peskin4Kernel ((k : ℝ) - x0)) :=
  summable_of_finset_support fun k hk ↦ by rw [peskin4Kernel_shift_eq_zero_of_notMem hk, mul_zero]
/-- Squared values of `peskin4Kernel` are summable over `ℤ`. -/
theorem summable_sq_peskin4Kernel_shift (x0 : ℝ) :
    Summable (fun k : ℤ ↦ peskin4Kernel ((k : ℝ) - x0) ^ 2) :=
  summable_of_finset_support fun k hk ↦ by rw [peskin4Kernel_shift_eq_zero_of_notMem hk]; norm_num
/-- Peskin's odd subgrid sum condition: `δ₄(⌊x₀⌋ - 1 - x₀) + δ₄(⌊x₀⌋ + 1 - x₀) = 1 / 2`. -/
theorem peskin4Kernel_subgrid_odd_sum (x0 : ℝ) :
    peskin4Kernel (((⌊x0⌋ - 1 : ℤ) : ℝ) - x0) + peskin4Kernel (((⌊x0⌋ + 1 : ℤ) : ℝ) - x0) =
      1 / 2 := by
  have hvals := peskin4Kernel_stencil_vals x0; rw [hvals.1, hvals.2.2.1]; ring
/-- Peskin's even subgrid sum condition: `δ₄(⌊x₀⌋ - x₀) + δ₄(⌊x₀⌋ + 2 - x₀) = 1 / 2`. -/
theorem peskin4Kernel_subgrid_even_sum (x0 : ℝ) :
    peskin4Kernel ((⌊x0⌋ : ℝ) - x0) + peskin4Kernel (((⌊x0⌋ + 2 : ℤ) : ℝ) - x0) = 1 / 2 := by
  have hvals := peskin4Kernel_stencil_vals x0; rw [hvals.2.1, hvals.2.2.2]; ring
private lemma peskin4_stencil_moments (x0 : ℝ) :
    (∑ k ∈ Finset.Icc (⌊x0⌋ - 1) (⌊x0⌋ + 2), peskin4Kernel ((k : ℝ) - x0) = 1) ∧
      (∑ k ∈ Finset.Icc (⌊x0⌋ - 1) (⌊x0⌋ + 2), ((k : ℝ) - x0) * peskin4Kernel ((k : ℝ) - x0) = 0) ∧
      (∑ k ∈ Finset.Icc (⌊x0⌋ - 1) (⌊x0⌋ + 2), peskin4Kernel ((k : ℝ) - x0) ^ 2 = 3 / 8) := by
  set m0 : ℤ := ⌊x0⌋; set u : ℝ := x0 - m0; set sqr : ℝ := Real.sqrt (1 + 4 * u - 4 * u ^ 2)
  have hu := floor_bounds x0
  have hsqr2 : sqr ^ 2 = 1 + 4 * u - 4 * u ^ 2 := Real.sq_sqrt (by nlinarith [hu.1, hu.2])
  have hvals := peskin4Kernel_stencil_vals x0
  refine ⟨by rw [sum_Icc_four, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2]; ring, ?_, ?_⟩
  · rw [sum_Icc_four, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2,
      show ((m0 - 1 : ℤ) : ℝ) - x0 = -1 - u by push_cast; dsimp [u]; ring,
      show (m0 : ℝ) - x0 = -u by dsimp [u]; ring,
      show ((m0 + 1 : ℤ) : ℝ) - x0 = 1 - u by push_cast; dsimp [u]; ring,
      show ((m0 + 2 : ℤ) : ℝ) - x0 = 2 - u by push_cast; dsimp [u]; ring]; ring
  · rw [sum_Icc_four, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2]
    calc ((1 / 8) * (3 - 2 * u - sqr)) ^ 2 + ((1 / 8) * (3 - 2 * u + sqr)) ^ 2 +
          ((1 / 8) * (1 + 2 * u + sqr)) ^ 2 + ((1 / 8) * (1 + 2 * u - sqr)) ^ 2
        = (1 / 64) * (2 * (3 - 2 * u) ^ 2 + 2 * (1 + 2 * u) ^ 2 + 4 * sqr ^ 2) := by ring
      _ = (1 / 64) * (2 * (3 - 2 * u) ^ 2 + 2 * (1 + 2 * u) ^ 2 + 4 * (1 + 4 * u - 4 * u ^ 2)) :=
          by rw [hsqr2]
      _ = 3 / 8 := by ring
/-- Exact zeroth discrete moment (`= 1`) of `peskin4Kernel` on any full-support finite stencil. -/
theorem sum_peskin4Kernel_eq_one (x0 : ℝ) {s : Finset ℤ}
    (hs : ∀ k : ℤ, |(k : ℝ) - x0| < 2 → k ∈ s) : ∑ k ∈ s, peskin4Kernel ((k : ℝ) - x0) = 1 :=
  (sum_kernel_eq_stencil (fun _ ↦ peskin4Kernel_eq_zero_of_le_abs) hs
    fun _ ↦ peskin4Kernel_shift_eq_zero_of_notMem).trans (peskin4_stencil_moments x0).1
/-- Exact zeroth discrete moment (`= 1`) of `peskin4Kernel` over `ℤ`. -/
theorem tsum_peskin4Kernel_eq_one (x0 : ℝ) : ∑' k : ℤ, peskin4Kernel ((k : ℝ) - x0) = 1 :=
  (tsum_eq_sum fun _ hk ↦ peskin4Kernel_shift_eq_zero_of_notMem hk).trans
    (peskin4_stencil_moments x0).1
/-- Exact first discrete moment (`= 0`) of `peskin4Kernel` on any full-support finite stencil. -/
theorem sum_mul_peskin4Kernel_eq_zero (x0 : ℝ) {s : Finset ℤ}
    (hs : ∀ k : ℤ, |(k : ℝ) - x0| < 2 → k ∈ s) :
    ∑ k ∈ s, ((k : ℝ) - x0) * peskin4Kernel ((k : ℝ) - x0) = 0 :=
  (sum_mul_kernel_eq_stencil (fun _ ↦ peskin4Kernel_eq_zero_of_le_abs) hs
    fun _ ↦ peskin4Kernel_shift_eq_zero_of_notMem).trans (peskin4_stencil_moments x0).2.1
/-- Exact first discrete moment (`= 0`) of `peskin4Kernel` over `ℤ`. -/
theorem tsum_mul_peskin4Kernel_eq_zero (x0 : ℝ) :
    ∑' k : ℤ, ((k : ℝ) - x0) * peskin4Kernel ((k : ℝ) - x0) = 0 :=
  (tsum_eq_sum fun k hk ↦ by rw [peskin4Kernel_shift_eq_zero_of_notMem hk, mul_zero]).trans
    (peskin4_stencil_moments x0).2.1
/-- Peskin's quadratic norm condition (`∑ δ₄² = 3 / 8`) on any full-support finite stencil. -/
theorem sum_sq_peskin4Kernel_eq (x0 : ℝ) {s : Finset ℤ}
    (hs : ∀ k : ℤ, |(k : ℝ) - x0| < 2 → k ∈ s) :
    ∑ k ∈ s, peskin4Kernel ((k : ℝ) - x0) ^ 2 = 3 / 8 :=
  ((Finset.sum_subset Finset.subset_union_left fun k _ hk ↦ by
    rw [peskin4Kernel_eq_zero_of_le_abs (le_of_not_gt fun hlt ↦ hk (hs k hlt))]; norm_num).trans
    (Finset.sum_subset Finset.subset_union_right fun k _ hk ↦ by
      rw [peskin4Kernel_shift_eq_zero_of_notMem hk]; norm_num).symm).trans
    (peskin4_stencil_moments x0).2.2
/-- Peskin's quadratic norm condition (`∑' δ₄² = 3 / 8`) over `ℤ`. -/
theorem tsum_sq_peskin4Kernel_eq (x0 : ℝ) : ∑' k : ℤ, peskin4Kernel ((k : ℝ) - x0) ^ 2 = 3 / 8 :=
  (tsum_eq_sum fun k hk ↦ by rw [peskin4Kernel_shift_eq_zero_of_notMem hk]; norm_num).trans
    (peskin4_stencil_moments x0).2.2

end Peskin4

/-! ### 4. Radial basis function `rbfKernel` and two-point spline `phi2SplineKernel` -/

section RBFAndPhi2
/-- Four-point truncated Gaussian radial basis function kernel $\mathrm{RBF}(r)$
(`Appendix.tex` lines 17–20). -/
noncomputable def rbfKernel (r : ℝ) : ℝ := if |r| < 2 then Real.exp (-2 * r ^ 2) else 0
theorem rbfKernel_def (r : ℝ) :
    rbfKernel r = if |r| < 2 then Real.exp (-2 * r ^ 2) else 0 := rfl
@[simp, grind =] theorem rbfKernel_neg (r : ℝ) : rbfKernel (-r) = rbfKernel r := by
  simp only [rbfKernel_def, abs_neg, neg_sq]
@[simp, grind =] theorem rbfKernel_abs (r : ℝ) : rbfKernel |r| = rbfKernel r := by
  simp only [rbfKernel_def, abs_abs, sq_abs]
/-- `rbfKernel r` vanishes for `2 ≤ |r|`. -/
theorem rbfKernel_eq_zero_of_le_abs {r : ℝ} (hr : 2 ≤ |r|) : rbfKernel r = 0 := by
  rw [rbfKernel_def, ite_eq_right (not_lt_of_ge hr)]
/-- `rbfKernel r` is strictly positive if and only if `|r| < 2`. -/
theorem rbfKernel_pos_iff {r : ℝ} : 0 < rbfKernel r ↔ |r| < 2 := by
  rw [rbfKernel_def]; split_ifs with h
  · exact iff_of_true (Real.exp_pos _) h
  · exact iff_of_false (lt_irrefl 0) h
/-- `rbfKernel` is globally nonnegative. -/
theorem rbfKernel_nonneg (r : ℝ) : 0 ≤ rbfKernel r :=
  nonneg_of_pos_iff_abs_lt (fun _ ↦ rbfKernel_pos_iff) (fun _ ↦ rbfKernel_eq_zero_of_le_abs) r
/-- `rbfKernel r` is bounded above by `1`. -/
theorem rbfKernel_le_one (r : ℝ) : rbfKernel r ≤ 1 := by
  rw [rbfKernel_def]; split_ifs
  · exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  · norm_num
/-- `rbfKernel` fails the zeroth discrete moment at `x₀ = 0` (`MLSTheory.tex` line 120). -/
theorem tsum_rbfKernel_zero_ne_one : ∑' k : ℤ, rbfKernel ((k : ℝ) - 0) ≠ 1 := by
  have hs0 : ∀ k : ℤ, k ∉ Finset.Icc ((0 : ℤ) - 1) ((0 : ℤ) + 1) →
      rbfKernel ((k : ℝ) - 0) = 0 := fun k hk ↦ by
    apply rbfKernel_eq_zero_of_le_abs; by_contra! hlt
    exact hk (mem_Icc_of_abs_sub_lt (by norm_num) (by norm_num) hlt)
  rw [tsum_eq_sum hs0, sum_Icc_three,
    show rbfKernel (((0 - 1 : ℤ) : ℝ) - 0) = Real.exp (-2) by rw [rbfKernel_def]; norm_num,
    show rbfKernel ((0 : ℤ) - 0) = 1 by rw [rbfKernel_def]; norm_num,
    show rbfKernel (((0 + 1 : ℤ) : ℝ) - 0) = Real.exp (-2) by rw [rbfKernel_def]; norm_num]
  linarith [Real.exp_pos (-2)]
private lemma rbf_one_fifth_bound {u : ℝ} (hu_lo : 23 / 25 ≤ u) (hu_hi : u ≤ 25 / 27) :
    (-6 / 5 : ℝ) * u ^ 36 - (1 / 5 : ℝ) * u + (4 / 5 : ℝ) * u ^ 16 + (9 / 5 : ℝ) * u ^ 81 < 0 := by
  have hu0 : 0 ≤ u := by linarith
  have hu4_lo : (5 / 7 : ℝ) ≤ u ^ 4 :=
    (by norm_num : (5 / 7 : ℝ) ≤ (23 / 25) ^ 4).trans (pow_le_pow_left₀ (by norm_num) hu_lo 4)
  have hu4_hi : u ^ 4 ≤ 14 / 19 := (pow_le_pow_left₀ hu0 hu_hi 4).trans (by norm_num)
  have hu36_lo : (4 / 11 : ℝ) ^ 3 ≤ u ^ 36 := by
    have h12 : (4 / 11 : ℝ) ≤ u ^ 12 := by
      rw [show u ^ 12 = (u ^ 4) ^ 3 by ring]
      exact (by norm_num : (4 / 11 : ℝ) ≤ (5 / 7) ^ 3).trans
        (pow_le_pow_left₀ (by norm_num) hu4_lo 3)
    rw [show u ^ 36 = (u ^ 12) ^ 3 by ring]; exact pow_le_pow_left₀ (by norm_num) h12 3
  have hu16_hi : u ^ 16 ≤ 59 / 200 := by
    rw [show u ^ 16 = (u ^ 4) ^ 4 by ring]
    exact (pow_le_pow_left₀ (by positivity) hu4_hi 4).trans (by norm_num)
  have hu81_hi : u ^ 81 ≤ (3 / 10 : ℝ) ^ 5 := by
    have hu80 : u ^ 80 ≤ (3 / 10 : ℝ) ^ 5 := by
      rw [show u ^ 80 = (u ^ 16) ^ 5 by ring]
      exact pow_le_pow_left₀ (by positivity) (hu16_hi.trans (by norm_num)) 5
    calc u ^ 81 = u ^ 80 * u := by ring
      _ ≤ u ^ 80 * 1 := mul_le_mul_of_nonneg_left (hu_hi.trans (by norm_num)) (by positivity)
      _ ≤ (3 / 10 : ℝ) ^ 5 := by simpa using hu80
  have hrats : (-6 / 5 : ℝ) * (4 / 11) ^ 3 - (1 / 5) * (23 / 25) + (4 / 5) * (59 / 200) +
      (9 / 5) * (3 / 10) ^ 5 < 0 := by norm_num
  linarith only [hu_lo, hu36_lo, hu16_hi, hu81_hi, hrats]
/-- `rbfKernel` fails the first discrete moment condition at `x₀ = 1 / 5`
(`MLSTheory.tex` line 120). -/
theorem tsum_mul_rbfKernel_one_fifth_ne_zero :
    ∑' k : ℤ, ((k : ℝ) - 1 / 5) * rbfKernel ((k : ℝ) - 1 / 5) ≠ 0 := by
  have hs0 : ∀ k : ℤ, k ∉ Finset.Icc ((0 : ℤ) - 1) ((0 : ℤ) + 2) →
      ((k : ℝ) - 1 / 5) * rbfKernel ((k : ℝ) - 1 / 5) = 0 := fun k hk ↦ by
    rw [rbfKernel_eq_zero_of_le_abs, mul_zero]; by_contra! hlt
    exact hk (mem_Icc_of_abs_sub_lt (by norm_num) (by norm_num) hlt)
  rw [tsum_eq_sum hs0, sum_Icc_four]
  have h_eval : ∀ (k : ℤ) (n : ℕ), |(k : ℝ) - 1 / 5| < 2 →
      -2 * ((k : ℝ) - 1 / 5) ^ 2 = (n : ℝ) * (-2 / 25) →
      rbfKernel ((k : ℝ) - 1 / 5) = Real.exp (-2 / 25) ^ n := fun k n hk ha ↦ by
    rw [rbfKernel_def, ite_eq_left hk, ha, Real.exp_nat_mul]
  rw [h_eval (0 - 1) 36 (by norm_num) (by norm_num),
    show rbfKernel ((0 : ℤ) - 1 / 5) = Real.exp (-2 / 25) by
      simpa using h_eval 0 1 (by norm_num) (by norm_num),
    h_eval (0 + 1) 16 (by norm_num) (by norm_num), h_eval (0 + 2) 81 (by norm_num) (by norm_num)]
  have hu_lo : (23 / 25 : ℝ) ≤ Real.exp (-2 / 25) := by
    have := Real.add_one_le_exp (-2 / 25 : ℝ); linarith
  have hu_hi : Real.exp (-2 / 25) ≤ 25 / 27 := by
    have h1 : (27 / 25 : ℝ) ≤ Real.exp (2 / 25) := by
      have := Real.add_one_le_exp (2 / 25 : ℝ); linarith
    calc Real.exp (-2 / 25 : ℝ) = (Real.exp (2 / 25))⁻¹ := by rw [← Real.exp_neg]; norm_num
      _ ≤ (27 / 25)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 25 / 27 := by norm_num
  have hrew :
      (((0 - 1 : ℤ) : ℝ) - 1 / 5) * Real.exp (-2 / 25) ^ 36 +
          ((0 : ℤ) - 1 / 5 : ℝ) * Real.exp (-2 / 25) +
          (((0 + 1 : ℤ) : ℝ) - 1 / 5) * Real.exp (-2 / 25) ^ 16 +
          (((0 + 2 : ℤ) : ℝ) - 1 / 5) * Real.exp (-2 / 25) ^ 81 =
        (-6 / 5 : ℝ) * Real.exp (-2 / 25) ^ 36 - (1 / 5 : ℝ) * Real.exp (-2 / 25) +
          (4 / 5 : ℝ) * Real.exp (-2 / 25) ^ 16 + (9 / 5 : ℝ) * Real.exp (-2 / 25) ^ 81 := by
    push_cast; ring
  exact hrew ▸ ne_of_lt (rbf_one_fifth_bound hu_lo hu_hi)
/-- Two-point (2.4-cell wide) cubic spline kernel $\varphi_2$ (`Appendix.tex` lines 21–25, 39),
evaluated via $\bar{r} = |r| / (6 / 5)$. -/
noncomputable def phi2SplineKernel (r : ℝ) : ℝ :=
  let rbar := |r| / (6 / 5)
  if rbar < 1 / 2 then 2 / 3 - 4 * rbar ^ 2 + 4 * rbar ^ 3
  else if rbar < 1 then 4 / 3 - 4 * rbar + 4 * rbar ^ 2 - (4 / 3) * rbar ^ 3 else 0
theorem phi2SplineKernel_def (r : ℝ) : phi2SplineKernel r = let rbar := |r| / (6 / 5)
    if rbar < 1 / 2 then 2 / 3 - 4 * rbar ^ 2 + 4 * rbar ^ 3
    else if rbar < 1 then 4 / 3 - 4 * rbar + 4 * rbar ^ 2 - (4 / 3) * rbar ^ 3 else 0 := rfl
@[simp, grind =] theorem phi2SplineKernel_neg (r : ℝ) :
    phi2SplineKernel (-r) = phi2SplineKernel r := by simp only [phi2SplineKernel_def, abs_neg]
@[simp, grind =] theorem phi2SplineKernel_abs (r : ℝ) :
    phi2SplineKernel |r| = phi2SplineKernel r := by simp only [phi2SplineKernel_def, abs_abs]
/-- `phi2SplineKernel r` vanishes for `6 / 5 ≤ |r|`. -/
theorem phi2SplineKernel_eq_zero_of_le_abs {r : ℝ} (hr : 6 / 5 ≤ |r|) :
    phi2SplineKernel r = 0 := by
  rw [phi2SplineKernel_def]; dsimp only
  have hrb : 1 ≤ |r| / (6 / 5) := by linarith
  rw [ite_eq_right (by linarith), ite_eq_right (not_lt_of_ge hrb)]
private lemma phi2SplineKernel_eq_le_form (r : ℝ) :
    phi2SplineKernel r = if |r| ≤ 3 / 5 then
        2 / 3 - 4 * (|r| / (6 / 5)) ^ 2 + 4 * (|r| / (6 / 5)) ^ 3
      else if |r| ≤ 6 / 5 then (4 / 3) * (1 - |r| / (6 / 5)) ^ 3 else 0 := by
  rw [phi2SplineKernel_def]; dsimp only; set s := |r|
  have h1 : (s / (6 / 5) < 1 / 2) ↔ s < 3 / 5 := by constructor <;> intro h <;> linarith
  have h2 : (s / (6 / 5) < 1) ↔ s < 6 / 5 := by constructor <;> intro h <;> linarith
  have hmid : 4 / 3 - 4 * (s / (6 / 5)) + 4 * (s / (6 / 5)) ^ 2 - (4 / 3) * (s / (6 / 5)) ^ 3 =
      (4 / 3) * (1 - s / (6 / 5)) ^ 3 := by ring
  simp_rw [h1, h2, hmid]
  exact ite_lt_to_le2 (by norm_num) (fun h ↦ by rw [h]; norm_num) fun h ↦ by rw [h]; norm_num
/-- `phi2SplineKernel r` is strictly positive if and only if `|r| < 6 / 5`. -/
theorem phi2SplineKernel_pos_iff {r : ℝ} : 0 < phi2SplineKernel r ↔ |r| < 6 / 5 := by
  rw [phi2SplineKernel_eq_le_form]; set s := |r|; split_ifs with h1 h2
  · have h_id : 2 / 3 - 4 * (s / (6 / 5)) ^ 2 + 4 * (s / (6 / 5)) ^ 3 = 1 / 6 +
        (1 - 2 * (s / (6 / 5))) * ((1 / 2) * (1 - 4 * (s / (6 / 5)) ^ 2) + s / (6 / 5)) := by ring
    have h4 : 4 * (s / (6 / 5)) ^ 2 ≤ 1 := by nlinarith [abs_nonneg r]
    have hprod : 0 ≤ (1 - 2 * (s / (6 / 5))) *
        ((1 / 2) * (1 - 4 * (s / (6 / 5)) ^ 2) + s / (6 / 5)) :=
      mul_nonneg (by linarith) (by linarith [abs_nonneg r])
    rw [h_id]; exact iff_of_true (by linarith) (by linarith)
  · refine ⟨fun h ↦ lt_of_le_of_ne h2 ?_, fun hlt ↦ ?_⟩
    · rintro hEq; rw [hEq] at h; norm_num at h
    · have : 0 < 1 - s / (6 / 5) := by linarith
      positivity
  · exact iff_of_false (lt_irrefl 0) (not_lt.mpr (le_of_not_ge h2))
/-- `phi2SplineKernel` is globally nonnegative. -/
theorem phi2SplineKernel_nonneg (r : ℝ) : 0 ≤ phi2SplineKernel r :=
  nonneg_of_pos_iff_abs_lt (fun _ ↦ phi2SplineKernel_pos_iff)
    (fun _ ↦ phi2SplineKernel_eq_zero_of_le_abs) r
/-- `phi2SplineKernel` is globally continuous on `ℝ`. -/
theorem continuous_phi2SplineKernel : Continuous phi2SplineKernel := by
  rw [show phi2SplineKernel = _ from funext phi2SplineKernel_eq_le_form]
  exact continuous_piecewise2_abs (by norm_num)
    (fun s ↦ 2 / 3 - 4 * (s / (6 / 5)) ^ 2 + 4 * (s / (6 / 5)) ^ 3)
    (fun s ↦ (4 / 3) * (1 - s / (6 / 5)) ^ 3) (by fun_prop) (by fun_prop)
    (by norm_num) (by norm_num)
/-- Exact zeroth discrete moment of `phi2SplineKernel` at `x₀ = 0`: `55 / 81`. -/
theorem tsum_phi2SplineKernel_zero_eq : ∑' k : ℤ, phi2SplineKernel ((k : ℝ) - 0) = 55 / 81 := by
  have hs0 : ∀ k : ℤ, k ∉ Finset.Icc ((0 : ℤ) - 1) ((0 : ℤ) + 1) →
      phi2SplineKernel ((k : ℝ) - 0) = 0 := fun k hk ↦ by
    apply phi2SplineKernel_eq_zero_of_le_abs; by_contra! hlt
    exact hk (mem_Icc_of_abs_sub_lt (by norm_num) (by norm_num) hlt)
  rw [tsum_eq_sum hs0, sum_Icc_three]; norm_num [phi2SplineKernel_def]
/-- `phi2SplineKernel` fails the zeroth discrete moment condition at `x₀ = 0`. -/
theorem tsum_phi2SplineKernel_zero_ne_one : ∑' k : ℤ, phi2SplineKernel ((k : ℝ) - 0) ≠ 1 := by
  rw [tsum_phi2SplineKernel_zero_eq]; norm_num
/-- Exact first discrete moment of `phi2SplineKernel` at `x₀ = 1 / 5`: `-61 / 810`. -/
theorem tsum_mul_phi2SplineKernel_one_fifth_eq :
    ∑' k : ℤ, ((k : ℝ) - 1 / 5) * phi2SplineKernel ((k : ℝ) - 1 / 5) = -61 / 810 := by
  have hs0 : ∀ k : ℤ, k ∉ ({0, 1} : Finset ℤ) →
      ((k : ℝ) - 1 / 5) * phi2SplineKernel ((k : ℝ) - 1 / 5) = 0 := fun k hk ↦ by
    rw [phi2SplineKernel_eq_zero_of_le_abs, mul_zero]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases (by omega : k ≤ -1 ∨ 2 ≤ k) with h | h
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]; linarith
    · have : (2 : ℝ) ≤ k := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  rw [tsum_eq_sum hs0, Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [phi2SplineKernel_def]
/-- `phi2SplineKernel` fails the first discrete moment condition at `x₀ = 1 / 5`. -/
theorem tsum_mul_phi2SplineKernel_one_fifth_ne_zero :
    ∑' k : ℤ, ((k : ℝ) - 1 / 5) * phi2SplineKernel ((k : ℝ) - 1 / 5) ≠ 0 := by
  rw [tsum_mul_phi2SplineKernel_one_fifth_eq]; norm_num

end RBFAndPhi2

/-! ### 5. Five-point spline kernel `phi5SplineKernel` and `appendixPhi5Printed` -/

section Phi5
/-- Literal printed five-point spline expression from `Appendix.tex` lines 26–30 and 39,
featuring `+ 655` on `1 / 2 ≤ |r| < 3 / 2`. -/
noncomputable def appendixPhi5Printed (r : ℝ) : ℝ :=
  let κ := |r| + 5 / 2
  if |r| < 1 / 2 then (1 / 24) * (6 * κ ^ 4 - 60 * κ ^ 3 + 210 * κ ^ 2 - 300 * κ + 155)
  else if |r| < 3 / 2 then (1 / 24) * (-4 * κ ^ 4 + 60 * κ ^ 3 - 330 * κ ^ 2 + 780 * κ + 655)
  else if |r| < 5 / 2 then (1 / 24) * (κ ^ 4 - 20 * κ ^ 3 + 150 * κ ^ 2 - 500 * κ + 625) else 0
theorem appendixPhi5Printed_def (r : ℝ) : appendixPhi5Printed r = let κ := |r| + 5 / 2
    if |r| < 1 / 2 then (1 / 24) * (6 * κ ^ 4 - 60 * κ ^ 3 + 210 * κ ^ 2 - 300 * κ + 155)
    else if |r| < 3 / 2 then (1 / 24) * (-4 * κ ^ 4 + 60 * κ ^ 3 - 330 * κ ^ 2 + 780 * κ + 655)
    else if |r| < 5 / 2 then (1 / 24) * (κ ^ 4 - 20 * κ ^ 3 + 150 * κ ^ 2 - 500 * κ + 625) else 0 :=
  rfl
/-- Repaired five-point quartic B-spline kernel $\varphi_5(r)$ (`- 655` on
`1 / 2 ≤ |r| < 3 / 2`, corresponding to the centered quartic cardinal B-spline $M_5$). -/
noncomputable def phi5SplineKernel (r : ℝ) : ℝ :=
  let κ := |r| + 5 / 2
  if |r| < 1 / 2 then (1 / 24) * (6 * κ ^ 4 - 60 * κ ^ 3 + 210 * κ ^ 2 - 300 * κ + 155)
  else if |r| < 3 / 2 then (1 / 24) * (-4 * κ ^ 4 + 60 * κ ^ 3 - 330 * κ ^ 2 + 780 * κ - 655)
  else if |r| < 5 / 2 then (1 / 24) * (κ ^ 4 - 20 * κ ^ 3 + 150 * κ ^ 2 - 500 * κ + 625) else 0
theorem phi5SplineKernel_def (r : ℝ) : phi5SplineKernel r = let κ := |r| + 5 / 2
    if |r| < 1 / 2 then (1 / 24) * (6 * κ ^ 4 - 60 * κ ^ 3 + 210 * κ ^ 2 - 300 * κ + 155)
    else if |r| < 3 / 2 then (1 / 24) * (-4 * κ ^ 4 + 60 * κ ^ 3 - 330 * κ ^ 2 + 780 * κ - 655)
    else if |r| < 5 / 2 then (1 / 24) * (κ ^ 4 - 20 * κ ^ 3 + 150 * κ ^ 2 - 500 * κ + 625) else 0 :=
  rfl
@[simp, grind =] theorem phi5SplineKernel_neg (r : ℝ) :
    phi5SplineKernel (-r) = phi5SplineKernel r := by simp only [phi5SplineKernel_def, abs_neg]
@[simp, grind =] theorem phi5SplineKernel_abs (r : ℝ) :
    phi5SplineKernel |r| = phi5SplineKernel r := by simp only [phi5SplineKernel_def, abs_abs]
/-- `appendixPhi5Printed` evaluates to `1321 / 24` at `r = 1 / 2` (jump from `11 / 24`). -/
theorem appendixPhi5Printed_at_half : appendixPhi5Printed (1 / 2) = 1321 / 24 := by
  norm_num [appendixPhi5Printed_def]
/-- `appendixPhi5Printed` is discontinuous at `r = 1 / 2` (`Appendix.tex` line 28). -/
theorem not_continuousAt_appendixPhi5Printed_half :
    ¬ ContinuousAt appendixPhi5Printed (1 / 2) := by
  intro hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  set r : ℝ := 1 / 2 - min (δ / 2) (1 / 4)
  have hr_pos : 0 < r := by dsimp [r]; linarith [min_le_right (δ / 2) (1 / 4)]
  have hr_lt : r < 1 / 2 := by
    dsimp [r]; linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 4)]
  have hdist : dist r (1 / 2) < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)]
    dsimp [r]; linarith [min_le_left (δ / 2) (1 / 4)]
  have hclose := hball hdist
  rw [Real.dist_eq, appendixPhi5Printed_at_half] at hclose
  have hval : appendixPhi5Printed r = 115 / 192 - (5 / 8) * r ^ 2 + (1 / 4) * r ^ 4 := by
    rw [appendixPhi5Printed_def]; dsimp only
    rw [ite_eq_left (abs_lt.mpr ⟨by linarith, hr_lt⟩), abs_of_pos hr_pos]; ring
  have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
  have hr4 : r ^ 4 ≤ 1 / 16 := by nlinarith
  have hle : appendixPhi5Printed r ≤ 1 := by rw [hval]; linarith [sq_nonneg r]
  linarith [(abs_lt.mp hclose).1]
/-- `appendixPhi5Printed` fails global continuity (`Appendix.tex` line 28). -/
theorem not_continuous_appendixPhi5Printed : ¬ Continuous appendixPhi5Printed :=
  fun h ↦ not_continuousAt_appendixPhi5Printed_half h.continuousAt
private lemma appendixPhi5Printed_shift_zero {k : ℤ} (x0 : ℝ) (hk : 5 / 2 ≤ |(k : ℝ) - x0|) :
    appendixPhi5Printed ((k : ℝ) - x0) = 0 := by
  rw [appendixPhi5Printed_def]; dsimp only
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (not_lt_of_ge hk)]
/-- `appendixPhi5Printed` has zeroth discrete moment `661 / 6` at `x₀ = 0` (`Appendix.tex`
line 28). -/
theorem tsum_appendixPhi5Printed_zero_eq :
    ∑' k : ℤ, appendixPhi5Printed ((k : ℝ) - 0) = 661 / 6 := by
  have hs0 : ∀ k : ℤ, k ∉ Finset.Icc ((0 : ℤ) - 2) ((0 : ℤ) + 2) →
      appendixPhi5Printed ((k : ℝ) - 0) = 0 := fun k hk ↦ by
    apply appendixPhi5Printed_shift_zero; by_contra! hlt
    exact hk (mem_Icc_of_abs_sub_lt (by norm_num) (by norm_num) hlt)
  rw [tsum_eq_sum hs0, sum_Icc_five]; norm_num [appendixPhi5Printed_def]
/-- `appendixPhi5Printed` violates the zeroth discrete moment condition at `x₀ = 0`. -/
theorem tsum_appendixPhi5Printed_zero_ne_one :
    ∑' k : ℤ, appendixPhi5Printed ((k : ℝ) - 0) ≠ 1 := by
  rw [tsum_appendixPhi5Printed_zero_eq]; norm_num
/-- `appendixPhi5Printed` has first discrete moment `-131 / 6` at `x₀ = 1 / 5`
(`Appendix.tex` line 28). -/
theorem tsum_mul_appendixPhi5Printed_one_fifth_eq :
    ∑' k : ℤ, ((k : ℝ) - 1 / 5) * appendixPhi5Printed ((k : ℝ) - 1 / 5) = -131 / 6 := by
  have hs0 : ∀ k : ℤ, k ∉ Finset.Icc ((0 : ℤ) - 2) ((0 : ℤ) + 2) →
      ((k : ℝ) - 1 / 5) * appendixPhi5Printed ((k : ℝ) - 1 / 5) = 0 := fun k hk ↦ by
    rw [appendixPhi5Printed_shift_zero, mul_zero]; by_contra! hlt
    exact hk (mem_Icc_of_abs_sub_lt (by norm_num) (by norm_num) hlt)
  rw [tsum_eq_sum hs0, sum_Icc_five]; norm_num [appendixPhi5Printed_def]
/-- `appendixPhi5Printed` violates the first discrete moment condition at `x₀ = 1 / 5`. -/
theorem tsum_mul_appendixPhi5Printed_one_fifth_ne_zero :
    ∑' k : ℤ, ((k : ℝ) - 1 / 5) * appendixPhi5Printed ((k : ℝ) - 1 / 5) ≠ 0 := by
  rw [tsum_mul_appendixPhi5Printed_one_fifth_eq]; norm_num
/-- `phi5SplineKernel r` vanishes for `5 / 2 ≤ |r|`. -/
theorem phi5SplineKernel_eq_zero_of_le_abs {r : ℝ} (hr : 5 / 2 ≤ |r|) :
    phi5SplineKernel r = 0 := by
  rw [phi5SplineKernel_def]; dsimp only
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (not_lt_of_ge hr)]
private noncomputable def phi5P1 (s : ℝ) : ℝ :=
  115 / 192 - (5 / 8) * s ^ 2 + (1 / 4) * s ^ 4
private noncomputable def phi5P2 (s : ℝ) : ℝ := (1 / 24) * (1 + 4 * (3 / 2 - s) +
  6 * (3 / 2 - s) ^ 2 + 4 * (3 / 2 - s) ^ 3 - 4 * (3 / 2 - s) ^ 4)
private noncomputable def phi5P3 (s : ℝ) : ℝ := (1 / 24) * (5 / 2 - s) ^ 4
private lemma phi5SplineKernel_eq_le_form (r : ℝ) :
    phi5SplineKernel r = if |r| ≤ 1 / 2 then phi5P1 |r| else if |r| ≤ 3 / 2 then phi5P2 |r|
      else if |r| ≤ 5 / 2 then phi5P3 |r| else 0 := by
  rw [phi5SplineKernel_def]; dsimp only; set s := |r|
  have hp1 : (1 / 24 : ℝ) * (6 * (s + 5 / 2) ^ 4 - 60 * (s + 5 / 2) ^ 3 +
      210 * (s + 5 / 2) ^ 2 - 300 * (s + 5 / 2) + 155) = phi5P1 s := by dsimp [phi5P1]; ring
  have hp2 : (1 / 24 : ℝ) * (-4 * (s + 5 / 2) ^ 4 + 60 * (s + 5 / 2) ^ 3 -
      330 * (s + 5 / 2) ^ 2 + 780 * (s + 5 / 2) - 655) = phi5P2 s := by dsimp [phi5P2]; ring
  have hp3 : (1 / 24 : ℝ) * ((s + 5 / 2) ^ 4 - 20 * (s + 5 / 2) ^ 3 + 150 * (s + 5 / 2) ^ 2 -
      500 * (s + 5 / 2) + 625) = phi5P3 s := by dsimp [phi5P3]; ring
  rw [hp1, hp2, hp3]
  exact ite_lt_to_le3 (by norm_num) (by norm_num) (fun h ↦ by rw [h]; norm_num [phi5P1, phi5P2])
    (fun h ↦ by rw [h]; norm_num [phi5P2, phi5P3]) (fun h ↦ by rw [h]; norm_num [phi5P3])
private lemma phi5_Icc1 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : phi5SplineKernel x = phi5P1 x :=
  by rw [phi5SplineKernel_eq_le_form, abs_of_nonneg hx0, ite_eq_left hx1]
private lemma phi5_Icc2 {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 3 / 2) :
    phi5SplineKernel x = phi5P2 x := by
  rw [phi5SplineKernel_eq_le_form, abs_of_nonneg (by linarith)]
  rcases eq_or_lt_of_le hx1 with rfl | hgt
  · rw [ite_eq_left le_rfl]; norm_num [phi5P1, phi5P2]
  · rw [ite_eq_right hgt.not_ge, ite_eq_left hx2]
private lemma phi5_Icc3 {x : ℝ} (hx2 : 3 / 2 ≤ x) (hx3 : x ≤ 5 / 2) :
    phi5SplineKernel x = phi5P3 x := by
  rw [phi5SplineKernel_eq_le_form, abs_of_nonneg (by linarith)]
  rcases eq_or_lt_of_le hx2 with rfl | hgt
  · rw [ite_eq_right (by norm_num), ite_eq_left le_rfl]; norm_num [phi5P2, phi5P3]
  · rw [ite_eq_right (by linarith), ite_eq_right hgt.not_ge, ite_eq_left hx3]
/-- `phi5SplineKernel r` is strictly positive if and only if `|r| < 5 / 2`. -/
theorem phi5SplineKernel_pos_iff {r : ℝ} : 0 < phi5SplineKernel r ↔ |r| < 5 / 2 := by
  rw [phi5SplineKernel_eq_le_form]; split_ifs with h1 h2 h3
  · dsimp [phi5P1]
    have : |r| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq' (by linarith [abs_nonneg r]) h1
    have : 0 ≤ |r| ^ 4 := by positivity
    exact iff_of_true (by linarith) (by linarith)
  · dsimp [phi5P2]; set t := 3 / 2 - |r|
    have ht : 0 ≤ t ∧ t ≤ 1 := ⟨sub_nonneg.mpr h2, by dsimp [t]; linarith⟩
    have hid : 1 + 4 * t + 6 * t ^ 2 + 4 * t ^ 3 - 4 * t ^ 4 =
        1 + 4 * t + 6 * t ^ 2 + 4 * t ^ 3 * (1 - t) := by ring
    rw [hid]
    have hpos : 0 < (1 / 24 : ℝ) * (1 + 4 * t + 6 * t ^ 2 + 4 * t ^ 3 * (1 - t)) := by
      nlinarith [ht.1, mul_nonneg (by positivity : 0 ≤ t ^ 3) (sub_nonneg.mpr ht.2), sq_nonneg t]
    exact iff_of_true hpos (by linarith)
  · refine ⟨fun h ↦ lt_of_le_of_ne h3 ?_, fun hlt ↦ ?_⟩
    · rintro hEq; rw [hEq] at h; norm_num [phi5P3] at h
    · dsimp [phi5P3]; have : 0 < 5 / 2 - |r| := sub_pos.mpr hlt; positivity
  · exact iff_of_false (lt_irrefl 0) (not_lt.mpr (le_of_not_ge h3))
/-- `phi5SplineKernel` is globally nonnegative. -/
theorem phi5SplineKernel_nonneg (r : ℝ) : 0 ≤ phi5SplineKernel r :=
  nonneg_of_pos_iff_abs_lt (fun _ ↦ phi5SplineKernel_pos_iff)
    (fun _ ↦ phi5SplineKernel_eq_zero_of_le_abs) r
/-- `phi5SplineKernel` is strictly decreasing on `[0, 5 / 2]`. -/
theorem phi5SplineKernel_strictAntiOn : StrictAntiOn phi5SplineKernel (Set.Icc 0 (5 / 2)) := by
  have h1 : StrictAntiOn phi5SplineKernel (Set.Icc 0 (1 / 2)) := fun a ha b hb hab ↦ by
    rw [phi5_Icc1 ha.1 ha.2, phi5_Icc1 hb.1 hb.2]; dsimp [phi5P1]
    have hdiff : (115 / 192 - (5 / 8) * a ^ 2 + (1 / 4) * a ^ 4) -
        (115 / 192 - (5 / 8) * b ^ 2 + (1 / 4) * b ^ 4) =
        (b ^ 2 - a ^ 2) * (5 / 8 - (1 / 4) * (a ^ 2 + b ^ 2)) := by ring
    have hpos := mul_pos (sub_pos.mpr (by nlinarith [ha.1, hb.1] : a ^ 2 < b ^ 2))
      (by nlinarith [ha.1, ha.2, hb.1, hb.2] : 0 < 5 / 8 - (1 / 4) * (a ^ 2 + b ^ 2))
    linarith [hdiff, hpos]
  have h2 : StrictAntiOn phi5SplineKernel (Set.Icc (1 / 2) (3 / 2)) := fun a ha b hb hab ↦ by
    rw [phi5_Icc2 ha.1 ha.2, phi5_Icc2 hb.1 hb.2]; dsimp [phi5P2]
    set x := 3 / 2 - b; set y := 3 / 2 - a
    have hx0 : 0 ≤ x := sub_nonneg.mpr hb.2
    have hy1 : y ≤ 1 := by dsimp [y]; linarith [ha.1]
    have hxy : x < y := by dsimp [x, y]; linarith
    have hx1 : x ≤ 1 := hxy.le.trans hy1; have hy0 : 0 ≤ y := hx0.trans hxy.le
    have hquot : (1 + 4 * y + 6 * y ^ 2 + 4 * y ^ 3 - 4 * y ^ 4) -
        (1 + 4 * x + 6 * x ^ 2 + 4 * x ^ 3 - 4 * x ^ 4) =
        (y - x) * (4 + 2 * (x + y) + 4 * x * (1 - x * y) + 4 * y * (1 - x * y) +
          4 * x ^ 2 * (1 - x) + 4 * y ^ 2 * (1 - y) + 4 * x * y) := by ring
    have hxy_le : x * y ≤ 1 := mul_le_one_of_nonneg_le_one hx0 hx1 hy1
    have hpos : 0 < 4 + 2 * (x + y) + 4 * x * (1 - x * y) + 4 * y * (1 - x * y) +
        4 * x ^ 2 * (1 - x) + 4 * y ^ 2 * (1 - y) + 4 * x * y := by
      nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hxy_le), mul_nonneg hy0 (sub_nonneg.mpr hxy_le),
        mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx1),
        mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy1), mul_nonneg hx0 hy0]
    linarith [mul_pos (sub_pos.mpr hxy) hpos, hquot]
  have h3 : StrictAntiOn phi5SplineKernel (Set.Icc (3 / 2) (5 / 2)) := fun a ha b hb hab ↦ by
    rw [phi5_Icc3 ha.1 ha.2, phi5_Icc3 hb.1 hb.2]; dsimp [phi5P3]
    linarith [pow_lt_pow_left₀ (by linarith : 5 / 2 - b < 5 / 2 - a) (sub_nonneg.mpr hb.2)
      (by norm_num : 4 ≠ 0)]
  exact strictAntiOn_Icc_union (3 / 2) (by norm_num) (by norm_num)
    (strictAntiOn_Icc_union (1 / 2) (by norm_num) (by norm_num) h1 h2) h3
/-- `phi5SplineKernel` is antitone on `[0, ∞)`. -/
theorem phi5SplineKernel_antitoneOn : AntitoneOn phi5SplineKernel (Set.Ici 0) :=
  antitoneOn_Ici_of_strictAntiOn_Icc (by norm_num) phi5SplineKernel_strictAntiOn fun r hr ↦
    phi5SplineKernel_eq_zero_of_le_abs (by rwa [abs_of_nonneg (by linarith)])
/-- `phi5SplineKernel` is globally continuous on `ℝ`. -/
theorem continuous_phi5SplineKernel : Continuous phi5SplineKernel := by
  rw [show phi5SplineKernel = _ from funext phi5SplineKernel_eq_le_form]
  exact continuous_piecewise3_abs (by norm_num) (by norm_num) phi5P1 phi5P2 phi5P3
    (by unfold phi5P1; fun_prop) (by unfold phi5P2; fun_prop) (by unfold phi5P3; fun_prop)
    (by norm_num [phi5P1, phi5P2]) (by norm_num [phi5P2, phi5P3]) (by norm_num [phi5P3])
private lemma phi5SplineKernel_shift_eq_zero_of_notMem {x0 : ℝ} {k : ℤ}
    (hk : k ∉ Finset.Icc (⌊x0 + 1 / 2⌋ - 2) (⌊x0 + 1 / 2⌋ + 2)) :
    phi5SplineKernel ((k : ℝ) - x0) = 0 := by
  apply phi5SplineKernel_eq_zero_of_le_abs; by_contra! hlt; have hv := floor_half_bounds x0
  exact hk (mem_Icc_of_abs_sub_lt (by push_cast; linarith [hv.1])
    (by push_cast; linarith [hv.2]) hlt)
/-- Shifted values of `phi5SplineKernel` are summable over `ℤ`. -/
theorem summable_phi5SplineKernel_shift (x0 : ℝ) :
    Summable (fun k : ℤ ↦ phi5SplineKernel ((k : ℝ) - x0)) :=
  summable_of_finset_support fun _ hk ↦ phi5SplineKernel_shift_eq_zero_of_notMem hk
/-- First-moment summands of `phi5SplineKernel` are summable over `ℤ`. -/
theorem summable_mul_phi5SplineKernel_shift (x0 : ℝ) :
    Summable (fun k : ℤ ↦ ((k : ℝ) - x0) * phi5SplineKernel ((k : ℝ) - x0)) :=
  summable_of_finset_support fun k hk ↦ by
    rw [phi5SplineKernel_shift_eq_zero_of_notMem hk, mul_zero]
private lemma phi5_stencil_moments (x0 : ℝ) :
    (∑ k ∈ Finset.Icc (⌊x0 + 1 / 2⌋ - 2) (⌊x0 + 1 / 2⌋ + 2), phi5SplineKernel ((k : ℝ) - x0) = 1) ∧
    (∑ k ∈ Finset.Icc (⌊x0 + 1 / 2⌋ - 2) (⌊x0 + 1 / 2⌋ + 2),
      ((k : ℝ) - x0) * phi5SplineKernel ((k : ℝ) - x0) = 0) := by
  set m0 : ℤ := ⌊x0 + 1 / 2⌋; set v : ℝ := x0 - m0; have hv := floor_half_bounds x0
  have hm2 : phi5SplineKernel (((m0 - 2 : ℤ) : ℝ) - x0) = phi5P3 (2 + v) := by
    rw [show ((m0 - 2 : ℤ) : ℝ) - x0 = -(2 + v) by push_cast; dsimp [v]; ring,
      phi5SplineKernel_neg, phi5_Icc3 (by linarith [hv.1]) (by linarith [hv.2])]
  have hm1 : phi5SplineKernel (((m0 - 1 : ℤ) : ℝ) - x0) = phi5P2 (1 + v) := by
    rw [show ((m0 - 1 : ℤ) : ℝ) - x0 = -(1 + v) by push_cast; dsimp [v]; ring,
      phi5SplineKernel_neg, phi5_Icc2 (by linarith [hv.1]) (by linarith [hv.2])]
  have h0 : phi5SplineKernel ((m0 : ℝ) - x0) = phi5P1 v := by
    rw [show (m0 : ℝ) - x0 = -v by dsimp [v]; ring, phi5SplineKernel_neg, ← phi5SplineKernel_abs,
      phi5_Icc1 (abs_nonneg v) (abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩)]
    dsimp [phi5P1]; rw [sq_abs, show |v| ^ 4 = (|v| ^ 2) ^ 2 by ring, sq_abs]; ring
  have hp1 : phi5SplineKernel (((m0 + 1 : ℤ) : ℝ) - x0) = phi5P2 (1 - v) := by
    rw [show ((m0 + 1 : ℤ) : ℝ) - x0 = 1 - v by push_cast; dsimp [v]; ring,
      phi5_Icc2 (by linarith [hv.2]) (by linarith [hv.1])]
  have hp2 : phi5SplineKernel (((m0 + 2 : ℤ) : ℝ) - x0) = phi5P3 (2 - v) := by
    rw [show ((m0 + 2 : ℤ) : ℝ) - x0 = 2 - v by push_cast; dsimp [v]; ring,
      phi5_Icc3 (by linarith [hv.2]) (by linarith [hv.1])]
  refine ⟨by rw [sum_Icc_five, hm2, hm1, h0, hp1, hp2]; dsimp [phi5P1, phi5P2, phi5P3]; ring, ?_⟩
  rw [sum_Icc_five, hm2, hm1, h0, hp1, hp2,
    show ((m0 - 2 : ℤ) : ℝ) - x0 = -2 - v by push_cast; dsimp [v]; ring,
    show ((m0 - 1 : ℤ) : ℝ) - x0 = -1 - v by push_cast; dsimp [v]; ring,
    show (m0 : ℝ) - x0 = -v by dsimp [v]; ring,
    show ((m0 + 1 : ℤ) : ℝ) - x0 = 1 - v by push_cast; dsimp [v]; ring,
    show ((m0 + 2 : ℤ) : ℝ) - x0 = 2 - v by push_cast; dsimp [v]; ring]
  dsimp [phi5P1, phi5P2, phi5P3]; ring
/-- Exact zeroth discrete moment (`= 1`) of `phi5SplineKernel` on any full-support finite
stencil. -/
theorem sum_phi5SplineKernel_eq_one (x0 : ℝ) {s : Finset ℤ}
    (hs : ∀ k : ℤ, |(k : ℝ) - x0| < 5 / 2 → k ∈ s) :
    ∑ k ∈ s, phi5SplineKernel ((k : ℝ) - x0) = 1 :=
  (sum_kernel_eq_stencil (fun _ ↦ phi5SplineKernel_eq_zero_of_le_abs) hs
    fun _ ↦ phi5SplineKernel_shift_eq_zero_of_notMem).trans (phi5_stencil_moments x0).1
/-- Exact zeroth discrete moment (`= 1`) of `phi5SplineKernel` over `ℤ`. -/
theorem tsum_phi5SplineKernel_eq_one (x0 : ℝ) : ∑' k : ℤ, phi5SplineKernel ((k : ℝ) - x0) = 1 :=
  (tsum_eq_sum fun _ hk ↦ phi5SplineKernel_shift_eq_zero_of_notMem hk).trans
    (phi5_stencil_moments x0).1
/-- Exact first discrete moment (`= 0`) of `phi5SplineKernel` on any full-support finite
stencil. -/
theorem sum_mul_phi5SplineKernel_eq_zero (x0 : ℝ) {s : Finset ℤ}
    (hs : ∀ k : ℤ, |(k : ℝ) - x0| < 5 / 2 → k ∈ s) :
    ∑ k ∈ s, ((k : ℝ) - x0) * phi5SplineKernel ((k : ℝ) - x0) = 0 :=
  (sum_mul_kernel_eq_stencil (fun _ ↦ phi5SplineKernel_eq_zero_of_le_abs) hs
    fun _ ↦ phi5SplineKernel_shift_eq_zero_of_notMem).trans (phi5_stencil_moments x0).2
/-- Exact first discrete moment (`= 0`) of `phi5SplineKernel` over `ℤ`. -/
theorem tsum_mul_phi5SplineKernel_eq_zero (x0 : ℝ) :
    ∑' k : ℤ, ((k : ℝ) - x0) * phi5SplineKernel ((k : ℝ) - x0) = 0 :=
  (tsum_eq_sum fun k hk ↦ by rw [phi5SplineKernel_shift_eq_zero_of_notMem hk, mul_zero]).trans
    (phi5_stencil_moments x0).2

end Phi5

/-! ### 6. Six-point spline kernel `phi6SplineKernel` and `appendixPhi6Printed` -/

section Phi6
/-- Literal printed six-point spline expression from `Appendix.tex` lines 32–37 and 39,
featuring `- 3645 * κ` on `0 ≤ |r| < 1`. -/
noncomputable def appendixPhi6Printed (r : ℝ) : ℝ :=
  let κ := |r| + 3
  if |r| < 1 then
    (1 / 60) * (-5 * κ ^ 5 + 90 * κ ^ 4 - 630 * κ ^ 3 + 2130 * κ ^ 2 - 3645 * κ + 2193)
  else if |r| < 2 then
    (1 / 120) * (5 * κ ^ 5 - 120 * κ ^ 4 + 1140 * κ ^ 3 - 5340 * κ ^ 2 + 12270 * κ - 10974)
  else if |r| < 3 then
    (1 / 120) * (-κ ^ 5 + 30 * κ ^ 4 - 360 * κ ^ 3 + 2160 * κ ^ 2 - 6480 * κ + 7776) else 0
theorem appendixPhi6Printed_def (r : ℝ) : appendixPhi6Printed r = let κ := |r| + 3
    if |r| < 1 then
      (1 / 60) * (-5 * κ ^ 5 + 90 * κ ^ 4 - 630 * κ ^ 3 + 2130 * κ ^ 2 - 3645 * κ + 2193)
    else if |r| < 2 then
      (1 / 120) * (5 * κ ^ 5 - 120 * κ ^ 4 + 1140 * κ ^ 3 - 5340 * κ ^ 2 + 12270 * κ - 10974)
    else if |r| < 3 then
      (1 / 120) * (-κ ^ 5 + 30 * κ ^ 4 - 360 * κ ^ 3 + 2160 * κ ^ 2 - 6480 * κ + 7776) else 0 := rfl
/-- Repaired six-point quintic B-spline kernel $\varphi_6(r)$ (`- 3465 * κ` on `0 ≤ |r| < 1`,
corresponding to the centered quintic cardinal B-spline $M_6$). -/
noncomputable def phi6SplineKernel (r : ℝ) : ℝ :=
  let κ := |r| + 3
  if |r| < 1 then
    (1 / 60) * (-5 * κ ^ 5 + 90 * κ ^ 4 - 630 * κ ^ 3 + 2130 * κ ^ 2 - 3465 * κ + 2193)
  else if |r| < 2 then
    (1 / 120) * (5 * κ ^ 5 - 120 * κ ^ 4 + 1140 * κ ^ 3 - 5340 * κ ^ 2 + 12270 * κ - 10974)
  else if |r| < 3 then
    (1 / 120) * (-κ ^ 5 + 30 * κ ^ 4 - 360 * κ ^ 3 + 2160 * κ ^ 2 - 6480 * κ + 7776) else 0
theorem phi6SplineKernel_def (r : ℝ) : phi6SplineKernel r = let κ := |r| + 3
    if |r| < 1 then
      (1 / 60) * (-5 * κ ^ 5 + 90 * κ ^ 4 - 630 * κ ^ 3 + 2130 * κ ^ 2 - 3465 * κ + 2193)
    else if |r| < 2 then
      (1 / 120) * (5 * κ ^ 5 - 120 * κ ^ 4 + 1140 * κ ^ 3 - 5340 * κ ^ 2 + 12270 * κ - 10974)
    else if |r| < 3 then
      (1 / 120) * (-κ ^ 5 + 30 * κ ^ 4 - 360 * κ ^ 3 + 2160 * κ ^ 2 - 6480 * κ + 7776) else 0 := rfl
@[simp, grind =] theorem phi6SplineKernel_neg (r : ℝ) :
    phi6SplineKernel (-r) = phi6SplineKernel r := by simp only [phi6SplineKernel_def, abs_neg]
@[simp, grind =] theorem phi6SplineKernel_abs (r : ℝ) :
    phi6SplineKernel |r| = phi6SplineKernel r := by simp only [phi6SplineKernel_def, abs_abs]
/-- `appendixPhi6Printed` evaluates to `-169 / 20` at `r = 0` (`Appendix.tex` line 33). -/
theorem appendixPhi6Printed_zero_eq : appendixPhi6Printed 0 = -169 / 20 := by
  norm_num [appendixPhi6Printed_def]
/-- `appendixPhi6Printed 0` is strictly negative (`Appendix.tex` line 33). -/
theorem appendixPhi6Printed_zero_lt_zero : appendixPhi6Printed 0 < 0 := by
  rw [appendixPhi6Printed_zero_eq]; norm_num
private lemma appendixPhi6Printed_shift_zero {r : ℝ} (hr : 3 ≤ |r|) :
    appendixPhi6Printed r = 0 := by
  rw [appendixPhi6Printed_def]; dsimp only
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (not_lt_of_ge hr)]
/-- `appendixPhi6Printed` has zeroth discrete moment `-8` at `x₀ = 0` (`Appendix.tex` line 33). -/
theorem tsum_appendixPhi6Printed_zero_eq : ∑' k : ℤ, appendixPhi6Printed ((k : ℝ) - 0) = -8 := by
  have hs0 : ∀ k : ℤ, k ∉ Finset.Icc ((0 : ℤ) - 2) ((0 : ℤ) + 2) →
      appendixPhi6Printed ((k : ℝ) - 0) = 0 := fun k hk ↦ by
    apply appendixPhi6Printed_shift_zero; by_contra! hlt
    exact hk (mem_Icc_of_abs_sub_lt (by norm_num) (by norm_num) hlt)
  rw [tsum_eq_sum hs0, sum_Icc_five]; norm_num [appendixPhi6Printed_def]
/-- `appendixPhi6Printed` violates the zeroth discrete moment condition at `x₀ = 0`. -/
theorem tsum_appendixPhi6Printed_zero_ne_one :
    ∑' k : ℤ, appendixPhi6Printed ((k : ℝ) - 0) ≠ 1 := by
  rw [tsum_appendixPhi6Printed_zero_eq]; norm_num
/-- `appendixPhi6Printed` has first discrete moment `-36 / 5` at `x₀ = 1 / 5`
(`Appendix.tex` line 33). -/
theorem tsum_mul_appendixPhi6Printed_one_fifth_eq :
    ∑' k : ℤ, ((k : ℝ) - 1 / 5) * appendixPhi6Printed ((k : ℝ) - 1 / 5) = -36 / 5 := by
  have hs0 : ∀ k : ℤ, k ∉ Finset.Icc ((0 : ℤ) - 2) ((0 : ℤ) + 3) →
      ((k : ℝ) - 1 / 5) * appendixPhi6Printed ((k : ℝ) - 1 / 5) = 0 := fun k hk ↦ by
    rw [appendixPhi6Printed_shift_zero, mul_zero]; by_contra! hlt
    exact hk (mem_Icc_of_abs_sub_lt (by norm_num) (by norm_num) hlt)
  rw [tsum_eq_sum hs0, sum_Icc_six]; norm_num [appendixPhi6Printed_def]
/-- `appendixPhi6Printed` violates the first discrete moment condition at `x₀ = 1 / 5`. -/
theorem tsum_mul_appendixPhi6Printed_one_fifth_ne_zero :
    ∑' k : ℤ, ((k : ℝ) - 1 / 5) * appendixPhi6Printed ((k : ℝ) - 1 / 5) ≠ 0 := by
  rw [tsum_mul_appendixPhi6Printed_one_fifth_eq]; norm_num
/-- `phi6SplineKernel r` vanishes for `3 ≤ |r|`. -/
theorem phi6SplineKernel_eq_zero_of_le_abs {r : ℝ} (hr : 3 ≤ |r|) : phi6SplineKernel r = 0 := by
  rw [phi6SplineKernel_def]; dsimp only
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (not_lt_of_ge hr)]
private noncomputable def phi6P1 (s : ℝ) : ℝ :=
  11 / 20 - (1 / 2) * s ^ 2 + (1 / 4) * s ^ 4 - (1 / 12) * s ^ 5
private noncomputable def phi6P2 (s : ℝ) : ℝ := (1 / 120) * (1 + 5 * (2 - s) +
  10 * (2 - s) ^ 2 + 10 * (2 - s) ^ 3 + 5 * (2 - s) ^ 4 - 5 * (2 - s) ^ 5)
private noncomputable def phi6P3 (s : ℝ) : ℝ := (1 / 120) * (3 - s) ^ 5
private lemma phi6SplineKernel_eq_le_form (r : ℝ) :
    phi6SplineKernel r = if |r| ≤ 1 then phi6P1 |r| else if |r| ≤ 2 then phi6P2 |r|
      else if |r| ≤ 3 then phi6P3 |r| else 0 := by
  rw [phi6SplineKernel_def]; dsimp only; set s := |r|
  have hp1 : (1 / 60 : ℝ) * (-5 * (s + 3) ^ 5 + 90 * (s + 3) ^ 4 - 630 * (s + 3) ^ 3 +
      2130 * (s + 3) ^ 2 - 3465 * (s + 3) + 2193) = phi6P1 s := by dsimp [phi6P1]; ring
  have hp2 : (1 / 120 : ℝ) * (5 * (s + 3) ^ 5 - 120 * (s + 3) ^ 4 + 1140 * (s + 3) ^ 3 -
      5340 * (s + 3) ^ 2 + 12270 * (s + 3) - 10974) = phi6P2 s := by dsimp [phi6P2]; ring
  have hp3 : (1 / 120 : ℝ) * (-(s + 3) ^ 5 + 30 * (s + 3) ^ 4 - 360 * (s + 3) ^ 3 +
      2160 * (s + 3) ^ 2 - 6480 * (s + 3) + 7776) = phi6P3 s := by dsimp [phi6P3]; ring
  rw [hp1, hp2, hp3]
  exact ite_lt_to_le3 (by norm_num) (by norm_num) (fun h ↦ by rw [h]; norm_num [phi6P1, phi6P2])
    (fun h ↦ by rw [h]; norm_num [phi6P2, phi6P3]) (fun h ↦ by rw [h]; norm_num [phi6P3])
private lemma phi6_Icc1 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : phi6SplineKernel x = phi6P1 x := by
  rw [phi6SplineKernel_eq_le_form, abs_of_nonneg hx0, ite_eq_left hx1]
private lemma phi6_Icc2 {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) : phi6SplineKernel x = phi6P2 x := by
  rw [phi6SplineKernel_eq_le_form, abs_of_nonneg (by linarith)]
  rcases eq_or_lt_of_le hx1 with rfl | hgt
  · rw [ite_eq_left le_rfl]; norm_num [phi6P1, phi6P2]
  · rw [ite_eq_right hgt.not_ge, ite_eq_left hx2]
private lemma phi6_Icc3 {x : ℝ} (hx2 : 2 ≤ x) (hx3 : x ≤ 3) : phi6SplineKernel x = phi6P3 x := by
  rw [phi6SplineKernel_eq_le_form, abs_of_nonneg (by linarith)]
  rcases eq_or_lt_of_le hx2 with rfl | hgt
  · rw [ite_eq_right (by norm_num), ite_eq_left le_rfl]; norm_num [phi6P2, phi6P3]
  · rw [ite_eq_right (by linarith), ite_eq_right hgt.not_ge, ite_eq_left hx3]
/-- `phi6SplineKernel r` is strictly positive if and only if `|r| < 3`. -/
theorem phi6SplineKernel_pos_iff {r : ℝ} : 0 < phi6SplineKernel r ↔ |r| < 3 := by
  rw [phi6SplineKernel_eq_le_form]; split_ifs with h1 h2 h3
  · dsimp [phi6P1]
    have hid : 11 / 20 - (1 / 2) * |r| ^ 2 + (1 / 4) * |r| ^ 4 - (1 / 12) * |r| ^ 5 =
        11 / 20 - (1 / 2) * |r| ^ 2 + (1 / 12) * |r| ^ 4 * (3 - |r|) := by ring
    have hs2 : |r| ^ 2 ≤ 1 := by nlinarith [abs_nonneg r]
    have hs4 : 0 ≤ |r| ^ 4 * (3 - |r|) := mul_nonneg (by positivity) (by linarith)
    rw [hid]; exact iff_of_true (by linarith) (by linarith)
  · dsimp [phi6P2]; set t := 2 - |r|
    have ht : 0 ≤ t ∧ t ≤ 1 := ⟨sub_nonneg.mpr h2, by dsimp [t]; linarith⟩
    have hid : 1 + 5 * t + 10 * t ^ 2 + 10 * t ^ 3 + 5 * t ^ 4 - 5 * t ^ 5 =
        1 + 5 * t + 10 * t ^ 2 + 10 * t ^ 3 + 5 * t ^ 4 * (1 - t) := by ring
    rw [hid]
    have hpos : 0 < (1 / 120 : ℝ) *
        (1 + 5 * t + 10 * t ^ 2 + 10 * t ^ 3 + 5 * t ^ 4 * (1 - t)) := by
      nlinarith [ht.1, mul_nonneg (by positivity : 0 ≤ t ^ 4) (sub_nonneg.mpr ht.2),
        sq_nonneg t, (by positivity : 0 ≤ t ^ 3)]
    exact iff_of_true hpos (by linarith)
  · refine ⟨fun h ↦ lt_of_le_of_ne h3 ?_, fun hlt ↦ ?_⟩
    · rintro hEq; rw [hEq] at h; norm_num [phi6P3] at h
    · dsimp [phi6P3]; have : 0 < 3 - |r| := sub_pos.mpr hlt; positivity
  · exact iff_of_false (lt_irrefl 0) (not_lt.mpr (le_of_not_ge h3))
/-- `phi6SplineKernel` is globally nonnegative. -/
theorem phi6SplineKernel_nonneg (r : ℝ) : 0 ≤ phi6SplineKernel r :=
  nonneg_of_pos_iff_abs_lt (fun _ ↦ phi6SplineKernel_pos_iff)
    (fun _ ↦ phi6SplineKernel_eq_zero_of_le_abs) r
/-- `phi6SplineKernel` is strictly decreasing on `[0, 3]`. -/
theorem phi6SplineKernel_strictAntiOn : StrictAntiOn phi6SplineKernel (Set.Icc 0 3) := by
  have h1 : StrictAntiOn phi6SplineKernel (Set.Icc 0 1) := fun a ha b hb hab ↦ by
    rw [phi6_Icc1 ha.1 ha.2, phi6_Icc1 hb.1 hb.2]; dsimp [phi6P1]
    have hdiff : (11 / 20 - (1 / 2) * a ^ 2 + (1 / 4) * a ^ 4 - (1 / 12) * a ^ 5) -
        (11 / 20 - (1 / 2) * b ^ 2 + (1 / 4) * b ^ 4 - (1 / 12) * b ^ 5) =
        (1 / 4) * (b ^ 2 - a ^ 2) * (2 - (a ^ 2 + b ^ 2)) + (1 / 12) * (b ^ 5 - a ^ 5) := by ring
    have h5 : a ^ 5 < b ^ 5 := pow_lt_pow_left₀ hab ha.1 (by norm_num : 5 ≠ 0)
    have hterm1 : 0 ≤ (1 / 4 : ℝ) * (b ^ 2 - a ^ 2) * (2 - (a ^ 2 + b ^ 2)) :=
      mul_nonneg (mul_nonneg (by norm_num) (by nlinarith [ha.1, hb.1]))
        (by nlinarith [ha.1, ha.2, hb.1, hb.2])
    linarith [hdiff, hterm1, h5]
  have h2 : StrictAntiOn phi6SplineKernel (Set.Icc 1 2) := fun a ha b hb hab ↦ by
    rw [phi6_Icc2 ha.1 ha.2, phi6_Icc2 hb.1 hb.2]; dsimp [phi6P2]
    set x := 2 - b; set y := 2 - a
    have hx0 : 0 ≤ x := sub_nonneg.mpr hb.2
    have hy1 : y ≤ 1 := by dsimp [y]; linarith [ha.1]
    have hxy : x < y := by dsimp [x, y]; linarith
    have hx1 : x ≤ 1 := hxy.le.trans hy1; have hy0 : 0 ≤ y := hx0.trans hxy.le
    have hquot : (1 + 5 * y + 10 * y ^ 2 + 10 * y ^ 3 + 5 * y ^ 4 - 5 * y ^ 5) -
        (1 + 5 * x + 10 * x ^ 2 + 10 * x ^ 3 + 5 * x ^ 4 - 5 * x ^ 5) =
        5 * (y - x) * (1 + 2 * (x + y) + x ^ 2 * (1 - x ^ 2) + y ^ 2 * (1 - y ^ 2) +
          x * y * (1 - x * y) + x ^ 2 * (1 - x * y) + y ^ 2 * (1 - x * y) +
          x * y + x ^ 3 + y ^ 3 + x ^ 2 * y + x * y ^ 2) := by ring
    have hxy_le : x * y ≤ 1 := mul_le_one_of_nonneg_le_one hx0 hx1 hy1
    have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
    have hy2 : 0 ≤ 1 - y ^ 2 := by nlinarith
    have hpos : 0 < 1 + 2 * (x + y) + x ^ 2 * (1 - x ^ 2) + y ^ 2 * (1 - y ^ 2) +
        x * y * (1 - x * y) + x ^ 2 * (1 - x * y) + y ^ 2 * (1 - x * y) +
        x * y + x ^ 3 + y ^ 3 + x ^ 2 * y + x * y ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg x) hx2, mul_nonneg (sq_nonneg y) hy2,
        mul_nonneg (mul_nonneg hx0 hy0) (sub_nonneg.mpr hxy_le),
        mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hxy_le),
        mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hxy_le),
        (by positivity : 0 ≤ x * y + x ^ 3 + y ^ 3 + x ^ 2 * y + x * y ^ 2)]
    linarith [mul_pos (by linarith : 0 < 5 * (y - x)) hpos, hquot]
  have h3 : StrictAntiOn phi6SplineKernel (Set.Icc 2 3) := fun a ha b hb hab ↦ by
    rw [phi6_Icc3 ha.1 ha.2, phi6_Icc3 hb.1 hb.2]; dsimp [phi6P3]
    linarith [pow_lt_pow_left₀ (by linarith : 3 - b < 3 - a) (sub_nonneg.mpr hb.2)
      (by norm_num : 5 ≠ 0)]
  exact strictAntiOn_Icc_union 2 (by norm_num) (by norm_num)
    (strictAntiOn_Icc_union 1 (by norm_num) (by norm_num) h1 h2) h3
/-- `phi6SplineKernel` is antitone on `[0, ∞)`. -/
theorem phi6SplineKernel_antitoneOn : AntitoneOn phi6SplineKernel (Set.Ici 0) :=
  antitoneOn_Ici_of_strictAntiOn_Icc (by norm_num) phi6SplineKernel_strictAntiOn fun r hr ↦
    phi6SplineKernel_eq_zero_of_le_abs (by rwa [abs_of_nonneg (by linarith)])
/-- `phi6SplineKernel` is globally continuous on `ℝ`. -/
theorem continuous_phi6SplineKernel : Continuous phi6SplineKernel := by
  rw [show phi6SplineKernel = _ from funext phi6SplineKernel_eq_le_form]
  exact continuous_piecewise3_abs (by norm_num) (by norm_num) phi6P1 phi6P2 phi6P3
    (by unfold phi6P1; fun_prop) (by unfold phi6P2; fun_prop) (by unfold phi6P3; fun_prop)
    (by norm_num [phi6P1, phi6P2]) (by norm_num [phi6P2, phi6P3]) (by norm_num [phi6P3])
private lemma phi6SplineKernel_shift_eq_zero_of_notMem {x0 : ℝ} {k : ℤ}
    (hk : k ∉ Finset.Icc (⌊x0⌋ - 2) (⌊x0⌋ + 3)) : phi6SplineKernel ((k : ℝ) - x0) = 0 := by
  apply phi6SplineKernel_eq_zero_of_le_abs; by_contra! hlt; have hu := floor_bounds x0
  exact hk (mem_Icc_of_abs_sub_lt (by push_cast; linarith [hu.1])
    (by push_cast; linarith [hu.2]) hlt)
/-- Shifted values of `phi6SplineKernel` are summable over `ℤ`. -/
theorem summable_phi6SplineKernel_shift (x0 : ℝ) :
    Summable (fun k : ℤ ↦ phi6SplineKernel ((k : ℝ) - x0)) :=
  summable_of_finset_support fun _ hk ↦ phi6SplineKernel_shift_eq_zero_of_notMem hk
/-- First-moment summands of `phi6SplineKernel` are summable over `ℤ`. -/
theorem summable_mul_phi6SplineKernel_shift (x0 : ℝ) :
    Summable (fun k : ℤ ↦ ((k : ℝ) - x0) * phi6SplineKernel ((k : ℝ) - x0)) :=
  summable_of_finset_support fun k hk ↦ by
    rw [phi6SplineKernel_shift_eq_zero_of_notMem hk, mul_zero]
private lemma phi6_stencil_moments (x0 : ℝ) :
    (∑ k ∈ Finset.Icc (⌊x0⌋ - 2) (⌊x0⌋ + 3), phi6SplineKernel ((k : ℝ) - x0) = 1) ∧
    (∑ k ∈ Finset.Icc (⌊x0⌋ - 2) (⌊x0⌋ + 3), ((k : ℝ) - x0) * phi6SplineKernel ((k : ℝ) - x0) =
      0) := by
  set m0 : ℤ := ⌊x0⌋; set u : ℝ := x0 - m0; have hu := floor_bounds x0
  have hm2 : phi6SplineKernel (((m0 - 2 : ℤ) : ℝ) - x0) = phi6P3 (2 + u) := by
    rw [show ((m0 - 2 : ℤ) : ℝ) - x0 = -(2 + u) by push_cast; dsimp [u]; ring,
      phi6SplineKernel_neg, phi6_Icc3 (by linarith [hu.1]) (by linarith [hu.2])]
  have hm1 : phi6SplineKernel (((m0 - 1 : ℤ) : ℝ) - x0) = phi6P2 (1 + u) := by
    rw [show ((m0 - 1 : ℤ) : ℝ) - x0 = -(1 + u) by push_cast; dsimp [u]; ring,
      phi6SplineKernel_neg, phi6_Icc2 (by linarith [hu.1]) (by linarith [hu.2])]
  have h0 : phi6SplineKernel ((m0 : ℝ) - x0) = phi6P1 u := by
    rw [show (m0 : ℝ) - x0 = -u by dsimp [u]; ring, phi6SplineKernel_neg,
      phi6_Icc1 hu.1 (by linarith [hu.2])]
  have hp1 : phi6SplineKernel (((m0 + 1 : ℤ) : ℝ) - x0) = phi6P1 (1 - u) := by
    rw [show ((m0 + 1 : ℤ) : ℝ) - x0 = 1 - u by push_cast; dsimp [u]; ring,
      phi6_Icc1 (by linarith [hu.2]) (by linarith [hu.1])]
  have hp2 : phi6SplineKernel (((m0 + 2 : ℤ) : ℝ) - x0) = phi6P2 (2 - u) := by
    rw [show ((m0 + 2 : ℤ) : ℝ) - x0 = 2 - u by push_cast; dsimp [u]; ring,
      phi6_Icc2 (by linarith [hu.2]) (by linarith [hu.1])]
  have hp3 : phi6SplineKernel (((m0 + 3 : ℤ) : ℝ) - x0) = phi6P3 (3 - u) := by
    rw [show ((m0 + 3 : ℤ) : ℝ) - x0 = 3 - u by push_cast; dsimp [u]; ring,
      phi6_Icc3 (by linarith [hu.2]) (by linarith [hu.1])]
  refine ⟨by rw [sum_Icc_six, hm2, hm1, h0, hp1, hp2, hp3]; dsimp [phi6P1, phi6P2, phi6P3]; ring,
    ?_⟩
  rw [sum_Icc_six, hm2, hm1, h0, hp1, hp2, hp3,
    show ((m0 - 2 : ℤ) : ℝ) - x0 = -2 - u by push_cast; dsimp [u]; ring,
    show ((m0 - 1 : ℤ) : ℝ) - x0 = -1 - u by push_cast; dsimp [u]; ring,
    show (m0 : ℝ) - x0 = -u by dsimp [u]; ring,
    show ((m0 + 1 : ℤ) : ℝ) - x0 = 1 - u by push_cast; dsimp [u]; ring,
    show ((m0 + 2 : ℤ) : ℝ) - x0 = 2 - u by push_cast; dsimp [u]; ring,
    show ((m0 + 3 : ℤ) : ℝ) - x0 = 3 - u by push_cast; dsimp [u]; ring]
  dsimp [phi6P1, phi6P2, phi6P3]; ring
/-- Exact zeroth discrete moment (`= 1`) of `phi6SplineKernel` on any full-support finite
stencil. -/
theorem sum_phi6SplineKernel_eq_one (x0 : ℝ) {s : Finset ℤ}
    (hs : ∀ k : ℤ, |(k : ℝ) - x0| < 3 → k ∈ s) :
    ∑ k ∈ s, phi6SplineKernel ((k : ℝ) - x0) = 1 :=
  (sum_kernel_eq_stencil (fun _ ↦ phi6SplineKernel_eq_zero_of_le_abs) hs
    fun _ ↦ phi6SplineKernel_shift_eq_zero_of_notMem).trans (phi6_stencil_moments x0).1
/-- Exact zeroth discrete moment (`= 1`) of `phi6SplineKernel` over `ℤ`. -/
theorem tsum_phi6SplineKernel_eq_one (x0 : ℝ) : ∑' k : ℤ, phi6SplineKernel ((k : ℝ) - x0) = 1 :=
  (tsum_eq_sum fun _ hk ↦ phi6SplineKernel_shift_eq_zero_of_notMem hk).trans
    (phi6_stencil_moments x0).1
/-- Exact first discrete moment (`= 0`) of `phi6SplineKernel` on any full-support finite
stencil. -/
theorem sum_mul_phi6SplineKernel_eq_zero (x0 : ℝ) {s : Finset ℤ}
    (hs : ∀ k : ℤ, |(k : ℝ) - x0| < 3 → k ∈ s) :
    ∑ k ∈ s, ((k : ℝ) - x0) * phi6SplineKernel ((k : ℝ) - x0) = 0 :=
  (sum_mul_kernel_eq_stencil (fun _ ↦ phi6SplineKernel_eq_zero_of_le_abs) hs
    fun _ ↦ phi6SplineKernel_shift_eq_zero_of_notMem).trans (phi6_stencil_moments x0).2
/-- Exact first discrete moment (`= 0`) of `phi6SplineKernel` over `ℤ`. -/
theorem tsum_mul_phi6SplineKernel_eq_zero (x0 : ℝ) :
    ∑' k : ℤ, ((k : ℝ) - x0) * phi6SplineKernel ((k : ℝ) - x0) = 0 :=
  (tsum_eq_sum fun k hk ↦ by rw [phi6SplineKernel_shift_eq_zero_of_notMem hk, mul_zero]).trans
    (phi6_stencil_moments x0).2

end Phi6

/-! ### 7. Multidimensional tensor-product kernels -/

section TensorProduct
/-- Dimensionless tensor-product kernel weight
`∏ a : Fin d, φ ((x a - X a) / h)` (`Appendix.tex` line 3). -/
noncomputable def tensorKernelWeight (d : ℕ) (φ : ℝ → ℝ) (h : ℝ)
    (x X : EuclideanSpace ℝ (Fin d)) : ℝ := ∏ a : Fin d, φ ((x a - X a) / h)
theorem tensorKernelWeight_def (d : ℕ) (φ : ℝ → ℝ) (h : ℝ) (x X : EuclideanSpace ℝ (Fin d)) :
    tensorKernelWeight d φ h x X = ∏ a : Fin d, φ ((x a - X a) / h) := rfl
@[simp, grind =] theorem tensorKernelWeight_apply (d : ℕ) (φ : ℝ → ℝ) (h : ℝ)
    (x X : EuclideanSpace ℝ (Fin d)) :
    tensorKernelWeight d φ h x X = ∏ a : Fin d, φ ((x a - X a) / h) := rfl
/-- Scaled multidimensional immersed boundary delta kernel
`∏ a : Fin d, (φ ((x a - X a) / h) / h)` (`ContinuousEqns.tex` line 28). -/
noncomputable def tensorIBDelta (d : ℕ) (φ : ℝ → ℝ) (h : ℝ)
    (x X : EuclideanSpace ℝ (Fin d)) : ℝ := ∏ a : Fin d, φ ((x a - X a) / h) / h
theorem tensorIBDelta_def (d : ℕ) (φ : ℝ → ℝ) (h : ℝ) (x X : EuclideanSpace ℝ (Fin d)) :
    tensorIBDelta d φ h x X = ∏ a : Fin d, φ ((x a - X a) / h) / h := rfl
@[simp, grind =] theorem tensorIBDelta_apply (d : ℕ) (φ : ℝ → ℝ) (h : ℝ)
    (x X : EuclideanSpace ℝ (Fin d)) :
    tensorIBDelta d φ h x X = ∏ a : Fin d, φ ((x a - X a) / h) / h := rfl
/-- Cartesian grid cell center `x0 + idx * h` in `EuclideanSpace ℝ (Fin d)`. -/
def uniformGridCenter (d : ℕ) (x0 : EuclideanSpace ℝ (Fin d)) (h : ℝ) (idx : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun a : Fin d ↦ x0 a + (idx a : ℝ) * h)
theorem uniformGridCenter_def (d : ℕ) (x0 : EuclideanSpace ℝ (Fin d)) (h : ℝ) (idx : Fin d → ℤ) :
    uniformGridCenter d x0 h idx = WithLp.toLp 2 (fun a : Fin d ↦ x0 a + (idx a : ℝ) * h) := rfl
@[simp, grind =] theorem uniformGridCenter_apply (d : ℕ) (x0 : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (idx : Fin d → ℤ) (a : Fin d) : uniformGridCenter d x0 h idx a = x0 a + (idx a : ℝ) * h := rfl
/-- Scaling identity connecting `tensorIBDelta` weighted by `h ^ d` to `tensorKernelWeight`. -/
theorem tensorIBDelta_mul_pow {d : ℕ} {φ : ℝ → ℝ} {h : ℝ} (hh : h ≠ 0)
    (x X : EuclideanSpace ℝ (Fin d)) :
    tensorIBDelta d φ h x X * h ^ d = tensorKernelWeight d φ h x X := by
  rw [tensorIBDelta_def, tensorKernelWeight_def]
  have hpow : h ^ d = ∏ _ : Fin d, h := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ ↦ div_mul_cancel₀ _ hh
/-- Nonnegativity of `tensorKernelWeight` for any nonnegative 1D kernel `φ`. -/
theorem tensorKernelWeight_nonneg {d : ℕ} {φ : ℝ → ℝ} (hφ : ∀ r, 0 ≤ φ r) (h : ℝ)
    (x X : EuclideanSpace ℝ (Fin d)) : 0 ≤ tensorKernelWeight d φ h x X :=
  Finset.prod_nonneg fun a _ ↦ hφ ((x a - X a) / h)
/-- Multivariate zeroth discrete moment (`= 1`) for `tensorKernelWeight` over a Cartesian
product stencil whenever `φ` satisfies the 1D zeroth discrete moment on each coordinate. -/
theorem sum_tensorKernelWeight_eq_one {d : ℕ} {φ : ℝ → ℝ} {h : ℝ} (hh : h ≠ 0)
    (x0 X : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hm0 : ∀ a : Fin d, ∑ k ∈ s a, φ ((k : ℝ) - (X a - x0 a) / h) = 1) :
    ∑ idx ∈ Fintype.piFinset s, tensorKernelWeight d φ h (uniformGridCenter d x0 h idx) X = 1 := by
  have hprod : ∑ idx ∈ Fintype.piFinset s,
        tensorKernelWeight d φ h (uniformGridCenter d x0 h idx) X =
      ∏ a : Fin d, ∑ k ∈ s a, φ ((k : ℝ) - (X a - x0 a) / h) := by
    rw [Finset.prod_univ_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [tensorKernelWeight_def]; refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [uniformGridCenter_apply]; congr 1; field_simp [hh]; ring
  rw [hprod]; exact Finset.prod_eq_one fun a _ ↦ hm0 a
/-- Multivariate first discrete moment (`= 0`) for `tensorKernelWeight` in every coordinate
`j : Fin d` over a Cartesian product stencil. -/
theorem sum_coord_mul_tensorKernelWeight_eq_zero {d : ℕ} {φ : ℝ → ℝ} {h : ℝ} (hh : h ≠ 0)
    (x0 X : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hm1 : ∀ a : Fin d, ∑ k ∈ s a, ((k : ℝ) - (X a - x0 a) / h) *
        φ ((k : ℝ) - (X a - x0 a) / h) = 0) (j : Fin d) :
    ∑ idx ∈ Fintype.piFinset s, (uniformGridCenter d x0 h idx j - X j) *
        tensorKernelWeight d φ h (uniformGridCenter d x0 h idx) X = 0 := by
  let g : Fin d → ℤ → ℝ := fun a k ↦
    if a = j then (h * ((k : ℝ) - (X a - x0 a) / h)) * φ ((k : ℝ) - (X a - x0 a) / h)
    else φ ((k : ℝ) - (X a - x0 a) / h)
  have hterm : ∀ idx : Fin d → ℤ, (uniformGridCenter d x0 h idx j - X j) *
        tensorKernelWeight d φ h (uniformGridCenter d x0 h idx) X = ∏ a : Fin d, g a (idx a) := by
    intro idx
    rw [tensorKernelWeight_def,
      ← Finset.mul_prod_erase (Finset.univ : Finset (Fin d)) _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ : Finset (Fin d)) (fun a ↦ g a (idx a))
        (Finset.mem_univ j)]
    have hj_factor : g j (idx j) = ((uniformGridCenter d x0 h idx) j - X j) *
        φ (((uniformGridCenter d x0 h idx) j - X j) / h) := by
      dsimp only [g]
      rw [ite_eq_left rfl, uniformGridCenter_apply,
        show h * ((idx j : ℝ) - (X j - x0 j) / h) = x0 j + (idx j : ℝ) * h - X j by
          field_simp [hh]; ring,
        show (idx j : ℝ) - (X j - x0 j) / h = (x0 j + (idx j : ℝ) * h - X j) / h by
          field_simp [hh]; ring]
    have hother : ∏ a ∈ Finset.univ.erase j, g a (idx a) =
        ∏ a ∈ Finset.univ.erase j, φ (((uniformGridCenter d x0 h idx) a - X a) / h) := by
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      dsimp only [g]; rw [ite_eq_right (Finset.mem_erase.mp ha).1, uniformGridCenter_apply]
      congr 1; field_simp [hh]; ring
    rw [hj_factor, hother]; ring
  calc ∑ idx ∈ Fintype.piFinset s, (uniformGridCenter d x0 h idx j - X j) *
          tensorKernelWeight d φ h (uniformGridCenter d x0 h idx) X
      = ∑ idx ∈ Fintype.piFinset s, ∏ a : Fin d, g a (idx a) :=
          Finset.sum_congr rfl fun idx _ ↦ hterm idx
    _ = ∏ a : Fin d, ∑ k ∈ s a, g a k := (Finset.prod_univ_sum s g).symm
    _ = 0 := Finset.prod_eq_zero (Finset.mem_univ j) <| by
          have hsum_j : ∑ k ∈ s j, g j k = h * ∑ k ∈ s j, ((k : ℝ) - (X j - x0 j) / h) *
              φ ((k : ℝ) - (X j - x0 j) / h) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp only [g]; rw [ite_eq_left rfl]; ring
          rw [hsum_j, hm1 j, mul_zero]
/-- Multivariate zeroth moment (`= 1`) for the Cartesian tensor product of `delta3Kernel`. -/
theorem sum_tensorKernelWeight_delta3Kernel_eq_one {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x0 X : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hs : ∀ a : Fin d, ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < 3 / 2 → k ∈ s a) :
    ∑ idx ∈ Fintype.piFinset s,
        tensorKernelWeight d delta3Kernel h (uniformGridCenter d x0 h idx) X = 1 :=
  sum_tensorKernelWeight_eq_one hh.ne' x0 X s fun a ↦
    sum_delta3Kernel_eq_one ((X a - x0 a) / h) (hs a)
/-- Multivariate first moment (`= 0`) for the Cartesian tensor product of `delta3Kernel`. -/
theorem sum_coord_mul_tensorKernelWeight_delta3Kernel_eq_zero {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x0 X : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hs : ∀ a : Fin d, ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < 3 / 2 → k ∈ s a) (j : Fin d) :
    ∑ idx ∈ Fintype.piFinset s, (uniformGridCenter d x0 h idx j - X j) *
        tensorKernelWeight d delta3Kernel h (uniformGridCenter d x0 h idx) X = 0 :=
  sum_coord_mul_tensorKernelWeight_eq_zero hh.ne' x0 X s
    (fun a ↦ sum_mul_delta3Kernel_eq_zero ((X a - x0 a) / h) (hs a)) j
/-- Multivariate zeroth moment (`= 1`) for the Cartesian tensor product of `peskin4Kernel`. -/
theorem sum_tensorKernelWeight_peskin4Kernel_eq_one {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x0 X : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hs : ∀ a : Fin d, ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < 2 → k ∈ s a) :
    ∑ idx ∈ Fintype.piFinset s,
        tensorKernelWeight d peskin4Kernel h (uniformGridCenter d x0 h idx) X = 1 :=
  sum_tensorKernelWeight_eq_one hh.ne' x0 X s fun a ↦
    sum_peskin4Kernel_eq_one ((X a - x0 a) / h) (hs a)
/-- Multivariate first moment (`= 0`) for the Cartesian tensor product of `peskin4Kernel`. -/
theorem sum_coord_mul_tensorKernelWeight_peskin4Kernel_eq_zero {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x0 X : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hs : ∀ a : Fin d, ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < 2 → k ∈ s a) (j : Fin d) :
    ∑ idx ∈ Fintype.piFinset s, (uniformGridCenter d x0 h idx j - X j) *
        tensorKernelWeight d peskin4Kernel h (uniformGridCenter d x0 h idx) X = 0 :=
  sum_coord_mul_tensorKernelWeight_eq_zero hh.ne' x0 X s
    (fun a ↦ sum_mul_peskin4Kernel_eq_zero ((X a - x0 a) / h) (hs a)) j
/-- Multivariate zeroth moment (`= 1`) for the Cartesian tensor product of `phi5SplineKernel`. -/
theorem sum_tensorKernelWeight_phi5SplineKernel_eq_one {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x0 X : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hs : ∀ a : Fin d, ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < 5 / 2 → k ∈ s a) :
    ∑ idx ∈ Fintype.piFinset s,
        tensorKernelWeight d phi5SplineKernel h (uniformGridCenter d x0 h idx) X = 1 :=
  sum_tensorKernelWeight_eq_one hh.ne' x0 X s fun a ↦
    sum_phi5SplineKernel_eq_one ((X a - x0 a) / h) (hs a)
/-- Multivariate first moment (`= 0`) for the Cartesian tensor product of `phi5SplineKernel`. -/
theorem sum_coord_mul_tensorKernelWeight_phi5SplineKernel_eq_zero {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x0 X : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hs : ∀ a : Fin d, ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < 5 / 2 → k ∈ s a) (j : Fin d) :
    ∑ idx ∈ Fintype.piFinset s, (uniformGridCenter d x0 h idx j - X j) *
        tensorKernelWeight d phi5SplineKernel h (uniformGridCenter d x0 h idx) X = 0 :=
  sum_coord_mul_tensorKernelWeight_eq_zero hh.ne' x0 X s
    (fun a ↦ sum_mul_phi5SplineKernel_eq_zero ((X a - x0 a) / h) (hs a)) j
/-- Multivariate zeroth moment (`= 1`) for the Cartesian tensor product of `phi6SplineKernel`. -/
theorem sum_tensorKernelWeight_phi6SplineKernel_eq_one {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x0 X : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hs : ∀ a : Fin d, ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < 3 → k ∈ s a) :
    ∑ idx ∈ Fintype.piFinset s,
        tensorKernelWeight d phi6SplineKernel h (uniformGridCenter d x0 h idx) X = 1 :=
  sum_tensorKernelWeight_eq_one hh.ne' x0 X s fun a ↦
    sum_phi6SplineKernel_eq_one ((X a - x0 a) / h) (hs a)
/-- Strict positivity of `tensorKernelWeight` when factors are nonnegative. -/
theorem tensorKernelWeight_pos_iff {d : ℕ} {φ : ℝ → ℝ} (hφ : ∀ r, 0 ≤ φ r) (h : ℝ)
    (x X : EuclideanSpace ℝ (Fin d)) :
    0 < tensorKernelWeight d φ h x X ↔ ∀ a : Fin d, 0 < φ ((x a - X a) / h) := by
  rw [tensorKernelWeight_def]
  constructor
  · intro hpos a
    by_contra! hle
    have h0 : φ ((x a - X a) / h) = 0 := le_antisymm hle (hφ _)
    rw [Finset.prod_eq_zero (Finset.mem_univ a) h0] at hpos
    exact lt_irrefl 0 hpos
  · exact fun ha ↦ Finset.prod_pos fun a _ ↦ ha a
/-- Multivariate zeroth discrete moment (`= 1`) for volume-weighted `tensorIBDelta` over a
Cartesian product stencil. -/
theorem sum_tensorIBDelta_mul_volume_eq_one {d : ℕ} {φ : ℝ → ℝ} {h : ℝ} (hh : h ≠ 0)
    (x0 X : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hm0 : ∀ a : Fin d, ∑ k ∈ s a, φ ((k : ℝ) - (X a - x0 a) / h) = 1) :
    ∑ idx ∈ Fintype.piFinset s,
        tensorIBDelta d φ h (uniformGridCenter d x0 h idx) X * h ^ d = 1 := by
  simp_rw [tensorIBDelta_mul_pow hh]
  exact sum_tensorKernelWeight_eq_one hh x0 X s hm0
/-- Multivariate first discrete moment (`= 0`) for volume-weighted `tensorIBDelta` in every
coordinate `j : Fin d`. -/
theorem sum_coord_mul_tensorIBDelta_mul_volume_eq_zero {d : ℕ} {φ : ℝ → ℝ} {h : ℝ} (hh : h ≠ 0)
    (x0 X : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hm1 : ∀ a : Fin d, ∑ k ∈ s a, ((k : ℝ) - (X a - x0 a) / h) *
        φ ((k : ℝ) - (X a - x0 a) / h) = 0) (j : Fin d) :
    ∑ idx ∈ Fintype.piFinset s, (uniformGridCenter d x0 h idx j - X j) *
        (tensorIBDelta d φ h (uniformGridCenter d x0 h idx) X * h ^ d) = 0 := by
  simp_rw [tensorIBDelta_mul_pow hh]
  exact sum_coord_mul_tensorKernelWeight_eq_zero hh x0 X s hm1 j
/-- Multivariate first moment (`= 0`) for the Cartesian tensor product of `phi6SplineKernel`. -/
theorem sum_coord_mul_tensorKernelWeight_phi6SplineKernel_eq_zero {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x0 X : EuclideanSpace ℝ (Fin d)) (s : Fin d → Finset ℤ)
    (hs : ∀ a : Fin d, ∀ k : ℤ, |(k : ℝ) - (X a - x0 a) / h| < 3 → k ∈ s a) (j : Fin d) :
    ∑ idx ∈ Fintype.piFinset s, (uniformGridCenter d x0 h idx j - X j) *
        tensorKernelWeight d phi6SplineKernel h (uniformGridCenter d x0 h idx) X = 0 :=
  sum_coord_mul_tensorKernelWeight_eq_zero hh.ne' x0 X s
    (fun a ↦ sum_mul_phi6SplineKernel_eq_zero ((X a - x0 a) / h) (hs a)) j

end TensorProduct

end Papers.arxiv_2104_07738
