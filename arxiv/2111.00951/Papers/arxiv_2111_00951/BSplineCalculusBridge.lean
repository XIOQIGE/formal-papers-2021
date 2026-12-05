module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Freire, Xiangru Xu, "Flatness-based
   Quadcopter Trajectory Planning and Tracking with Continuous-time Safety Guarantees",
   arXiv:2111.00951 (v1), https://arxiv.org/abs/2111.00951, DOI:
   https://doi.org/10.1109/TCST.2023.3250954. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00951.BSplineVCP
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Topology.Algebra.Monoid

/-!
# Clamped B-Spline Smoothness and Derivative Recursion (`P1`)

This module bridges the finite-difference virtual control point curves `bsplineDerivCurve` from
`BSplineVCP` to Mathlib's `HasDerivWithinAt`, `HasDerivAt`, `ContDiffOn`, and
`iteratedDerivWithin` on clamped uniform knot sequences:

1. Right-hand derivative formula `hasDerivWithinAt_Ici_bsplineDerivCurve` on `[τ_0, τ_v]` and
   two-sided open-span derivative `hasDerivAt_bsplineDerivCurve_on_Ioo`.
2. Continuity of `BSpline.basis τ p j` (`p ≥ 1`) and `bsplineDerivCurve` on `[τ_0, τ_v)`.
3. Two-sided interior differentiability `hasDerivAt_bsplineDerivCurve_Ioo` across interior knots.
4. Property `P1`: `contDiffOn_and_iteratedDerivWithin_bsplineCurve` (`C^{d-1}` on `[τ_0, τ_v)` with
   `iteratedDerivWithin r` matching `bsplineDerivCurve`) and `contDiffOn_bsplineCurve_Ioo` (`C^∞`
   away from knots).
-/

@[expose] public section

open Set

namespace Papers.arxiv_2111_00951

/-- Right-derivative of `bsplineDerivCurve τ d N P r` equals `bsplineDerivCurve τ d N P (r + 1)`
at every `t : ℝ` when `r < d` and `IsPaperKnotSeq τ d N`. -/
theorem hasDerivWithinAt_Ici_bsplineDerivCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℕ → ℝ} {d N r : ℕ} (hτ : IsPaperKnotSeq τ d N) (hr : r < d) (P : ℕ → E) (t : ℝ) :
    HasDerivWithinAt (bsplineDerivCurve τ d N P r)
      (bsplineDerivCurve τ d N P (r + 1) t) (Set.Ici t) t := by
  rcases hτ with ⟨_, hdN, hk_mono, hlo, hhi⟩
  set p := d - (r + 1)
  have hp1 : d - r = p + 1 := by omega
  have hstep : ∀ j, HasDerivWithinAt (fun y ↦ BSpline.basis τ (p + 1) j y • vcp τ d N P r j)
      (BSpline.zBasisDeriv (extKnot τ) p ((j + 1 : ℕ) : ℤ) t • vcp τ d N P r j)
      (Set.Ici t) t := fun j ↦ by
    simp_rw [basis_eq_zBasis_extKnot τ (p + 1) j]
    exact (BSpline.hasDerivWithinAt_Ici_zBasis_succ (monotone_extKnot hk_mono) p
      ((j + 1 : ℕ) : ℤ) t).smul_const (vcp τ d N P r j)
  have hsum_deriv : HasDerivWithinAt (bsplineDerivCurve τ d N P r)
      (∑ j ∈ Finset.range (N + r + 1),
        BSpline.zBasisDeriv (extKnot τ) p ((j + 1 : ℕ) : ℤ) t • vcp τ d N P r j)
      (Set.Ici t) t := by
    have hfun : bsplineDerivCurve τ d N P r = fun y ↦
        ∑ j ∈ Finset.range (N + r + 1), BSpline.basis τ (p + 1) j y • vcp τ d N P r j := by
      ext y; simp [bsplineDerivCurve_def, hp1]
    rw [hfun]
    exact HasDerivWithinAt.fun_sum fun j _ ↦ hstep j
  convert hsum_deriv using 1
  symm
  have hzd : ∀ j : ℕ, BSpline.zBasisDeriv (extKnot τ) p ((j + 1 : ℕ) : ℤ) t =
      ((p + 1 : ℝ) / (τ (j + p + 1) - τ j)) * BSpline.basis τ p j t -
      ((p + 1 : ℝ) / (τ (j + p + 2) - τ (j + 1))) * BSpline.basis τ p (j + 1) t := fun j ↦ by
    rw [BSpline.zBasisDeriv_apply, basis_eq_zBasis_extKnot τ p j t,
      basis_eq_zBasis_extKnot τ p (j + 1) t]
    have ha : ((j + 1 : ℕ) : ℤ) + (p : ℤ) + 1 = ((j + p + 2 : ℕ) : ℤ) := by omega
    have hb : ((j + 1 : ℕ) : ℤ) + (p : ℤ) = ((j + p + 1 : ℕ) : ℤ) := by omega
    have hc : ((j + 1 : ℕ) : ℤ) - 1 = ((j : ℕ) : ℤ) := by omega
    have hd : ((j + 1 : ℕ) : ℤ) + 1 = ((j + 1 + 1 : ℕ) : ℤ) := by omega
    rw [ha, hb, hc, hd]
    simp only [extKnot_apply, Int.toNat_natCast]
  simp_rw [hzd, sub_smul, Finset.sum_sub_distrib]
  have hsub1 : Finset.Icc (r + 1) N ⊆ Finset.range (N + r + 1) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    exact Finset.mem_range.mpr (by omega)
  have hN_split1 : ∑ j ∈ Finset.range (N + r + 1),
      (((p + 1 : ℝ) / (τ (j + p + 1) - τ j)) * BSpline.basis τ p j t) • vcp τ d N P r j =
      ∑ j ∈ Finset.Icc (r + 1) N,
        (((p + 1 : ℝ) / (τ (j + p + 1) - τ j)) * BSpline.basis τ p j t) • vcp τ d N P r j := by
    symm
    refine Finset.sum_subset hsub1 fun j _ hnot ↦ ?_
    rw [Finset.mem_Icc] at hnot
    rcases not_and_or.mp hnot with hj_lt | hj_gt
    · have hle : j ≤ r := by omega
      rcases eq_or_lt_of_le hle with hjr | hj_lt'
      · have hb0 : BSpline.basis τ p j t = 0 := by
          rw [hjr]
          exact BSpline.basis_eq_zero_of_eq hk_mono
            (by rw [hlo r (by omega), hlo (r + p + 1) (by omega)]) t
        rw [hb0, mul_zero, zero_smul]
      · simp [vcp_eq_zero_of_lt τ d N P hj_lt']
    · simp [vcp_eq_zero_of_gt τ d N P (by omega : N < j)]
  have hsub2 : Finset.Icc (r + 1) N ⊆ Finset.Icc 1 (N + r + 1) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj ⊢
    omega
  have hN_split2 : ∑ j ∈ Finset.range (N + r + 1),
      (((p + 1 : ℝ) / (τ (j + p + 2) - τ (j + 1))) * BSpline.basis τ p (j + 1) t) •
        vcp τ d N P r j =
      ∑ j ∈ Finset.Icc (r + 1) N,
        (((p + 1 : ℝ) / (τ (j + p + 1) - τ j)) * BSpline.basis τ p j t) •
          vcp τ d N P r (j - 1) := by
    have hshift : ∑ j ∈ Finset.range (N + r + 1),
        (((p + 1 : ℝ) / (τ (j + p + 2) - τ (j + 1))) * BSpline.basis τ p (j + 1) t) •
          vcp τ d N P r j =
        ∑ k ∈ Finset.Icc 1 (N + r + 1),
          (((p + 1 : ℝ) / (τ (k + p + 1) - τ k)) * BSpline.basis τ p k t) •
            vcp τ d N P r (k - 1) := by
      refine Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega),
          by have := (Finset.mem_Icc.mp hk).1; omega⟩)
        (fun j _ ↦ by
          rw [show (j + 1) + p + 1 = j + p + 2 by omega, Nat.add_sub_cancel])
    rw [hshift]
    symm
    refine Finset.sum_subset hsub2 fun k hk hnot ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    rw [Finset.mem_Icc] at hnot
    rcases not_and_or.mp hnot with hk_lt | hk_gt
    · simp [vcp_eq_zero_of_lt τ d N P (by omega : k - 1 < r)]
    · have hk_ge : N + 1 ≤ k := by omega
      rcases eq_or_lt_of_le hk_ge with hk_eq | hk_gt'
      · rw [← hk_eq]
        have hb0 : BSpline.basis τ p (N + 1) t = 0 :=
          BSpline.basis_eq_zero_of_eq hk_mono
            (by rw [hhi (N + 1) le_rfl (by omega), hhi (N + 1 + p + 1) (by omega) (by omega)]) t
        simp [hb0]
      · simp [vcp_eq_zero_of_gt τ d N P (by omega : N < k - 1)]
  rw [hN_split1, hN_split2, ← Finset.sum_sub_distrib]
  have hsub3 : Finset.Icc (r + 1) N ⊆ Finset.range (N + (r + 1) + 1) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    exact Finset.mem_range.mpr (by omega)
  have hrhs : bsplineDerivCurve τ d N P (r + 1) t =
      ∑ j ∈ Finset.Icc (r + 1) N, BSpline.basis τ p j t • vcp τ d N P (r + 1) j := by
    rw [bsplineDerivCurve_def, show d - (r + 1) = p by rfl]
    symm
    refine Finset.sum_subset hsub3 fun j _ hnot ↦ ?_
    rw [Finset.mem_Icc] at hnot
    rcases not_and_or.mp hnot with hlt | hgt
    · rw [vcp_eq_zero_of_lt τ d N P (Nat.lt_of_not_ge hlt), smul_zero]
    · rw [vcp_eq_zero_of_gt τ d N P (Nat.lt_of_not_ge hgt), smul_zero]
  rw [hrhs]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_Icc.mp hj
  simp only [vcp_succ, hj', and_self, ↓reduceIte, ← smul_sub, smul_smul,
    mul_comm (BSpline.basis τ p j t)]
  congr 2
  have h1 : d - r = p + 1 := by omega
  have h2 : j + d - r = j + p + 1 := by omega
  rw [h1, h2]
  push_cast; rfl

/-- On any open knot span `Set.Ioo (τ m) (τ (m + 1))`, `bsplineDerivCurve τ d N P r` has two-sided
derivative `bsplineDerivCurve τ d N P (r + 1) t` when `r < d`. -/
theorem hasDerivAt_bsplineDerivCurve_on_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℕ → ℝ} {d N r m : ℕ} (hτ : IsPaperKnotSeq τ d N) (hr : r < d) (P : ℕ → E)
    {t : ℝ} (ht : t ∈ Set.Ioo (τ m) (τ (m + 1))) :
    HasDerivAt (bsplineDerivCurve τ d N P r) (bsplineDerivCurve τ d N P (r + 1) t) t := by
  have hk_mono := hτ.2.2.1
  set p := d - (r + 1)
  have hp1 : d - r = p + 1 := by omega
  have hmem : t ∈ Set.Ioo (extKnot τ (((m + 1 : ℕ) : ℤ) - 1)) (extKnot τ ((m + 1 : ℕ) : ℤ)) := by
    simpa [extKnot_apply] using ht
  have hstep : ∀ j, HasDerivAt (fun y ↦ BSpline.basis τ (p + 1) j y • vcp τ d N P r j)
      (BSpline.zBasisDeriv (extKnot τ) p ((j + 1 : ℕ) : ℤ) t • vcp τ d N P r j) t := fun j ↦ by
    simp_rw [basis_eq_zBasis_extKnot τ (p + 1) j]
    exact (BSpline.hasDerivAt_zBasis_succ (monotone_extKnot hk_mono) p
      ((j + 1 : ℕ) : ℤ) hmem).smul_const (vcp τ d N P r j)
  have hsum_deriv : HasDerivAt (bsplineDerivCurve τ d N P r)
      (∑ j ∈ Finset.range (N + r + 1),
        BSpline.zBasisDeriv (extKnot τ) p ((j + 1 : ℕ) : ℤ) t • vcp τ d N P r j) t := by
    have hfun : bsplineDerivCurve τ d N P r = fun y ↦
        ∑ j ∈ Finset.range (N + r + 1), BSpline.basis τ (p + 1) j y • vcp τ d N P r j := by
      ext y; simp [bsplineDerivCurve_def, hp1]
    rw [hfun]
    exact HasDerivAt.fun_sum fun j _ ↦ hstep j
  have hright := hasDerivWithinAt_Ici_bsplineDerivCurve hτ hr P t
  have hleft := hsum_deriv.hasDerivWithinAt (s := Set.Ici t)
  have heq : (∑ j ∈ Finset.range (N + r + 1),
        BSpline.zBasisDeriv (extKnot τ) p ((j + 1 : ℕ) : ℤ) t • vcp τ d N P r j) =
      bsplineDerivCurve τ d N P (r + 1) t :=
    (uniqueDiffOn_Ici t t le_rfl).eq_deriv _ hleft hright
  rwa [← heq]

private theorem basis_one_continuousOn_Ioo {τ : ℕ → ℝ} {d N : ℕ}
    (hτ : IsClampedUniform τ d N) (k : ℕ) :
    ContinuousOn (BSpline.basis τ 1 k) (Set.Ioo (τ 0) (τ (N + d + 1))) := by
  rcases hτ.1 with ⟨hd, hdN, hk_mono, hlo, hhi⟩
  have hstrict := strictMonoOn_of_isClampedUniform hτ
  rcases le_or_gt (N + 1) k with hk_gt | hk_le
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun y hy ↦ ?_
    have hle : τ (N + d + 1) ≤ τ k := by
      rw [← hhi (N + 1) le_rfl (by omega)]
      exact hk_mono hk_gt
    exact BSpline.basis_eq_zero_of_lt hk_mono (hy.2.trans_le hle)
  · rcases le_or_gt (k + 1) d with hk1_le | hk1_gt
    · have h1eq : τ (k + 1) = τ k := by rw [hlo (k + 1) hk1_le, hlo k (by omega)]
      by_cases h2eq : τ (k + 2) = τ (k + 1)
      · refine (continuousOn_const (c := (0 : ℝ))).congr fun y _ ↦ ?_
        simp [BSpline.basis_succ_apply, h1eq, h2eq]
      · have hk1_eq_d : k + 1 = d := by
          by_contra hne
          have : k + 2 ≤ d := by omega
          exact h2eq (by rw [hlo (k + 2) this, hlo (k + 1) hk1_le])
        have hlt2 : τ (k + 1) < τ (k + 2) := lt_of_le_of_ne (hk_mono (by omega)) (Ne.symm h2eq)
        have hcont : Continuous
            (fun y : ℝ ↦ max 0 ((τ (k + 2) - y) / (τ (k + 2) - τ (k + 1)))) := by
          fun_prop
        refine hcont.continuousOn.congr fun y hy ↦ ?_
        dsimp only
        rw [BSpline.basis_succ_apply, show k + 0 + 1 = k + 1 by omega,
          show k + 0 + 2 = k + 2 by omega,
          show (if τ (k + 1) = τ k then (0 : ℝ) else
            ((y - τ k) / (τ (k + 1) - τ k)) * BSpline.basis τ 0 k y) = 0 from by simp [h1eq],
          zero_add, ite_eq_right h2eq]
        have h0 : BSpline.basis τ 0 (k + 1) y = if y < τ (k + 2) then 1 else 0 := by
          rw [BSpline.basis_zero_apply, show (k + 1) + 1 = k + 2 by omega]
          have hle_y : τ (k + 1) ≤ y := by rw [hlo (k + 1) hk1_le]; exact hy.1.le
          simp [hle_y]
        rw [h0]
        split_ifs with hlt
        · rw [mul_one, max_eq_right]
          exact div_nonneg (sub_nonneg.mpr hlt.le) (sub_pos.mpr hlt2).le
        · rw [mul_zero, max_eq_left]
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hlt))
            (sub_pos.mpr hlt2).le
    · have hk_ge_d : d ≤ k := by omega
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk_le) with hkN_eq | hk_lt
      · have h2eq : τ (N + 2) = τ (N + 1) := by
          rw [hhi (N + 2) (by omega) (by omega), hhi (N + 1) le_rfl (by omega)]
        have hlt1 : τ N < τ (N + 1) :=
          hstrict ⟨hdN, by omega⟩ ⟨by omega, le_rfl⟩ (Nat.lt_succ_self N)
        have h1ne : τ (N + 1) ≠ τ N := hlt1.ne'
        have hcont : Continuous (fun y : ℝ ↦ max 0 ((y - τ N) / (τ (N + 1) - τ N))) := by fun_prop
        refine hcont.continuousOn.congr fun y hy ↦ ?_
        rw [hkN_eq, BSpline.basis_succ_apply, show N + 0 + 1 = N + 1 by omega,
          show N + 0 + 2 = N + 2 by omega]
        simp only [h1ne, h2eq, ↓reduceIte, add_zero]
        have h0 : BSpline.basis τ 0 N y = if τ N ≤ y then 1 else 0 := by
          rw [BSpline.basis_zero_apply]
          have hylt : y < τ (N + 1) := by rw [hhi (N + 1) le_rfl (by omega)]; exact hy.2
          simp [hylt]
        rw [h0]
        split_ifs with hle
        · rw [mul_one, max_eq_right]
          exact div_nonneg (sub_nonneg.mpr hle) (sub_pos.mpr hlt1).le
        · rw [mul_zero, max_eq_left]
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_le.mp hle).le)
            (sub_pos.mpr hlt1).le
      · have hlt1 : τ k < τ (k + 1) :=
          hstrict ⟨hk_ge_d, by omega⟩ ⟨by omega, by omega⟩ (Nat.lt_succ_self k)
        have hlt2 : τ (k + 1) < τ (k + 2) :=
          hstrict ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Nat.lt_succ_self (k + 1))
        have h1ne : τ (k + 1) ≠ τ k := hlt1.ne'
        have h2ne : τ (k + 2) ≠ τ (k + 1) := hlt2.ne'
        have hcont : Continuous (fun y : ℝ ↦
            max 0 ((y - τ k) / (τ (k + 1) - τ k)) ⊓
              max 0 ((τ (k + 2) - y) / (τ (k + 2) - τ (k + 1)))) := by fun_prop
        refine hcont.continuousOn.congr fun y _ ↦ ?_
        rw [BSpline.basis_succ_apply, show k + 0 + 1 = k + 1 by omega,
          show k + 0 + 2 = k + 2 by omega]
        simp only [h1ne, h2ne, ↓reduceIte, BSpline.basis_zero_apply,
          show (k + 1) + 1 = k + 2 by omega]
        by_cases hA : y < τ k
        · have hB : ¬ τ k ≤ y := not_le_of_gt hA
          have hC : ¬ τ (k + 1) ≤ y := not_le_of_gt (hA.trans hlt1)
          simp only [hB, false_and, ↓reduceIte, mul_zero, hC, add_zero]
          rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hA.le)
            (sub_pos.mpr hlt1).le)]
          exact (min_eq_left (le_max_left _ _)).symm
        · push Not at hA
          by_cases hB : y < τ (k + 1)
          · have hC : ¬ τ (k + 1) ≤ y := not_le_of_gt hB
            simp only [hA, hB, and_self, ↓reduceIte, mul_one, hC, false_and, mul_zero, add_zero]
            have hleft_le : (y - τ k) / (τ (k + 1) - τ k) ≤ 1 :=
              (div_le_one (sub_pos.mpr hlt1)).mpr (sub_le_sub_right hB.le _)
            have hleft_nn : 0 ≤ (y - τ k) / (τ (k + 1) - τ k) :=
              div_nonneg (sub_nonneg.mpr hA) (sub_pos.mpr hlt1).le
            have hright_ge : 1 ≤ (τ (k + 2) - y) / (τ (k + 2) - τ (k + 1)) :=
              (one_le_div (sub_pos.mpr hlt2)).mpr (sub_le_sub_left hB.le _)
            rw [max_eq_right hleft_nn, max_eq_right (zero_le_one.trans hright_ge),
              inf_eq_left.mpr (hleft_le.trans hright_ge)]
          · push Not at hB
            by_cases hC : y < τ (k + 2)
            · have hnot : ¬ y < τ (k + 1) := not_lt.mpr hB
              simp only [hnot, and_false, ↓reduceIte, mul_zero, zero_add, hB, hC, and_self, mul_one]
              have hleft_ge : 1 ≤ (y - τ k) / (τ (k + 1) - τ k) :=
                (one_le_div (sub_pos.mpr hlt1)).mpr (sub_le_sub_right hB _)
              have hright_le : (τ (k + 2) - y) / (τ (k + 2) - τ (k + 1)) ≤ 1 :=
                (div_le_one (sub_pos.mpr hlt2)).mpr (sub_le_sub_left hB _)
              have hright_nn : 0 ≤ (τ (k + 2) - y) / (τ (k + 2) - τ (k + 1)) :=
                div_nonneg (sub_nonneg.mpr hC.le) (sub_pos.mpr hlt2).le
              rw [max_eq_right (zero_le_one.trans hleft_ge), max_eq_right hright_nn,
                inf_eq_right.mpr (hright_le.trans hleft_ge)]
            · push Not at hC
              have hnot1 : ¬ y < τ (k + 1) := not_lt.mpr hB
              have hnot2 : ¬ y < τ (k + 2) := not_lt.mpr hC
              simp only [hnot1, and_false, ↓reduceIte, mul_zero, hnot2, add_zero]
              rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hC)
                (sub_pos.mpr hlt2).le)]
              exact (min_eq_right (le_max_left _ _)).symm

/-- Every B-spline basis function of positive degree `p ≥ 1` on a clamped uniform knot vector is
continuous on `Set.Ico (τ 0) (τ (N + d + 1))`. -/
theorem continuousOn_basis_of_isClampedUniform {τ : ℕ → ℝ} {d N p : ℕ}
    (hτ : IsClampedUniform τ d N) (hp : 1 ≤ p) (j : ℕ) :
    ContinuousOn (BSpline.basis τ p j) (Set.Ico (τ 0) (τ (N + d + 1))) := by
  have hIoo : ∀ q, 1 ≤ q → ∀ k,
      ContinuousOn (BSpline.basis τ q k) (Set.Ioo (τ 0) (τ (N + d + 1))) := by
    intro q hq
    induction q with
    | zero => omega
    | succ q ih =>
      intro k
      rcases eq_or_ne q 0 with rfl | hq0
      · exact basis_one_continuousOn_Ioo hτ k
      · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
        have h1 := ih hq1 k
        have h2 := ih hq1 (k + 1)
        have hlin1 : Continuous (fun y : ℝ ↦
            if τ (k + q + 1) = τ k then (0 : ℝ) else (y - τ k) / (τ (k + q + 1) - τ k)) := by
          split_ifs <;> fun_prop
        have hlin2 : Continuous (fun y : ℝ ↦
            if τ (k + q + 2) = τ (k + 1) then (0 : ℝ)
            else (τ (k + q + 2) - y) / (τ (k + q + 2) - τ (k + 1))) := by
          split_ifs <;> fun_prop
        refine ((hlin1.continuousOn.mul h1).add (hlin2.continuousOn.mul h2)).congr fun y _ ↦ ?_
        rw [BSpline.basis_succ_apply]
        split_ifs <;> simp
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · have hz : BSpline.basis τ p j = BSpline.zBasis (extKnot τ) p ((j + 1 : ℕ) : ℤ) :=
      funext fun y ↦ basis_eq_zBasis_extKnot τ p j y
    rw [hz]
    exact (BSpline.continuousWithinAt_Ici_zBasis (extKnot τ) p ((j + 1 : ℕ) : ℤ) (τ 0)).mono
      fun _ hy ↦ hy.1
  · exact ((hIoo p hp j t ⟨hgt, ht.2⟩).continuousAt (Ioo_mem_nhds hgt ht.2)).continuousWithinAt

theorem continuousOn_bsplineDerivCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℕ → ℝ} {d N r : ℕ} (hτ : IsClampedUniform τ d N) (hr : r < d) (P : ℕ → E) :
    ContinuousOn (bsplineDerivCurve τ d N P r) (Set.Ico (τ 0) (τ (N + d + 1))) := by
  refine continuousOn_finsetSum _ fun j _ ↦ ?_
  exact (continuousOn_basis_of_isClampedUniform hτ (by omega) j).smul continuousOn_const

/-- On a clamped uniform knot vector, for `r + 1 < d`, `bsplineDerivCurve τ d N P r` has two-sided
derivative `bsplineDerivCurve τ d N P (r + 1) t` at every interior point `t ∈ (τ 0, τ_v)`. -/
theorem hasDerivAt_bsplineDerivCurve_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℕ → ℝ} {d N r : ℕ} (hτ : IsClampedUniform τ d N) (hr : r + 1 < d) (P : ℕ → E)
    {t : ℝ} (ht : t ∈ Set.Ioo (τ 0) (τ (N + d + 1))) :
    HasDerivAt (bsplineDerivCurve τ d N P r) (bsplineDerivCurve τ d N P (r + 1) t) t := by
  rcases hτ.1 with ⟨_, hdN, hk_mono, hlo, hhi⟩
  have hz : ∀ y ∈ Set.Ico (τ 0) (τ (N + d + 1)),
      ∃ m ∈ Finset.Icc d N, y ∈ Set.Ico (τ m) (τ (m + 1)) := fun y hy ↦ by
    have ht_eq : y ∈ Set.Ico (extKnot τ (d : ℤ)) (extKnot τ ((N + 1 : ℕ) : ℤ)) := by
      simpa [extKnot_apply, hlo d le_rfl, hhi (N + 1) le_rfl (by omega)] using hy
    obtain ⟨k, hk_Icc, hxk⟩ := BSpline.exists_mem_Ico_knot_span (monotone_extKnot hk_mono) ht_eq
    rw [Finset.mem_Icc] at hk_Icc
    have hk_pos : 1 ≤ k.toNat := by omega
    refine ⟨(k - 1).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simpa [extKnot_apply, show (k - 1).toNat = k.toNat - 1 by omega,
      Nat.sub_add_cancel hk_pos] using hxk
  obtain ⟨m, hm_Icc, htm⟩ := hz t ⟨ht.1.le, ht.2⟩
  rw [Finset.mem_Icc] at hm_Icc
  rcases eq_or_lt_of_le htm.1 with h_eq | h_lt
  · have hm_gt : d < m := by
      by_contra hle
      have hmd : m = d := by omega
      rw [hmd, hlo d le_rfl] at h_eq
      exact ht.1.ne h_eq
    have hstrict := strictMonoOn_of_isClampedUniform hτ
    have hprev : τ (m - 1) < t := by
      rw [← h_eq]
      exact hstrict ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
    have hA : HasDerivWithinAt (bsplineDerivCurve τ d N P r)
        (bsplineDerivCurve τ d N P (r + 1) t) (Set.Ici t) t :=
      hasDerivWithinAt_Ici_bsplineDerivCurve hτ.1 (by omega) P t
    have hdiff_left : DifferentiableOn ℝ (bsplineDerivCurve τ d N P r) (Set.Ioo (τ (m - 1)) t) :=
      fun y hy ↦
        (hasDerivAt_bsplineDerivCurve_on_Ioo hτ.1 (by omega) P
          (show y ∈ Set.Ioo (τ (m - 1)) (τ ((m - 1) + 1)) by
            rw [show (m - 1) + 1 = m by omega, h_eq]; exact hy)
        ).differentiableAt.differentiableWithinAt
    have hIco_mem : Set.Ico (τ 0) (τ (N + d + 1)) ∈ nhds t :=
      Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Ico_self
    have hf_cont : ContinuousAt (bsplineDerivCurve τ d N P r) t :=
      (continuousOn_bsplineDerivCurve hτ (Nat.lt_of_succ_lt hr) P t
        ⟨ht.1.le, ht.2⟩).continuousAt hIco_mem
    have hg_cont : ContinuousAt (bsplineDerivCurve τ d N P (r + 1)) t :=
      (continuousOn_bsplineDerivCurve hτ hr P t ⟨ht.1.le, ht.2⟩).continuousAt hIco_mem
    have hB : HasDerivWithinAt (bsplineDerivCurve τ d N P r)
        (bsplineDerivCurve τ d N P (r + 1) t) (Set.Iic t) t := by
      refine hasDerivWithinAt_Iic_of_tendsto_deriv hdiff_left hf_cont.continuousWithinAt
        (Ioo_mem_nhdsLT hprev) ?_
      refine (hg_cont.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono _ Subset.rfl)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hprev] with y hy
      exact (hasDerivAt_bsplineDerivCurve_on_Ioo hτ.1 (by omega) P
        (show y ∈ Set.Ioo (τ (m - 1)) (τ ((m - 1) + 1)) by
          rw [show (m - 1) + 1 = m by omega, h_eq]; exact hy)).deriv.symm
    simpa using hB.union hA
  · exact hasDerivAt_bsplineDerivCurve_on_Ioo hτ.1 (by omega) P ⟨h_lt, htm.2⟩

theorem hasDerivWithinAt_Ico_bsplineDerivCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℕ → ℝ} {d N r : ℕ} (hτ : IsClampedUniform τ d N) (hr : r + 1 < d) (P : ℕ → E)
    {t : ℝ} (ht : t ∈ Set.Ico (τ 0) (τ (N + d + 1))) :
    HasDerivWithinAt (bsplineDerivCurve τ d N P r) (bsplineDerivCurve τ d N P (r + 1) t)
      (Set.Ico (τ 0) (τ (N + d + 1))) t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · exact (hasDerivWithinAt_Ici_bsplineDerivCurve hτ.1 (by omega) P (τ 0)).mono
      fun _ hy ↦ hy.1
  · exact (hasDerivAt_bsplineDerivCurve_Ioo hτ hr P ⟨hgt, ht.2⟩).hasDerivWithinAt

/-- **Property P1 (Clamped uniform smoothness)**: `bsplineCurve τ d N P` is `C^{d-1}` on
`[τ_0, τ_v)` and its `r`-th `iteratedDerivWithin` (`0 ≤ r ≤ d - 1`) equals
`bsplineDerivCurve τ d N P r` everywhere on `[τ_0, τ_v)`. -/
theorem contDiffOn_and_iteratedDerivWithin_bsplineCurve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℕ → ℝ} {d N : ℕ} (hτ : IsClampedUniform τ d N) (P : ℕ → E) :
    ContDiffOn ℝ (d - 1) (bsplineCurve τ d N P) (Set.Ico (τ 0) (τ (N + d + 1))) ∧
      ∀ r ≤ d - 1, ∀ t ∈ Set.Ico (τ 0) (τ (N + d + 1)),
        iteratedDerivWithin r (bsplineCurve τ d N P) (Set.Ico (τ 0) (τ (N + d + 1))) t =
          bsplineDerivCurve τ d N P r t := by
  have hd0 : 0 < d := hτ.1.1
  set I := Set.Ico (τ 0) (τ (N + d + 1))
  have huniq : UniqueDiffOn ℝ I := uniqueDiffOn_Ico (τ 0) (τ (N + d + 1))
  have hderiv : ∀ r ≤ d - 1, Set.EqOn (iteratedDerivWithin r (bsplineCurve τ d N P) I)
      (bsplineDerivCurve τ d N P r) I := by
    intro r
    induction r with
    | zero =>
      intro _ t _
      simp [iteratedDerivWithin_zero, bsplineDerivCurve_zero]
    | succ r ih =>
      intro hr t ht
      have hr1 : r ≤ d - 1 := Nat.le_of_succ_le hr
      have h_eq := ih hr1
      rw [iteratedDerivWithin_succ]
      have hcongr : derivWithin (iteratedDerivWithin r (bsplineCurve τ d N P) I) I t =
          derivWithin (bsplineDerivCurve τ d N P r) I t :=
        derivWithin_congr (fun y hy ↦ h_eq hy) (h_eq ht)
      rw [hcongr]
      have hd : HasDerivWithinAt (bsplineDerivCurve τ d N P r)
          (bsplineDerivCurve τ d N P (r + 1) t) I t :=
        hasDerivWithinAt_Ico_bsplineDerivCurve hτ (by omega) P ht
      exact hd.derivWithin (huniq t ht)
  refine ⟨?_, hderiv⟩
  apply contDiffOn_of_continuousOn_differentiableOn_deriv
  · intro m hm
    have hm' : m ≤ d - 1 := Nat.cast_le.mp hm
    exact (continuousOn_bsplineDerivCurve hτ (by omega) P).congr fun t ht ↦ hderiv m hm' ht
  · intro m hm
    have hm' : m < d - 1 := Nat.cast_lt.mp hm
    intro t ht
    exact (hasDerivWithinAt_Ico_bsplineDerivCurve hτ (by omega) P ht).differentiableWithinAt.congr
      (fun y hy ↦ hderiv m hm'.le hy) (hderiv m hm'.le ht)

/-- Away from knots (`t ∈ (τ m, τ (m + 1))`), `bsplineCurve τ d N P` is `C^∞` (Property P1). -/
theorem contDiffOn_bsplineCurve_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℕ → ℝ} {d N m : ℕ} (hτ : IsPaperKnotSeq τ d N) (P : ℕ → E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (bsplineCurve τ d N P) (Set.Ioo (τ m) (τ (m + 1))) := by
  set U := Set.Ioo (τ m) (τ (m + 1))
  have hopen : IsOpen U := isOpen_Ioo
  rcases U.eq_empty_or_nonempty with h_emp | ⟨t₀, ht₀⟩
  · rw [h_emp]; exact contDiffOn_empty
  · have h_base : ContDiffOn ℝ (⊤ : ℕ∞) (bsplineDerivCurve τ d N P d) U := by
      refine (contDiffOn_const (c := bsplineDerivCurve τ d N P d t₀)).congr fun y hy ↦ ?_
      simp only [bsplineDerivCurve_def, Nat.sub_self]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [basis_eq_zBasis_extKnot, basis_eq_zBasis_extKnot]
      rcases lt_trichotomy j m with hlt | rfl | hgt
      · have hle : extKnot τ ((j + 1 : ℕ) : ℤ) ≤ τ m := by
          simpa [extKnot_apply] using hτ.2.2.1 (by omega : j + 1 ≤ m)
        rw [BSpline.zBasis_zero_of_not_mem_Ico (fun h ↦ not_lt_of_ge hle (hy.1.trans h.2)),
          BSpline.zBasis_zero_of_not_mem_Ico (fun h ↦ not_lt_of_ge hle (ht₀.1.trans h.2))]
      · rw [BSpline.zBasis_zero_of_mem_Ico (by simpa [extKnot_apply] using ⟨hy.1.le, hy.2⟩),
          BSpline.zBasis_zero_of_mem_Ico (by simpa [extKnot_apply] using ⟨ht₀.1.le, ht₀.2⟩)]
      · have hle : τ (m + 1) ≤ extKnot τ (((j + 1 : ℕ) : ℤ) - 1) := by
          simpa [extKnot_apply] using hτ.2.2.1 (by omega : m + 1 ≤ j)
        rw [BSpline.zBasis_zero_of_not_mem_Ico (fun h ↦ not_lt_of_ge hle (h.1.trans_lt hy.2)),
          BSpline.zBasis_zero_of_not_mem_Ico (fun h ↦ not_lt_of_ge hle (h.1.trans_lt ht₀.2))]
    have hstep : ∀ k ≤ d, ContDiffOn ℝ (⊤ : ℕ∞) (bsplineDerivCurve τ d N P (d - k)) U := by
      intro k
      induction k with
      | zero => intro _; simpa using h_base
      | succ k ih =>
        intro hk
        have hih := ih (Nat.le_of_succ_le hk)
        have hrd : d - (k + 1) < d := by omega
        have hsucc : d - (k + 1) + 1 = d - k := by omega
        rw [contDiffOn_infty_iff_deriv_of_isOpen hopen]
        refine ⟨fun y hy ↦ (hasDerivAt_bsplineDerivCurve_on_Ioo hτ hrd P
            hy).differentiableAt.differentiableWithinAt, ?_⟩
        refine hih.congr fun y hy ↦ ?_
        rw [← hsucc]
        exact (hasDerivAt_bsplineDerivCurve_on_Ioo hτ hrd P hy).deriv
    have h0 := hstep d le_rfl
    rw [Nat.sub_self] at h0
    exact h0.congr fun y _ ↦ (bsplineDerivCurve_zero τ d N P y).symm

/-! ### 5. Clamped Left- and Right-Endpoint Interpolation and Limits -/

/-- At the clamped left endpoint `τ 0` (`τ 0 < τ (d + 1)`), the basis function `BSpline.basis` of
degree `d - r` (`r ≤ d`) at index `r` equals `1`. -/
theorem basis_eq_one_at_left_endpoint {τ : ℕ → ℝ} {d N r : ℕ}
    (hτ : IsPaperKnotSeq τ d N) (hlt : τ 0 < τ (d + 1)) (hr : r ≤ d) :
    BSpline.basis τ (d - r) r (τ 0) = 1 := by
  rw [basis_eq_zBasis_extKnot]
  refine BSpline.zBasis_eval_knot_of_mult_eq_one (monotone_extKnot hτ.2.2.1) (d - r)
    ((r + 1 : ℕ) : ℤ) (τ 0) ?_ ?_ ?_
  · simp only [extKnot_apply, show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by omega, Int.toNat_natCast]
    exact (hτ.2.2.2.1 r hr).le
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_le : k.toNat ≤ d := by omega
    simpa [extKnot_apply] using hτ.2.2.2.1 k.toNat hk_le
  · have hrhs : ((r + 1 : ℕ) : ℤ) + ((d - r : ℕ) : ℤ) = ((d + 1 : ℕ) : ℤ) := by omega
    rw [hrhs]
    simpa [extKnot_apply] using hlt

/-- At the clamped left endpoint `τ 0` (`τ 0 < τ (d + 1)`), every other basis function
`BSpline.basis τ (d - r) j` (`j ≠ r`) vanishes. -/
theorem basis_eq_zero_at_left_endpoint_of_ne {τ : ℕ → ℝ} {d N r j : ℕ}
    (hτ : IsPaperKnotSeq τ d N) (hlt : τ 0 < τ (d + 1)) (hr : r ≤ d) (hne : j ≠ r) :
    BSpline.basis τ (d - r) j (τ 0) = 0 := by
  rw [basis_eq_zBasis_extKnot]
  refine BSpline.zBasis_eval_knot_eq_zero_of_ne (monotone_extKnot hτ.2.2.1) (d - r) (τ 0)
    (i := ((r + 1 : ℕ) : ℤ)) ?_ ?_ ?_ (by omega)
  · simp only [extKnot_apply, show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by omega, Int.toNat_natCast]
    exact (hτ.2.2.2.1 r hr).le
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_le : k.toNat ≤ d := by omega
    simpa [extKnot_apply] using hτ.2.2.2.1 k.toNat hk_le
  · have hrhs : ((r + 1 : ℕ) : ℤ) + ((d - r : ℕ) : ℤ) = ((d + 1 : ℕ) : ℤ) := by omega
    rw [hrhs]
    simpa [extKnot_apply] using hlt

/-- At the left endpoint `τ 0` of a clamped uniform knot sequence, `bsplineDerivCurve` equals
`vcp τ d N P r r`. -/
theorem bsplineDerivCurve_left_endpoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ : ℕ → ℝ} {d N r : ℕ} (hτ : IsClampedUniform τ d N) (hr : r ≤ d) (P : ℕ → E) :
    bsplineDerivCurve τ d N P r (τ 0) = vcp τ d N P r r := by
  have hdN : d ≤ N := hτ.1.2.1
  have hstrict := strictMonoOn_of_isClampedUniform hτ
  have hlt : τ 0 < τ (d + 1) := by
    rw [← hτ.1.2.2.2.1 d le_rfl]
    exact hstrict ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ (Nat.lt_succ_self d)
  rw [bsplineDerivCurve_def, Finset.sum_eq_single r]
  · rw [basis_eq_one_at_left_endpoint hτ.1 hlt hr, one_smul]
  · intro j _ hj
    rw [basis_eq_zero_at_left_endpoint_of_ne hτ.1 hlt hr hj, zero_smul]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- At the left endpoint `τ 0` of a clamped uniform knot sequence, `bsplineCurve τ d N P (τ 0)`
interpolates the first control point `P 0`. -/
theorem bsplineCurve_left_endpoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ : ℕ → ℝ} {d N : ℕ} (hτ : IsClampedUniform τ d N) (P : ℕ → E) :
    bsplineCurve τ d N P (τ 0) = P 0 := by
  rw [← bsplineDerivCurve_zero, bsplineDerivCurve_left_endpoint hτ (Nat.zero_le d) P, vcp_zero]
  simp

/-- At the right endpoint `τ (N + d + 1)`, `BSpline.clampedBasis` acts as the Kronecker delta at
`j = N`. -/
theorem clampedBasis_right_endpoint {τ : ℕ → ℝ} {d N r : ℕ}
    (hτ : IsClampedUniform τ d N) (hr : r ≤ d) (j : ℕ) :
    BSpline.clampedBasis τ (d - r) N j (τ (N + d + 1)) = if j = N then 1 else 0 := by
  have hk_lt : τ (d - r) < τ (N + 1) := by
    rw [hτ.1.2.2.2.1 (d - r) (Nat.sub_le d r), hτ.1.2.2.2.2 (N + 1) le_rfl (by omega)]
    exact hτ.2.1
  rw [← hτ.1.2.2.2.2 (N + 1) le_rfl (by omega)]
  exact BSpline.clampedBasis_right hk_lt j

/-- Left-endpoint matrix boundary form equals `vcp τ d N P r r` (and `bsplineDerivCurve` at
`τ 0`). -/
theorem left_endpoint_BMat_sum_eq_vcp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ : ℕ → ℝ} {d N r : ℕ} (hτ : IsClampedUniform τ d N) (hr : r ≤ d) (P : ℕ → E) :
    ∑ j : Fin (N + r + 1), BSpline.basis τ (d - r) j.1 (τ 0) •
        (∑ i : Fin (N + 1), BMat τ d N r i j • P i.1) =
      vcp τ d N P r r := by
  have hdN : d ≤ N := hτ.1.2.1
  have hrew : ∑ j : Fin (N + r + 1), BSpline.basis τ (d - r) j.1 (τ 0) •
      (∑ i : Fin (N + 1), BMat τ d N r i j • P i.1) =
      bsplineDerivCurve τ d N P r (τ 0) := by
    rw [bsplineDerivCurve_def, ← Fin.sum_univ_eq_sum_range
      (fun j ↦ BSpline.basis τ (d - r) j (τ 0) • vcp τ d N P r j) (N + r + 1)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [vcp_eq_sum_BMat τ d N P hr (hr.trans hdN) j]
  rw [hrew, bsplineDerivCurve_left_endpoint hτ hr P]

/-- Clamped right-endpoint matrix boundary form equals `vcp τ d N P r N`. -/
theorem clamped_right_endpoint_eq_vcp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ : ℕ → ℝ} {d N r : ℕ} (hτ : IsClampedUniform τ d N) (hr : r ≤ d) (P : ℕ → E) :
    ∑ j : Fin (N + r + 1), BSpline.clampedBasis τ (d - r) N j.1 (τ (N + d + 1)) •
        (∑ i : Fin (N + 1), BMat τ d N r i j • P i.1) =
      vcp τ d N P r N := by
  have hdN : d ≤ N := hτ.1.2.1
  simp_rw [clampedBasis_right_endpoint hτ hr]
  rw [Finset.sum_eq_single (⟨N, by omega⟩ : Fin (N + r + 1))]
  · simp only [↓reduceIte, one_smul]
    exact (vcp_eq_sum_BMat τ d N P hr (hr.trans hdN) ⟨N, by omega⟩).symm
  · intro j _ hj
    have hne : j.1 ≠ N := fun h ↦ hj (Fin.ext h)
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- Left-hand limit of `bsplineDerivCurve τ d N P r t` as `t → τ_v⁻` equals `vcp τ d N P r N`
(and hence `bsplineCurve τ d N P t → P N` as `t → τ_v⁻`). -/
theorem tendsto_bsplineDerivCurve_right_endpoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {τ : ℕ → ℝ} {d N r : ℕ} (hτ : IsClampedUniform τ d N)
    (hr : r ≤ d) (P : ℕ → E) :
    Filter.Tendsto (bsplineDerivCurve τ d N P r)
      (nhdsWithin (τ (N + d + 1)) (Set.Iio (τ (N + d + 1)))) (nhds (vcp τ d N P r N)) := by
  have hdN : d ≤ N := hτ.1.2.1
  have hk_mono := hτ.1.2.2.1
  have hstrict := strictMonoOn_of_isClampedUniform hτ
  have hlt_N : τ N < τ (N + 1) :=
    hstrict ⟨hdN, by omega⟩ ⟨by omega, le_rfl⟩ (Nat.lt_succ_self N)
  have hN1_eq : τ (N + 1) = τ (N + d + 1) := hτ.1.2.2.2.2 (N + 1) le_rfl (by omega)
  have hlt_b : τ N < τ (N + d + 1) := hN1_eq ▸ hlt_N
  have h_pow : ∀ t ∈ Set.Ioo (τ N) (τ (N + d + 1)),
      BSpline.basis τ (d - r) N t = ((t - τ N) / (τ (N + d + 1) - τ N)) ^ (d - r) := by
    intro t ht
    rw [← hN1_eq]
    refine BSpline.basis_last_eq_pow_on_Ico hk_mono hlt_N (fun j hj1 hj2 ↦ ?_)
      ⟨ht.1.le, hN1_eq ▸ ht.2⟩
    rw [hτ.1.2.2.2.2 j hj1 (by omega), hN1_eq]
  have htend_N : Filter.Tendsto (BSpline.basis τ (d - r) N)
      (nhdsWithin (τ (N + d + 1)) (Set.Iio (τ (N + d + 1)))) (nhds 1) := by
    have hlim : Filter.Tendsto (fun t : ℝ ↦ ((t - τ N) / (τ (N + d + 1) - τ N)) ^ (d - r))
        (nhdsWithin (τ (N + d + 1)) (Set.Iio (τ (N + d + 1)))) (nhds 1) := by
      rw [← show ((τ (N + d + 1) - τ N) / (τ (N + d + 1) - τ N)) ^ (d - r) = 1 by
        rw [div_self (sub_ne_zero.mpr hlt_b.ne'), one_pow]]
      exact (((continuous_id.sub continuous_const).div_const _).pow
        (d - r)).continuousWithinAt.tendsto
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hlt_b)] with t ht1 ht2
    exact (h_pow t ⟨ht2, ht1⟩).symm
  have htend_ne : ∀ j ∈ Finset.range (N + r + 1), j ≠ N →
      Filter.Tendsto (BSpline.basis τ (d - r) j)
        (nhdsWithin (τ (N + d + 1)) (Set.Iio (τ (N + d + 1)))) (nhds 0) := by
    intro j _ hne
    have h1 : Filter.Tendsto (fun t : ℝ ↦ (1 : ℝ) - BSpline.basis τ (d - r) N t)
        (nhdsWithin (τ (N + d + 1)) (Set.Iio (τ (N + d + 1)))) (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend_N
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Filter.Eventually.of_forall fun t ↦ BSpline.basis_nonneg hk_mono (d - r) j t) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hlt_b)] with t ht1 ht2
    have hsum := BSpline.sum_basis_eq_one hk_mono (by omega : d - r ≤ N)
      ⟨(hk_mono (by omega : d - r ≤ N)).trans ht2.le, hN1_eq.symm ▸ ht1⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_self N))] at hsum
    by_cases hjN : j ≤ N
    · have hle := Finset.single_le_sum (f := fun k ↦ BSpline.basis τ (d - r) k t)
        (fun k _ ↦ BSpline.basis_nonneg hk_mono (d - r) k t)
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hjN)⟩)
      linarith
    · have h0 : BSpline.basis τ (d - r) j t = 0 :=
        BSpline.basis_eq_zero_of_lt hk_mono (ht1.trans_le
          (by
            rw [← hτ.1.2.2.2.2 (N + 1) le_rfl (by omega)]
            exact hk_mono (by omega : N + 1 ≤ j)))
      have hle1 := BSpline.basis_le_one hk_mono (d - r) N t
      linarith
  have hsum_tend : Filter.Tendsto
      (fun t ↦ ∑ j ∈ Finset.range (N + r + 1),
        BSpline.basis τ (d - r) j t • vcp τ d N P r j)
      (nhdsWithin (τ (N + d + 1)) (Set.Iio (τ (N + d + 1))))
      (nhds (∑ j ∈ Finset.range (N + r + 1),
        (if j = N then (1 : ℝ) else 0) • vcp τ d N P r j)) := by
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    by_cases hjn : j = N
    · rw [hjn]
      simpa using htend_N.smul (tendsto_const_nhds (x := vcp τ d N P r N))
    · simpa [hjn] using (htend_ne j hj hjn).smul (tendsto_const_nhds (x := vcp τ d N P r j))
  rw [Finset.sum_eq_single N (fun j _ hjn ↦ by simp [hjn])
    (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)] at hsum_tend
  change Filter.Tendsto
    (fun t ↦ ∑ j ∈ Finset.range (N + r + 1),
      BSpline.basis τ (d - r) j t • vcp τ d N P r j)
    (nhdsWithin (τ (N + d + 1)) (Set.Iio (τ (N + d + 1)))) (nhds (vcp τ d N P r N))
  simpa using hsum_tend

end Papers.arxiv_2111_00951
