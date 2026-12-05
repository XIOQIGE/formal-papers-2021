module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mansour Toufik, Reza Rastegar, Armend
   Shabani, "On column-convex and convex Carlitz polyominoes", arXiv:2102.00445,
   https://arxiv.org/abs/2102.00445. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.RingTheory.PowerSeries.Expand
public import Papers.arxiv_2102_00445.Sec3TopBotKernel

/-!
# Section 3: Full Convex Kernel Equation and Repaired Theorem 3.2

Formalization of `\eqref{res2}`, the $x = w^2$ quadratic kernel roots $u_\pm$, and repaired
Theorem 3.2 (`\label{thMG1}`, `main.tex` lines 591–630) under standard Lean axioms, together with
formal counterexamples to the typographical misprints in `main.tex` lines 595 and 627.
-/

public section

namespace Papers.arxiv_2102_00445

open Combinatorics.Grid
open scoped PowerSeries Papers.arxiv_2102_00445

/-! ### 1. Full Convex Kernel Equation `\eqref{res2}` -/

/-- Cleared convex kernel polynomial $(1 - p q x)(1 - u)^2 + (p + q) x (1 - u) - x$ of
`\eqref{res2}` (`main.tex` lines 601, 608). -/
noncomputable def sec3FullKernelCleared (u : BivSeries) : BivSeries :=
  (1 - pSer * qSer * xSer) * (1 - u) ^ 2 + (pSer + qSer) * xSer * (1 - u) - xSer

lemma sec3FullKernelCleared_def (u : BivSeries) :
    sec3FullKernelCleared u =
      (1 - pSer * qSer * xSer) * (1 - u) ^ 2 + (pSer + qSer) * xSer * (1 - u) - xSer := by
  unfold sec3FullKernelCleared; rfl

private lemma evalU_of_G_full_rec {x₀ : BivSeries} {H_bt H_t H_b H : ℕ → BivSeries}
    (hbt : Sec3IsYGraded H_bt) (ht : Sec3IsYGraded H_t) (hb : Sec3IsYGraded H_b)
    (hg : Sec3IsYGraded H)
    (hrec : ∀ {a : ℕ}, 1 ≤ a → H a = x₀ * ySer ^ a +
      ∑ s ∈ Finset.Icc 1 (a - 1),
        ((a - 1 - s : ℕ) : BivSeries) * x₀ * ySer ^ (a - s) * H_bt s +
      pSer * ∑ s ∈ Finset.Icc 1 (a - 1), x₀ * ySer ^ (a - s) * H_t s +
      qSer * ∑ s ∈ Finset.Icc 1 (a - 1), x₀ * ySer ^ (a - s) * H_b s +
      pSer * qSer * x₀ * H a +
      ∑ s ∈ Finset.Icc 2 a, x₀ * (∑ j ∈ Finset.Icc (a + 1 - s) (a - 1), ySer ^ j) * H_t s +
      ∑ s ∈ Finset.Icc 2 a, x₀ * (∑ j ∈ Finset.Icc (a + 1 - s) (a - 1), ySer ^ j) * H_b s +
      x₀ * (∑ j ∈ Finset.Icc 1 (a - 1), ySer ^ j) * sumFrom H_t (a + 1) +
      x₀ * (∑ j ∈ Finset.Icc 1 (a - 1), ySer ^ j) * sumFrom H_b (a + 1) +
      (pSer + qSer) * x₀ * sumFrom H (a + 1) +
      x₀ * sumFrom (fun s ↦ ((s - 1 - a : ℕ) : BivSeries) * H s) (a + 1))
    (u : BivSeries) :
    ((1 - pSer * qSer * x₀) * (1 - u) ^ 2 + (pSer + qSer) * x₀ * (1 - u) - x₀) *
        (1 - ySer * u) ^ 2 * evalU H u =
      x₀ * ySer * (1 - u) ^ 2 * (1 - ySer * u) +
        x₀ * ySer ^ 2 * u ^ 2 * (1 - u) ^ 2 * evalU H_bt u +
        x₀ * ySer * u * (1 - u) ^ 2 * (1 - ySer * u) * (pSer * evalU H_t u + qSer * evalU H_b u) +
        x₀ * ySer * u * (1 - u) * (1 - ySer * u) *
          (evalU H_t 1 + evalU H_b 1 - evalU H_t u - evalU H_b u) +
        ((pSer + qSer) * x₀ * (1 - u) - x₀) * (1 - ySer * u) ^ 2 * evalU H 1 +
        x₀ * (1 - u) * (1 - ySer * u) ^ 2 * derivUAtOne H := by
  have hsum : ∀ a, 1 ≤ a → H a = x₀ * ySer ^ a +
      x₀ * ∑ s ∈ Finset.Icc 1 (a - 1), (((a - s - 1 : ℕ) : BivSeries) * ySer ^ (a - s)) *
        H_bt s +
      (pSer * x₀) * ∑ s ∈ Finset.Icc 1 (a - 1), ySer ^ (a - s) * H_t s +
      (qSer * x₀) * ∑ s ∈ Finset.Icc 1 (a - 1), ySer ^ (a - s) * H_b s +
      pSer * qSer * x₀ * H a + x₀ * sec3YGeomBridge H_t a + x₀ * sec3YGeomBridge H_b a +
      ((pSer + qSer) * x₀) * sumFrom H (a + 1) +
      x₀ * sumFrom (fun s ↦ ((s - 1 - a : ℕ) : BivSeries) * H s) (a + 1) := fun a ha ↦ by
    conv_lhs => rw [hrec ha, sec3_pull_lin_Icc, sec3_pull_ySer_Icc H_t, sec3_pull_ySer_Icc H_b,
      sec3_pull_yGeom_Icc H_t, sec3_pull_yGeom_Icc H_b]
    rw [sec3YGeomBridge_def, sec3YGeomBridge_def]; ring
  have h1 := sec3_evalU_congr_pos hsum u
  simp only [sec3_evalU_add] at h1
  rw [sec3_evalU_const_mul sec3IsYGraded_ySer_pow x₀ u,
    sec3_evalU_const_mul (sec3IsYGraded_cauchy sec3IsYGraded_lin_ySer_pow hbt) x₀ u,
    sec3_evalU_cauchy_Icc sec3IsYGraded_lin_ySer_pow hbt u,
    sec3_evalU_const_mul (sec3IsYGraded_cauchy sec3IsYGraded_ySer_pow ht) (pSer * x₀) u,
    sec3_evalU_cauchy_Icc sec3IsYGraded_ySer_pow ht u,
    sec3_evalU_const_mul (sec3IsYGraded_cauchy sec3IsYGraded_ySer_pow hb) (qSer * x₀) u,
    sec3_evalU_cauchy_Icc sec3IsYGraded_ySer_pow hb u,
    sec3_evalU_const_mul hg (pSer * qSer * x₀) u,
    sec3_evalU_const_mul (sec3IsYGraded_yGeomBridge ht) x₀ u,
    sec3_evalU_const_mul (sec3IsYGraded_yGeomBridge hb) x₀ u,
    sec3_evalU_const_mul (sec3IsYGraded_sumFrom_succ hg) ((pSer + qSer) * x₀) u,
    sec3_evalU_const_mul (sec3IsYGraded_sumFrom_lin hg) x₀ u] at h1
  linear_combination (1 - u) ^ 2 * (1 - ySer * u) ^ 2 * h1 +
    (x₀ * (1 - u) ^ 2 * (1 - ySer * u) +
        x₀ * u * (1 - u) ^ 2 * (1 - ySer * u) * (pSer * evalU H_t u + qSer * evalU H_b u)) *
      sec3_evalU_ySer_pow u + (x₀ * u * (1 - u) ^ 2 * evalU H_bt u) * sec3_evalU_lin_ySer_pow u +
    (x₀ * (1 - u) * (1 - ySer * u)) * sec3_evalU_yGeomBridge ht u +
    (x₀ * (1 - u) * (1 - ySer * u)) * sec3_evalU_yGeomBridge hb u +
    ((pSer + qSer) * x₀ * (1 - u) * (1 - ySer * u) ^ 2) * sec3_evalU_sumFrom_succ hg u +
    (x₀ * (1 - ySer * u) ^ 2) * sec3_evalU_sumFrom_lin hg u

/-- Cleared functional equation `\eqref{res2}` (`main.tex` lines 600–605) for $G(u; x, y, p, q)$
over $\mathcal{CP}$. -/
theorem G_evalU_kernel_eq (u : BivSeries) :
    sec3FullKernelCleared u * (1 - ySer * u) ^ 2 * evalU G_a u =
      xSer * ySer * (1 - u) ^ 2 * (1 - ySer * u) +
        xSer * ySer ^ 2 * u ^ 2 * (1 - u) ^ 2 * evalU G_bt_a u +
        xSer * ySer * u * (1 - u) ^ 2 * (1 - ySer * u) *
          (pSer * evalU G_t_a u + qSer * evalU G_b_a u) +
        xSer * ySer * u * (1 - u) * (1 - ySer * u) *
          (G_t_series + G_b_series - evalU G_t_a u - evalU G_b_a u) +
        ((pSer + qSer) * xSer * (1 - u) - xSer) * (1 - ySer * u) ^ 2 * G_series +
        xSer * (1 - u) * (1 - ySer * u) ^ 2 * derivUAtOne G_a := by
  rw [sec3FullKernelCleared_def, ← evalU_G_t_a_one, ← evalU_G_b_a_one, ← evalU_G_a_one]
  exact evalU_of_G_full_rec sec3IsYGraded_G_bt_a sec3IsYGraded_G_t_a sec3IsYGraded_G_b_a
    sec3IsYGraded_G_a G_a_rec u

/-! ### 2. $x = w^2$ Substitution, Kernel Roots $u_\pm$, and Theorem 3.2 -/

/-- Substitution homomorphism $x \mapsto w^2$ (`PowerSeries.expand 2`) on the outer variable of
`BivSeries`, adjoining $\sqrt{x} = w$ (`xSer`). -/
noncomputable def expandX2 : BivSeries →+* BivSeries where
  toFun := PowerSeries.expand 2 (by norm_num : (2 : ℕ) ≠ 0)
  map_one' := map_one _
  map_mul' := map_mul _
  map_zero' := map_zero _
  map_add' := map_add _

lemma expandX2_def (S : BivSeries) :
    expandX2 S = PowerSeries.expand 2 (by norm_num : (2 : ℕ) ≠ 0) S := by unfold expandX2; rfl

lemma expandX2_injective : Function.Injective expandX2 := fun _ _ h ↦ by
  rw [expandX2_def, expandX2_def] at h; exact PowerSeries.expand_injective 2 (by norm_num) h

@[simp] lemma expandX2_xSer : expandX2 xSer = xSer ^ 2 := by
  rw [expandX2_def, xSer_def, PowerSeries.expand_X]
@[simp] lemma expandX2_ySer : expandX2 ySer = ySer := by
  rw [expandX2_def, ySer_def, PowerSeries.expand_C]
@[simp] lemma expandX2_pSer : expandX2 pSer = pSer := by
  rw [expandX2_def, pSer_def, PowerSeries.expand_C]
@[simp] lemma expandX2_qSer : expandX2 qSer = qSer := by
  rw [expandX2_def, qSer_def, PowerSeries.expand_C]

lemma bivCoeff_expandX2_mul (m k : ℕ) (S : BivSeries) :
    bivCoeff (2 * m) k (expandX2 S) = bivCoeff m k S := by
  rw [expandX2_def, bivCoeff_def, PowerSeries.coeff_expand_mul, ← bivCoeff_def]

lemma bivCoeff_expandX2_odd (m k : ℕ) (S : BivSeries) :
    bivCoeff (2 * m + 1) k (expandX2 S) = 0 := by
  rw [expandX2_def, bivCoeff_def, PowerSeries.coeff_expand,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), map_zero]

private lemma isYGraded_expandX2 {H : ℕ → BivSeries} (hH : Sec3IsYGraded H) :
    Sec3IsYGraded (fun a ↦ expandX2 (H a)) := fun a m j hja ↦ by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · rw [bivCoeff_expandX2_mul]; exact hH a r j hja
  · exact bivCoeff_expandX2_odd r j (H a)

private lemma expandX2_evalU {H : ℕ → BivSeries} (hH : Sec3IsYGraded H) (u : BivSeries) :
    expandX2 (evalU H u) = evalU (fun a ↦ expandX2 (H a)) (expandX2 u) := bivSeries_ext fun m k ↦ by
  have hR := sec3_bivCoeff_mul_evalU_eq_sum_Icc (isYGraded_expandX2 hH) 1 (expandX2 u) m k k le_rfl
  simp only [one_mul] at hR; rw [hR]
  rw [show (∑ a ∈ Finset.Icc 1 k, expandX2 (H a) * (expandX2 u) ^ (a - 1)) =
      expandX2 (∑ a ∈ Finset.Icc 1 k, H a * u ^ (a - 1)) by
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, map_pow]]
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · rw [bivCoeff_expandX2_mul, bivCoeff_expandX2_mul]
    simpa only [one_mul] using sec3_bivCoeff_mul_evalU_eq_sum_Icc hH 1 u r k k le_rfl
  · rw [bivCoeff_expandX2_odd, bivCoeff_expandX2_odd]

private lemma expandX2_sumFrom {H : ℕ → BivSeries} (hH : Sec3IsYGraded H) (a₀ : ℕ) :
    expandX2 (sumFrom H a₀) = sumFrom (fun s ↦ expandX2 (H s)) a₀ :=
  bivSeries_ext fun m k ↦ by
    have hR := bivCoeff_mul_sumFrom (isYGraded_expandX2 hH) 1 a₀ m k
    simp only [one_mul] at hR; rw [hR]
    rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
    · rw [bivCoeff_expandX2_mul]
      have hL := bivCoeff_mul_sumFrom hH 1 a₀ r k; simp only [one_mul] at hL; rw [hL]
      exact Finset.sum_congr rfl fun s _ ↦ (bivCoeff_expandX2_mul r k (H s)).symm
    · rw [bivCoeff_expandX2_odd]
      exact (Finset.sum_eq_zero fun s _ ↦ bivCoeff_expandX2_odd r k (H s)).symm

lemma expandX2_bivSwapPQ (S : BivSeries) :
    expandX2 (bivSwapPQ S) = bivSwapPQ (expandX2 S) := by
  rw [expandX2_def, expandX2_def, bivSwapPQ_def, PowerSeries.map_expand]

/-- Radical $\sqrt{1 + \frac{(p - q)^2}{4} w^2}$ in `BivSeries` (`w = xSer`, `x = w^2`). -/
noncomputable def sec3FullRad : BivSeries :=
  PowerSeries.posSqrt (1 + (algebraMap ℚ BivSeries (1 / 4)) * (pSer - qSer) ^ 2 * xSer ^ 2)

lemma sec3FullRad_def :
    sec3FullRad = PowerSeries.posSqrt
      (1 + (algebraMap ℚ BivSeries (1 / 4)) * (pSer - qSer) ^ 2 * xSer ^ 2) := by
  unfold sec3FullRad; rfl

lemma constantCoeff_sec3FullRad_arg :
    PowerSeries.constantCoeff
      (1 + (algebraMap ℚ BivSeries (1 / 4)) * (pSer - qSer) ^ 2 * xSer ^ 2) = 1 := by
  simp [xSer_def]

lemma sec3FullRad_sq :
    (2 * xSer * sec3FullRad) ^ 2 = (pSer - qSer) ^ 2 * xSer ^ 4 + 4 * xSer ^ 2 := by
  have h4 : (4 : BivSeries) * algebraMap ℚ BivSeries (1 / 4) = 1 := by
    rw [← map_ofNat (algebraMap ℚ BivSeries) 4, ← map_mul]; norm_num
  have hsq : sec3FullRad ^ 2 =
      1 + (algebraMap ℚ BivSeries (1 / 4)) * (pSer - qSer) ^ 2 * xSer ^ 2 := by
    rw [sec3FullRad_def]; exact PowerSeries.posSqrt_sq constantCoeff_sec3FullRad_arg
  linear_combination 4 * xSer ^ 2 * hsq + (pSer - qSer) ^ 2 * xSer ^ 4 * h4

private lemma isUnit_one_sub_pq_w2 : IsUnit (1 - pSer * qSer * xSer ^ 2) := by
  rw [sec3_isUnit_bivSeries_iff, sec3_bivCoeff_zero_zero]; simp [xSer_def]

private lemma isUnit_two_mul_one_sub_pq_w2 : IsUnit (2 * (1 - pSer * qSer * xSer ^ 2)) := by
  rw [sec3_isUnit_bivSeries_iff, sec3_bivCoeff_zero_zero]
  simp only [map_mul, map_sub, map_pow, map_one, map_ofNat, xSer_def, PowerSeries.constantCoeff_X,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, mul_one]
  exact sec3_isUnit_natCast_coeffPQ (by norm_num : ((2 : ℕ) : ℚ) ≠ 0)

private lemma isUnit_natCast_bivSeries {n : ℕ} (hn : (n : ℚ) ≠ 0) : IsUnit (n : BivSeries) := by
  rw [sec3_isUnit_bivSeries_iff, sec3_bivCoeff_zero_zero, map_natCast, map_natCast]
  exact sec3_isUnit_natCast_coeffPQ hn

/-- Positive-branch kernel root $u_+ \in \mathrm{BivSeries}$ (`x = w^2`, `main.tex` line 612). -/
noncomputable def sec3RootPlus : BivSeries :=
  1 + ((pSer + qSer) * xSer ^ 2 + 2 * xSer * sec3FullRad) *
    Ring.inverse (2 * (1 - pSer * qSer * xSer ^ 2))

lemma sec3RootPlus_def :
    sec3RootPlus = 1 + ((pSer + qSer) * xSer ^ 2 + 2 * xSer * sec3FullRad) *
      Ring.inverse (2 * (1 - pSer * qSer * xSer ^ 2)) := by
  unfold sec3RootPlus; rfl

/-- Negative-branch kernel root $u_- \in \mathrm{BivSeries}$ (`x = w^2`, `main.tex` line 612). -/
noncomputable def sec3RootMinus : BivSeries :=
  1 + ((pSer + qSer) * xSer ^ 2 - 2 * xSer * sec3FullRad) *
    Ring.inverse (2 * (1 - pSer * qSer * xSer ^ 2))

lemma sec3RootMinus_def :
    sec3RootMinus = 1 + ((pSer + qSer) * xSer ^ 2 - 2 * xSer * sec3FullRad) *
      Ring.inverse (2 * (1 - pSer * qSer * xSer ^ 2)) := by
  unfold sec3RootMinus; rfl

private lemma bivSwapPQ_inv_two_one_sub_pq_w2 :
    bivSwapPQ (Ring.inverse (2 * (1 - pSer * qSer * xSer ^ 2))) =
      Ring.inverse (2 * (1 - pSer * qSer * xSer ^ 2)) := by
  have hmul := congrArg bivSwapPQ (Ring.mul_inverse_cancel _ isUnit_two_mul_one_sub_pq_w2)
  rw [map_mul, map_one, map_mul, map_ofNat, map_sub, map_one, map_mul, map_mul, bivSwapPQ_pSer,
    bivSwapPQ_qSer, map_pow, bivSwapPQ_xSer, mul_comm qSer pSer] at hmul
  linear_combination Ring.inverse (2 * (1 - pSer * qSer * xSer ^ 2)) * hmul -
    bivSwapPQ (Ring.inverse (2 * (1 - pSer * qSer * xSer ^ 2))) *
      Ring.inverse_mul_cancel _ isUnit_two_mul_one_sub_pq_w2

@[simp] lemma bivSwapPQ_sec3RootPlus : bivSwapPQ sec3RootPlus = sec3RootPlus := by
  have hrad : bivSwapPQ sec3FullRad = sec3FullRad := by
    have hsq : (bivSwapPQ sec3FullRad - sec3FullRad) *
        (bivSwapPQ sec3FullRad + sec3FullRad) = 0 := by
      have hs1 : sec3FullRad ^ 2 =
          1 + (algebraMap ℚ BivSeries (1 / 4)) * (pSer - qSer) ^ 2 * xSer ^ 2 := by
        rw [sec3FullRad_def]; exact PowerSeries.posSqrt_sq constantCoeff_sec3FullRad_arg
      have hq : bivSwapPQ (algebraMap ℚ BivSeries (1 / 4)) = algebraMap ℚ BivSeries (1 / 4) := by
        rw [Algebra.algebraMap_eq_smul_one]; ext m k; simp [Algebra.smul_def, bivSwapPQ_def]
      have hs2 := congrArg bivSwapPQ hs1
      rw [map_pow, map_add, map_one, map_mul, map_mul, hq, map_pow, map_sub, bivSwapPQ_pSer,
        bivSwapPQ_qSer, map_pow, bivSwapPQ_xSer] at hs2
      linear_combination hs2 - hs1
    rcases mul_eq_zero.mp hsq with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso; have hc := congrArg (bivCoeff 0 0) h2
      rw [bivCoeff_add, bivCoeff_bivSwapPQ, sec3_bivCoeff_zero_zero, sec3FullRad_def,
        PowerSeries.constantCoeff_posSqrt] at hc; simp at hc
  rw [sec3RootPlus_def, map_add, map_one, map_mul, map_add, map_mul, map_add, bivSwapPQ_pSer,
    bivSwapPQ_qSer, map_pow, bivSwapPQ_xSer, map_mul, map_mul, map_ofNat, bivSwapPQ_xSer, hrad,
    bivSwapPQ_inv_two_one_sub_pq_w2]
  ring

@[simp] lemma bivSwapPQ_sec3RootMinus : bivSwapPQ sec3RootMinus = sec3RootMinus := by
  have hsum : sec3RootPlus + sec3RootMinus =
      2 + 2 * (pSer + qSer) * xSer ^ 2 * Ring.inverse (2 * (1 - pSer * qSer * xSer ^ 2)) := by
    rw [sec3RootPlus_def, sec3RootMinus_def]; ring
  have hs := congrArg bivSwapPQ hsum
  rw [map_add, bivSwapPQ_sec3RootPlus, map_add, map_ofNat, map_mul, map_mul, map_mul, map_ofNat,
    map_add, bivSwapPQ_pSer, bivSwapPQ_qSer, map_pow, bivSwapPQ_xSer,
    bivSwapPQ_inv_two_one_sub_pq_w2] at hs
  linear_combination hs - hsum

/-- Difference formula $u_+ - u_- = 2 w \sqrt{1 + \frac{(p - q)^2}{4} w^2} (1 - p q w^2)^{-1}$. -/
theorem sec3RootPlus_sub_sec3RootMinus :
    sec3RootPlus - sec3RootMinus =
      2 * xSer * sec3FullRad * Ring.inverse (1 - pSer * qSer * xSer ^ 2) := by
  rw [sec3RootPlus_def, sec3RootMinus_def]
  linear_combination
    (2 * xSer * sec3FullRad * Ring.inverse (1 - pSer * qSer * xSer ^ 2)) *
        Ring.mul_inverse_cancel _ isUnit_two_mul_one_sub_pq_w2 -
      (4 * xSer * sec3FullRad * Ring.inverse (2 * (1 - pSer * qSer * xSer ^ 2))) *
        Ring.inverse_mul_cancel _ isUnit_one_sub_pq_w2

theorem sec3RootPlus_sub_sec3RootMinus_ne_zero : sec3RootPlus - sec3RootMinus ≠ 0 := by
  rw [sec3RootPlus_sub_sec3RootMinus]; intro h
  have hmul : 2 * xSer * sec3FullRad = 0 := by
    linear_combination (1 - pSer * qSer * xSer ^ 2) * h -
      (2 * xSer * sec3FullRad) * Ring.inverse_mul_cancel _ isUnit_one_sub_pq_w2
  have hrad0 : PowerSeries.constantCoeff sec3FullRad = 1 := by
    rw [sec3FullRad_def, PowerSeries.constantCoeff_posSqrt]
  have hc : bivCoeff 1 0 (xSer * (2 * sec3FullRad)) = 0 := by
    rw [show xSer * (2 * sec3FullRad) = 2 * xSer * sec3FullRad by ring, hmul, bivCoeff_zero]
  rw [bivCoeff_def, xSer_def, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_ofNat, hrad0, mul_one] at hc
  have hc0 := congrArg (evalPQ 0 0) hc
  simp only [map_ofNat, map_zero, OfNat.ofNat_ne_zero] at hc0

lemma one_sub_sec3Roots_mul :
    2 * (1 - pSer * qSer * xSer ^ 2) * (1 - sec3RootPlus) =
      -((pSer + qSer) * xSer ^ 2 + 2 * xSer * sec3FullRad) ∧
      2 * (1 - pSer * qSer * xSer ^ 2) * (1 - sec3RootMinus) =
        -((pSer + qSer) * xSer ^ 2 - 2 * xSer * sec3FullRad) := by
  have hu2 := Ring.mul_inverse_cancel _ isUnit_two_mul_one_sub_pq_w2
  rw [sec3RootPlus_def, sec3RootMinus_def]
  exact ⟨by linear_combination -((pSer + qSer) * xSer ^ 2 + 2 * xSer * sec3FullRad) * hu2,
    by linear_combination -((pSer + qSer) * xSer ^ 2 - 2 * xSer * sec3FullRad) * hu2⟩

/-- Both $u_+$ and $u_-$ annihilate the $x = w^2$-substituted convex kernel (`main.tex`
lines 608–613). -/
theorem sec3FullKernel_roots :
    ((1 - pSer * qSer * xSer ^ 2) * (1 - sec3RootPlus) ^ 2 +
        (pSer + qSer) * xSer ^ 2 * (1 - sec3RootPlus) - xSer ^ 2 = 0) ∧
      ((1 - pSer * qSer * xSer ^ 2) * (1 - sec3RootMinus) ^ 2 +
        (pSer + qSer) * xSer ^ 2 * (1 - sec3RootMinus) - xSer ^ 2 = 0) := by
  have h4ne : (4 * (1 - pSer * qSer * xSer ^ 2) : BivSeries) ≠ 0 :=
    mul_ne_zero (isUnit_natCast_bivSeries (by norm_num : ((4 : ℕ) : ℚ) ≠ 0)).ne_zero
      isUnit_one_sub_pq_w2.ne_zero
  obtain ⟨hp, hm⟩ := one_sub_sec3Roots_mul
  refine ⟨mul_left_cancel₀ h4ne ?_, mul_left_cancel₀ h4ne ?_⟩
  · rw [mul_zero]
    linear_combination (2 * (1 - pSer * qSer * xSer ^ 2) * (1 - sec3RootPlus) +
      (pSer + qSer) * xSer ^ 2 - 2 * xSer * sec3FullRad) * hp + sec3FullRad_sq
  · rw [mul_zero]
    linear_combination (2 * (1 - pSer * qSer * xSer ^ 2) * (1 - sec3RootMinus) +
      (pSer + qSer) * xSer ^ 2 + 2 * xSer * sec3FullRad) * hm + sec3FullRad_sq

lemma expandX2_G_bt_evalU_at (u : BivSeries) :
    ((1 - pSer * qSer * xSer ^ 2) * (1 - ySer * u) ^ 2 -
        xSer ^ 2 * ySer * u * (-ySer * u * (pSer + qSer - 1) + pSer + qSer)) *
      evalU (fun a ↦ expandX2 (G_bt_a a)) u = xSer ^ 2 * ySer * (1 - ySer * u) :=
  sec3_evalU_of_G_bt_rec (isYGraded_expandX2 sec3IsYGraded_G_bt_a) (fun {a} ha ↦ by
    have hm := congrArg expandX2 (G_bt_a_rec ha)
    simp only [map_add, map_mul, map_pow, map_natCast, map_sum, expandX2_xSer, expandX2_ySer,
      expandX2_pSer, expandX2_qSer] at hm; exact hm) u

lemma expandX2_G_t_evalU_at (u : BivSeries) :
    ((1 - pSer * qSer * xSer ^ 2) * (1 - u) * (1 - ySer * u) + qSer * xSer ^ 2 * (1 - ySer * u) -
        pSer * xSer ^ 2 * ySer * u * (1 - u) + xSer ^ 2 * ySer * u) *
      (1 - ySer * u) * evalU (fun a ↦ expandX2 (G_t_a a)) u =
    xSer ^ 2 * ySer * (1 - u) * (1 - ySer * u) +
      (xSer ^ 2 * ySer ^ 2 * u ^ 2 + qSer * xSer ^ 2 * ySer * u * (1 - ySer * u)) * (1 - u) *
        evalU (fun a ↦ expandX2 (G_bt_a a)) u +
      (xSer ^ 2 * ySer * u + qSer * xSer ^ 2 * (1 - ySer * u)) * (1 - ySer * u) *
        expandX2 G_t_series := by
  rw [show expandX2 G_t_series = evalU (fun a ↦ expandX2 (G_t_a a)) 1 by
    rw [← evalU_G_t_a_one, expandX2_evalU sec3IsYGraded_G_t_a, map_one]]
  refine sec3_evalU_of_G_t_rec (isYGraded_expandX2 sec3IsYGraded_G_bt_a)
    (isYGraded_expandX2 sec3IsYGraded_G_t_a) (fun {a} ha ↦ ?_) u
  have hm := congrArg expandX2 (G_t_a_rec ha)
  simp only [map_add, map_mul, map_pow, map_natCast, map_sum, expandX2_xSer, expandX2_ySer,
    expandX2_pSer, expandX2_qSer, expandX2_sumFrom sec3IsYGraded_G_t_a] at hm; exact hm

private lemma expandX2_G_evalU_at (u : BivSeries) :
    ((1 - pSer * qSer * xSer ^ 2) * (1 - u) ^ 2 +
        (pSer + qSer) * xSer ^ 2 * (1 - u) - xSer ^ 2) *
      (1 - ySer * u) ^ 2 * evalU (fun a ↦ expandX2 (G_a a)) u =
    xSer ^ 2 * ySer * (1 - u) ^ 2 * (1 - ySer * u) +
      xSer ^ 2 * ySer ^ 2 * u ^ 2 * (1 - u) ^ 2 * evalU (fun a ↦ expandX2 (G_bt_a a)) u +
      xSer ^ 2 * ySer * u * (1 - u) ^ 2 * (1 - ySer * u) *
        (pSer * evalU (fun a ↦ expandX2 (G_t_a a)) u +
          qSer * evalU (fun a ↦ expandX2 (G_b_a a)) u) +
      xSer ^ 2 * ySer * u * (1 - u) * (1 - ySer * u) *
        (expandX2 G_t_series + expandX2 G_b_series -
          evalU (fun a ↦ expandX2 (G_t_a a)) u - evalU (fun a ↦ expandX2 (G_b_a a)) u) +
      ((pSer + qSer) * xSer ^ 2 * (1 - u) - xSer ^ 2) * (1 - ySer * u) ^ 2 * expandX2 G_series +
      xSer ^ 2 * (1 - u) * (1 - ySer * u) ^ 2 * expandX2 (derivUAtOne G_a) := by
  rw [show expandX2 G_t_series = evalU (fun a ↦ expandX2 (G_t_a a)) 1 by
      rw [← evalU_G_t_a_one, expandX2_evalU sec3IsYGraded_G_t_a, map_one],
    show expandX2 G_b_series = evalU (fun a ↦ expandX2 (G_b_a a)) 1 by
      rw [← evalU_G_b_a_one, expandX2_evalU sec3IsYGraded_G_b_a, map_one],
    show expandX2 G_series = evalU (fun a ↦ expandX2 (G_a a)) 1 by
      rw [← evalU_G_a_one, expandX2_evalU sec3IsYGraded_G_a, map_one],
    show expandX2 (derivUAtOne G_a) = derivUAtOne (fun a ↦ expandX2 (G_a a)) by
      rw [derivUAtOne_def, derivUAtOne_def,
        expandX2_sumFrom (fun _ _ _ hjs ↦ bivCoeff_mul_eq_zero_of_gt sec3IsYGraded_G_a _ hjs)]
      congr 1; ext s; rw [map_mul, map_natCast]]
  refine evalU_of_G_full_rec (isYGraded_expandX2 sec3IsYGraded_G_bt_a)
    (isYGraded_expandX2 sec3IsYGraded_G_t_a) (isYGraded_expandX2 sec3IsYGraded_G_b_a)
    (isYGraded_expandX2 sec3IsYGraded_G_a) (fun {a} ha ↦ ?_) u
  have hm := congrArg expandX2 (G_a_rec ha)
  have hlin := expandX2_sumFrom (H := fun s ↦ ((s - 1 - a : ℕ) : BivSeries) * G_a s)
    (fun _ _ _ hjs ↦ bivCoeff_mul_eq_zero_of_gt sec3IsYGraded_G_a _ hjs) (a + 1)
  simp only [map_mul, map_natCast] at hlin
  simp only [map_add, map_mul, map_pow, map_natCast, map_sum, expandX2_xSer, expandX2_ySer,
    expandX2_pSer, expandX2_qSer, expandX2_sumFrom sec3IsYGraded_G_t_a,
    expandX2_sumFrom sec3IsYGraded_G_b_a, expandX2_sumFrom sec3IsYGraded_G_a] at hm
  rwa [hlin] at hm

private lemma evalU_expandX2_G_b_eq_swap (u : BivSeries) (hu : bivSwapPQ u = u) :
    evalU (fun a ↦ expandX2 (G_b_a a)) u = bivSwapPQ (evalU (fun a ↦ expandX2 (G_t_a a)) u) :=
  bivSeries_ext fun m k ↦ by
    rw [bivCoeff_bivSwapPQ, evalU_def, evalU_def, bivCoeff_mk, bivCoeff_mk, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show expandX2 (G_b_a a) * u ^ (a - 1) = bivSwapPQ (expandX2 (G_t_a a) * u ^ (a - 1)) by
        rw [map_mul, map_pow, hu, ← expandX2_bivSwapPQ, G_b_a_eq_swap_pq, bivSwapPQ_def],
      bivCoeff_bivSwapPQ]

private lemma thm3_2_elim_alg {R : Type*} [CommRing R]
    {y p q up um gbtp gbtm gtp gtm gbp gbm g1 gt1 gb1 d1 : R}
    (hp : y * (1 - up) ^ 2 * (1 - y * up) + y ^ 2 * up ^ 2 * (1 - up) ^ 2 * gbtp +
      y * up * (1 - up) ^ 2 * (1 - y * up) * (p * gtp + q * gbp) +
      y * up * (1 - up) * (1 - y * up) * (gt1 + gb1 - gtp - gbp) +
      ((p + q) * (1 - up) - 1) * (1 - y * up) ^ 2 * g1 + (1 - up) * (1 - y * up) ^ 2 * d1 = 0)
    (hm : y * (1 - um) ^ 2 * (1 - y * um) + y ^ 2 * um ^ 2 * (1 - um) ^ 2 * gbtm +
      y * um * (1 - um) ^ 2 * (1 - y * um) * (p * gtm + q * gbm) +
      y * um * (1 - um) * (1 - y * um) * (gt1 + gb1 - gtm - gbm) +
      ((p + q) * (1 - um) - 1) * (1 - y * um) ^ 2 * g1 + (1 - um) * (1 - y * um) ^ 2 * d1 = 0) :
    (up - um) * (1 - y * up) ^ 2 * (1 - y * um) ^ 2 * g1 =
      y * (y - 1) * (1 - up) * (1 - um) * (up - um) * (1 - y * up) * (1 - y * um) +
        y ^ 2 * (1 - up) * (1 - um) *
          (up ^ 2 * (1 - up) * (1 - y * um) ^ 2 * gbtp -
            um ^ 2 * (1 - um) * (1 - y * up) ^ 2 * gbtm) -
        y * up * (1 - up) * (1 - um) * (1 - y * up) * (1 - y * um) ^ 2 *
          ((1 - p * (1 - up)) * gtp + (1 - q * (1 - up)) * gbp) +
        y * um * (1 - up) * (1 - um) * (1 - y * up) ^ 2 * (1 - y * um) *
          ((1 - p * (1 - um)) * gtm + (1 - q * (1 - um)) * gbm) +
        y * (1 - up) * (1 - um) * (up - um) * (1 - y * up) * (1 - y * um) * (gt1 + gb1) := by
  let Up := (1 - up) * (1 - y * up) ^ 2
  let Um := (1 - um) * (1 - y * um) ^ 2
  let a0 := y * (1 - up) ^ 2 * (1 - y * up)
  let a1 := y ^ 2 * up ^ 2 * (1 - up) ^ 2 * gbtp
  let ap := y * up * (1 - up) ^ 2 * (1 - y * up)
  let ar := y * up * (1 - up) * (1 - y * up)
  let a4 := ((p + q) * (1 - up) - 1) * (1 - y * up) ^ 2 * g1
  let a5 := (1 - up) * (1 - y * up) ^ 2 * d1
  let b0 := y * (1 - um) ^ 2 * (1 - y * um)
  let b1 := y ^ 2 * um ^ 2 * (1 - um) ^ 2 * gbtm
  let bp := y * um * (1 - um) ^ 2 * (1 - y * um)
  let br := y * um * (1 - um) * (1 - y * um)
  let b4 := ((p + q) * (1 - um) - 1) * (1 - y * um) ^ 2 * g1
  let b5 := (1 - um) * (1 - y * um) ^ 2 * d1
  have hc : Um * (a0 + a1 + ap * (p * gtp + q * gbp) + ar * (gt1 + gb1 - gtp - gbp) +
        a4 + a5) -
      Up * (b0 + b1 + bp * (p * gtm + q * gbm) + br * (gt1 + gb1 - gtm - gbm) +
        b4 + b5) = 0 := by
    rw [hp, hm, mul_zero, mul_zero, sub_self]
  have hd1 : Um * a5 - Up * b5 = 0 := by dsimp only [Up, Um, a5, b5]; ring
  have h0 : Um * a0 - Up * b0 =
      y * (y - 1) * (1 - up) * (1 - um) * (up - um) * (1 - y * up) * (1 - y * um) := by
    dsimp only [Up, Um, a0, b0]; ring
  have hg1 : Um * a4 - Up * b4 = -((up - um) * (1 - y * up) ^ 2 * (1 - y * um) ^ 2 * g1) := by
    dsimp only [Up, Um, a4, b4]; ring
  have hgtp : Um * (ap * (p * gtp) - ar * gtp) =
      -(y * up * (1 - up) * (1 - um) * (1 - y * up) * (1 - y * um) ^ 2 *
        ((1 - p * (1 - up)) * gtp)) := by
    dsimp only [Um, ap, ar]; ring
  have hgbp : Um * (ap * (q * gbp) - ar * gbp) =
      -(y * up * (1 - up) * (1 - um) * (1 - y * up) * (1 - y * um) ^ 2 *
        ((1 - q * (1 - up)) * gbp)) := by
    dsimp only [Um, ap, ar]; ring
  have hgtm : -(Up * (bp * (p * gtm) - br * gtm)) =
      y * um * (1 - up) * (1 - um) * (1 - y * up) ^ 2 * (1 - y * um) *
        ((1 - p * (1 - um)) * gtm) := by
    dsimp only [Up, bp, br]; ring
  have hgbm : -(Up * (bp * (q * gbm) - br * gbm)) =
      y * um * (1 - up) * (1 - um) * (1 - y * up) ^ 2 * (1 - y * um) *
        ((1 - q * (1 - um)) * gbm) := by
    dsimp only [Up, bp, br]; ring
  have hgtb : Um * (ar * (gt1 + gb1)) - Up * (br * (gt1 + gb1)) =
      y * (1 - up) * (1 - um) * (up - um) * (1 - y * up) * (1 - y * um) * (gt1 + gb1) := by
    dsimp only [Up, Um, ar, br]; ring
  have hgbt : Um * a1 - Up * b1 =
      y ^ 2 * (1 - up) * (1 - um) *
        (up ^ 2 * (1 - up) * (1 - y * um) ^ 2 * gbtp -
          um ^ 2 * (1 - um) * (1 - y * up) ^ 2 * gbtm) := by
    dsimp only [Up, Um, a1, b1]; ring
  have hsplit : ∀ (U V x0 x1 xp xr x4 x5 y0 y1 yp yr y4 y5 : R),
      U * (x0 + x1 + xp * (p * gtp + q * gbp) + xr * (gt1 + gb1 - gtp - gbp) + x4 + x5) -
        V * (y0 + y1 + yp * (p * gtm + q * gbm) + yr * (gt1 + gb1 - gtm - gbm) + y4 + y5) =
      (U * x0 - V * y0) + (U * x1 - V * y1) +
        U * (xp * (p * gtp) - xr * gtp) + U * (xp * (q * gbp) - xr * gbp) +
        (-(V * (yp * (p * gtm) - yr * gtm))) + (-(V * (yp * (q * gbm) - yr * gbm))) +
        (U * (xr * (gt1 + gb1)) - V * (yr * (gt1 + gb1))) + (U * x4 - V * y4) +
        (U * x5 - V * y5) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by ring
  have hcomb := hsplit Um Up a0 a1 ap ar a4 a5 b0 b1 bp br b4 b5
  rw [hc, h0, hgbt, hgtp, hgbp, hgtm, hgbm, hgtb, hg1, hd1] at hcomb
  have hfin : ∀ (L T0 T1 Tp1 Tp2 Tm1 Tm2 Tb : R),
      0 = T0 + T1 + (-Tp1) + (-Tp2) + Tm1 + Tm2 + Tb + (-L) + 0 →
      L = T0 + T1 - (Tp1 + Tp2) + (Tm1 + Tm2) + Tb := fun _ _ _ _ _ _ _ _ h ↦ by
    linear_combination h
  have hres := hfin _ _ _ _ _ _ _ _ hcomb
  rw [← mul_add (y * up * (1 - up) * (1 - um) * (1 - y * up) * (1 - y * um) ^ 2),
    ← mul_add (y * um * (1 - up) * (1 - um) * (1 - y * up) ^ 2 * (1 - y * um))] at hres
  exact hres

/-- Repaired Theorem 3.2 (`\label{thMG1}`, `main.tex` lines 616–630): closed-form formula for
$G(1; x, y, p, q)$ (`expandX2 G_series` under $x = w^2$, where $w =$ `xSer`) in terms of the
kernel roots $u_+$ (`sec3RootPlus`) and $u_-$ (`sec3RootMinus`), repairing the typographical
misprint `G^b(1; x, y, q, p)` on `main.tex` line 627 to `G^b(1; x, y, p, q)`. -/
theorem thm3_2_G_series :
    (sec3RootPlus - sec3RootMinus) * (1 - ySer * sec3RootPlus) ^ 2 *
        (1 - ySer * sec3RootMinus) ^ 2 * expandX2 G_series =
      ySer * (ySer - 1) * (1 - sec3RootPlus) * (1 - sec3RootMinus) *
          (sec3RootPlus - sec3RootMinus) * (1 - ySer * sec3RootPlus) *
          (1 - ySer * sec3RootMinus) +
        ySer ^ 2 * (1 - sec3RootPlus) * (1 - sec3RootMinus) *
          (sec3RootPlus ^ 2 * (1 - sec3RootPlus) * (1 - ySer * sec3RootMinus) ^ 2 *
              evalU (fun a ↦ expandX2 (G_bt_a a)) sec3RootPlus -
            sec3RootMinus ^ 2 * (1 - sec3RootMinus) * (1 - ySer * sec3RootPlus) ^ 2 *
              evalU (fun a ↦ expandX2 (G_bt_a a)) sec3RootMinus) -
        ySer * sec3RootPlus * (1 - sec3RootPlus) * (1 - sec3RootMinus) *
          (1 - ySer * sec3RootPlus) * (1 - ySer * sec3RootMinus) ^ 2 *
          ((1 - pSer * (1 - sec3RootPlus)) * evalU (fun a ↦ expandX2 (G_t_a a)) sec3RootPlus +
            (1 - qSer * (1 - sec3RootPlus)) *
              bivSwapPQ (evalU (fun a ↦ expandX2 (G_t_a a)) sec3RootPlus)) +
        ySer * sec3RootMinus * (1 - sec3RootPlus) * (1 - sec3RootMinus) *
          (1 - ySer * sec3RootPlus) ^ 2 * (1 - ySer * sec3RootMinus) *
          ((1 - pSer * (1 - sec3RootMinus)) * evalU (fun a ↦ expandX2 (G_t_a a)) sec3RootMinus +
            (1 - qSer * (1 - sec3RootMinus)) *
              bivSwapPQ (evalU (fun a ↦ expandX2 (G_t_a a)) sec3RootMinus)) +
        ySer * (1 - sec3RootPlus) * (1 - sec3RootMinus) * (sec3RootPlus - sec3RootMinus) *
          (1 - ySer * sec3RootPlus) * (1 - ySer * sec3RootMinus) *
          (expandX2 G_t_series + expandX2 G_b_series) := by
  have hcancel : ∀ u : BivSeries, bivSwapPQ u = u →
      (1 - pSer * qSer * xSer ^ 2) * (1 - u) ^ 2 + (pSer + qSer) * xSer ^ 2 * (1 - u) -
        xSer ^ 2 = 0 →
      ySer * (1 - u) ^ 2 * (1 - ySer * u) +
        ySer ^ 2 * u ^ 2 * (1 - u) ^ 2 * evalU (fun a ↦ expandX2 (G_bt_a a)) u +
        ySer * u * (1 - u) ^ 2 * (1 - ySer * u) *
          (pSer * evalU (fun a ↦ expandX2 (G_t_a a)) u +
            qSer * bivSwapPQ (evalU (fun a ↦ expandX2 (G_t_a a)) u)) +
        ySer * u * (1 - u) * (1 - ySer * u) *
          (expandX2 G_t_series + expandX2 G_b_series -
            evalU (fun a ↦ expandX2 (G_t_a a)) u -
            bivSwapPQ (evalU (fun a ↦ expandX2 (G_t_a a)) u)) +
        ((pSer + qSer) * (1 - u) - 1) * (1 - ySer * u) ^ 2 * expandX2 G_series +
        (1 - u) * (1 - ySer * u) ^ 2 * expandX2 (derivUAtOne G_a) = 0 := fun u hu hk ↦ by
    have heq := expandX2_G_evalU_at u
    rw [hk, zero_mul, zero_mul, evalU_expandX2_G_b_eq_swap u hu] at heq
    exact mul_left_cancel₀ (pow_ne_zero 2 sec3_xSer_ne_zero)
      (by rw [mul_zero]; linear_combination -heq)
  exact thm3_2_elim_alg (hcancel _ bivSwapPQ_sec3RootPlus sec3FullKernel_roots.1)
    (hcancel _ bivSwapPQ_sec3RootMinus sec3FullKernel_roots.2)

/-! ### 3. Formal Counterexamples to Typographical Misprints in Section 3 -/

private lemma bivCoeff_one_chainGenSeries {Q : ColChain → Prop} {a : ℕ} (ha : 1 ≤ a)
    (hsingle : Q (singleColChain a ha)) (k : ℕ) :
    bivCoeff 1 k (chainGenSeries Q a) = if k = a then 1 else 0 := by
  have hdec := chainGenSeries_decomp ha Q (fun s b₂ C' ↦ ∃ hov, Q (prependChain a ha b₂ C' hov))
    hsingle (fun _ _ _ hov _ ↦ ⟨fun h ↦ ⟨hov, h⟩, fun ⟨_, h⟩ ↦ h⟩)
  have h0 : ∀ P' s' k', bivCoeff 0 k' (chainGenSeries P' s') = 0 := fun P' s' k' ↦ by
    rw [chainGenSeries_def, bivCoeff_genSeriesOf]
    refine Finset.sum_eq_zero fun ν hν ↦ False.elim ?_
    exact Finset.card_ne_zero.mpr ⟨0, ν.isOriginAnchored.1⟩ ((Set.Finite.mem_toFinset _).mp hν).2.1
  have hglue : ∀ s b₂, bivCoeff 1 k (glueTerm a s b₂ *
      chainGenSeries (fun C' ↦ ∃ hov, Q (prependChain a ha b₂ C' hov)) s) = 0 := fun s b₂ ↦ by
    rw [glueTerm_def,
      show (if b₂ = 0 then pSer else 1) * (if b₂ + (s : ℤ) = (a : ℤ) then qSer else 1) * xSer *
          ySer ^ ((a : ℤ) - (min (a : ℤ) (b₂ + s) - max 0 b₂)).toNat *
          chainGenSeries (fun C' ↦ ∃ hov, Q (prependChain a ha b₂ C' hov)) s =
        xSer * ((if b₂ = 0 then pSer else 1) * (if b₂ + (s : ℤ) = (a : ℤ) then qSer else 1) *
          ySer ^ ((a : ℤ) - (min (a : ℤ) (b₂ + s) - max 0 b₂)).toNat *
          chainGenSeries (fun C' ↦ ∃ hov, Q (prependChain a ha b₂ C' hov)) s) by ring,
      bivCoeff_def, xSer_def, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul]
    have hz : PowerSeries.constantCoeff
        (chainGenSeries (fun C' ↦ ∃ hov, Q (prependChain a ha b₂ C' hov)) s) = 0 :=
      PowerSeries.ext fun j ↦ by
        rw [map_zero, ← PowerSeries.coeff_zero_eq_constantCoeff, ← bivCoeff_def]; exact h0 _ _ _
    rw [hz, mul_zero, map_zero]
  rw [hdec, bivCoeff_add, bivCoeff_mk, bivCoeff_def, xSer_def, ySer_def, ← map_pow,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    PowerSeries.coeff_X_pow,
    Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun b₂ _ ↦ hglue s b₂, add_zero]

private lemma bivCoeff_succ_xSer_mul (m k : ℕ) (S : BivSeries) :
    bivCoeff (m + 1) k (xSer * S) = bivCoeff m k S := by
  rw [bivCoeff_def, xSer_def, PowerSeries.coeff_succ_X_mul, ← bivCoeff_def]
private lemma bivCoeff_pSer_mul (m k : ℕ) (S : BivSeries) :
    bivCoeff m k (pSer * S) = pVar * bivCoeff m k S := by
  rw [bivCoeff_def, pSer_def, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, ← bivCoeff_def]
private lemma bivCoeff_qSer_mul (m k : ℕ) (S : BivSeries) :
    bivCoeff m k (qSer * S) = qVar * bivCoeff m k S := by
  rw [bivCoeff_def, qSer_def, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, ← bivCoeff_def]
private lemma bivCoeff_succ_ySer_mul (m k : ℕ) (S : BivSeries) :
    bivCoeff m (k + 1) (ySer * S) = bivCoeff m k S := by
  rw [bivCoeff_def, ySer_def, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, ← bivCoeff_def]

private lemma bivCoeff_xSer_ySer_pow (m k a : ℕ) :
    bivCoeff m k (xSer * ySer ^ a) = if m = 1 ∧ k = a then 1 else 0 := by
  rw [bivCoeff_def, xSer_def, ySer_def, ← map_pow]
  rcases m with _ | _ | m''
  · simp
  · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), map_zero]
    simp

private lemma singleColChain_unimodal {a : ℕ} (ha : 1 ≤ a) :
    (singleColChain a ha).IsUnimodal :=
  ⟨fun i j k _ _ ↦ by fin_cases i; fin_cases j; fin_cases k; simp,
    fun i j k _ _ ↦ by fin_cases i; fin_cases j; fin_cases k; simp⟩

private lemma bivCoeff_one_G_bt_a {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    bivCoeff 1 k (G_bt_a a) = if k = a then 1 else 0 := by
  rw [G_bt_a_eq_chainGenSeries]
  exact bivCoeff_one_chainGenSeries ha ⟨singleColChain_unimodal ha,
    (isBotMonotone_chainCells _).mpr fun i j _ ↦ by fin_cases i; fin_cases j; rfl,
    (isTopMonotone_chainCells _).mpr fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩ k

private lemma bivCoeff_one_G_t_a {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    bivCoeff 1 k (G_t_a a) = if k = a then 1 else 0 := by
  rw [G_t_a_eq_chainGenSeries]
  exact bivCoeff_one_chainGenSeries ha ⟨singleColChain_unimodal ha,
    (isTopMonotone_chainCells _).mpr fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩ k

private lemma bivCoeff_one_G_a {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    bivCoeff 1 k (G_a a) = if k = a then 1 else 0 := by
  rw [G_a_eq_chainGenSeries]; exact bivCoeff_one_chainGenSeries ha (singleColChain_unimodal ha) k

/-- Formal counterexample to the `x G_a` typographical misprint in the displayed recurrence
`main.tex` line 595: at $a = 1$, $[x^2 y^1] G_1(x, y, p, q) = p q$, whereas replacing `p q x G_1`
by `x G_1` yields $1 \neq p q$. -/
theorem sec3_G_a_rec_typo_erratum :
    bivCoeff 2 1 (G_a 1) = pVar * qVar ∧
      bivCoeff 2 1
        (xSer * ySer ^ 1 +
          ∑ s ∈ Finset.Icc 1 0,
            ((1 - 1 - s : ℕ) : BivSeries) * xSer * ySer ^ (1 - s) * G_bt_a s +
          pSer * ∑ s ∈ Finset.Icc 1 0, xSer * ySer ^ (1 - s) * G_t_a s +
          qSer * ∑ s ∈ Finset.Icc 1 0, xSer * ySer ^ (1 - s) * G_b_a s +
          xSer * G_a 1 +
          ∑ s ∈ Finset.Icc 2 1,
            xSer * (∑ j ∈ Finset.Icc (2 - s) 0, ySer ^ j) * G_t_a s +
          ∑ s ∈ Finset.Icc 2 1,
            xSer * (∑ j ∈ Finset.Icc (2 - s) 0, ySer ^ j) * G_b_a s +
          xSer * (∑ j ∈ Finset.Icc 1 0, ySer ^ j) * sumFrom G_t_a 2 +
          xSer * (∑ j ∈ Finset.Icc 1 0, ySer ^ j) * sumFrom G_b_a 2 +
          (pSer + qSer) * xSer * sumFrom G_a 2 +
          xSer * sumFrom (fun s ↦ ((s - 2 : ℕ) : BivSeries) * G_a s) 2) ≠
        bivCoeff 2 1 (G_a 1) := by
  have hsf : ∀ H : ℕ → BivSeries, Sec3IsYGraded H → ∀ c, bivCoeff 2 1 (c * sumFrom H 2) = 0 :=
    fun H hH c ↦ by rw [bivCoeff_mul_sumFrom hH c 2 2 1, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty]
  have hlinG : Sec3IsYGraded (fun s ↦ ((s - 2 : ℕ) : BivSeries) * G_a s) :=
    fun _ _ _ h ↦ bivCoeff_mul_eq_zero_of_gt sec3IsYGraded_G_a _ h
  have hlinG' : Sec3IsYGraded (fun s ↦ ((s - 1 - 1 : ℕ) : BivSeries) * G_a s) :=
    fun _ _ _ h ↦ bivCoeff_mul_eq_zero_of_gt sec3IsYGraded_G_a _ h
  have htrue : bivCoeff 2 1 (G_a 1) = pVar * qVar := by
    rw [G_a_rec le_rfl]
    simp only [Nat.sub_self, Finset.Icc_eq_empty (by omega : ¬1 ≤ 0),
      Finset.Icc_eq_empty (by omega : ¬2 ≤ 1), Finset.sum_empty, mul_zero, zero_mul, add_zero,
      bivCoeff_add, bivCoeff_xSer_ySer_pow, show (1 : ℕ) + 1 = 2 from rfl,
      hsf _ sec3IsYGraded_G_a, hsf _ hlinG']
    rw [show pSer * qSer * xSer * G_a 1 = xSer * (pSer * (qSer * G_a 1)) by ring,
      bivCoeff_succ_xSer_mul, bivCoeff_pSer_mul, bivCoeff_qSer_mul, bivCoeff_one_G_a le_rfl]; simp
  refine ⟨htrue, ?_⟩
  simp only [Finset.Icc_eq_empty (by omega : ¬1 ≤ 0), Finset.Icc_eq_empty (by omega : ¬2 ≤ 1),
    Finset.sum_empty, mul_zero, zero_mul, add_zero, bivCoeff_add, hsf _ sec3IsYGraded_G_a,
    hsf _ hlinG, htrue]
  rw [bivCoeff_xSer_ySer_pow, bivCoeff_succ_xSer_mul, bivCoeff_one_G_a le_rfl]
  simp only [OfNat.ofNat_ne_one, false_and, ↓reduceIte, zero_add]
  intro heq; have h0 := congrArg (evalPQ 0 0) heq; simp at h0

private lemma bivCoeff_two_two_G_t_series :
    bivCoeff 2 2 G_t_series = pVar + 2 * qVar + pVar * qVar := by
  have h1 : bivCoeff 2 2 (G_t_a 1) = qVar := by
    rw [G_t_a_rec le_rfl]
    simp only [Nat.sub_self, Finset.Icc_eq_empty (by omega : ¬1 ≤ 0),
      Finset.Icc_eq_empty (by omega : ¬2 ≤ 1), Finset.sum_empty, mul_zero, zero_add, add_zero,
      bivCoeff_add, bivCoeff_xSer_ySer_pow, OfNat.ofNat_ne_one, false_and, ↓reduceIte]
    rw [show pSer * qSer * xSer * G_t_a 1 = xSer * (pSer * (qSer * G_t_a 1)) by ring,
      bivCoeff_succ_xSer_mul, bivCoeff_pSer_mul, bivCoeff_qSer_mul, bivCoeff_one_G_t_a le_rfl,
      bivCoeff_mul_sumFrom sec3IsYGraded_G_t_a _ 2 2 2, show max 1 2 = 2 by omega, Finset.Icc_self,
      Finset.sum_singleton, show xSer * qSer * G_t_a 2 = xSer * (qSer * G_t_a 2) by ring,
      bivCoeff_succ_xSer_mul, bivCoeff_qSer_mul, bivCoeff_one_G_t_a (by omega)]; simp
  have h2 : bivCoeff 2 2 (G_t_a 2) = pVar + qVar + pVar * qVar := by
    rw [G_t_a_rec (by omega : 1 ≤ 2)]
    simp only [show 2 - 1 = 1 by omega, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
      Nat.cast_zero, zero_mul, pow_one, bivCoeff_add, bivCoeff_xSer_ySer_pow, bivCoeff_zero,
      OfNat.ofNat_ne_one, false_and, ↓reduceIte, zero_add]
    rw [show qSer * (xSer * ySer * G_bt_a 1) = xSer * (ySer * (qSer * G_bt_a 1)) by ring,
      show pSer * (xSer * ySer * G_t_a 1) = xSer * (ySer * (pSer * G_t_a 1)) by ring,
      show pSer * qSer * xSer * G_t_a 2 = xSer * (pSer * (qSer * G_t_a 2)) by ring,
      mul_assoc xSer ySer (G_t_a 2), bivCoeff_succ_xSer_mul, bivCoeff_succ_ySer_mul,
      bivCoeff_succ_xSer_mul, bivCoeff_succ_ySer_mul, bivCoeff_succ_xSer_mul,
      bivCoeff_succ_xSer_mul, bivCoeff_succ_ySer_mul, bivCoeff_qSer_mul, bivCoeff_pSer_mul,
      bivCoeff_pSer_mul, bivCoeff_qSer_mul, bivCoeff_one_G_bt_a le_rfl, bivCoeff_one_G_t_a le_rfl,
      bivCoeff_one_G_t_a (by omega : 1 ≤ 2), bivCoeff_mul_sumFrom sec3IsYGraded_G_t_a _ 3 2 2,
      Finset.Icc_eq_empty (by omega), Finset.sum_empty, sec3IsYGraded_G_t_a 2 1 1 (by omega)]
    simp only [↓reduceIte, mul_one, add_zero]; ring
  rw [← evalU_G_t_a_one, coeff_evalU_eq_sum_Icc sec3IsYGraded_G_t_a 1 le_rfl]
  simp only [one_pow, mul_one, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), h1, h2]; ring

/-- Formal counterexample to `G^b(1; x, y, q, p)` on `main.tex` line 627 in Theorem 3.2:
$[x^2 y^2] G^t(1; x, y, p, q) = p + 2 q + p q$ while
$[x^2 y^2] G^b(1; x, y, p, q) = 2 p + q + p q$, so
`G^b(1; x, y, q, p) = G_t_series ≠ G_b_series`. -/
theorem sec3_thm3_2_typo_erratum :
    bivCoeff 2 2 G_t_series = pVar + 2 * qVar + pVar * qVar ∧
      bivCoeff 2 2 G_b_series = 2 * pVar + qVar + pVar * qVar ∧
      bivSwapPQ G_b_series = G_t_series ∧
      G_t_series + bivSwapPQ G_b_series ≠ G_t_series + G_b_series ∧
      ySer * (1 - sec3RootPlus) * (1 - sec3RootMinus) * (sec3RootPlus - sec3RootMinus) *
          (1 - ySer * sec3RootPlus) * (1 - ySer * sec3RootMinus) *
          (expandX2 G_t_series + expandX2 (bivSwapPQ G_b_series)) ≠
        ySer * (1 - sec3RootPlus) * (1 - sec3RootMinus) * (sec3RootPlus - sec3RootMinus) *
          (1 - ySer * sec3RootPlus) * (1 - ySer * sec3RootMinus) *
          (expandX2 G_t_series + expandX2 G_b_series) := by
  have ht := bivCoeff_two_two_G_t_series
  have hb : bivCoeff 2 2 G_b_series = 2 * pVar + qVar + pVar * qVar := by
    rw [G_b_series_eq_swap_pq, bivCoeff_bivSwapPQ, ht]
    simp only [map_add, map_mul, map_ofNat, swapPQ_pVar, swapPQ_qVar]; ring
  have hswap : bivSwapPQ G_b_series = G_t_series := by
    rw [G_b_series_eq_swap_pq, bivSwapPQ_bivSwapPQ]
  have hne : G_t_series + bivSwapPQ G_b_series ≠ G_t_series + G_b_series := fun heq ↦ by
    have hc := congrArg (evalPQ 1 0 ∘ bivCoeff 2 2) (add_left_cancel heq)
    dsimp only [Function.comp_apply] at hc; rw [hswap, ht, hb] at hc
    simp only [map_add, map_mul, map_ofNat, evalPQ_pVar, evalPQ_qVar] at hc; norm_num at hc
  refine ⟨ht, hb, hswap, hne, fun hmul ↦ hne ?_⟩
  obtain ⟨hp, hm⟩ := one_sub_sec3Roots_mul
  have hprod : 4 * (1 - pSer * qSer * xSer ^ 2) ^ 2 * (1 - sec3RootPlus) * (1 - sec3RootMinus) =
      -4 * xSer ^ 2 * (1 - pSer * qSer * xSer ^ 2) := by
    linear_combination (2 * (1 - pSer * qSer * xSer ^ 2) * (1 - sec3RootMinus)) * hp -
      ((pSer + qSer) * xSer ^ 2 + 2 * xSer * sec3FullRad) * hm - sec3FullRad_sq
  have hrhs : (-4 * xSer ^ 2 * (1 - pSer * qSer * xSer ^ 2) : BivSeries) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr
      (isUnit_natCast_bivSeries (by norm_num : ((4 : ℕ) : ℚ) ≠ 0)).ne_zero)
      (pow_ne_zero 2 sec3_xSer_ne_zero)) isUnit_one_sub_pq_w2.ne_zero
  have hfac_ne : ySer * (1 - sec3RootPlus) * (1 - sec3RootMinus) *
      (sec3RootPlus - sec3RootMinus) * (1 - ySer * sec3RootPlus) *
      (1 - ySer * sec3RootMinus) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero sec3_ySer_ne_zero
      (fun hz ↦ hrhs (by rw [hz, mul_zero, zero_mul] at hprod; exact hprod.symm)))
      (fun hz ↦ hrhs (by rw [hz, mul_zero] at hprod; exact hprod.symm)))
      sec3RootPlus_sub_sec3RootMinus_ne_zero) (sec3_isUnit_one_sub_ySer_mul sec3RootPlus).ne_zero)
      (sec3_isUnit_one_sub_ySer_mul sec3RootMinus).ne_zero
  have hexp := mul_left_cancel₀ hfac_ne hmul
  rw [← map_add, ← map_add] at hexp; exact expandX2_injective hexp

end Papers.arxiv_2102_00445
