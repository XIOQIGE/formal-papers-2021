module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongfang Li, Hongyu Qin, Jiwei Zhang,
   "Sharp pointwise-in-time error estimate of L1 scheme for nonlinear subdiffusion equations",
   arXiv:2101.04554, https://arxiv.org/abs/2101.04554. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04554.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Temporal and Spatial Truncation Error Estimates for `arxiv-2101.04554`

Formalizes the temporal L1 truncation error estimate (Lemma 2.1, eq. (2.5)) and the spatial
central finite difference truncation error estimate (eq. (2.1)) of Li, Qin, and Zhang
(`arXiv:2101.04554`):

- `abs_caputoL1Diff_sub_caputoDeriv_eq`: sign-invariance relating
  $|D_\tau^\alpha v^n - \partial_{t_n}^\alpha v|$ to `caputoL1Residual`.
- `lemma_2_1_lt_one`: sharp L1 truncation error bound
  $O(\tau^{\sigma - \alpha} n^{-\min(1 + \alpha, 2 - \sigma)})$ for $0 < \sigma < 1$.
- `lemma_2_1_gt_one`: sharp L1 truncation error bound
  $O(\tau^{\sigma - \alpha} n^{-2 + \sigma})$ for $1 < \sigma \le 2$.
- `lemma_2_1`: combined piecewise statement for $\sigma \in (0, 1) \cup (1, 2]$.
- `central_diff_error_1d`: fourth-order Taylor bound for the 1D central second difference.
- `spatial_truncation_error`: $O(h^2)$ spatial Laplacian truncation error on interior grid points
  under homogeneous Dirichlet boundary conditions.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2101_04554

open Filter MeasureTheory NumericalAnalysis Set
open scoped Topology Nat

public section

/-! ### Basic Sign Relation -/

/-- The absolute truncation error $|D_\tau^\alpha v^n - \partial_{t_n}^\alpha v|$ equals
$|R^n(v)|$ (`NumericalAnalysis.caputoL1Residual`). -/
theorem abs_caputoL1Diff_sub_caputoDeriv_eq (α τ : ℝ) (v : ℝ → ℝ) (n : ℕ) :
    |caputoL1Diff α τ (fun k ↦ v ((k : ℝ) * τ)) n - caputoDeriv α 0 v ((n : ℝ) * τ)| =
      |caputoL1Residual α τ v n| := by
  rw [caputoL1Residual_def, abs_sub_comm]

/-! ### Private Helpers for Lemma 2.1 -/

private lemma integral_hasDerivWithinAt_of_subset {S : Set ℝ} {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ S)
    (hf : ∀ x ∈ S, HasDerivWithinAt f (f' x) S x) (hf' : ContinuousOn f' S) :
    ∫ x in a..b, f' x = f b - f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hf_cont : ContinuousOn f (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact fun x hx ↦ ((hf x (hsub hx)).mono hsub).continuousWithinAt
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hf_cont (fun x hx ↦ ?_)
      ((hf'.mono hsub).intervalIntegrable_of_Icc hab)
    rw [min_eq_left hab, max_eq_right hab] at hx
    exact (((hf x (hsub (Ioo_subset_Icc_self hx))).mono hsub).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt

private lemma abs_integral_le_of_le_on_Icc {f B : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hB : ContinuousOn B (Icc a b)) (hle : ∀ x ∈ Icc a b, |f x| ≤ B x) :
    |∫ x in a..b, f x| ≤ ∫ x in a..b, B x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hB.intervalIntegrable_of_Icc hab).1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa only [Real.norm_eq_abs] using hle x (Ioc_subset_Icc_self hx)

private lemma intervalIntegrable_sub_rpow_neg {α a b T : ℝ} (hα1 : α < 1) (hab : a ≤ b)
    (hbT : b ≤ T) : IntervalIntegrable (fun s : ℝ ↦ (T - s) ^ (-α)) volume a b := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume 0 (T - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (T - s) ^ (-α)) volume a T := by
    simpa [sub_self] using (h0.comp_sub_left T).symm
  exact h1.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (hab.trans hbT)]; exact Icc_subset_Icc_right hbT)

private lemma integral_sub_rpow_neg {α a b T : ℝ} (hα1 : α < 1) :
    ∫ s in a..b, (T - s) ^ (-α) = ((T - a) ^ (1 - α) - (T - b) ^ (1 - α)) / (1 - α) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-α)) T,
    integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring]

private lemma rpow_le_const_mul_rpow {x y c p : ℝ} (hx : 0 < x) (hc : 0 < c) (hp : p ≤ 0)
    (hxy : x / c ≤ y) : y ^ p ≤ c ^ (-p) * x ^ p := by
  calc y ^ p ≤ (x / c) ^ p := Real.rpow_le_rpow_of_nonpos (div_pos hx hc) hxy hp
    _ = x ^ p / c ^ p := Real.div_rpow hx.le hc.le p
    _ = c ^ (-p) * x ^ p := by rw [Real.rpow_neg hc.le, div_eq_mul_inv, mul_comm]

private lemma hasDerivAt_sub_rpow_neg {α T s : ℝ} (hTs : 0 < T - s) :
    HasDerivAt (fun u : ℝ ↦ (T - u) ^ (-α)) (α * (T - s) ^ (-α - 1)) s := by
  have hd : HasDerivAt (fun u : ℝ ↦ (T - u) ^ (-α)) ((0 - 1) * (-α) * (T - s) ^ (-α - 1)) s :=
    ((hasDerivAt_const s T).fun_sub (hasDerivAt_id s)).rpow_const (p := -α) (Or.inl hTs.ne')
  rwa [show (0 - 1) * (-α) * (T - s) ^ (-α - 1) = α * (T - s) ^ (-α - 1) by ring] at hd

private lemma tendsto_integral_left_zero {f : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hf : IntervalIntegrable f volume 0 τ) :
    Tendsto (fun ε ↦ ∫ s in ε..τ, f s) (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..τ, f s)) := by
  have hcont := (intervalIntegral.continuousOn_primitive_interval' hf
    (a := τ) right_mem_uIcc).neg 0 (by rw [uIcc_of_le hτ.le]; exact ⟨le_rfl, hτ.le⟩)
  have h0 : ContinuousWithinAt (fun ε ↦ -(∫ s in τ..ε, f s)) (Ioo 0 τ) 0 :=
    hcont.mono (by rw [uIcc_of_le hτ.le]; exact Ioo_subset_Icc_self)
  have hrew : (fun ε ↦ -(∫ s in τ..ε, f s)) = (fun ε ↦ ∫ s in ε..τ, f s) := by
    funext ε; rw [intervalIntegral.integral_symm, neg_neg]
  rw [hrew] at h0
  simpa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hτ] using h0

private lemma abs_sub_le_mul_of_hasDerivWithinAt {S : Set ℝ} {g g2 : ℝ → ℝ} {M₂ a b : ℝ}
    (hsub : Icc a b ⊆ S) (hg : ∀ x ∈ S, HasDerivWithinAt g (g2 x) S x)
    (hg2_cont : ContinuousOn g2 S) (hg2_le : ∀ x ∈ S, |g2 x| ≤ M₂)
    {u s : ℝ} (hu : u ∈ Icc a b) (hs : s ∈ Icc a b) :
    |g s - g u| ≤ M₂ * (b - a) := by
  have hord : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b → x ≤ y → |g y - g x| ≤ M₂ * (b - a) := by
    intro x y hx hy hxy
    have hsub_xy : Icc x y ⊆ S := (Icc_subset_Icc hx.1 hy.2).trans hsub
    rw [← integral_hasDerivWithinAt_of_subset hxy hsub_xy hg hg2_cont]
    exact (abs_integral_le_of_le_on_Icc hxy continuousOn_const
      fun ξ hξ ↦ hg2_le ξ (hsub_xy hξ)).trans
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; nlinarith [hx.1, hy.2,
        (abs_nonneg (g2 x)).trans (hg2_le x (hsub hx))])
  rcases le_total u s with hus | hsu
  · exact hord hu hs hus
  · rw [abs_sub_comm]; exact hord hs hu hsu

private lemma abs_linearInterp_error_le {S : Set ℝ} {v g g2 : ℝ → ℝ} {M₂ a b : ℝ}
    (hab : a < b) (hsub : Icc a b ⊆ S) (hM₂_nn : 0 ≤ M₂)
    (hv : ∀ x ∈ S, HasDerivWithinAt v (g x) S x)
    (hg : ∀ x ∈ S, HasDerivWithinAt g (g2 x) S x)
    (hg2_cont : ContinuousOn g2 S) (hg2_le : ∀ x ∈ S, |g2 x| ≤ M₂) :
    ∀ s ∈ Icc a b,
      |v s - (v a + (s - a) / (b - a) * (v b - v a))| ≤ M₂ * (b - a) ^ 2 := by
  intro s hs
  have hv_cont : ContinuousOn v (Icc a b) :=
    fun x hx ↦ ((hv x (hsub hx)).mono hsub).continuousWithinAt
  have hv_deriv : ∀ x ∈ Ioo a b, HasDerivAt v (g x) x := fun x hx ↦
    ((hv x (hsub (Ioo_subset_Icc_self hx))).mono hsub).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  obtain ⟨ξ, hξ, hmv_ab⟩ := exists_hasDerivAt_eq_slope v g hab hv_cont hv_deriv
  rcases eq_or_lt_of_le hs.1 with rfl | has
  · simp [mul_nonneg hM₂_nn (sq_nonneg (b - a))]
  · obtain ⟨η, hη, hmv_as⟩ := exists_hasDerivAt_eq_slope v g has
      (hv_cont.mono (Icc_subset_Icc_right hs.2))
      (fun x hx ↦ hv_deriv x ⟨hx.1, hx.2.trans_le hs.2⟩)
    have hsa_pos : 0 < s - a := sub_pos.mpr has
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hdiff : v s - (v a + (s - a) / (b - a) * (v b - v a)) = (s - a) * (g η - g ξ) := by
      have h1 : v s - v a = g η * (s - a) := by
        have := congrArg (· * (s - a)) hmv_as.symm
        rwa [div_mul_cancel₀ _ hsa_pos.ne'] at this
      have h2 : (v b - v a) / (b - a) = g ξ := hmv_ab.symm
      rw [show (s - a) / (b - a) * (v b - v a) = (s - a) * ((v b - v a) / (b - a)) by ring, h2]
      linarith
    rw [hdiff, abs_mul, abs_of_pos hsa_pos]
    have hgd := abs_sub_le_mul_of_hasDerivWithinAt hsub hg hg2_cont hg2_le
      (Ioo_subset_Icc_self hξ) ⟨hη.1.le, hη.2.le.trans hs.2⟩
    calc (s - a) * |g η - g ξ| ≤ (b - a) * (M₂ * (b - a)) :=
          mul_le_mul (by linarith [hs.2]) hgd (abs_nonneg _) hba_pos.le
      _ = M₂ * (b - a) ^ 2 := by ring

private lemma abs_history_subinterval_integral_le {S : Set ℝ} {v g g2 : ℝ → ℝ}
    {α M₂ a b T : ℝ} (hα0 : 0 < α) (hab : a < b) (hbT : b < T) (hsub : Icc a b ⊆ S)
    (hM₂_nn : 0 ≤ M₂) (hv : ∀ x ∈ S, HasDerivWithinAt v (g x) S x)
    (hg : ∀ x ∈ S, HasDerivWithinAt g (g2 x) S x) (hg2_cont : ContinuousOn g2 S)
    (hg2_le : ∀ x ∈ S, |g2 x| ≤ M₂) :
    |∫ s in a..b, (T - s) ^ (-α) * (g s - (v b - v a) / (b - a))| ≤
      M₂ * (b - a) ^ 2 * ((T - b) ^ (-α) - (T - a) ^ (-α)) := by
  let w : ℝ → ℝ := fun s ↦ v s - (v a + (s - a) / (b - a) * (v b - v a))
  let w' : ℝ → ℝ := fun s ↦ g s - (v b - v a) / (b - a)
  let K : ℝ → ℝ := fun s ↦ (T - s) ^ (-α)
  let K' : ℝ → ℝ := fun s ↦ α * (T - s) ^ (-α - 1)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hg_cont : ContinuousOn g S := fun x hx ↦ (hg x hx).continuousWithinAt
  have hK_deriv : ∀ s ∈ Icc a b, HasDerivAt K (K' s) s :=
    fun s hs ↦ hasDerivAt_sub_rpow_neg (by linarith [hs.2])
  have hK_cont : ContinuousOn K (Icc a b) :=
    fun s hs ↦ (hK_deriv s hs).continuousAt.continuousWithinAt
  have hK'_cont : ContinuousOn K' (Icc a b) :=
    continuousOn_const.mul (ContinuousOn.rpow_const
      (continuousOn_const.sub continuousOn_id) fun s hs ↦ Or.inl (by linarith [hs.2]))
  have hw_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt w (w' s) (Icc a b) s := fun s hs ↦ by
    have hd : HasDerivAt (fun u ↦ v a + (u - a) / (b - a) * (v b - v a))
        (0 + (1 - 0) / (b - a) * (v b - v a)) s :=
      (hasDerivAt_const s (v a)).fun_add
        ((((hasDerivAt_id s).fun_sub (hasDerivAt_const s a)).div_const (b - a)).mul_const
          (v b - v a))
    rw [show 0 + (1 - 0) / (b - a) * (v b - v a) = (v b - v a) / (b - a) by ring] at hd
    exact ((hv s (hsub hs)).mono hsub).fun_sub hd.hasDerivWithinAt
  have hw_cont : ContinuousOn w (Icc a b) := fun s hs ↦ (hw_deriv s hs).continuousWithinAt
  have hw'_cont : ContinuousOn w' (Icc a b) := (hg_cont.mono hsub).sub continuousOn_const
  have hibp : ∫ s in a..b, (K' s * w s + K s * w' s) = K b * w b - K a * w a :=
    integral_hasDerivWithinAt_of_subset hab.le Subset.rfl
      (fun s hs ↦ ((hK_deriv s hs).hasDerivWithinAt).fun_mul (hw_deriv s hs))
      ((hK'_cont.mul hw_cont).add (hK_cont.mul hw'_cont))
  have hint1 : IntervalIntegrable (fun s ↦ K' s * w s) volume a b :=
    (hK'_cont.mul hw_cont).intervalIntegrable_of_Icc hab.le
  have hint2 : IntervalIntegrable (fun s ↦ K s * w' s) volume a b :=
    (hK_cont.mul hw'_cont).intervalIntegrable_of_Icc hab.le
  have hwb : w b = 0 := by dsimp only [w]; rw [div_self hba_pos.ne', one_mul]; ring
  rw [show w a = 0 by simp [w], hwb, mul_zero, mul_zero, sub_self,
    intervalIntegral.integral_add hint1 hint2] at hibp
  have hw_le := abs_linearInterp_error_le hab hsub hM₂_nn hv hg hg2_cont hg2_le
  have hK_int : ∫ s in a..b, K' s = K b - K a :=
    integral_hasDerivWithinAt_of_subset hab.le Subset.rfl
      (fun s hs ↦ (hK_deriv s hs).hasDerivWithinAt) hK'_cont
  change |∫ s in a..b, K s * w' s| ≤ M₂ * (b - a) ^ 2 * (K b - K a)
  rw [show ∫ s in a..b, K s * w' s = -∫ s in a..b, K' s * w s by linarith, abs_neg]
  refine (abs_integral_le_of_le_on_Icc (B := fun s ↦ (M₂ * (b - a) ^ 2) * K' s) hab.le
    (continuousOn_const.mul hK'_cont) fun s hs ↦ ?_).trans
    (by rw [intervalIntegral.integral_const_mul, hK_int])
  have hK'_nn : 0 ≤ K' s := mul_nonneg hα0.le (Real.rpow_nonneg (by linarith [hs.2]) _)
  rw [abs_mul, abs_of_nonneg hK'_nn, mul_comm]
  exact mul_le_mul_of_nonneg_right (hw_le s hs) hK'_nn

private lemma abs_last_subinterval_integral_le {S : Set ℝ} {v g g2 : ℝ → ℝ}
    {α M₂ a T : ℝ} (hα1 : α < 1) (haT : a < T) (hsub : Icc a T ⊆ S)
    (hv : ∀ x ∈ S, HasDerivWithinAt v (g x) S x)
    (hg : ∀ x ∈ S, HasDerivWithinAt g (g2 x) S x)
    (hg2_cont : ContinuousOn g2 S) (hg2_le : ∀ x ∈ S, |g2 x| ≤ M₂) :
    |∫ s in a..T, (T - s) ^ (-α) * (g s - (v T - v a) / (T - a))| ≤
      M₂ * (T - a) ^ (2 - α) / (1 - α) := by
  have hg_cont : ContinuousOn g S := fun x hx ↦ (hg x hx).continuousWithinAt
  have hTa_pos : 0 < T - a := sub_pos.mpr haT
  have hw'_le : ∀ s ∈ Icc a T, |g s - (v T - v a) / (T - a)| ≤ M₂ * (T - a) := by
    intro s hs
    have hdiff : g s - (v T - v a) / (T - a) = (∫ u in a..T, (g s - g u)) / (T - a) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((hg_cont.mono hsub).intervalIntegrable_of_Icc haT.le),
        intervalIntegral.integral_const, smul_eq_mul,
        integral_hasDerivWithinAt_of_subset haT.le hsub hv hg_cont]
      field_simp [hTa_pos.ne']
    rw [hdiff, abs_div, abs_of_pos hTa_pos, div_le_iff₀ hTa_pos]
    exact (abs_integral_le_of_le_on_Icc haT.le continuousOn_const fun u hu ↦
      abs_sub_le_mul_of_hasDerivWithinAt hsub hg hg2_cont hg2_le hu hs).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
  have hK_int := intervalIntegrable_sub_rpow_neg hα1 haT.le le_rfl
  rw [intervalIntegral.integral_of_le haT.le, ← Real.norm_eq_abs]
  calc ‖∫ s in Ioc a T, (T - s) ^ (-α) * (g s - (v T - v a) / (T - a))‖
      ≤ ∫ s in Ioc a T, (T - s) ^ (-α) * (M₂ * (T - a)) := by
        refine norm_integral_le_of_norm_le (hK_int.mul_const (M₂ * (T - a))).1 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hTs _)]
        exact mul_le_mul_of_nonneg_left (hw'_le s (Ioc_subset_Icc_self hs))
          (Real.rpow_nonneg hTs _)
    _ = (∫ s in a..T, (T - s) ^ (-α)) * (M₂ * (T - a)) := by
        rw [← intervalIntegral.integral_of_le haT.le, intervalIntegral.integral_mul_const]
    _ = M₂ * (T - a) ^ (2 - α) / (1 - α) := by
        rw [integral_sub_rpow_neg hα1, sub_self, Real.zero_rpow (by linarith : 1 - α ≠ 0),
          sub_zero]
        have hrpow : (T - a) ^ (1 - α) * (T - a) = (T - a) ^ (2 - α) := by
          calc (T - a) ^ (1 - α) * (T - a) = (T - a) ^ (1 - α) * (T - a) ^ (1 : ℝ) := by
                rw [Real.rpow_one]
            _ = (T - a) ^ (2 - α) := by
                rw [← Real.rpow_add hTa_pos, show 1 - α + 1 = 2 - α by ring]
        rw [show (T - a) ^ (1 - α) / (1 - α) * (M₂ * (T - a)) =
          M₂ * ((T - a) ^ (1 - α) * (T - a)) / (1 - α) by ring, hrpow]

private lemma derivWithin_Ioc_eq_deriv {v : ℝ → ℝ} {T x : ℝ} (hx : x ∈ Ioo 0 T) :
    derivWithin v (Ioc 0 T) x = deriv v x :=
  derivWithin_of_mem_nhds (Ioc_mem_nhds hx.1 hx.2)

private lemma iteratedDerivWithin_two_Ioc_eq {v : ℝ → ℝ} {T x : ℝ} (hx : x ∈ Ioo 0 T) :
    iteratedDerivWithin 2 v (Ioc 0 T) x = iteratedDeriv 2 v x := by
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_of_mem_nhds (Ioc_mem_nhds hx.1 hx.2), iteratedDeriv_succ, iteratedDeriv_one]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact derivWithin_Ioc_eq_deriv hy

private lemma abs_le_on_Ioc_of_Ioo {f B : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (Ioc 0 T)) (hB : ContinuousOn B (Ioc 0 T))
    (hle : ∀ x ∈ Ioo 0 T, |f x| ≤ B x) :
    ∀ x ∈ Ioc 0 T, |f x| ≤ B x := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with hxT | hlt
  · subst hxT
    have hmem : x ∈ closure (Ioo 0 x) := by rw [closure_Ioo hT.ne]; exact ⟨hT.le, le_rfl⟩
    have hcl : ContinuousWithinAt (fun t ↦ |f t|) (Ioo 0 x) x :=
      (hf.abs x ⟨hT, le_rfl⟩).mono Ioo_subset_Ioc_self
    have hcr : ContinuousWithinAt B (Ioo 0 x) x := (hB x ⟨hT, le_rfl⟩).mono Ioo_subset_Ioc_self
    have : (𝓝[Ioo 0 x] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
    exact le_of_tendsto_of_tendsto hcl hcr (eventually_nhdsWithin_of_forall hle)
  · exact hle x ⟨hx.1, hlt⟩

private lemma intervalIntegrable_derivWithin_Ioc {v : ℝ → ℝ} {T τ σ C_t : ℝ}
    (hτ : 0 < τ) (hτT : τ ≤ T) (hσ0 : 0 < σ)
    (hv_smooth : ContDiffOn ℝ 2 v (Ioc 0 T))
    (hd1 : ∀ t ∈ Ioc 0 T, |deriv v t| ≤ C_t * t ^ (σ - 1)) :
    IntervalIntegrable (derivWithin v (Ioc 0 T)) volume 0 τ := by
  have hT : 0 < T := hτ.trans_le hτT
  have hg_cont : ContinuousOn (derivWithin v (Ioc 0 T)) (Ioc 0 T) := by
    rw [← iteratedDerivWithin_one]
    exact hv_smooth.continuousOn_iteratedDerivWithin (by norm_cast) (uniqueDiffOn_Ioc 0 T)
  have hB_cont : ContinuousOn (fun u : ℝ ↦ C_t * u ^ (σ - 1)) (Ioc 0 T) :=
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl hu.1.ne')
  have hg_le : ∀ u ∈ Ioc 0 T, |derivWithin v (Ioc 0 T) u| ≤ C_t * u ^ (σ - 1) :=
    abs_le_on_Ioc_of_Ioo hT hg_cont hB_cont fun u hu ↦ by
      rw [derivWithin_Ioc_eq_deriv hu]; exact hd1 u (Ioo_subset_Ioc_self hu)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le]
  have hdom : IntegrableOn (fun s : ℝ ↦ C_t * s ^ (σ - 1)) (Ioc 0 τ) :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < σ - 1)).const_mul C_t).1
  refine hdom.mono' ((hg_cont.mono (Ioc_subset_Ioc_right hτT)).aestronglyMeasurable
    measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs]
  exact hg_le s ⟨hs.1, hs.2.trans hτT⟩

private lemma abs_sub_zero_le_of_deriv_bound {v : ℝ → ℝ} {T σ C_t : ℝ}
    (hT : 0 < T) (hσ0 : 0 < σ) (hCt : 0 ≤ C_t)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_smooth : ContDiffOn ℝ 2 v (Ioc 0 T))
    (hd1 : ∀ t ∈ Ioc 0 T, |deriv v t| ≤ C_t * t ^ (σ - 1)) :
    ∀ s ∈ Icc 0 T, |v s - v 0| ≤ C_t / σ * s ^ σ := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simp [Real.zero_rpow hσ0.ne']
  · let S : Set ℝ := Ioc 0 T
    let g : ℝ → ℝ := derivWithin v S
    have hv_diff : DifferentiableOn ℝ v S := hv_smooth.differentiableOn (by norm_num)
    have hg_cont : ContinuousOn g S := by
      dsimp only [g]; rw [← iteratedDerivWithin_one]
      exact hv_smooth.continuousOn_iteratedDerivWithin (by norm_cast) (uniqueDiffOn_Ioc 0 T)
    have hB_cont : ContinuousOn (fun t : ℝ ↦ C_t * t ^ (σ - 1)) S :=
      continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ht.1.ne')
    have hg_le : ∀ t ∈ S, |g t| ≤ C_t * t ^ (σ - 1) :=
      abs_le_on_Ioc_of_Ioo hT hg_cont hB_cont fun t ht ↦ by
        dsimp only [g]; rw [derivWithin_Ioc_eq_deriv ht]; exact hd1 t (Ioo_subset_Ioc_self ht)
    have hε_bound : ∀ ε ∈ Ioo 0 s, |v s - v ε| ≤ C_t / σ * s ^ σ := by
      intro ε hε
      have hsub : Icc ε s ⊆ S := fun u hu ↦ ⟨hε.1.trans_le hu.1, hu.2.trans hs.2⟩
      rw [← integral_hasDerivWithinAt_of_subset hε.2.le hsub
        (fun u hu ↦ (hv_diff u hu).hasDerivWithinAt) hg_cont]
      refine (abs_integral_le_of_le_on_Icc hε.2.le (hB_cont.mono hsub)
        fun u hu ↦ hg_le u (hsub hu)).trans ?_
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < σ - 1)), show σ - 1 + 1 = σ by ring]
      have hε_nn : 0 ≤ ε ^ σ := Real.rpow_nonneg hε.1.le σ
      calc C_t * ((s ^ σ - ε ^ σ) / σ) ≤ C_t * (s ^ σ / σ) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hσ0.le) hCt
        _ = C_t / σ * s ^ σ := by ring
    have hv0 : ContinuousWithinAt v (Ioi 0) 0 := by
      have h2 : ContinuousWithinAt v (Ioo 0 T) 0 :=
        (hv_cont 0 ⟨le_rfl, hT.le⟩).mono Ioo_subset_Icc_self
      simpa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hT] using h2
    refine le_of_tendsto (continuousWithinAt_const.sub hv0).abs ?_
    filter_upwards [Ioo_mem_nhdsGT hs_pos] with ε hε
    exact hε_bound ε hε

private lemma integrableOn_beta_kernel {α σ τ : ℝ} (hα1 : α < 1) (hσ0 : 0 < σ) (hτ : 0 < τ) :
    IntegrableOn (fun s : ℝ ↦ (τ - s) ^ (-α) * s ^ (σ - 1)) (Ioo 0 τ) := by
  have h1 : IntegrableOn (fun s : ℝ ↦ (τ - s) ^ (-α) * s ^ (σ - 1)) (Ioc 0 (τ / 2)) := by
    have hs_int : IntervalIntegrable (fun s : ℝ ↦ s ^ (σ - 1)) volume 0 (τ / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hK_cont : ContinuousOn (fun s : ℝ ↦ (τ - s) ^ (-α)) (uIcc 0 (τ / 2)) := by
      rw [uIcc_of_le (half_pos hτ).le]
      exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ Or.inl (by linarith [hs.2])
    exact (hs_int.continuousOn_mul hK_cont).1
  have h2 : IntegrableOn (fun s : ℝ ↦ (τ - s) ^ (-α) * s ^ (σ - 1)) (Ioc (τ / 2) τ) := by
    have hK_int := intervalIntegrable_sub_rpow_neg hα1 (half_lt_self hτ).le le_rfl
    have hs_cont : ContinuousOn (fun s : ℝ ↦ s ^ (σ - 1)) (uIcc (τ / 2) τ) := by
      rw [uIcc_of_le (half_lt_self hτ).le]
      exact ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (by linarith [hs.1])
    exact (hK_int.mul_continuousOn hs_cont).1
  have hunion : IntegrableOn (fun s : ℝ ↦ (τ - s) ^ (-α) * s ^ (σ - 1)) (Ioc 0 τ) := by
    rw [← Ioc_union_Ioc_eq_Ioc (half_pos hτ).le (half_lt_self hτ).le]; exact h1.union h2
  exact hunion.mono_set Ioo_subset_Ioc_self

private lemma caputoL1Residual_one_le {α σ C_t τ : ℝ} {v : ℝ → ℝ}
    (hα1 : α < 1) (hσ0 : 0 < σ) (hCt : 0 ≤ C_t) (hτ : 0 < τ)
    (hv_cont : ContinuousOn v (Icc 0 τ)) (hv_smooth : ContDiffOn ℝ 2 v (Ioc 0 τ))
    (hd1 : ∀ t ∈ Ioc 0 τ, |deriv v t| ≤ C_t * t ^ (σ - 1)) :
    |caputoL1Residual α τ v 1| ≤
      (Real.Gamma σ / Real.Gamma (σ + 1 - α) + 1 / (σ * Real.Gamma (2 - α))) *
        C_t * τ ^ (σ - α) := by
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hcap : |caputoDeriv α 0 v τ| ≤
      Real.Gamma σ / Real.Gamma (σ + 1 - α) * C_t * τ ^ (σ - α) := by
    rw [MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def,
      ← Real.norm_eq_abs]
    have hdom_int : IntegrableOn
        (fun s : ℝ ↦ ((τ - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) * (C_t * s ^ (σ - 1)))
        (Ioo 0 τ) := by
      have h : IntegrableOn
          (fun s : ℝ ↦ C_t / Real.Gamma (1 - α) * ((τ - s) ^ (-α) * s ^ (σ - 1))) (Ioo 0 τ) :=
        (integrableOn_beta_kernel hα1 hσ0 hτ).const_mul (C_t / Real.Gamma (1 - α))
      refine IntegrableOn.congr_fun h (fun s _ ↦ ?_) measurableSet_Ioo
      rw [show 1 - α - 1 = -α by ring]; ring
    have hle : ‖∫ s in Ioo 0 τ, ((τ - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv v s‖ ≤
        ∫ s in Ioo 0 τ, ((τ - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) * (C_t * s ^ (σ - 1)) := by
      refine norm_integral_le_of_norm_le hdom_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hK_nn : 0 ≤ (τ - s) ^ (1 - α - 1) / Real.Gamma (1 - α) :=
        div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hG1.le
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
      exact mul_le_mul_of_nonneg_left (hd1 s (Ioo_subset_Ioc_self hs)) hK_nn
    refine hle.trans_eq ?_
    have hrl := MeasureTheory.riemannLiouvilleIntegral_sub_rpow
      (α := 1 - α) (β := σ - 1) (a := 0) (x := τ) (by linarith) (by linarith) hτ
    rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl
    have hrew : (∫ s in Ioo 0 τ,
        ((τ - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) * (C_t * s ^ (σ - 1))) =
        C_t * ∫ s in Ioo 0 τ, ((τ - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • (s - 0) ^ (σ - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [sub_zero, smul_eq_mul]; ring
    rw [hrew, hrl, sub_zero, show σ - 1 + 1 = σ by ring,
      show 1 - α + (σ - 1) + 1 = σ + 1 - α by ring,
      show 1 - α + (σ - 1) = σ - α by ring]
    ring
  have hl1 : |caputoL1Diff α τ (fun k ↦ v ((k : ℝ) * τ)) 1| ≤
      1 / (σ * Real.Gamma (2 - α)) * C_t * τ ^ (σ - α) := by
    rw [caputoL1Diff_eq_sum_range, Finset.sum_range_one]
    simp only [Nat.sub_self, caputoL1Weight_zero, zero_add, Nat.cast_one, one_mul,
      Nat.cast_zero, zero_mul]
    have hdiff := abs_sub_zero_le_of_deriv_bound hτ hσ0 hCt hv_cont hv_smooth hd1 τ ⟨hτ.le, le_rfl⟩
    rw [abs_div, abs_mul, abs_of_pos (div_pos one_pos hG2),
      abs_of_pos (Real.rpow_pos_of_pos hτ α)]
    calc 1 / Real.Gamma (2 - α) * |v τ - v 0| / τ ^ α
        ≤ 1 / Real.Gamma (2 - α) * (C_t / σ * τ ^ σ) / τ ^ α := by gcongr
      _ = 1 / (σ * Real.Gamma (2 - α)) * C_t * (τ ^ σ / τ ^ α) := by ring
      _ = 1 / (σ * Real.Gamma (2 - α)) * C_t * τ ^ (σ - α) := by rw [← Real.rpow_sub hτ]
  rw [caputoL1Residual_def, Nat.cast_one, one_mul]
  exact (abs_sub _ _).trans ((add_le_add hcap hl1).trans_eq (by ring))

private lemma caputoL1Residual_eq_sum_integral_singular {α σ C_t τ : ℝ} {v : ℝ → ℝ} {n : ℕ}
    (hα1 : α < 1) (hσ0 : 0 < σ) (hτ : 0 < τ) (hn : 2 ≤ n)
    (hv_smooth : ContDiffOn ℝ 2 v (Ioc 0 ((n : ℝ) * τ)))
    (hd1 : ∀ t ∈ Ioc 0 ((n : ℝ) * τ), |deriv v t| ≤ C_t * t ^ (σ - 1)) :
    caputoL1Residual α τ v n =
      (1 / Real.Gamma (1 - α)) *
        ∑ k ∈ Finset.range n,
          ∫ s in ((k : ℝ) * τ)..(((k + 1 : ℕ) : ℝ) * τ),
            ((n : ℝ) * τ - s) ^ (-α) *
              (derivWithin v (Ioc 0 ((n : ℝ) * τ)) s -
                (v (((k + 1 : ℕ) : ℝ) * τ) - v ((k : ℝ) * τ)) / τ) := by
  let T : ℝ := (n : ℝ) * τ
  let S : Set ℝ := Ioc 0 T
  let g : ℝ → ℝ := derivWithin v S
  let t : ℕ → ℝ := fun k ↦ (k : ℝ) * τ
  have hT : 0 < T := mul_pos (by exact_mod_cast (by omega : 0 < n)) hτ
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG2_eq : (1 - α) * Real.Gamma (1 - α) = Real.Gamma (2 - α) := by
    rw [← Real.Gamma_add_one (by linarith : 1 - α ≠ 0), show 1 - α + 1 = 2 - α by ring]
  have hg_cont : ContinuousOn g S := by
    dsimp only [g]; rw [← iteratedDerivWithin_one]
    exact hv_smooth.continuousOn_iteratedDerivWithin (by norm_cast) (uniqueDiffOn_Ioc 0 T)
  have htk_le : ∀ k, t k ≤ t (k + 1) := fun k ↦ by dsimp only [t]; push_cast; linarith
  have htk_T : ∀ k ≤ n, t k ≤ T := fun k hk ↦
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτ.le
  have hint_g : ∀ k < n,
      IntervalIntegrable (fun s ↦ (T - s) ^ (-α) * g s) volume (t k) (t (k + 1)) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hτ_lt_T : τ < T := by
        dsimp only [T]
        have hn2 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
        nlinarith
      have hK_cont : ContinuousOn (fun s : ℝ ↦ (T - s) ^ (-α)) (Icc 0 τ) :=
        ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun s hs ↦ Or.inl (by linarith [hs.2])
      have hg_int := intervalIntegrable_derivWithin_Ioc hτ hτ_lt_T.le hσ0 hv_smooth hd1
      rw [show t 0 = 0 by simp [t], show t 1 = τ by simp [t]]
      exact hg_int.continuousOn_mul (by rwa [uIcc_of_le hτ.le])
    · have hsub : Icc (t k) (t (k + 1)) ⊆ S := fun s hs ↦
        ⟨lt_of_lt_of_le (mul_pos (by exact_mod_cast hk_pos) hτ) hs.1,
          hs.2.trans (htk_T (k + 1) hk)⟩
      refine (intervalIntegrable_sub_rpow_neg hα1 (htk_le k) (htk_T (k + 1) hk)).mul_continuousOn ?_
      rw [uIcc_of_le (htk_le k)]; exact hg_cont.mono hsub
  have hcaputo_sum : MeasureTheory.caputoDeriv α 0 v T =
      (1 / Real.Gamma (1 - α)) *
        ∑ k ∈ Finset.range n, ∫ s in t k..t (k + 1), (T - s) ^ (-α) * g s := by
    rw [MeasureTheory.caputoDeriv_def,
      MeasureTheory.riemannLiouvilleIntegral_congr (g := g) fun s hs ↦
        (derivWithin_Ioc_eq_deriv hs).symm,
      MeasureTheory.riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hT.le]
    have hpull : (∫ s in (0 : ℝ)..T, ((T - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • g s) =
        (1 / Real.Gamma (1 - α)) * ∫ s in (0 : ℝ)..T, (T - s) ^ (-α) * g s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        rw [smul_eq_mul, show 1 - α - 1 = -α by ring]; ring
    rw [hpull, show (0 : ℝ) = t 0 by simp [t], show T = t n from rfl]
    congr 1; symm
    exact intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ hint_g k hk
  have hl1_sum : caputoL1Diff α τ (fun k ↦ v (t k)) n =
      (1 / Real.Gamma (1 - α)) *
        ∑ k ∈ Finset.range n,
          ∫ s in t k..t (k + 1), (T - s) ^ (-α) * ((v (t (k + 1)) - v (t k)) / τ) := by
    rw [caputoL1Diff_eq_sum_range, div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    let j : ℕ := n - 1 - k
    have hj1 : T - t k = ((j + 1 : ℕ) : ℝ) * τ := by
      dsimp only [T, t]; rw [show j + 1 = n - k by omega, Nat.cast_sub hk_lt.le]; ring
    have hj0 : T - t (k + 1) = (j : ℝ) * τ := by
      dsimp only [T, t]
      rw [show j = n - (k + 1) by omega, Nat.cast_sub hk_lt, Nat.cast_add, Nat.cast_one]; ring
    rw [intervalIntegral.integral_mul_const, integral_sub_rpow_neg hα1, hj1, hj0,
      Real.mul_rpow (Nat.cast_nonneg (j + 1)) hτ.le, Real.mul_rpow (Nat.cast_nonneg j) hτ.le]
    change (τ ^ α)⁻¹ * (caputoL1Weight α j * (v (t (k + 1)) - v (t k))) = _
    rw [caputoL1Weight_eq_sub hα1 j, ← hG2_eq]
    have hτ_pow : τ ^ (1 - α) * τ ^ α = τ := by
      rw [← Real.rpow_add hτ, show 1 - α + α = 1 by ring, Real.rpow_one]
    have hτ_pos : 0 < τ ^ α := Real.rpow_pos_of_pos hτ α
    field_simp [hG1.ne', (by linarith : 1 - α ≠ 0), hτ_pos.ne', hτ.ne']
    calc (((j + 1 : ℕ) : ℝ) ^ (1 - α) - (j : ℝ) ^ (1 - α)) * (v (t (k + 1)) - v (t k)) * τ
        = (((j + 1 : ℕ) : ℝ) ^ (1 - α) - (j : ℝ) ^ (1 - α)) * (v (t (k + 1)) - v (t k)) *
            (τ ^ (1 - α) * τ ^ α) := by rw [hτ_pow]
      _ = _ := by ring
  rw [caputoL1Residual_def]
  change MeasureTheory.caputoDeriv α 0 v T - caputoL1Diff α τ (fun k ↦ v (t k)) n = _
  rw [hcaputo_sum, hl1_sum, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  have hK_k := intervalIntegrable_sub_rpow_neg hα1 (htk_le k) (htk_T (k + 1) hk_lt)
  rw [← intervalIntegral.integral_sub (hint_g k hk_lt) (hK_k.mul_const _)]
  exact intervalIntegral.integral_congr fun s _ ↦ by ring

private lemma abs_first_subinterval_integral_le {α σ C_t τ : ℝ} {v : ℝ → ℝ} {n : ℕ}
    (hα0 : 0 < α) (hσ0 : 0 < σ) (hCt : 0 ≤ C_t) (hτ : 0 < τ) (hn : 2 ≤ n)
    (hv_cont : ContinuousOn v (Icc 0 ((n : ℝ) * τ)))
    (hv_smooth : ContDiffOn ℝ 2 v (Ioc 0 ((n : ℝ) * τ)))
    (hd1 : ∀ t ∈ Ioc 0 ((n : ℝ) * τ), |deriv v t| ≤ C_t * t ^ (σ - 1)) :
    |∫ s in (0 : ℝ)..τ,
        ((n : ℝ) * τ - s) ^ (-α) *
          (derivWithin v (Ioc 0 ((n : ℝ) * τ)) s - (v τ - v 0) / τ)| ≤
      (2 * α * (2 : ℝ) ^ (α + 1) / σ) * C_t * τ ^ (σ - α) * (n : ℝ) ^ (-(1 + α)) := by
  let T : ℝ := (n : ℝ) * τ
  let S : Set ℝ := Ioc 0 T
  let g : ℝ → ℝ := derivWithin v S
  let w : ℝ → ℝ := fun s ↦ (v s - v 0) - (v τ - v 0) / τ * s
  let w' : ℝ → ℝ := fun s ↦ g s - (v τ - v 0) / τ
  let K : ℝ → ℝ := fun s ↦ (T - s) ^ (-α)
  let K' : ℝ → ℝ := fun s ↦ α * (T - s) ^ (-α - 1)
  have hT : 0 < T := mul_pos (by exact_mod_cast (by omega : 0 < n)) hτ
  have hτ_lt_T : τ < T := by
    dsimp only [T]
    have hn2 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    nlinarith
  have hv_diff : DifferentiableOn ℝ v S := hv_smooth.differentiableOn (by norm_num)
  have hg_cont : ContinuousOn g S := by
    dsimp only [g]; rw [← iteratedDerivWithin_one]
    exact hv_smooth.continuousOn_iteratedDerivWithin (by norm_cast) (uniqueDiffOn_Ioc 0 T)
  have hK_deriv : ∀ s ∈ Icc 0 τ, HasDerivAt K (K' s) s :=
    fun s hs ↦ hasDerivAt_sub_rpow_neg (by linarith [hs.2])
  have hK_cont : ContinuousOn K (Icc 0 τ) :=
    fun s hs ↦ (hK_deriv s hs).continuousAt.continuousWithinAt
  have hK'_cont : ContinuousOn K' (Icc 0 τ) :=
    continuousOn_const.mul (ContinuousOn.rpow_const
      (continuousOn_const.sub continuousOn_id) fun s hs ↦ Or.inl (by linarith [hs.2]))
  have hw_cont : ContinuousOn w (Icc 0 τ) :=
    ((hv_cont.mono (Icc_subset_Icc_right hτ_lt_T.le)).sub continuousOn_const).sub
      (continuousOn_const.mul continuousOn_id)
  have hKw'_int : IntervalIntegrable (fun s ↦ K s * w' s) volume 0 τ :=
    ((intervalIntegrable_derivWithin_Ioc hτ hτ_lt_T.le hσ0 hv_smooth hd1).sub
      intervalIntegrable_const).continuousOn_mul (by rwa [uIcc_of_le hτ.le])
  have hK'w_int : IntervalIntegrable (fun s ↦ K' s * w s) volume 0 τ :=
    (hK'_cont.mul hw_cont).intervalIntegrable_of_Icc hτ.le
  have hibp_eps : ∀ ε ∈ Ioo 0 τ,
      ∫ s in ε..τ, K s * w' s = -K ε * w ε - ∫ s in ε..τ, K' s * w s := by
    intro ε hε
    have hsub_S : Icc ε τ ⊆ S := fun s hs ↦ ⟨hε.1.trans_le hs.1, hs.2.trans hτ_lt_T.le⟩
    have hsub_0 : Icc ε τ ⊆ Icc 0 τ := Icc_subset_Icc_left hε.1.le
    have hw_deriv : ∀ s ∈ Icc ε τ, HasDerivWithinAt w (w' s) (Icc ε τ) s := fun s hs ↦ by
      have hlin : HasDerivAt (fun u ↦ (v τ - v 0) / τ * u) ((v τ - v 0) / τ) s := by
        simpa using (hasDerivAt_id s).const_mul ((v τ - v 0) / τ)
      exact ((((hv_diff s (hsub_S hs)).hasDerivWithinAt).mono hsub_S).sub_const (v 0)).fun_sub
        hlin.hasDerivWithinAt
    have hibp := integral_hasDerivWithinAt_of_subset hε.2.le Subset.rfl
      (fun s hs ↦ ((hK_deriv s (hsub_0 hs)).hasDerivWithinAt).fun_mul (hw_deriv s hs))
      (((hK'_cont.mono hsub_0).mul (hw_cont.mono hsub_0)).add
        ((hK_cont.mono hsub_0).mul ((hg_cont.mono hsub_S).sub continuousOn_const)))
    have hint1 : IntervalIntegrable (fun s ↦ K' s * w s) volume ε τ :=
      ((hK'_cont.mono hsub_0).mul (hw_cont.mono hsub_0)).intervalIntegrable_of_Icc hε.2.le
    have hint2 : IntervalIntegrable (fun s ↦ K s * w' s) volume ε τ :=
      ((hK_cont.mono hsub_0).mul
        ((hg_cont.mono hsub_S).sub continuousOn_const)).intervalIntegrable_of_Icc hε.2.le
    have hwτ : w τ = 0 := by dsimp only [w]; field_simp [hτ.ne']; ring
    rw [hwτ, mul_zero, zero_sub, intervalIntegral.integral_add hint1 hint2] at hibp
    linarith
  have hibp_zero : ∫ s in (0 : ℝ)..τ, K s * w' s = -∫ s in (0 : ℝ)..τ, K' s * w s := by
    have hKw0 : Tendsto (fun ε ↦ -K ε * w ε) (𝓝[>] 0) (𝓝 0) := by
      have hK0 : ContinuousWithinAt K (Ioo 0 τ) 0 :=
        (hK_cont 0 ⟨le_rfl, hτ.le⟩).mono Ioo_subset_Icc_self
      have hw0 : ContinuousWithinAt w (Ioo 0 τ) 0 :=
        (hw_cont 0 ⟨le_rfl, hτ.le⟩).mono Ioo_subset_Icc_self
      have hprod : Tendsto (fun ε ↦ -K ε * w ε) (𝓝[Ioo 0 τ] 0) (𝓝 (-K 0 * w 0)) :=
        hK0.neg.mul hw0
      rw [nhdsWithin_Ioo_eq_nhdsGT hτ, show w 0 = 0 by simp [w], mul_zero] at hprod
      exact hprod
    have heq : (fun ε ↦ ∫ s in ε..τ, K s * w' s) =ᶠ[𝓝[>] 0]
        (fun ε ↦ -K ε * w ε - ∫ s in ε..τ, K' s * w s) := by
      filter_upwards [Ioo_mem_nhdsGT hτ] with ε hε; exact hibp_eps ε hε
    simpa [zero_sub] using tendsto_nhds_unique
      ((tendsto_integral_left_zero hτ hKw'_int).congr' heq)
      (hKw0.sub (tendsto_integral_left_zero hτ hK'w_int))
  have hw_le : ∀ s ∈ Icc 0 τ, |w s| ≤ 2 * (C_t / σ) * τ ^ σ := by
    intro s hs
    have hdiff := abs_sub_zero_le_of_deriv_bound hT hσ0 hCt hv_cont hv_smooth hd1
    have hs_bd : |v s - v 0| ≤ C_t / σ * τ ^ σ :=
      (hdiff s ⟨hs.1, hs.2.trans hτ_lt_T.le⟩).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1 hs.2 hσ0.le) (div_nonneg hCt hσ0.le))
    have hτ_bd : |v τ - v 0| ≤ C_t / σ * τ ^ σ := hdiff τ ⟨hτ.le, hτ_lt_T.le⟩
    dsimp only [w]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_div, abs_of_pos hτ, abs_of_nonneg hs.1]
    have hlin_bd : |v τ - v 0| / τ * s ≤ C_t / σ * τ ^ σ :=
      (mul_le_mul_of_nonneg_left hs.2 (div_nonneg (abs_nonneg _) hτ.le)).trans
        ((div_mul_cancel₀ _ hτ.ne').le.trans hτ_bd)
    linarith
  have hTτ : T - τ = ((n - 1 : ℕ) : ℝ) * τ := by
    dsimp only [T]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  change |∫ s in (0 : ℝ)..τ, K s * w' s| ≤ _
  rw [hibp_zero, abs_neg]
  calc |∫ s in (0 : ℝ)..τ, K' s * w s|
      ≤ ∫ s in (0 : ℝ)..τ, (α * (T - τ) ^ (-α - 1)) * (2 * (C_t / σ) * τ ^ σ) := by
        refine abs_integral_le_of_le_on_Icc hτ.le continuousOn_const fun s hs ↦ ?_
        have hK'_nn : 0 ≤ K' s := mul_nonneg hα0.le (Real.rpow_nonneg (by linarith [hs.2]) _)
        rw [abs_mul, abs_of_nonneg hK'_nn]
        refine mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hs.2]) (by linarith)) hα0.le)
          (hw_le s hs) (abs_nonneg _) (mul_nonneg hα0.le (Real.rpow_nonneg (by linarith) _))
    _ = (2 * α / σ) * C_t * τ ^ (σ - α) * ((n - 1 : ℕ) : ℝ) ^ (-(1 + α)) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hTτ,
          Real.mul_rpow hnm1_pos.le hτ.le, show -α - 1 = -(1 + α) by ring]
        have hτ_comb : τ * τ ^ (-(1 + α)) * τ ^ σ = τ ^ (σ - α) := by
          calc τ * τ ^ (-(1 + α)) * τ ^ σ
              = τ ^ (1 : ℝ) * τ ^ (-(1 + α)) * τ ^ σ := by rw [Real.rpow_one]
            _ = τ ^ (1 + -(1 + α) + σ) := by rw [← Real.rpow_add hτ, ← Real.rpow_add hτ]
            _ = τ ^ (σ - α) := by congr 1; ring
        rw [← hτ_comb]; ring
    _ ≤ (2 * α * (2 : ℝ) ^ (α + 1) / σ) * C_t * τ ^ (σ - α) * (n : ℝ) ^ (-(1 + α)) := by
        have hrpow : ((n - 1 : ℕ) : ℝ) ^ (-(1 + α)) ≤
            (2 : ℝ) ^ (α + 1) * (n : ℝ) ^ (-(1 + α)) := by
          have hhalf : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
            have : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : n ≤ 2 * (n - 1))
            linarith
          simpa [neg_neg, show 1 + α = α + 1 by ring] using
            rpow_le_const_mul_rpow (by exact_mod_cast (by omega : 0 < n))
              (by norm_num : (0 : ℝ) < 2) (by linarith : -(1 + α) ≤ 0) hhalf
        calc (2 * α / σ) * C_t * τ ^ (σ - α) * ((n - 1 : ℕ) : ℝ) ^ (-(1 + α))
            ≤ (2 * α / σ) * C_t * τ ^ (σ - α) * ((2 : ℝ) ^ (α + 1) * (n : ℝ) ^ (-(1 + α))) :=
              mul_le_mul_of_nonneg_left hrpow (by positivity)
          _ = (2 * α * (2 : ℝ) ^ (α + 1) / σ) * C_t * τ ^ (σ - α) * (n : ℝ) ^ (-(1 + α)) := by
              ring

private lemma sub_rpow_neg_le_mul {α a b T : ℝ} (hα0 : 0 < α) (hab : a ≤ b) (hbT : b < T) :
    (T - b) ^ (-α) - (T - a) ^ (-α) ≤ α * (b - a) * (T - b) ^ (-α - 1) := by
  let K : ℝ → ℝ := fun s ↦ (T - s) ^ (-α)
  let K' : ℝ → ℝ := fun s ↦ α * (T - s) ^ (-α - 1)
  have hK_deriv : ∀ s ∈ Icc a b, HasDerivAt K (K' s) s :=
    fun s hs ↦ hasDerivAt_sub_rpow_neg (by linarith [hs.2])
  have hK'_cont : ContinuousOn K' (Icc a b) :=
    continuousOn_const.mul (ContinuousOn.rpow_const
      (continuousOn_const.sub continuousOn_id) fun s hs ↦ Or.inl (by linarith [hs.2]))
  change K b - K a ≤ _
  rw [← integral_hasDerivWithinAt_of_subset hab Subset.rfl
    (fun s hs ↦ (hK_deriv s hs).hasDerivWithinAt) hK'_cont]
  refine (intervalIntegral.integral_mono_on hab (hK'_cont.intervalIntegrable_of_Icc hab)
    intervalIntegrable_const (f := K') (g := fun _ ↦ α * (T - b) ^ (-α - 1)) fun s hs ↦ ?_).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hs.2]) (by linarith)) hα0.le

private lemma sum_rpow_sub_two_lt_one {σ : ℝ} (hσ1 : σ < 1) (m : ℕ) :
    ∑ k ∈ Finset.Ico 1 m, (k : ℝ) ^ (σ - 2) ≤ 1 + 1 / (1 - σ) := by
  have hpos : 0 < 1 / (1 - σ) := div_pos one_pos (by linarith)
  rcases le_or_gt m 2 with hm | hm
  · rcases le_or_gt m 1 with hm1 | hm1
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; linarith
    · have hm2 : m = 2 := by omega
      subst hm2
      rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, Nat.cast_one, Real.one_rpow]
      linarith
  · rw [← Finset.sum_Ico_consecutive (f := fun k : ℕ ↦ (k : ℝ) ^ (σ - 2))
      (by omega : 1 ≤ 2) (by omega : 2 ≤ m)]
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, Nat.cast_one, Real.one_rpow]
    have hstep : ∀ k ∈ Finset.Ico 2 m,
        (k : ℝ) ^ (σ - 2) ≤ (((k - 1 : ℕ) : ℝ) ^ (σ - 1) - (k : ℝ) ^ (σ - 1)) / (1 - σ) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hkm1_lt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (σ - 1))
        (fun x ↦ (σ - 1) * x ^ (σ - 2)) hkm1_lt
        (ContinuousOn.rpow_const continuousOn_id
          fun x hx ↦ Or.inl (lt_of_lt_of_le hkm1_pos hx.1).ne')
        (fun x hx ↦ by
          simpa [show σ - 1 - 1 = σ - 2 by ring] using
            (hasDerivAt_id x).rpow_const (p := σ - 1) (Or.inl (hkm1_pos.trans hx.1).ne'))
      rw [show (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring,
        div_one] at hmv
      have hc_le := Real.rpow_le_rpow_of_nonpos (hkm1_pos.trans hc.1) hc.2.le
        (by linarith : σ - 2 ≤ 0)
      rw [le_div_iff₀ (by linarith : 0 < 1 - σ)]; nlinarith
    have hsum_le : ∑ k ∈ Finset.Ico 2 m, (k : ℝ) ^ (σ - 2) ≤ 1 / (1 - σ) := by
      calc ∑ k ∈ Finset.Ico 2 m, (k : ℝ) ^ (σ - 2)
          ≤ (∑ k ∈ Finset.Ico 2 m,
              (((k - 1 : ℕ) : ℝ) ^ (σ - 1) - (k : ℝ) ^ (σ - 1))) / (1 - σ) := by
            rw [Finset.sum_div]; exact Finset.sum_le_sum hstep
        _ = (1 - ((m - 1 : ℕ) : ℝ) ^ (σ - 1)) / (1 - σ) := by
            congr 1; rw [Finset.sum_Ico_eq_sum_range]
            have hrew : ∑ j ∈ Finset.range (m - 2),
                (((2 + j - 1 : ℕ) : ℝ) ^ (σ - 1) - ((2 + j : ℕ) : ℝ) ^ (σ - 1)) =
                ∑ j ∈ Finset.range (m - 2),
                  (((j + 1 : ℕ) : ℝ) ^ (σ - 1) - (((j + 1) + 1 : ℕ) : ℝ) ^ (σ - 1)) :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [show 2 + j - 1 = j + 1 by omega, show 2 + j = (j + 1) + 1 by omega]
            rw [hrew, Finset.sum_range_sub' (fun j ↦ ((j + 1 : ℕ) : ℝ) ^ (σ - 1)) (m - 2)]
            simp [show m - 2 + 1 = m - 1 by omega]
        _ ≤ 1 / (1 - σ) :=
            div_le_div_of_nonneg_right
              (by linarith [Real.rpow_nonneg (Nat.cast_nonneg (m - 1)) (σ - 1)]) (by linarith)
    linarith

private lemma sum_rpow_sub_two_gt_one {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) {m n : ℕ}
    (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ico 1 m, (k : ℝ) ^ (σ - 2) ≤ (n : ℝ) ^ (σ - 1) / (σ - 1) := by
  rcases le_or_gt m 1 with hm | hm
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by linarith)
  · have hstep : ∀ k ∈ Finset.Ico 1 m,
        (k : ℝ) ^ (σ - 2) ≤ ((k : ℝ) ^ (σ - 1) - ((k - 1 : ℕ) : ℝ) ^ (σ - 1)) / (σ - 1) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkm1_lt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (σ - 1))
        (fun x ↦ (σ - 1) * x ^ (σ - 2)) hkm1_lt
        (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by linarith))
        (fun x hx ↦ by
          simpa [show σ - 1 - 1 = σ - 2 by ring] using (hasDerivAt_id x).rpow_const (p := σ - 1)
            (Or.inl (lt_of_le_of_lt (Nat.cast_nonneg _) hx.1).ne'))
      rw [show (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub hk1, Nat.cast_one]; ring,
        div_one] at hmv
      have hc_le := Real.rpow_le_rpow_of_nonpos (lt_of_le_of_lt (Nat.cast_nonneg _) hc.1)
        hc.2.le (by linarith : σ - 2 ≤ 0)
      rw [le_div_iff₀ (by linarith : 0 < σ - 1)]; nlinarith
    calc ∑ k ∈ Finset.Ico 1 m, (k : ℝ) ^ (σ - 2)
        ≤ (∑ k ∈ Finset.Ico 1 m,
            ((k : ℝ) ^ (σ - 1) - ((k - 1 : ℕ) : ℝ) ^ (σ - 1))) / (σ - 1) := by
          rw [Finset.sum_div]; exact Finset.sum_le_sum hstep
      _ = (((m - 1 : ℕ) : ℝ) ^ (σ - 1) - (0 : ℝ) ^ (σ - 1)) / (σ - 1) := by
          congr 1; rw [Finset.sum_Ico_eq_sum_range]
          have hrew : ∑ j ∈ Finset.range (m - 1),
              (((1 + j : ℕ) : ℝ) ^ (σ - 1) - ((1 + j - 1 : ℕ) : ℝ) ^ (σ - 1)) =
              ∑ j ∈ Finset.range (m - 1), (((j + 1 : ℕ) : ℝ) ^ (σ - 1) - (j : ℝ) ^ (σ - 1)) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [show 1 + j - 1 = j by omega, show 1 + j = j + 1 by omega]
          rw [hrew, Finset.sum_range_sub (fun j ↦ (j : ℝ) ^ (σ - 1)) (m - 1)]; simp
      _ ≤ (n : ℝ) ^ (σ - 1) / (σ - 1) := by
          rw [Real.zero_rpow (by linarith : σ - 1 ≠ 0), sub_zero]
          exact div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : m - 1 ≤ n))
              (by linarith)) (by linarith)

private lemma caputoL1Residual_ge_two_le {α σ C_t τ S_mid : ℝ} {v : ℝ → ℝ} {n : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hσ0 : 0 < σ) (hσ2 : σ ≤ 2) (hCt : 0 ≤ C_t) (hτ : 0 < τ)
    (hn : 2 ≤ n)
    (hv_cont : ContinuousOn v (Icc 0 ((n : ℝ) * τ)))
    (hv_smooth : ContDiffOn ℝ 2 v (Ioc 0 ((n : ℝ) * τ)))
    (hd1 : ∀ t ∈ Ioc 0 ((n : ℝ) * τ), |deriv v t| ≤ C_t * t ^ (σ - 1))
    (hd2 : ∀ t ∈ Ioc 0 ((n : ℝ) * τ), |iteratedDeriv 2 v t| ≤ C_t * t ^ (σ - 2))
    (hS : ∑ k ∈ Finset.Ico 1 ((n + 1) / 2), (k : ℝ) ^ (σ - 2) ≤ S_mid) :
    |caputoL1Residual α τ v n| ≤
      (1 / Real.Gamma (1 - α)) * C_t * τ ^ (σ - α) *
        (((2 * α * (2 : ℝ) ^ (α + 1) / σ) + (α * (3 : ℝ) ^ (1 + α)) * S_mid) *
            (n : ℝ) ^ (-(1 + α)) +
          ((2 : ℝ) ^ (2 - σ) + (2 : ℝ) ^ (2 - σ) / (1 - α)) * (n : ℝ) ^ (σ - 2)) := by
  let T : ℝ := (n : ℝ) * τ
  let S : Set ℝ := Ioc 0 T
  let g : ℝ → ℝ := derivWithin v S
  let g2 : ℝ → ℝ := iteratedDerivWithin 2 v S
  let t : ℕ → ℝ := fun k ↦ (k : ℝ) * τ
  let F : ℕ → ℝ := fun k ↦
    ∫ s in t k..t (k + 1), (T - s) ^ (-α) * (g s - (v (t (k + 1)) - v (t k)) / τ)
  let m : ℕ := (n + 1) / 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hT : 0 < T := mul_pos hn_pos hτ
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hUD : UniqueDiffOn ℝ S := uniqueDiffOn_Ioc 0 T
  have hv_diff : DifferentiableOn ℝ v S := hv_smooth.differentiableOn (by norm_num)
  have hg_diff : DifferentiableOn ℝ g S := by
    dsimp only [g]; rw [← iteratedDerivWithin_one]
    exact hv_smooth.differentiableOn_iteratedDerivWithin (by norm_cast) hUD
  have hv_has : ∀ x ∈ S, HasDerivWithinAt v (g x) S x := fun x hx ↦ (hv_diff x hx).hasDerivWithinAt
  have hg_has : ∀ x ∈ S, HasDerivWithinAt g (g2 x) S x := fun x hx ↦ by
    dsimp only [g2]; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact (hg_diff x hx).hasDerivWithinAt
  have hg2_cont : ContinuousOn g2 S := hv_smooth.continuousOn_iteratedDerivWithin le_rfl hUD
  have hg2_le : ∀ x ∈ S, |g2 x| ≤ C_t * x ^ (σ - 2) :=
    abs_le_on_Ioc_of_Ioo hT hg2_cont
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl hx.1.ne'))
      fun x hx ↦ by
        dsimp only [g2]; rw [iteratedDerivWithin_two_Ioc_eq hx]
        exact hd2 x (Ioo_subset_Ioc_self hx)
  have htk_sub : ∀ k, t (k + 1) - t k = τ := fun k ↦ by dsimp only [t]; push_cast; ring
  have hsplit : ∑ k ∈ Finset.range n, F k =
      F 0 + (∑ k ∈ Finset.Ico 1 m, F k) + (∑ k ∈ Finset.Ico m (n - 1), F k) + F (n - 1) := by
    have hn_eq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn_eq, Finset.sum_range_succ]
    have hrange : ∑ k ∈ Finset.range (n - 1), F k = F 0 + ∑ k ∈ Finset.Ico 1 (n - 1), F k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < n - 1))]
      congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hrange, ← Finset.sum_Ico_consecutive (f := F) (by omega : 1 ≤ m) (by omega : m ≤ n - 1)]
    ring
  have hF0 : |F 0| ≤
      (2 * α * (2 : ℝ) ^ (α + 1) / σ) * C_t * τ ^ (σ - α) * (n : ℝ) ^ (-(1 + α)) := by
    simpa [F, t, T, g] using
      abs_first_subinterval_integral_le hα0 hσ0 hCt hτ hn hv_cont hv_smooth hd1
  have hF_hist : ∀ k, 1 ≤ k → k + 1 < n →
      |F k| ≤ C_t * (t k) ^ (σ - 2) * τ ^ 2 * ((T - t (k + 1)) ^ (-α) - (T - t k) ^ (-α)) := by
    intro k hk1 hk_lt
    have hk_pos : 0 < t k := mul_pos (by exact_mod_cast hk1) hτ
    have hkt_T : t (k + 1) < T := mul_lt_mul_of_pos_right (by exact_mod_cast hk_lt) hτ
    have hsub_k : Icc (t k) (t (k + 1)) ⊆ S :=
      fun x hx ↦ ⟨hk_pos.trans_le hx.1, hx.2.trans hkt_T.le⟩
    simpa [F, htk_sub k] using abs_history_subinterval_integral_le hα0 (by linarith [htk_sub k])
      hkt_T Subset.rfl (mul_nonneg hCt (Real.rpow_nonneg hk_pos.le _))
      (fun x hx ↦ (hv_has x (hsub_k hx)).mono hsub_k)
      (fun x hx ↦ (hg_has x (hsub_k hx)).mono hsub_k) (hg2_cont.mono hsub_k)
      (fun x hx ↦ (hg2_le x (hsub_k hx)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hk_pos hx.1 (by linarith)) hCt))
  have hF_mid1 : |∑ k ∈ Finset.Ico 1 m, F k| ≤
      (α * (3 : ℝ) ^ (1 + α)) * S_mid * C_t * τ ^ (σ - α) * (n : ℝ) ^ (-(1 + α)) := by
    have hterm : ∀ k ∈ Finset.Ico 1 m,
        |F k| ≤ (α * (3 : ℝ) ^ (1 + α)) * C_t * τ ^ (σ - α) * (n : ℝ) ^ (-(1 + α)) *
          (k : ℝ) ^ (σ - 2) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkm : k < m := (Finset.mem_Ico.mp hk).2
      have hk_lt : k + 1 < n := by omega
      have hkt_T : t (k + 1) < T := by
        dsimp only [t, T]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hk_lt) hτ
      have hdiff_le := sub_rpow_neg_le_mul hα0 (by linarith [htk_sub k] : t k ≤ t (k + 1)) hkt_T
      rw [htk_sub k] at hdiff_le
      have hTk1 : T - t (k + 1) = ((n - k - 1 : ℕ) : ℝ) * τ := by
        dsimp only [T, t]
        rw [show n - k - 1 = n - (k + 1) by omega, Nat.cast_sub (by omega : k + 1 ≤ n),
          Nat.cast_add, Nat.cast_one]
        ring
      have hnk_rpow : ((n - k - 1 : ℕ) : ℝ) ^ (-α - 1) ≤
          (3 : ℝ) ^ (1 + α) * (n : ℝ) ^ (-(1 + α)) := by
        have hthird : (n : ℝ) / 3 ≤ ((n - k - 1 : ℕ) : ℝ) := by
          have : (n : ℝ) ≤ 3 * ((n - k - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n ≤ 3 * (n - k - 1))
          linarith
        rw [show -α - 1 = -(1 + α) by ring]
        simpa [neg_neg] using rpow_le_const_mul_rpow hn_pos (by norm_num : (0 : ℝ) < 3)
          (by linarith : -(1 + α) ≤ 0) hthird
      have hτ_comb : τ ^ (σ - 2) * τ ^ 2 * τ * τ ^ (-α - 1) = τ ^ (σ - α) := by
        calc τ ^ (σ - 2) * τ ^ 2 * τ * τ ^ (-α - 1)
            = τ ^ (σ - 2) * τ ^ (2 : ℝ) * τ ^ (1 : ℝ) * τ ^ (-α - 1) := by
              rw [Real.rpow_two, Real.rpow_one]
          _ = τ ^ (σ - 2 + 2 + 1 + (-α - 1)) := by
              rw [← Real.rpow_add hτ, ← Real.rpow_add hτ, ← Real.rpow_add hτ]
          _ = τ ^ (σ - α) := by congr 1; ring
      calc |F k|
          ≤ C_t * (t k) ^ (σ - 2) * τ ^ 2 * (α * τ * (T - t (k + 1)) ^ (-α - 1)) :=
            (hF_hist k hk1 hk_lt).trans (mul_le_mul_of_nonneg_left hdiff_le (by positivity))
        _ = α * C_t * τ ^ (σ - α) * ((n - k - 1 : ℕ) : ℝ) ^ (-α - 1) * (k : ℝ) ^ (σ - 2) := by
            rw [hTk1, Real.mul_rpow (Nat.cast_nonneg k) hτ.le,
              Real.mul_rpow (Nat.cast_nonneg (n - k - 1)) hτ.le, ← hτ_comb]
            ring
        _ ≤ (α * (3 : ℝ) ^ (1 + α)) * C_t * τ ^ (σ - α) * (n : ℝ) ^ (-(1 + α)) *
              (k : ℝ) ^ (σ - 2) := by
            have h1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hnk_rpow (by positivity : 0 ≤ α * C_t * τ ^ (σ - α)))
              (Real.rpow_nonneg (Nat.cast_nonneg k) (σ - 2))
            exact h1.trans_eq (by ring)
    calc |∑ k ∈ Finset.Ico 1 m, F k|
        ≤ ∑ k ∈ Finset.Ico 1 m, |F k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ (α * (3 : ℝ) ^ (1 + α)) * C_t * τ ^ (σ - α) * (n : ℝ) ^ (-(1 + α)) *
            ∑ k ∈ Finset.Ico 1 m, (k : ℝ) ^ (σ - 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (α * (3 : ℝ) ^ (1 + α)) * S_mid * C_t * τ ^ (σ - α) * (n : ℝ) ^ (-(1 + α)) := by
          have := mul_le_mul_of_nonneg_left hS
            (by positivity : 0 ≤ (α * (3 : ℝ) ^ (1 + α)) * C_t * τ ^ (σ - α) * (n : ℝ) ^ (-(1 + α)))
          exact this.trans_eq (by ring)
  have hF_mid2 : |∑ k ∈ Finset.Ico m (n - 1), F k| ≤
      (2 : ℝ) ^ (2 - σ) * C_t * τ ^ (σ - α) * (n : ℝ) ^ (σ - 2) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have htm_pos : 0 < t m := mul_pos hm_pos hτ
    have hterm : ∀ k ∈ Finset.Ico m (n - 1),
        |F k| ≤ C_t * (t m) ^ (σ - 2) * τ ^ 2 * ((T - t (k + 1)) ^ (-α) - (T - t k) ^ (-α)) := by
      intro k hk
      have hmk : m ≤ k := (Finset.mem_Ico.mp hk).1
      have hkn : k < n - 1 := (Finset.mem_Ico.mp hk).2
      have htk_rpow : (t k) ^ (σ - 2) ≤ (t m) ^ (σ - 2) :=
        Real.rpow_le_rpow_of_nonpos htm_pos
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hmk) hτ.le) (by linarith)
      have hdiff_nn : 0 ≤ (T - t (k + 1)) ^ (-α) - (T - t k) ^ (-α) := by
        have hkt_T : t (k + 1) < T := by
          dsimp only [t, T]
          exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : k + 1 < n)) hτ
        linarith [Real.rpow_le_rpow_of_nonpos (by linarith : 0 < T - t (k + 1))
          (by linarith [htk_sub k] : T - t (k + 1) ≤ T - t k) (by linarith : -α ≤ 0)]
      exact (hF_hist k (by omega) (by omega)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htk_rpow hCt) (sq_nonneg τ))
          hdiff_nn)
    have htele : ∑ k ∈ Finset.Ico m (n - 1), ((T - t (k + 1)) ^ (-α) - (T - t k) ^ (-α)) ≤
        τ ^ (-α) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hrew : ∑ j ∈ Finset.range (n - 1 - m),
          ((T - t (m + j + 1)) ^ (-α) - (T - t (m + j)) ^ (-α)) =
          (T - t (m + (n - 1 - m))) ^ (-α) - (T - t m) ^ (-α) := by
        simpa [add_assoc] using Finset.sum_range_sub (fun j ↦ (T - t (m + j)) ^ (-α)) (n - 1 - m)
      rw [hrew, show m + (n - 1 - m) = n - 1 by omega,
        show T - t (n - 1) = τ by
          dsimp only [T, t]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring]
      have htm_le_T : t m ≤ T := by
        dsimp only [t, T]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m ≤ n)) hτ.le
      linarith [Real.rpow_nonneg (sub_nonneg.mpr htm_le_T) (-α)]
    have hm_rpow : (m : ℝ) ^ (σ - 2) ≤ (2 : ℝ) ^ (2 - σ) * (n : ℝ) ^ (σ - 2) := by
      have hhalf : (n : ℝ) / 2 ≤ (m : ℝ) := by
        have : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * m)
        linarith
      simpa [show -(σ - 2) = 2 - σ by ring] using
        rpow_le_const_mul_rpow hn_pos (by norm_num : (0 : ℝ) < 2) (by linarith : σ - 2 ≤ 0) hhalf
    have hτ_comb : τ ^ (σ - 2) * τ ^ 2 * τ ^ (-α) = τ ^ (σ - α) := by
      calc τ ^ (σ - 2) * τ ^ 2 * τ ^ (-α)
          = τ ^ (σ - 2) * τ ^ (2 : ℝ) * τ ^ (-α) := by rw [Real.rpow_two]
        _ = τ ^ (σ - 2 + 2 + -α) := by rw [← Real.rpow_add hτ, ← Real.rpow_add hτ]
        _ = τ ^ (σ - α) := by congr 1; ring
    calc |∑ k ∈ Finset.Ico m (n - 1), F k|
        ≤ C_t * (t m) ^ (σ - 2) * τ ^ 2 * τ ^ (-α) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left htele (by positivity)
      _ = C_t * τ ^ (σ - α) * (m : ℝ) ^ (σ - 2) := by
          dsimp only [t]; rw [Real.mul_rpow hm_pos.le hτ.le, ← hτ_comb]; ring
      _ ≤ (2 : ℝ) ^ (2 - σ) * C_t * τ ^ (σ - α) * (n : ℝ) ^ (σ - 2) := by
          have := mul_le_mul_of_nonneg_left hm_rpow (by positivity : 0 ≤ C_t * τ ^ (σ - α))
          exact this.trans_eq (by ring)
  have hF_last : |F (n - 1)| ≤
      ((2 : ℝ) ^ (2 - σ) / (1 - α)) * C_t * τ ^ (σ - α) * (n : ℝ) ^ (σ - 2) := by
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have ht_pos : 0 < t (n - 1) := mul_pos hnm1_pos hτ
    have hTnm1 : T - t (n - 1) = τ := by
      dsimp only [T, t]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
    have ht_eq : t ((n - 1) + 1) = T := by
      dsimp only [T, t]; rw [show n - 1 + 1 = n by omega]
    have hsub_last : Icc (t (n - 1)) T ⊆ S := fun x hx ↦ ⟨ht_pos.trans_le hx.1, hx.2⟩
    have hlast := abs_last_subinterval_integral_le hα1 (by linarith : t (n - 1) < T) Subset.rfl
      (fun x hx ↦ (hv_has x (hsub_last hx)).mono hsub_last)
      (fun x hx ↦ (hg_has x (hsub_last hx)).mono hsub_last) (hg2_cont.mono hsub_last)
      (fun x hx ↦ (hg2_le x (hsub_last hx)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht_pos hx.1 (by linarith)) hCt))
    rw [hTnm1] at hlast
    have hnm1_rpow : ((n - 1 : ℕ) : ℝ) ^ (σ - 2) ≤ (2 : ℝ) ^ (2 - σ) * (n : ℝ) ^ (σ - 2) := by
      have hhalf : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
        have : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - 1))
        linarith
      simpa [show -(σ - 2) = 2 - σ by ring] using
        rpow_le_const_mul_rpow hn_pos (by norm_num : (0 : ℝ) < 2) (by linarith : σ - 2 ≤ 0) hhalf
    have hτ_comb : τ ^ (σ - 2) * τ ^ (2 - α) = τ ^ (σ - α) := by
      rw [← Real.rpow_add hτ, show σ - 2 + (2 - α) = σ - α by ring]
    calc |F (n - 1)|
        ≤ C_t * (t (n - 1)) ^ (σ - 2) * τ ^ (2 - α) / (1 - α) := by simpa [F, ht_eq] using hlast
      _ = (C_t / (1 - α)) * τ ^ (σ - α) * ((n - 1 : ℕ) : ℝ) ^ (σ - 2) := by
          dsimp only [t]; rw [Real.mul_rpow hnm1_pos.le hτ.le, ← hτ_comb]; ring
      _ ≤ ((2 : ℝ) ^ (2 - σ) / (1 - α)) * C_t * τ ^ (σ - α) * (n : ℝ) ^ (σ - 2) := by
          have := mul_le_mul_of_nonneg_left hnm1_rpow
            (by positivity : 0 ≤ C_t / (1 - α) * τ ^ (σ - α))
          exact this.trans_eq (by ring)
  rw [caputoL1Residual_eq_sum_integral_singular hα1 hσ0 hτ hn hv_smooth hd1]
  change |1 / Real.Gamma (1 - α) * ∑ k ∈ Finset.range n, F k| ≤ _
  rw [abs_mul, abs_of_pos (div_pos one_pos hG1), hsplit]
  have hsum_abs : |F 0 + (∑ k ∈ Finset.Ico 1 m, F k) +
      (∑ k ∈ Finset.Ico m (n - 1), F k) + F (n - 1)| ≤
      |F 0| + |∑ k ∈ Finset.Ico 1 m, F k| + |∑ k ∈ Finset.Ico m (n - 1), F k| + |F (n - 1)| := by
    have h1 := abs_add_le (F 0 + (∑ k ∈ Finset.Ico 1 m, F k) +
      (∑ k ∈ Finset.Ico m (n - 1), F k)) (F (n - 1))
    have h2 := abs_add_le (F 0 + ∑ k ∈ Finset.Ico 1 m, F k) (∑ k ∈ Finset.Ico m (n - 1), F k)
    have h3 := abs_add_le (F 0) (∑ k ∈ Finset.Ico 1 m, F k)
    linarith
  have htotal : |F 0 + (∑ k ∈ Finset.Ico 1 m, F k) +
      (∑ k ∈ Finset.Ico m (n - 1), F k) + F (n - 1)| ≤
      C_t * τ ^ (σ - α) *
        (((2 * α * (2 : ℝ) ^ (α + 1) / σ) + (α * (3 : ℝ) ^ (1 + α)) * S_mid) *
            (n : ℝ) ^ (-(1 + α)) +
          ((2 : ℝ) ^ (2 - σ) + (2 : ℝ) ^ (2 - σ) / (1 - α)) * (n : ℝ) ^ (σ - 2)) := by
    linarith
  exact (mul_le_mul_of_nonneg_left htotal (div_pos one_pos hG1).le).trans_eq (by ring)

/-! ### Lemma 2.1: Sharp Pointwise-in-Time L1 Truncation Error -/

/-- **Lemma 2.1 (case $0 < \sigma < 1$)** of Li, Qin, and Zhang (`arXiv:2101.04554`, eq. (2.5)):
for $0 < \alpha < 1$, $0 < \sigma < 1$, and $C_t \ge 0$, there exists $C > 0$ depending only on
$\alpha, \sigma, C_t$ such that for every step size $\tau > 0$, index $n \ge 1$, and
$v \in C([0, n\tau]) \cap C^2((0, n\tau])$ satisfying $|v^{(m)}(t)| \le C_t t^{\sigma - m}$
($m = 1, 2$),
$$|R^n(v)| \le C \tau^{\sigma - \alpha} n^{-\min(1 + \alpha, 2 - \sigma)}.$$ -/
theorem lemma_2_1_lt_one {α σ C_t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hCt : 0 ≤ C_t) :
    ∃ C > 0, ∀ (τ : ℝ), 0 < τ → ∀ (n : ℕ), 1 ≤ n →
      ∀ (v : ℝ → ℝ),
        ContinuousOn v (Icc 0 ((n : ℝ) * τ)) →
        ContDiffOn ℝ 2 v (Ioc 0 ((n : ℝ) * τ)) →
        (∀ t ∈ Ioc 0 ((n : ℝ) * τ), |deriv v t| ≤ C_t * t ^ (σ - 1)) →
        (∀ t ∈ Ioc 0 ((n : ℝ) * τ), |iteratedDeriv 2 v t| ≤ C_t * t ^ (σ - 2)) →
        |caputoL1Residual α τ v n| ≤
          C * τ ^ (σ - α) * (n : ℝ) ^ (-(min (1 + α) (2 - σ))) := by
  let A : ℝ := 2 * α * (2 : ℝ) ^ (α + 1) / σ + α * (3 : ℝ) ^ (1 + α) * (1 + 1 / (1 - σ))
  let B : ℝ := (2 : ℝ) ^ (2 - σ) + (2 : ℝ) ^ (2 - σ) / (1 - α)
  let C₁ : ℝ := Real.Gamma σ / Real.Gamma (σ + 1 - α) + 1 / (σ * Real.Gamma (2 - α))
  let C₂ : ℝ := (1 / Real.Gamma (1 - α)) * (A + B)
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hGσ : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ0
  have hGσα : 0 < Real.Gamma (σ + 1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hA_nn : 0 ≤ A := by
    dsimp only [A]
    have : 0 < 1 - σ := by linarith
    positivity
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have : 0 < 1 - α := by linarith
    positivity
  have hC1_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC2_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  refine ⟨1 + C_t * (C₁ + C₂), by positivity, fun τ hτ n hn v hv_cont hv_smooth hd1 hd2 ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h1 := caputoL1Residual_one_le hα1 hσ0 hCt hτ
      (by simpa using hv_cont) (by simpa using hv_smooth) (by simpa using hd1)
    rw [Nat.cast_one, Real.one_rpow, mul_one]
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hτ.le _))
  · have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow1 : (n : ℝ) ^ (-(1 + α)) ≤ (n : ℝ) ^ (-(min (1 + α) (2 - σ))) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (neg_le_neg (min_le_left _ _))
    have hpow2 : (n : ℝ) ^ (σ - 2) ≤ (n : ℝ) ^ (-(min (1 + α) (2 - σ))) := by
      rw [show σ - 2 = -(2 - σ) by ring]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (neg_le_neg (min_le_right _ _))
    have h2 := caputoL1Residual_ge_two_le hα0 hα1 hσ0 (by linarith) hCt hτ (by omega)
      hv_cont hv_smooth hd1 hd2 (sum_rpow_sub_two_lt_one hσ1 ((n + 1) / 2))
    have hcomb : A * (n : ℝ) ^ (-(1 + α)) + B * (n : ℝ) ^ (σ - 2) ≤
        (A + B) * (n : ℝ) ^ (-(min (1 + α) (2 - σ))) := by
      conv_rhs => rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hpow1 hA_nn)
        (mul_le_mul_of_nonneg_left hpow2 hB_nn)
    refine h2.trans ?_
    calc 1 / Real.Gamma (1 - α) * C_t * τ ^ (σ - α) *
          (A * (n : ℝ) ^ (-(1 + α)) + B * (n : ℝ) ^ (σ - 2))
        ≤ 1 / Real.Gamma (1 - α) * C_t * τ ^ (σ - α) *
            ((A + B) * (n : ℝ) ^ (-(min (1 + α) (2 - σ)))) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = (C_t * C₂) * τ ^ (σ - α) * (n : ℝ) ^ (-(min (1 + α) (2 - σ))) := by
          dsimp only [C₂]; ring
      _ ≤ (1 + C_t * (C₁ + C₂)) * τ ^ (σ - α) * (n : ℝ) ^ (-(min (1 + α) (2 - σ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hτ.le _))
            (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- **Lemma 2.1 (case $1 < \sigma \le 2$)** of Li, Qin, and Zhang (`arXiv:2101.04554`, eq. (2.5)):
for $0 < \alpha < 1$, $1 < \sigma \le 2$, and $C_t \ge 0$, there exists $C > 0$ depending only on
$\alpha, \sigma, C_t$ such that for every step size $\tau > 0$, index $n \ge 1$, and
$v \in C([0, n\tau]) \cap C^2((0, n\tau])$ satisfying $|v^{(m)}(t)| \le C_t t^{\sigma - m}$
($m = 1, 2$),
$$|R^n(v)| \le C \tau^{\sigma - \alpha} n^{-2 + \sigma}.$$ -/
theorem lemma_2_1_gt_one {α σ C_t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hCt : 0 ≤ C_t) :
    ∃ C > 0, ∀ (τ : ℝ), 0 < τ → ∀ (n : ℕ), 1 ≤ n →
      ∀ (v : ℝ → ℝ),
        ContinuousOn v (Icc 0 ((n : ℝ) * τ)) →
        ContDiffOn ℝ 2 v (Ioc 0 ((n : ℝ) * τ)) →
        (∀ t ∈ Ioc 0 ((n : ℝ) * τ), |deriv v t| ≤ C_t * t ^ (σ - 1)) →
        (∀ t ∈ Ioc 0 ((n : ℝ) * τ), |iteratedDeriv 2 v t| ≤ C_t * t ^ (σ - 2)) →
        |caputoL1Residual α τ v n| ≤
          C * τ ^ (σ - α) * (n : ℝ) ^ (-2 + σ) := by
  have hσ0 : 0 < σ := by linarith
  let A₁ : ℝ := 2 * α * (2 : ℝ) ^ (α + 1) / σ
  let A₂ : ℝ := α * (3 : ℝ) ^ (1 + α) / (σ - 1)
  let B : ℝ := (2 : ℝ) ^ (2 - σ) + (2 : ℝ) ^ (2 - σ) / (1 - α)
  let C₁ : ℝ := Real.Gamma σ / Real.Gamma (σ + 1 - α) + 1 / (σ * Real.Gamma (2 - α))
  let C₂ : ℝ := (1 / Real.Gamma (1 - α)) * (A₁ + A₂ + B)
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hGσ : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ0
  have hGσα : 0 < Real.Gamma (σ + 1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hA1_nn : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have hA2_nn : 0 ≤ A₂ := by
    dsimp only [A₂]
    have : 0 < σ - 1 := by linarith
    positivity
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have : 0 < 1 - α := by linarith
    positivity
  have hC1_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC2_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  refine ⟨1 + C_t * (C₁ + C₂), by positivity, fun τ hτ n hn v hv_cont hv_smooth hd1 hd2 ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h1 := caputoL1Residual_one_le hα1 hσ0 hCt hτ
      (by simpa using hv_cont) (by simpa using hv_smooth) (by simpa using hd1)
    rw [Nat.cast_one, Real.one_rpow, mul_one]
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hτ.le _))
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 := caputoL1Residual_ge_two_le hα0 hα1 hσ0 hσ2 hCt hτ (by omega)
      hv_cont hv_smooth hd1 hd2
      (sum_rpow_sub_two_gt_one hσ1 hσ2 (by omega : (n + 1) / 2 ≤ n))
    have hpow1 : (n : ℝ) ^ (-(1 + α)) ≤ (n : ℝ) ^ (-2 + σ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hpow2 : (n : ℝ) ^ (σ - 1) * (n : ℝ) ^ (-(1 + α)) ≤ (n : ℝ) ^ (-2 + σ) := by
      rw [← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hinner : (A₁ + α * (3 : ℝ) ^ (1 + α) * ((n : ℝ) ^ (σ - 1) / (σ - 1))) *
          (n : ℝ) ^ (-(1 + α)) + B * (n : ℝ) ^ (σ - 2) ≤
        (A₁ + A₂ + B) * (n : ℝ) ^ (-2 + σ) := by
      have hterm1 := mul_le_mul_of_nonneg_left hpow1 hA1_nn
      have hterm2 : α * (3 : ℝ) ^ (1 + α) * ((n : ℝ) ^ (σ - 1) / (σ - 1)) * (n : ℝ) ^ (-(1 + α)) ≤
          A₂ * (n : ℝ) ^ (-2 + σ) := by
        rw [show α * (3 : ℝ) ^ (1 + α) * ((n : ℝ) ^ (σ - 1) / (σ - 1)) * (n : ℝ) ^ (-(1 + α)) =
            A₂ * ((n : ℝ) ^ (σ - 1) * (n : ℝ) ^ (-(1 + α))) by dsimp only [A₂]; ring]
        exact mul_le_mul_of_nonneg_left hpow2 hA2_nn
      rw [show σ - 2 = -2 + σ by ring]
      linarith
    refine h2.trans ?_
    calc 1 / Real.Gamma (1 - α) * C_t * τ ^ (σ - α) *
          ((A₁ + α * (3 : ℝ) ^ (1 + α) * ((n : ℝ) ^ (σ - 1) / (σ - 1))) * (n : ℝ) ^ (-(1 + α)) +
            B * (n : ℝ) ^ (σ - 2))
        ≤ 1 / Real.Gamma (1 - α) * C_t * τ ^ (σ - α) * ((A₁ + A₂ + B) * (n : ℝ) ^ (-2 + σ)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (C_t * C₂) * τ ^ (σ - α) * (n : ℝ) ^ (-2 + σ) := by dsimp only [C₂]; ring
      _ ≤ (1 + C_t * (C₁ + C₂)) * τ ^ (σ - α) * (n : ℝ) ^ (-2 + σ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hτ.le _))
            (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- **Lemma 2.1 (combined)** of Li, Qin, and Zhang (`arXiv:2101.04554`, eq. (2.5)):
sharp pointwise-in-time truncation error bound for the Caputo L1 scheme on both regimes
$\sigma \in (0, 1)$ and $\sigma \in (1, 2]$. -/
theorem lemma_2_1 {α σ C_t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ : (0 < σ ∧ σ < 1) ∨ (1 < σ ∧ σ ≤ 2)) (hCt : 0 ≤ C_t) :
    ∃ C > 0, ∀ (τ : ℝ), 0 < τ → ∀ (n : ℕ), 1 ≤ n →
      ∀ (v : ℝ → ℝ),
        ContinuousOn v (Icc 0 ((n : ℝ) * τ)) →
        ContDiffOn ℝ 2 v (Ioc 0 ((n : ℝ) * τ)) →
        (∀ t ∈ Ioc 0 ((n : ℝ) * τ), |deriv v t| ≤ C_t * t ^ (σ - 1)) →
        (∀ t ∈ Ioc 0 ((n : ℝ) * τ), |iteratedDeriv 2 v t| ≤ C_t * t ^ (σ - 2)) →
        |caputoL1Residual α τ v n| ≤
          C * τ ^ (σ - α) *
            if σ < 1 then (n : ℝ) ^ (-(min (1 + α) (2 - σ))) else (n : ℝ) ^ (-2 + σ) := by
  rcases hσ with ⟨hσ0, hσ1⟩ | ⟨hσ1, hσ2⟩
  · obtain ⟨C, hC, hbd⟩ := lemma_2_1_lt_one hα0 hα1 hσ0 hσ1 hCt
    refine ⟨C, hC, fun τ hτ n hn v h1 h2 h3 h4 ↦ ?_⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hσ1 h]
    exact hbd τ hτ n hn v h1 h2 h3 h4
  · obtain ⟨C, hC, hbd⟩ := lemma_2_1_gt_one hα0 hα1 hσ1 hσ2 hCt
    refine ⟨C, hC, fun τ hτ n hn v h1 h2 h3 h4 ↦ ?_⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hσ1.le)]
    exact hbd τ hτ n hn v h1 h2 h3 h4

/-! ### Central Finite Difference Error (1D) -/

/-- Fourth-order Taylor error bound for the 1D central second-order finite difference:
for $g \in C^4([a, b])$ with $|g^{(4)}| \le C_x$ on $[a, b]$ and
$[x_0 - h, x_0 + h] \subseteq [a, b]$,
$$\left|\frac{g(x_0 - h) - 2 g(x_0) + g(x_0 + h)}{h^2} - g''(x_0)\right|
  \le \frac{C_x}{12} h^2.$$ -/
theorem central_diff_error_1d {g : ℝ → ℝ} {a b x₀ h C_x : ℝ}
    (hh : 0 < h) (hlo : a ≤ x₀ - h) (hhi : x₀ + h ≤ b)
    (hg : ContDiffOn ℝ 4 g (Icc a b))
    (hbd : ∀ s ∈ Icc a b, |iteratedDeriv 4 g s| ≤ C_x) :
    |(g (x₀ - h) - 2 * g x₀ + g (x₀ + h)) / h ^ 2 - iteratedDeriv 2 g x₀| ≤
      C_x / 12 * h ^ 2 := by
  have hg_at : ContDiffAt ℝ 4 g x₀ := hg.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have hsub_r : uIcc x₀ (x₀ + h) ⊆ Icc a b := by
    rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) hhi
  have hsub_l : uIcc x₀ (x₀ - h) ⊆ Icc a b := by
    rw [uIcc_of_ge (by linarith)]; exact Icc_subset_Icc hlo (by linarith)
  have hne_r : x₀ ≠ x₀ + h := by linarith
  have hne_l : x₀ ≠ x₀ - h := by linarith
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3)
    hne_r (hg.mono hsub_r)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3)
    hne_l (hg.mono hsub_l)
  have hideriv_eq : ∀ {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hx₀s : x₀ ∈ s) (k : ℕ) (hk : k ≤ 3),
      iteratedDerivWithin k g s x₀ = iteratedDeriv k g x₀ := by
    intro s hs hx₀s k hk
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hs (hg_at.of_le (by norm_cast; omega)) hx₀s]
  have hur : UniqueDiffOn ℝ (uIcc x₀ (x₀ + h)) := uniqueDiffOn_uIcc hne_r
  have hul : UniqueDiffOn ℝ (uIcc x₀ (x₀ - h)) := uniqueDiffOn_uIcc hne_l
  have ht_r : taylorWithinEval g 3 (uIcc x₀ (x₀ + h)) x₀ (x₀ + h) =
      g x₀ + h * iteratedDeriv 1 g x₀ + (h ^ 2 / 2) * iteratedDeriv 2 g x₀ +
        (h ^ 3 / 6) * iteratedDeriv 3 g x₀ := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, smul_eq_mul,
      hideriv_eq hur left_mem_uIcc 1 (by omega), hideriv_eq hur left_mem_uIcc 2 (by omega),
      hideriv_eq hur left_mem_uIcc 3 (by omega), Nat.factorial]
    ring
  have ht_l : taylorWithinEval g 3 (uIcc x₀ (x₀ - h)) x₀ (x₀ - h) =
      g x₀ - h * iteratedDeriv 1 g x₀ + (h ^ 2 / 2) * iteratedDeriv 2 g x₀ -
        (h ^ 3 / 6) * iteratedDeriv 3 g x₀ := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, smul_eq_mul,
      hideriv_eq hul left_mem_uIcc 1 (by omega), hideriv_eq hul left_mem_uIcc 2 (by omega),
      hideriv_eq hul left_mem_uIcc 3 (by omega), Nat.factorial]
    ring
  rw [ht_r] at hξ₁_eq; rw [ht_l] at hξ₂_eq
  have hsum : (g (x₀ - h) - 2 * g x₀ + g (x₀ + h)) / h ^ 2 - iteratedDeriv 2 g x₀ =
      (iteratedDeriv 4 g ξ₁ + iteratedDeriv 4 g ξ₂) * h ^ 2 / 24 := by
    have hfac : ((4 : ℕ)! : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [show (3 + 1 : ℕ) = 4 by rfl, hfac] at hξ₁_eq hξ₂_eq
    have h1 : x₀ + h - x₀ = h := by ring
    have h2 : x₀ - h - x₀ = -h := by ring
    rw [h1] at hξ₁_eq; rw [h2] at hξ₂_eq
    have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
    field_simp [hh2]
    linarith
  have hξ₁_ab : ξ₁ ∈ Icc a b := hsub_r (Ioo_subset_Icc_self hξ₁_mem)
  have hξ₂_ab : ξ₂ ∈ Icc a b := hsub_l (Ioo_subset_Icc_self hξ₂_mem)
  rw [hsum, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hh),
    abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  calc |iteratedDeriv 4 g ξ₁ + iteratedDeriv 4 g ξ₂| * h ^ 2 / 24
      ≤ (|iteratedDeriv 4 g ξ₁| + |iteratedDeriv 4 g ξ₂|) * h ^ 2 / 24 := by
        gcongr; exact abs_add_le _ _
    _ ≤ (C_x + C_x) * h ^ 2 / 24 := by
        gcongr
        · exact hbd ξ₁ hξ₁_ab
        · exact hbd ξ₂ hξ₂_ab
    _ = C_x / 12 * h ^ 2 := by ring

private lemma gridExt_shift_minus_eq_coordSlice {d M : ℕ} {α σ Ldom T C_t C_x : ℝ}
    {f : ℝ → ℝ} {u0 : (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → ℝ → ℝ}
    (hsol : IsSubdiffusionSolution α σ Ldom T C_t C_x f u0 u)
    (hL : 0 < Ldom) (hM : 2 ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T)
    (i : InteriorGrid d M) (j : Fin d) :
    gridExt (fun k ↦ u (gridPoint Ldom M k) t)
        (Function.update (interiorToInt i) j (interiorToInt i j - 1)) =
      coordSlice (fun y ↦ u y t) (gridPoint Ldom M i) j
        (gridPoint Ldom M i j - Ldom / (M : ℝ)) := by
  let idx := Function.update (interiorToInt i) j (interiorToInt i j - 1)
  by_cases hj0 : (i j).1 = 0
  · have hnot : ¬ ∀ l, 1 ≤ idx l ∧ idx l ≤ (M - 1 : ℕ) := by
      intro hall
      have h1 := (hall j).1
      dsimp only [idx] at h1
      rw [Function.update_self, interiorToInt_apply, hj0] at h1
      omega
    have hcoord0 : gridPoint Ldom M i j - Ldom / (M : ℝ) = 0 := by
      rw [gridPoint_apply, hj0]; push_cast; ring
    have hbdry : Function.update (gridPoint Ldom M i) j 0 ∈ boxBoundary d Ldom := by
      rw [mem_boxBoundary_iff, mem_closedBoxDomain_iff, mem_boxDomain_iff]
      refine ⟨fun l ↦ ?_, fun hall ↦ ?_⟩
      · by_cases hlj : l = j
        · subst hlj; rw [Function.update_self]; exact ⟨le_rfl, hL.le⟩
        · rw [Function.update_of_ne hlj]
          exact Ioo_subset_Icc_self (mem_boxDomain_iff.mp (gridPoint_mem_boxDomain hL hM i) l)
      · have h0 := hall j
        rw [Function.update_self] at h0
        exact lt_irrefl 0 h0.1
    rw [gridExt_of_not_mem _ idx hnot, coordSlice_apply, hcoord0, hsol.bdry _ hbdry t ht]
  · have hall : ∀ l, 1 ≤ idx l ∧ idx l ≤ (M - 1 : ℕ) := by
      intro l
      dsimp only [idx]
      by_cases hlj : l = j
      · subst hlj; rw [Function.update_self, interiorToInt_apply]; have := (i l).2; omega
      · rw [Function.update_of_ne hlj, interiorToInt_apply]; have := (i l).2; omega
    rw [gridExt_of_mem _ idx hall, coordSlice_apply]
    congr 1
    funext l
    by_cases hlj : l = j
    · subst hlj
      rw [Function.update_self, gridPoint_apply, gridPoint_apply]
      dsimp only
      have hidx : (idx l - 1).toNat + 1 = (i l).1 := by
        dsimp only [idx]; rw [Function.update_self, interiorToInt_apply]; omega
      rw [hidx]; push_cast; ring
    · rw [Function.update_of_ne hlj, gridPoint_apply, gridPoint_apply]
      dsimp only
      have hidx : (idx l - 1).toNat = (i l).1 := by
        dsimp only [idx]; rw [Function.update_of_ne hlj, interiorToInt_apply]; omega
      rw [hidx]

private lemma gridExt_shift_plus_eq_coordSlice {d M : ℕ} {α σ Ldom T C_t C_x : ℝ}
    {f : ℝ → ℝ} {u0 : (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → ℝ → ℝ}
    (hsol : IsSubdiffusionSolution α σ Ldom T C_t C_x f u0 u)
    (hL : 0 < Ldom) (hM : 2 ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T)
    (i : InteriorGrid d M) (j : Fin d) :
    gridExt (fun k ↦ u (gridPoint Ldom M k) t)
        (Function.update (interiorToInt i) j (interiorToInt i j + 1)) =
      coordSlice (fun y ↦ u y t) (gridPoint Ldom M i) j
        (gridPoint Ldom M i j + Ldom / (M : ℝ)) := by
  let idx := Function.update (interiorToInt i) j (interiorToInt i j + 1)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  by_cases hjtop : (i j).1 + 2 = M
  · have hnot : ¬ ∀ l, 1 ≤ idx l ∧ idx l ≤ (M - 1 : ℕ) := by
      intro hall
      have h2 := (hall j).2
      dsimp only [idx] at h2
      rw [Function.update_self, interiorToInt_apply] at h2
      omega
    have hcoordL : gridPoint Ldom M i j + Ldom / (M : ℝ) = Ldom := by
      rw [gridPoint_apply]
      have hcast : (((i j).1 + 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hjtop
      calc (((i j).1 + 1 : ℕ) : ℝ) * (Ldom / (M : ℝ)) + Ldom / (M : ℝ)
          = ((((i j).1 + 1 : ℕ) : ℝ) + 1) * (Ldom / (M : ℝ)) := by ring
        _ = (M : ℝ) * (Ldom / (M : ℝ)) := by rw [hcast]
        _ = Ldom := mul_div_cancel₀ Ldom hMpos.ne'
    have hbdry : Function.update (gridPoint Ldom M i) j Ldom ∈ boxBoundary d Ldom := by
      rw [mem_boxBoundary_iff, mem_closedBoxDomain_iff, mem_boxDomain_iff]
      refine ⟨fun l ↦ ?_, fun hall ↦ ?_⟩
      · by_cases hlj : l = j
        · subst hlj; rw [Function.update_self]; exact ⟨hL.le, le_rfl⟩
        · rw [Function.update_of_ne hlj]
          exact Ioo_subset_Icc_self (mem_boxDomain_iff.mp (gridPoint_mem_boxDomain hL hM i) l)
      · have hL' := hall j
        rw [Function.update_self] at hL'
        exact lt_irrefl Ldom hL'.2
    rw [gridExt_of_not_mem _ idx hnot, coordSlice_apply, hcoordL, hsol.bdry _ hbdry t ht]
  · have hall : ∀ l, 1 ≤ idx l ∧ idx l ≤ (M - 1 : ℕ) := by
      intro l
      dsimp only [idx]
      by_cases hlj : l = j
      · subst hlj; rw [Function.update_self, interiorToInt_apply]; have := (i l).2; omega
      · rw [Function.update_of_ne hlj, interiorToInt_apply]; have := (i l).2; omega
    rw [gridExt_of_mem _ idx hall, coordSlice_apply]
    congr 1
    funext l
    by_cases hlj : l = j
    · subst hlj
      rw [Function.update_self, gridPoint_apply, gridPoint_apply]
      dsimp only
      have hidx : (idx l - 1).toNat = (i l).1 + 1 := by
        dsimp only [idx]; rw [Function.update_self, interiorToInt_apply]; omega
      rw [hidx]; push_cast; ring
    · rw [Function.update_of_ne hlj, gridPoint_apply, gridPoint_apply]
      dsimp only
      have hidx : (idx l - 1).toNat = (i l).1 := by
        dsimp only [idx]; rw [Function.update_of_ne hlj, interiorToInt_apply]; omega
      rw [hidx]

/-- **Spatial central finite difference truncation error** (eq. (2.1) of `main.tex`):
for any exact solution `u` satisfying `IsSubdiffusionSolution` with spatial $C^4$ bound $C_x$,
at every interior grid point $x_i \in \Omega$ and time $t \in [0, T]$,
$$|\Delta u(x_i, t) - \Delta_h u(x_i, t)| \le \frac{d C_x}{12} h^2, \qquad
  h = L_{\mathrm{dom}} / M.$$ -/
theorem spatial_truncation_error {d M : ℕ} {α σ Ldom T C_t C_x : ℝ}
    {f : ℝ → ℝ} {u0 : (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → ℝ → ℝ}
    (hsol : IsSubdiffusionSolution α σ Ldom T C_t C_x f u0 u)
    (hL : 0 < Ldom) (hM : 2 ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : InteriorGrid d M) :
    |spatialLaplacian (fun y ↦ u y t) (gridPoint Ldom M i) -
      discreteLaplacian (Ldom / (M : ℝ)) (fun k ↦ u (gridPoint Ldom M k) t) i| ≤
      (d : ℝ) * C_x / 12 * (Ldom / (M : ℝ)) ^ 2 := by
  let h : ℝ := Ldom / (M : ℝ)
  let x : Fin d → ℝ := gridPoint Ldom M i
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hh : 0 < h := div_pos hL hMpos
  have hx_mem : x ∈ boxDomain d Ldom := gridPoint_mem_boxDomain hL hM i
  rw [spatialLaplacian_def, discreteLaplacian_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hdir : ∀ j : Fin d,
      |iteratedDeriv 2 (coordSlice (fun y ↦ u y t) x j) (x j) -
        centralDiffDir h (fun k ↦ u (gridPoint Ldom M k) t) i j| ≤ C_x / 12 * h ^ 2 := by
    intro j
    let g : ℝ → ℝ := coordSlice (fun y ↦ u y t) x j
    have hcd : centralDiffDir h (fun k ↦ u (gridPoint Ldom M k) t) i j =
        (g (x j - h) - 2 * g (x j) + g (x j + h)) / h ^ 2 := by
      rw [centralDiffDir_def, gridExt_shift_minus_eq_coordSlice hsol hL hM ht i j,
        gridExt_shift_plus_eq_coordSlice hsol hL hM ht i j]
      have hgx : g (x j) = u x t := by simp [g]
      rw [hgx]
    have hlo : 0 ≤ x j - h := by
      dsimp only [x, h]
      rw [gridPoint_apply]
      have : (((i j).1 + 1 : ℕ) : ℝ) * (Ldom / (M : ℝ)) - Ldom / (M : ℝ) =
          ((i j).1 : ℝ) * (Ldom / (M : ℝ)) := by push_cast; ring
      rw [this]
      positivity
    have hhi : x j + h ≤ Ldom := by
      dsimp only [x, h]
      rw [gridPoint_apply]
      have hij : (i j).1 + 2 ≤ M := by have := (i j).2; omega
      have hcast : (((i j).1 + 1 : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hij
      calc (((i j).1 + 1 : ℕ) : ℝ) * (Ldom / (M : ℝ)) + Ldom / (M : ℝ)
          = ((((i j).1 + 1 : ℕ) : ℝ) + 1) * (Ldom / (M : ℝ)) := by ring
        _ ≤ (M : ℝ) * (Ldom / (M : ℝ)) := mul_le_mul_of_nonneg_right hcast hh.le
        _ = Ldom := mul_div_cancel₀ Ldom hMpos.ne'
    rw [hcd, abs_sub_comm]
    exact central_diff_error_1d hh hlo hhi
      (hsol.smooth_space x hx_mem t ht j) (hsol.deriv4_space_bound x hx_mem t ht j)
  calc ∑ j : Fin d,
        |iteratedDeriv 2 (coordSlice (fun y ↦ u y t) x j) (x j) -
          centralDiffDir h (fun k ↦ u (gridPoint Ldom M k) t) i j|
      ≤ ∑ _j : Fin d, C_x / 12 * h ^ 2 := Finset.sum_le_sum fun j _ ↦ hdir j
    _ = (d : ℝ) * C_x / 12 * h ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end

end Papers.arxiv_2101_04554
