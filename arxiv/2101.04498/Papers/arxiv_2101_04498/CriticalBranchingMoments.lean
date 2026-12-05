module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. L. Krapivsky, S. Redner, "Immortal
   Branching Processes", arXiv:2101.04498, https://arxiv.org/abs/2101.04498, DOI:
   https://doi.org/10.1016/j.physa.2021.125853. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04498.CriticalBranching

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Critical Branching Process: Uniqueness, Moments, and Scaling Limit

This module formalizes the $\ell^1$-uniqueness of the master equation, the integer moments
$\langle m^k \rangle = \sum_{m \ge 1} m^k P_m(t)$ (Section 2, `main.tex:249-262`), and the
classical scaling limit $P_m(t) \simeq t^{-2} e^{-m / t}$ (`main.tex:416-420`) of
P. L. Krapivsky and S. Redner, *Immortal Branching Processes* (`arXiv:2101.04498`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2101_04498.eq_criticalBranchingProb_of_isCriticalBranchingSol`: full
  $\ell^1$-uniqueness of the infinite master system `\eqref{master}` with initial condition
  $P_m(0) = \delta_{m, 1}$.
- `Papers.arxiv_2101_04498.criticalBranchingMoment`: integer moments
  $\langle m^k \rangle = \sum_{m \ge 1} m^k P_m(t)$, exact low-order evaluations
  (`criticalBranchingMoment_zero`, `criticalBranchingMoment_one`, `criticalBranchingMoment_two`),
  continuity, and the general $k$-th moment differential recurrence
  (`hasDerivAt_criticalBranchingMoment`).
- `Papers.arxiv_2101_04498.tendsto_sq_mul_criticalBranchingProb_of_tendsto_div_nonneg` and
  `Papers.arxiv_2101_04498.tendsto_sq_mul_criticalBranchingProb_of_tendsto_div_pos`: scaling limit
  $t^2 P_{m(t)}(t) \to e^{-\mu}$ as $t \to \infty$ with $m(t) / t \to \mu$.

## Source correspondence

- `\label{sec:classic}` (`main.tex:218-263`):
  - `\eqref{master}` (`main.tex:224-231`): `eq_criticalBranchingProb_of_isCriticalBranchingSol`.
  - Unnumbered moment formulas (`main.tex:249-262`): `criticalBranchingMoment`,
    `criticalBranchingMoment_zero`, `criticalBranchingMoment_one`,
    `criticalBranchingMoment_two`, `hasDerivAt_criticalBranchingMoment`.
- Classical scaling comparison (`main.tex:416-420`):
  `tendsto_sq_mul_criticalBranchingProb_of_tendsto_div_nonneg`,
  `tendsto_sq_mul_criticalBranchingProb_of_tendsto_div_pos`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_04498

/-! ### 1. Full $\ell^1$-uniqueness of the critical branching master equation -/

private lemma hasDerivWithinAt_partialGenFun {D : ℕ → ℝ → ℝ} (hD : IsCriticalBranchingSol D)
    {F₀ z : ℝ → ℝ} {T : ℝ}
    (hF₀ : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt F₀ (D 1 t) (Set.Ici t) t)
    (hz : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt z (-((z t - 1) ^ 2)) (Set.Ici t) t)
    (N : ℕ) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    HasDerivWithinAt (fun s ↦ F₀ s + ∑ k ∈ Finset.range N, D (k + 1) s * z s ^ (k + 1))
      (((N + 1 : ℕ) : ℝ) * D (N + 1) t * z t ^ N - (N : ℝ) * D N t * z t ^ (N + 1))
      (Set.Ici t) t := by
  induction N with
  | zero => simpa using hF₀ t ht
  | succ K ih =>
    have hDK := ((isCriticalBranchingSol_def D).mp hD (K + 1) (by omega) t ht.1).mono
      (Set.Ici_subset_Ici.mpr ht.1)
    have hzK : HasDerivWithinAt (fun s ↦ z s ^ (K + 1))
        (((K + 1 : ℕ) : ℝ) * z t ^ K * (-((z t - 1) ^ 2))) (Set.Ici t) t := by
      simpa using (hz t ht).fun_pow (K + 1)
    rw [show (fun s ↦ F₀ s + ∑ k ∈ Finset.range (K + 1), D (k + 1) s * z s ^ (k + 1)) =
        fun s ↦ (F₀ s + ∑ k ∈ Finset.range K, D (k + 1) s * z s ^ (k + 1)) +
          D (K + 1) s * z s ^ (K + 1) by ext s; rw [Finset.sum_range_succ, add_assoc]]
    exact (ih.fun_add (hDK.fun_mul hzK)).congr_deriv (by push_cast; ring)

private lemma continuousOn_partialGenFun {D : ℕ → ℝ → ℝ} {F₀ z : ℝ → ℝ} {T : ℝ}
    (hF₀ : ContinuousOn F₀ (Set.Icc 0 T)) (hz : ContinuousOn z (Set.Icc 0 T))
    (hD : ∀ k : ℕ, 1 ≤ k → ContinuousOn (D k) (Set.Icc 0 T)) (N : ℕ) :
    ContinuousOn (fun s ↦ F₀ s + ∑ k ∈ Finset.range N, D (k + 1) s * z s ^ (k + 1))
      (Set.Icc 0 T) := by
  induction N with
  | zero => simpa using hF₀
  | succ K ih =>
    rw [show (fun s ↦ F₀ s + ∑ k ∈ Finset.range (K + 1), D (k + 1) s * z s ^ (k + 1)) =
        fun s ↦ (F₀ s + ∑ k ∈ Finset.range K, D (k + 1) s * z s ^ (k + 1)) +
          D (K + 1) s * z s ^ (K + 1) by ext s; rw [Finset.sum_range_succ, add_assoc]]
    exact ih.add ((hD (K + 1) (by omega)).mul (hz.pow (K + 1)))

private lemma eq_zero_of_powerSeries_eq_zero_Ioo {c : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hsum : Summable fun m ↦ |c m|) (hle : (∑' m : ℕ, |c m|) ≤ M)
    (hzero : ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2), (∑' m : ℕ, c m * w ^ m) = 0) :
    ∀ m : ℕ, c m = 0 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    apply abs_nonpos_iff.mp
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let w : ℝ := min (1 / 4) (ε / (M + 1))
    have hw_pos : 0 < w := lt_min (by norm_num) (by positivity)
    have hw_lt : w < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have hw_s : Summable (fun k : ℕ ↦ c k * w ^ k) :=
      Summable.of_norm_bounded hsum fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hw_pos.le k)]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hw_pos.le (by linarith))
    have hsplit := (hw_s.sum_add_tsum_nat_add (m + 1)).symm
    rw [hzero w ⟨hw_pos, hw_lt⟩, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul]),
      zero_add] at hsplit
    have hshift : Summable (fun k : ℕ ↦ |c (k + (m + 1))| * w) :=
      ((summable_nat_add_iff (m + 1)).mpr hsum).mul_right w
    have hdom : ∀ k : ℕ, ‖c (k + (m + 1)) * w ^ (k + 1)‖ ≤ |c (k + (m + 1))| * w := fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hw_pos.le _), pow_succ']
      have hw_pow : w ^ k ≤ 1 := pow_le_one₀ hw_pos.le (by linarith)
      calc |c (k + (m + 1))| * (w * w ^ k) = (|c (k + (m + 1))| * w) * w ^ k := by ring
        _ ≤ (|c (k + (m + 1))| * w) * 1 := mul_le_mul_of_nonneg_left hw_pow (by positivity)
        _ = |c (k + (m + 1))| * w := mul_one _
    have htail_s : Summable (fun k : ℕ ↦ c (k + (m + 1)) * w ^ (k + 1)) :=
      Summable.of_norm_bounded hshift hdom
    have hfactor : (∑' k : ℕ, c (k + (m + 1)) * w ^ (k + (m + 1))) =
        w ^ m * (c m + ∑' k : ℕ, c (k + (m + 1)) * w ^ (k + 1)) - c m * w ^ m := by
      have : (∑' k : ℕ, c (k + (m + 1)) * w ^ (k + (m + 1))) =
          w ^ m * ∑' k : ℕ, c (k + (m + 1)) * w ^ (k + 1) := by
        rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
      rw [this]; ring
    have hcm_eq : c m = -(∑' k : ℕ, c (k + (m + 1)) * w ^ (k + 1)) := by
      have hmul : w ^ m * (c m + ∑' k : ℕ, c (k + (m + 1)) * w ^ (k + 1)) = 0 := by linarith
      linarith [(mul_eq_zero.mp hmul).resolve_left (pow_ne_zero m hw_pos.ne')]
    have hnorm : |∑' k : ℕ, c (k + (m + 1)) * w ^ (k + 1)| ≤ M * w := by
      have h1 := (norm_tsum_le_tsum_norm htail_s.norm).trans
        (Summable.tsum_le_tsum hdom htail_s.norm hshift)
      rw [Real.norm_eq_abs, tsum_mul_right] at h1
      have h2 : (∑' k : ℕ, |c (k + (m + 1))|) ≤ M := by
        refine le_trans ?_ hle
        rw [← hsum.sum_add_tsum_nat_add (m + 1)]
        linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range (m + 1)) ↦ abs_nonneg (c i)]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hw_pos.le)
    rw [hcm_eq, abs_neg]
    have hw_le : w ≤ ε / (M + 1) := min_le_right _ _
    have hM_div : M * (ε / (M + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
    exact hnorm.trans ((mul_le_mul_of_nonneg_left hw_le hM).trans hM_div)

private lemma genFun_eq_zero_of_isCriticalBranchingSol {D : ℕ → ℝ → ℝ}
    (hD_sol : IsCriticalBranchingSol D) (hD_zero : ∀ k : ℕ, 1 ≤ k → D k 0 = 0)
    {t M : ℝ} (ht : 0 ≤ t)
    (hD_sum : ∀ s ∈ Set.Icc 0 t,
      Summable (fun n : ℕ ↦ |D (n + 1) s|) ∧ (∑' n : ℕ, |D (n + 1) s|) ≤ M)
    {F₀ : ℝ → ℝ} (hF₀_cont : Continuous F₀) (hF₀_0 : F₀ 0 = 0)
    (hF₀_Ico : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt F₀ (D 1 s) (Set.Ici s) s)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    F₀ t + (∑' k : ℕ, D (k + 1) t * w ^ (k + 1)) = 0 := by
  have hw0 : 0 < w := hw.1
  have hw1 : 0 < 1 - w := by linarith [hw.2]
  have hD_cont : ∀ k : ℕ, 1 ≤ k → ContinuousOn (D k) (Set.Ici 0) :=
    fun k hk s hs ↦ ((isCriticalBranchingSol_def D).mp hD_sol k hk s hs).continuousWithinAt
  let z : ℝ → ℝ := fun s ↦ 1 - (1 - w) / (1 + (1 - w) * (t - s))
  let r : ℝ := 1 - (1 - w) / (1 + (1 - w) * t)
  have hden_pos : 0 < 1 + (1 - w) * t := by positivity
  have hr0 : 0 ≤ r := sub_nonneg.mpr <| (div_le_one hden_pos).mpr <| by
    have : 0 ≤ (1 - w) * t + w := by positivity
    linarith
  have hr1 : r < 1 := by dsimp [r]; linarith [div_pos hw1 hden_pos]
  have hz_bounds : ∀ s ∈ Set.Icc 0 t, 0 ≤ z s ∧ z s ≤ r := fun s hs ↦ by
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have hds : 0 < 1 + (1 - w) * (t - s) := by positivity
    refine ⟨sub_nonneg.mpr ((div_le_one hds).mpr (by
      have : 0 ≤ (1 - w) * (t - s) + w := by positivity
      linarith)), ?_⟩
    have hsub_le : (1 - w) / (1 + (1 - w) * t) ≤ (1 - w) / (1 + (1 - w) * (t - s)) := by
      gcongr; nlinarith [hs.1]
    dsimp [z, r]; linarith
  have hz_cont : ContinuousOn z (Set.Icc 0 t) :=
    continuousOn_const.sub <| continuousOn_const.div
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))
      fun s hs ↦ by have : 0 ≤ t - s := sub_nonneg.mpr hs.2; positivity
  have hz_deriv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt z (-((z s - 1) ^ 2)) (Set.Ici s) s := by
    intro s hs
    have hds : 1 + (1 - w) * (t - s) ≠ 0 := by
      have : 0 ≤ t - s := sub_nonneg.mpr hs.2.le; positivity
    have hq : HasDerivAt (fun u ↦ 1 + (1 - w) * (t - u)) (-(1 - w)) s :=
      ((((hasDerivAt_id' s).const_sub t).const_mul (1 - w)).const_add 1).congr_deriv (by ring)
    exact ((hasDerivAt_const s (1 : ℝ)).fun_sub
      ((hasDerivAt_const s (1 - w)).fun_div hq hds)).hasDerivWithinAt.congr_deriv
      (by dsimp [z]; field_simp; ring)
  have hbound_N : ∀ N : ℕ, 1 ≤ N →
      |F₀ t + ∑ k ∈ Finset.range N, D (k + 1) t * w ^ (k + 1)| ≤
        ((2 * N + 1 : ℕ) : ℝ) * M * r ^ N * t := by
    intro N hN
    let S_N : ℝ → ℝ := fun s ↦ F₀ s + ∑ k ∈ Finset.range N, D (k + 1) s * z s ^ (k + 1)
    have hSN_cont : ContinuousOn S_N (Set.Icc 0 t) :=
      continuousOn_partialGenFun hF₀_cont.continuousOn hz_cont
        (fun k hk ↦ (hD_cont k hk).mono Set.Icc_subset_Ici_self) N
    have hSN_0 : ‖S_N 0‖ ≤ (0 : ℝ) := by
      have h0 : S_N 0 = 0 := by
        simp only [S_N, hF₀_0, zero_add]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hD_zero (k + 1) (by omega), zero_mul]
      simp [h0]
    have hSN_bound : ∀ s ∈ Set.Ico 0 t,
        ‖((N + 1 : ℕ) : ℝ) * D (N + 1) s * z s ^ N - (N : ℝ) * D N s * z s ^ (N + 1)‖ ≤
          0 * ‖S_N s‖ + ((2 * N + 1 : ℕ) : ℝ) * M * r ^ N := by
      intro s hs
      have hs_Icc : s ∈ Set.Icc 0 t := ⟨hs.1, hs.2.le⟩
      obtain ⟨hz0, hzr⟩ := hz_bounds s hs_Icc
      have hterm : ∀ k : ℕ, 1 ≤ k → |D k s| ≤ M := fun k hk ↦ by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
        exact ((hD_sum s hs_Icc).1.le_tsum n fun _ _ ↦ abs_nonneg _).trans (hD_sum s hs_Icc).2
      have hp1 : z s ^ N ≤ r ^ N := pow_le_pow_left₀ hz0 hzr N
      have hp2 : z s ^ (N + 1) ≤ r ^ N :=
        (pow_le_pow_left₀ hz0 hzr (N + 1)).trans
          (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr0 N) hr1.le)
      have htri : |((N + 1 : ℕ) : ℝ) * D (N + 1) s * z s ^ N -
          (N : ℝ) * D N s * z s ^ (N + 1)| ≤
          ((N + 1 : ℕ) : ℝ) * |D (N + 1) s| * z s ^ N +
            (N : ℝ) * |D N s| * z s ^ (N + 1) := by
        have h := norm_sub_le (((N + 1 : ℕ) : ℝ) * D (N + 1) s * z s ^ N)
          ((N : ℝ) * D N s * z s ^ (N + 1))
        simpa only [Real.norm_eq_abs, abs_mul, Nat.abs_cast,
          abs_of_nonneg (pow_nonneg hz0 _)] using h
      rw [zero_mul, zero_add, Real.norm_eq_abs]
      refine htri.trans ?_
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hterm 1 (le_refl 1))
      have h1 : ((N + 1 : ℕ) : ℝ) * |D (N + 1) s| * z s ^ N ≤
          ((N + 1 : ℕ) : ℝ) * M * r ^ N := by
        have := hterm (N + 1) (by omega); gcongr
      have h2 : (N : ℝ) * |D N s| * z s ^ (N + 1) ≤ (N : ℝ) * M * r ^ N := by
        have := hterm N hN; gcongr
      linarith [show ((N + 1 : ℕ) : ℝ) * M * r ^ N + (N : ℝ) * M * r ^ N =
        ((2 * N + 1 : ℕ) : ℝ) * M * r ^ N by push_cast; ring]
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hSN_cont
      (fun s hs ↦ hasDerivWithinAt_partialGenFun hD_sol hF₀_Ico hz_deriv N hs)
      hSN_0 hSN_bound t ⟨ht, le_rfl⟩
    simpa [S_N, z, gronwallBound_K0, Real.norm_eq_abs, mul_assoc] using hgron
  have hw_succ : Summable (fun k : ℕ ↦ D (k + 1) t * w ^ (k + 1)) :=
    Summable.of_norm_bounded (hD_sum t ⟨ht, le_rfl⟩).1 fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hw0.le (k + 1))]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hw0.le (by linarith))
  have hlhs : Filter.Tendsto
      (fun N : ℕ ↦ |F₀ t + ∑ k ∈ Finset.range N, D (k + 1) t * w ^ (k + 1)|)
      Filter.atTop (nhds |F₀ t + ∑' k : ℕ, D (k + 1) t * w ^ (k + 1)|) :=
    (tendsto_const_nhds.add hw_succ.hasSum.tendsto_sum_nat).abs
  have hrhs : Filter.Tendsto (fun N : ℕ ↦ ((2 * N + 1 : ℕ) : ℝ) * M * r ^ N * t)
      Filter.atTop (nhds 0) := by
    have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
    have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm).tendsto_atTop_zero
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    exact (((h1.const_mul 2).add h0).mul_const (M * t) |>.congr
      fun N ↦ by push_cast; ring).trans (by simp)
  exact abs_nonpos_iff.mp <| le_of_tendsto_of_tendsto hlhs hrhs
    (Filter.eventually_atTop.mpr ⟨1, hbound_N⟩)

/-- Full $\ell^1$-uniqueness of the classical critical branching master equation on $[0, \infty)$:
any locally $\ell^1$-bounded solution $P$ of `\eqref{master}` satisfying the initial condition
$P_m(0) = \delta_{m, 1}$ for $m \ge 1$ is identically equal to `criticalBranchingProb` for all
$m \ge 1$ and $t \ge 0$. -/
theorem eq_criticalBranchingProb_of_isCriticalBranchingSol {P : ℕ → ℝ → ℝ}
    (hsol : IsCriticalBranchingSol P)
    (hinit : ∀ m : ℕ, 1 ≤ m → P m 0 = if m = 1 then 1 else 0)
    (hl1 : ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T,
      Summable (fun n : ℕ ↦ |P (n + 1) t|) ∧ (∑' n : ℕ, |P (n + 1) t|) ≤ C)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    P m t = criticalBranchingProb m t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [hinit m hm, criticalBranchingProb_zero_right]
  · let D : ℕ → ℝ → ℝ := fun k s ↦ P k s - criticalBranchingProb k s
    have hD_sol : IsCriticalBranchingSol D := (isCriticalBranchingSol_def D).mpr fun k hk s hs ↦
      (((isCriticalBranchingSol_def P).mp hsol k hk s hs).fun_sub
        ((isCriticalBranchingSol_def criticalBranchingProb).mp
          isCriticalBranchingSol_criticalBranchingProb k hk s hs)).congr_deriv
        (by simp only [D]; ring)
    have hD_zero : ∀ k : ℕ, 1 ≤ k → D k 0 = 0 := fun k hk ↦ by
      simp [D, hinit k hk, criticalBranchingProb_zero_right]
    obtain ⟨C, hC⟩ := hl1 t ht
    let M : ℝ := max 0 C + 1
    have hD_sum : ∀ s ∈ Set.Icc 0 t,
        Summable (fun n : ℕ ↦ |D (n + 1) s|) ∧ (∑' n : ℕ, |D (n + 1) s|) ≤ M := by
      intro s hs
      obtain ⟨hPs, hPs_le⟩ := hC s hs
      have hQs : Summable (fun n : ℕ ↦ |criticalBranchingProb (n + 1) s|) :=
        (summable_criticalBranchingProb_succ hs.1).congr fun n ↦
          (abs_of_nonneg (criticalBranchingProb_nonneg (n + 1) hs.1)).symm
      have hsub : ∀ n : ℕ, |D (n + 1) s| ≤ |P (n + 1) s| + |criticalBranchingProb (n + 1) s| :=
        fun n ↦ by simpa only [Real.norm_eq_abs] using
          norm_sub_le (P (n + 1) s) (criticalBranchingProb (n + 1) s)
      have hDs := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hsub (hPs.add hQs)
      refine ⟨hDs, ?_⟩
      have hQs_le : (∑' n : ℕ, |criticalBranchingProb (n + 1) s|) ≤ 1 := by
        rw [tsum_congr fun n ↦ abs_of_nonneg (criticalBranchingProb_nonneg (n + 1) hs.1),
          tsum_criticalBranchingProb_succ hs.1, div_le_one (by linarith [hs.1])]
        linarith [hs.1]
      calc (∑' n : ℕ, |D (n + 1) s|)
        _ ≤ (∑' n : ℕ, |P (n + 1) s|) + ∑' n : ℕ, |criticalBranchingProb (n + 1) s| := by
            rw [← hPs.tsum_add hQs]; exact Summable.tsum_le_tsum hsub hDs (hPs.add hQs)
        _ ≤ C + 1 := add_le_add hPs_le hQs_le
        _ ≤ M := by dsimp [M]; linarith [le_max_right 0 C]
    have hD1_cont : ContinuousOn (D 1) (Set.Ici 0) :=
      fun s hs ↦ ((isCriticalBranchingSol_def D).mp hD_sol 1 (le_refl 1) s hs).continuousWithinAt
    let g₁ : ℝ → ℝ := fun s ↦ D 1 (max 0 s)
    have hg₁_cont : Continuous g₁ :=
      hD1_cont.comp_continuous (continuous_const.max continuous_id) fun s ↦ le_max_left 0 s
    let F₀ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, g₁ u
    have hF₀_deriv : ∀ s : ℝ, HasDerivAt F₀ (g₁ s) s := fun s ↦
      intervalIntegral.integral_hasDerivAt_right (hg₁_cont.intervalIntegrable _ _)
        hg₁_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg₁_cont.continuousAt
    have hF₀_cont : Continuous F₀ :=
      Differentiable.continuous fun s ↦ (hF₀_deriv s).differentiableAt
    let c : ℕ → ℝ | 0 => F₀ t | n + 1 => D (n + 1) t
    have hc_sum : Summable (fun k ↦ |c k|) := by
      rw [← summable_nat_add_iff 1]; exact (hD_sum t ⟨ht, le_rfl⟩).1
    have hc_zero : ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2), (∑' k : ℕ, c k * w ^ k) = 0 := by
      intro w hw
      have hw_sum : Summable (fun k : ℕ ↦ c k * w ^ k) :=
        Summable.of_norm_bounded hc_sum fun k ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hw.1.le k)]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hw.1.le (by linarith [hw.2]))
      have hzero_sum := genFun_eq_zero_of_isCriticalBranchingSol hD_sol hD_zero ht_pos.le hD_sum
        hF₀_cont intervalIntegral.integral_same
        (fun s hs ↦ by simpa [g₁, max_eq_right hs.1] using
          (hF₀_deriv s).hasDerivWithinAt (s := Set.Ici s)) hw
      rw [← hw_sum.sum_add_tsum_nat_add 1]
      simpa [c] using hzero_sum
    have hc_le : (∑' k : ℕ, |c k|) ≤ |F₀ t| + M := by
      rw [← hc_sum.sum_add_tsum_nat_add 1]
      simpa [c] using (hD_sum t ⟨ht, le_rfl⟩).2
    have hall := eq_zero_of_powerSeries_eq_zero_Ioo (by positivity : 0 ≤ |F₀ t| + M)
      hc_sum hc_le hc_zero
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_add_of_le' hm
    exact sub_eq_zero.mp (hall (n + 1))

/-! ### 2. Integer moments and general $k$-th moment differential equation -/

/-- Integer moment $\langle m^k \rangle = \sum_{m \ge 1} m^k P_m(t)$ of the classical critical
branching process at time $t$. -/
noncomputable def criticalBranchingMoment (k : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * criticalBranchingProb (n + 1) t

/-- Explicit series definition of `criticalBranchingMoment`. -/
theorem criticalBranchingMoment_def (k : ℕ) (t : ℝ) :
    criticalBranchingMoment k t =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * criticalBranchingProb (n + 1) t := by
  rfl

private lemma summable_succ_pow_mul_geometric (k : ℕ) {r : ℝ} (hr : ‖r‖ < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * r ^ n) := by
  refine (summable_sum fun j (_ : j ∈ Finset.range (k + 1)) ↦
    (summable_pow_mul_geometric_of_norm_lt_one j hr).mul_left (Nat.choose k j : ℝ)).congr fun n ↦ ?_
  have hexp : (((n + 1 : ℕ) : ℝ) ^ k) =
      ∑ j ∈ Finset.range (k + 1), (n : ℝ) ^ j * (Nat.choose k j : ℝ) := by
    push_cast; simpa [one_pow] using add_pow (n : ℝ) 1 k
  rw [hexp, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Summability of the $k$-th moment series $\sum_{n \ge 0} (n + 1)^k P_{n + 1}(t)$ on the full
analytic convergence domain $t > -1 / 2$. -/
theorem summable_pow_mul_criticalBranchingProb_succ (k : ℕ) {t : ℝ} (ht : -1 / 2 < t) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * criticalBranchingProb (n + 1) t) := by
  have h1t : 0 < 1 + t := by linarith
  have hr : ‖t / (1 + t)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h1t, div_lt_one h1t, abs_lt]
    exact ⟨by linarith, by linarith⟩
  refine ((summable_succ_pow_mul_geometric k hr).mul_left (1 / (1 + t) ^ 2)).congr fun n ↦ ?_
  simp only [criticalBranchingProb_succ, div_pow]; field_simp; ring

/-- Summability of the $k$-th moment series $\sum_{n \ge 0} (n + 1)^k P_{n + 1}(t)$ for all
$t \ge 0$. -/
theorem summable_pow_mul_criticalBranchingProb_succ_of_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * criticalBranchingProb (n + 1) t) :=
  summable_pow_mul_criticalBranchingProb_succ k (by linarith)

@[simp]
theorem criticalBranchingMoment_zero_right (k : ℕ) :
    criticalBranchingMoment k 0 = 1 := by
  rw [criticalBranchingMoment_def, tsum_eq_single 0]
  · simp
  · intro n hn
    have hn1 : n + 1 ≠ 1 := by omega
    simp only [criticalBranchingProb_zero_right, hn1, ↓reduceIte, mul_zero]

/-- Zeroth moment (survival probability) $\langle m^0 \rangle = (1 + t)^{-1}$ for $t \ge 0$. -/
theorem criticalBranchingMoment_zero {t : ℝ} (ht : 0 ≤ t) :
    criticalBranchingMoment 0 t = 1 / (1 + t) := by
  simp only [criticalBranchingMoment_def, pow_zero, one_mul]
  exact tsum_criticalBranchingProb_succ ht

/-- Conserved first moment $\langle m^1 \rangle = 1$ for $t \ge 0$. -/
theorem criticalBranchingMoment_one {t : ℝ} (ht : 0 ≤ t) :
    criticalBranchingMoment 1 t = 1 := by
  have h1t : 0 < 1 + t := by linarith
  have hr : ‖t / (1 + t)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h1t, div_lt_one h1t, abs_of_nonneg ht]; linarith
  have hcomb := ((hasSum_coe_mul_geometric_of_norm_lt_one hr).add
    (hasSum_geometric_of_norm_lt_one hr)).mul_left (1 / (1 + t) ^ 2)
  have hfun : (fun n : ℕ ↦ 1 / (1 + t) ^ 2 * ((n : ℝ) * (t / (1 + t)) ^ n + (t / (1 + t)) ^ n)) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 1 * criticalBranchingProb (n + 1) t := by
    ext n; simp only [criticalBranchingProb_succ, div_pow, pow_one]; push_cast; field_simp; ring
  rw [hfun] at hcomb
  rw [criticalBranchingMoment_def, hcomb.tsum_eq]; field_simp; ring

private lemma add_one_pow_sub_two_add_sub_one_pow (k : ℕ) (x : ℝ) :
    (x + 1) ^ k - 2 * x ^ k + (x - 1) ^ k =
      2 * ∑ a ∈ Finset.Icc 1 (k / 2), (Nat.choose k (2 * a) : ℝ) * x ^ (k - 2 * a) := by
  have hcomb : (x + 1) ^ k + (x - 1) ^ k =
      ∑ r ∈ Finset.range (k + 1), (1 + (-1 : ℝ) ^ r) * (k.choose r : ℝ) * x ^ (k - r) := by
    rw [add_comm x 1, add_pow, sub_eq_add_neg, add_comm x (-1), add_pow, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [one_pow]; ring
  have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ k)
  rw [← Finset.insert_erase h0_mem, Finset.sum_insert (Finset.notMem_erase 0 _)] at hcomb
  have hsub : (x + 1) ^ k - 2 * x ^ k + (x - 1) ^ k =
      ∑ r ∈ (Finset.range (k + 1)).erase 0,
        (1 + (-1 : ℝ) ^ r) * (k.choose r : ℝ) * x ^ (k - r) := by
    have : (1 + (-1 : ℝ) ^ 0) * (k.choose 0 : ℝ) * x ^ (k - 0) = 2 * x ^ k := by
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]; ring
    linarith
  rw [hsub, Finset.mul_sum]
  have hfilter : (∑ r ∈ (Finset.range (k + 1)).erase 0,
        (1 + (-1 : ℝ) ^ r) * (k.choose r : ℝ) * x ^ (k - r)) =
      ∑ r ∈ ((Finset.range (k + 1)).erase 0).filter Even,
        2 * ((k.choose r : ℝ) * x ^ (k - r)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hev
    · rw [hev.neg_one_pow]; ring
    · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow]; ring
  rw [hfilter]
  refine (Finset.sum_nbij' (fun a ↦ 2 * a) (fun r ↦ r / 2) ?_ ?_ ?_ ?_ ?_).symm
  · intro a ha
    rw [Finset.mem_Icc] at ha
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, ⟨a, by ring⟩⟩
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hr
    obtain ⟨_, ⟨a, rfl⟩⟩ := hr
    rw [Finset.mem_Icc]; omega
  · intro _ _; omega
  · intro r hr; obtain ⟨_, ⟨a, rfl⟩⟩ := Finset.mem_filter.mp hr; omega
  · intro _ _; rfl

private lemma partialSum_moment_deriv {k : ℕ} (hk : 1 ≤ k) (P : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N,
        ((n + 1 : ℕ) : ℝ) ^ k *
          ((((n + 1 : ℕ) : ℝ) + 1) * P (n + 2) - 2 * ((n + 1 : ℕ) : ℝ) * P (n + 1) +
            (((n + 1 : ℕ) : ℝ) - 1) * P n)) =
      (∑ n ∈ Finset.range N,
          ((n + 1 : ℕ) : ℝ) *
            ((((n + 1 : ℕ) : ℝ) + 1) ^ k - 2 * ((n + 1 : ℕ) : ℝ) ^ k +
              (((n + 1 : ℕ) : ℝ) - 1) ^ k) * P (n + 1)) +
        ((N : ℝ) ^ k * ((N : ℝ) + 1) * P (N + 1) - ((N : ℝ) + 1) ^ k * (N : ℝ) * P N) := by
  induction N with
  | zero => simp [zero_pow (by omega : k ≠ 0)]
  | succ M ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; push_cast; ring

private lemma norm_momentDerivTerm_le (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Ioo (-1 / 4 : ℝ) (t + 1)) :
    ‖((n + 1 : ℕ) : ℝ) ^ k *
        ((((n + 1 : ℕ) : ℝ) + 1) * criticalBranchingProb (n + 2) s -
          2 * ((n + 1 : ℕ) : ℝ) * criticalBranchingProb (n + 1) s +
          (((n + 1 : ℕ) : ℝ) - 1) * criticalBranchingProb n s)‖ ≤
      24 * (((n + 1 : ℕ) : ℝ) ^ (k + 1) * ((t + 1) / (t + 2)) ^ n) := by
  let r₀ : ℝ := (t + 1) / (t + 2)
  have hr₀_half : 1 / 2 ≤ r₀ := by
    dsimp [r₀]; rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hr₀_lt : r₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hprob_bound : ∀ j : ℕ, |criticalBranchingProb (j + 1) s| ≤ 4 * r₀ ^ j := fun j ↦ by
    have h1s_pos : 0 < 1 + s := by linarith [hs.1]
    have hratio : |s| / (1 + s) ≤ r₀ := by
      by_cases hs0 : 0 ≤ s
      · rw [abs_of_nonneg hs0]; dsimp [r₀]
        rw [div_le_div_iff₀ h1s_pos (by linarith)]; nlinarith [hs.2]
      · push Not at hs0; rw [abs_of_neg hs0]
        have hle3 : (-s) / (1 + s) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ h1s_pos (by norm_num)]; linarith [hs.1]
        exact hle3.trans (by linarith [hr₀_half])
    have hinv_sq : 1 / (1 + s) ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (pow_pos h1s_pos 2)]; nlinarith [hs.1]
    rw [show |criticalBranchingProb (j + 1) s| = (1 / (1 + s) ^ 2) * (|s| / (1 + s)) ^ j by
      rw [criticalBranchingProb_succ, abs_div, abs_pow, abs_pow, abs_of_pos h1s_pos, div_pow]
      field_simp; ring]
    exact mul_le_mul hinv_sq (pow_le_pow_left₀ (by positivity) hratio j) (by positivity)
      (by positivity)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have hb1 : (((n + 1 : ℕ) : ℝ) + 1) * |criticalBranchingProb (n + 2) s| ≤
      8 * ((n + 1 : ℕ) : ℝ) * r₀ ^ n := by
    have hp := hprob_bound (n + 1)
    have hpow : r₀ ^ (n + 1) ≤ r₀ ^ n := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (by linarith) n) hr₀_lt.le
    calc (((n + 1 : ℕ) : ℝ) + 1) * |criticalBranchingProb (n + 2) s|
      _ ≤ (2 * ((n + 1 : ℕ) : ℝ)) * (4 * r₀ ^ (n + 1)) :=
          mul_le_mul (by push_cast; linarith) hp (abs_nonneg _) (by positivity)
      _ = 8 * ((n + 1 : ℕ) : ℝ) * r₀ ^ (n + 1) := by ring
      _ ≤ 8 * ((n + 1 : ℕ) : ℝ) * r₀ ^ n := by gcongr
  have hb2 : 2 * ((n + 1 : ℕ) : ℝ) * |criticalBranchingProb (n + 1) s| ≤
      8 * ((n + 1 : ℕ) : ℝ) * r₀ ^ n := by
    have hp := hprob_bound n
    calc 2 * ((n + 1 : ℕ) : ℝ) * |criticalBranchingProb (n + 1) s|
      _ ≤ 2 * ((n + 1 : ℕ) : ℝ) * (4 * r₀ ^ n) := by gcongr
      _ = 8 * ((n + 1 : ℕ) : ℝ) * r₀ ^ n := by ring
  have hb3 : |(((n + 1 : ℕ) : ℝ) - 1) * criticalBranchingProb n s| ≤
      8 * ((n + 1 : ℕ) : ℝ) * r₀ ^ n := by
    rcases n with _ | m
    · have h0 : (((0 + 1 : ℕ) : ℝ) - 1) * criticalBranchingProb 0 s = 0 := by norm_num
      rw [h0, abs_zero]; positivity
    · rw [abs_mul, abs_of_nonneg (by push_cast; linarith)]
      have hp := hprob_bound m
      have hr_step : r₀ ^ m ≤ 2 * r₀ ^ (m + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (by linarith : 0 ≤ r₀) m, hr₀_half]
      calc (((m + 1 + 1 : ℕ) : ℝ) - 1) * |criticalBranchingProb (m + 1) s|
        _ ≤ ((m + 1 + 1 : ℕ) : ℝ) * (4 * r₀ ^ m) :=
            mul_le_mul (by linarith) hp (abs_nonneg _) (by positivity)
        _ ≤ ((m + 1 + 1 : ℕ) : ℝ) * (4 * (2 * r₀ ^ (m + 1))) := by gcongr
        _ = 8 * ((m + 1 + 1 : ℕ) : ℝ) * r₀ ^ (m + 1) := by ring
  have htri : |(((n + 1 : ℕ) : ℝ) + 1) * criticalBranchingProb (n + 2) s -
        2 * ((n + 1 : ℕ) : ℝ) * criticalBranchingProb (n + 1) s +
        (((n + 1 : ℕ) : ℝ) - 1) * criticalBranchingProb n s| ≤
      24 * ((n + 1 : ℕ) : ℝ) * r₀ ^ n := by
    have h1 := norm_add_le
      ((((n + 1 : ℕ) : ℝ) + 1) * criticalBranchingProb (n + 2) s -
        2 * ((n + 1 : ℕ) : ℝ) * criticalBranchingProb (n + 1) s)
      ((((n + 1 : ℕ) : ℝ) - 1) * criticalBranchingProb n s)
    have h2 := norm_sub_le
      ((((n + 1 : ℕ) : ℝ) + 1) * criticalBranchingProb (n + 2) s)
      (2 * ((n + 1 : ℕ) : ℝ) * criticalBranchingProb (n + 1) s)
    simp only [Real.norm_eq_abs] at h1 h2
    have ha1 : |(((n + 1 : ℕ) : ℝ) + 1) * criticalBranchingProb (n + 2) s| =
        (((n + 1 : ℕ) : ℝ) + 1) * |criticalBranchingProb (n + 2) s| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    have ha2 : |2 * ((n + 1 : ℕ) : ℝ) * criticalBranchingProb (n + 1) s| =
        2 * ((n + 1 : ℕ) : ℝ) * |criticalBranchingProb (n + 1) s| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    linarith
  calc ((n + 1 : ℕ) : ℝ) ^ k *
        |(((n + 1 : ℕ) : ℝ) + 1) * criticalBranchingProb (n + 2) s -
          2 * ((n + 1 : ℕ) : ℝ) * criticalBranchingProb (n + 1) s +
          (((n + 1 : ℕ) : ℝ) - 1) * criticalBranchingProb n s|
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ k * (24 * ((n + 1 : ℕ) : ℝ) * r₀ ^ n) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = 24 * (((n + 1 : ℕ) : ℝ) ^ (k + 1) * r₀ ^ n) := by rw [pow_succ]; ring

/-- General $k$-th moment differential equation
$\frac{d\langle m^k \rangle}{dt} = 2 \sum_{a = 1}^{\lfloor k / 2 \rfloor} \binom{k}{2 a}
\langle m^{k - 2 a + 1} \rangle$ for $k \ge 1$ and $t \ge 0$. -/
theorem hasDerivAt_criticalBranchingMoment {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (criticalBranchingMoment k)
      (2 * ∑ a ∈ Finset.Icc 1 (k / 2),
        (Nat.choose k (2 * a) : ℝ) * criticalBranchingMoment (k - 2 * a + 1) t) t := by
  let U : Set ℝ := Set.Ioo (-1 / 4 : ℝ) (t + 1)
  let r₀ : ℝ := (t + 1) / (t + 2)
  have ht_mem : t ∈ U := ⟨by linarith, by linarith⟩
  have hr₀_lt : r₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hr₀_norm : ‖r₀‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hr₀_lt
  let g' : ℕ → ℝ → ℝ := fun n s ↦ ((n + 1 : ℕ) : ℝ) ^ k *
    ((((n + 1 : ℕ) : ℝ) + 1) * criticalBranchingProb (n + 2) s -
      2 * ((n + 1 : ℕ) : ℝ) * criticalBranchingProb (n + 1) s +
      (((n + 1 : ℕ) : ℝ) - 1) * criticalBranchingProb n s)
  let u : ℕ → ℝ := fun n ↦ 24 * (((n + 1 : ℕ) : ℝ) ^ (k + 1) * r₀ ^ n)
  have hu_sum : Summable u := (summable_succ_pow_mul_geometric (k + 1) hr₀_norm).mul_left 24
  have hg'_bound : ∀ n : ℕ, ∀ s ∈ U, ‖g' n s‖ ≤ u n :=
    fun n _ hs ↦ norm_momentDerivTerm_le k ht n hs
  have htsum_deriv : HasDerivAt (criticalBranchingMoment k) (∑' n : ℕ, g' n t) t :=
    hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
      (fun n s hs ↦ (hasDerivAt_criticalBranchingProb (m := n + 1) (by omega)
        (by linarith [hs.1])).const_mul (((n + 1 : ℕ) : ℝ) ^ k))
      hg'_bound ht_mem (summable_pow_mul_criticalBranchingProb_succ_of_nonneg k ht) ht_mem
  refine htsum_deriv.congr_deriv ?_
  have hg'_sum : Summable (fun n : ℕ ↦ g' n t) :=
    Summable.of_norm_bounded hu_sum fun n ↦ hg'_bound n t ht_mem
  let targetTerm : ℕ → ℝ := fun n ↦
    ((n + 1 : ℕ) : ℝ) *
      ((((n + 1 : ℕ) : ℝ) + 1) ^ k - 2 * ((n + 1 : ℕ) : ℝ) ^ k +
        (((n + 1 : ℕ) : ℝ) - 1) ^ k) * criticalBranchingProb (n + 1) t
  have htarget_eq : ∀ n : ℕ, targetTerm n =
      ∑ a ∈ Finset.Icc 1 (k / 2),
        (2 * (Nat.choose k (2 * a) : ℝ)) *
          (((n + 1 : ℕ) : ℝ) ^ (k - 2 * a + 1) * criticalBranchingProb (n + 1) t) := fun n ↦ by
    dsimp [targetTerm]
    rw [add_one_pow_sub_two_add_sub_one_pow k ((n + 1 : ℕ) : ℝ), mul_comm ((n + 1 : ℕ) : ℝ),
      mul_assoc, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [pow_succ]; ring
  have htarget_sum : Summable targetTerm := by
    rw [funext htarget_eq]
    exact summable_sum fun a _ ↦
      (summable_pow_mul_criticalBranchingProb_succ_of_nonneg (k - 2 * a + 1) ht).mul_left _
  have hbnd1 : Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) ^ k * ((N : ℝ) + 1) * criticalBranchingProb (N + 1) t)
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun N ↦ mul_nonneg (by positivity) (criticalBranchingProb_nonneg (N + 1) ht))
      (fun N ↦ mul_le_mul_of_nonneg_right
        (by rw [pow_succ]; push_cast; gcongr; linarith)
        (criticalBranchingProb_nonneg (N + 1) ht))
      (summable_pow_mul_criticalBranchingProb_succ_of_nonneg (k + 1) ht).tendsto_atTop_zero
  have hbnd2 : Filter.Tendsto
      (fun N : ℕ ↦ ((N : ℝ) + 1) ^ k * (N : ℝ) * criticalBranchingProb N t)
      Filter.atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero
      (fun N ↦ mul_nonneg (by positivity) (criticalBranchingProb_nonneg (N + 1) ht))
      (fun N ↦ ?_)
      (((summable_pow_mul_criticalBranchingProb_succ_of_nonneg (k + 1) ht).mul_left
        ((2 : ℝ) ^ k)).tendsto_atTop_zero)
    have hpow : (((N + 1 : ℕ) : ℝ) + 1) ^ k * ((N + 1 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ k * ((N + 1 : ℕ) : ℝ) ^ (k + 1) := by
      calc (((N + 1 : ℕ) : ℝ) + 1) ^ k * ((N + 1 : ℕ) : ℝ)
        _ ≤ (2 * ((N + 1 : ℕ) : ℝ)) ^ k * ((N + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k) (by positivity)
        _ = (2 : ℝ) ^ k * ((N + 1 : ℕ) : ℝ) ^ (k + 1) := by rw [mul_pow, pow_succ]; ring
    exact (mul_le_mul_of_nonneg_right hpow (criticalBranchingProb_nonneg (N + 1) ht)).trans_eq
      (by ring)
  have hrhs : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, g' n t)
      Filter.atTop (nhds (∑' n : ℕ, targetTerm n)) := by
    have h := htarget_sum.hasSum.tendsto_sum_nat.add (hbnd1.sub hbnd2)
    rw [sub_self, add_zero] at h
    exact h.congr fun N ↦ (partialSum_moment_deriv hk (fun m ↦ criticalBranchingProb m t) N).symm
  rw [tendsto_nhds_unique hg'_sum.hasSum.tendsto_sum_nat hrhs, tsum_congr htarget_eq,
    Summable.tsum_finsetSum fun a _ ↦
      (summable_pow_mul_criticalBranchingProb_succ_of_nonneg (k - 2 * a + 1) ht).mul_left _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [tsum_mul_left, criticalBranchingMoment_def]; ring

/-- Right-sided derivative formulation of `hasDerivAt_criticalBranchingMoment` on $[0, \infty)$. -/
theorem hasDerivWithinAt_criticalBranchingMoment {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (criticalBranchingMoment k)
      (2 * ∑ a ∈ Finset.Icc 1 (k / 2),
        (Nat.choose k (2 * a) : ℝ) * criticalBranchingMoment (k - 2 * a + 1) t)
      (Set.Ici 0) t :=
  (hasDerivAt_criticalBranchingMoment hk ht).hasDerivWithinAt

/-- Continuity of the $k$-th moment $t \mapsto \langle m^k \rangle(t)$ on $[0, \infty)$. -/
theorem continuousOn_criticalBranchingMoment (k : ℕ) :
    ContinuousOn (criticalBranchingMoment k) (Set.Ici 0) := by
  rcases k with _ | m
  · refine (continuousOn_const.div (continuousOn_const.add continuousOn_id) fun t ht ↦ ?_).congr
      fun t ht ↦ criticalBranchingMoment_zero ht
    intro h0; simp only [Pi.add_apply, id_eq] at h0; linarith [Set.mem_Ici.mp ht]
  · exact fun t ht ↦
      (hasDerivAt_criticalBranchingMoment (by omega) ht).continuousAt.continuousWithinAt

private lemma eq_of_hasDerivAt_zero_Ioo {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hcont : ContinuousOn g (Set.Icc 0 T)) (hderiv : ∀ u ∈ Set.Ioo 0 T, HasDerivAt g 0 u) :
    g T = g 0 := by
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hT hcont hderiv
  have hzero : (g T - g 0) / (T - 0) = 0 := hslope.symm
  rw [sub_zero, div_eq_zero_iff] at hzero
  exact sub_eq_zero.mp (hzero.resolve_right hT.ne')

/-- Exact second moment $\langle m^2 \rangle = 1 + 2 t$ for $t \ge 0$. -/
theorem criticalBranchingMoment_two {t : ℝ} (ht : 0 ≤ t) :
    criticalBranchingMoment 2 t = 1 + 2 * t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · have hg_cont : ContinuousOn (fun u ↦ criticalBranchingMoment 2 u - (1 + 2 * u))
        (Set.Icc 0 t) :=
      ((continuousOn_criticalBranchingMoment 2).mono Set.Icc_subset_Ici_self).sub
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    have heq := eq_of_hasDerivAt_zero_Ioo ht_pos hg_cont fun u hu ↦ by
      have hm2 := hasDerivAt_criticalBranchingMoment (k := 2) (by omega) hu.1.le
      have hval : (2 : ℝ) * ∑ a ∈ Finset.Icc 1 (2 / 2),
          (Nat.choose 2 (2 * a) : ℝ) * criticalBranchingMoment (2 - 2 * a + 1) u = 2 := by
        simp [criticalBranchingMoment_one hu.1.le]
      rw [hval] at hm2
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) 2 u := by
        simpa using ((hasDerivAt_id' u).const_mul 2).const_add 1
      simpa using hm2.fun_sub hlin
    simp only [criticalBranchingMoment_zero_right, mul_zero, add_zero, sub_self] at heq
    exact sub_eq_zero.mp heq

/-! ### 3. Classical scaling limit (`main.tex:419`) -/

private lemma tendsto_sq_mul_criticalBranchingProb_aux {m : ℝ → ℕ} {μ : ℝ}
    (hm : ∀ᶠ t in Filter.atTop, 1 ≤ m t)
    (hlim : Filter.Tendsto (fun t : ℝ ↦ (m t : ℝ) / t) Filter.atTop (nhds μ)) :
    Filter.Tendsto (fun t : ℝ ↦ t ^ 2 * criticalBranchingProb (m t) t)
      Filter.atTop (nhds (Real.exp (-μ))) := by
  have hinv_zero : Filter.Tendsto (fun t : ℝ ↦ 1 / t) Filter.atTop (nhds 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hupper : Filter.Tendsto (fun t : ℝ ↦ (m t : ℝ) / t + 1 / t) Filter.atTop (nhds μ) := by
    simpa using hlim.add hinv_zero
  have hlower : Filter.Tendsto (fun t : ℝ ↦ ((m t : ℝ) / t + 1 / t) * (t / (1 + t)))
      Filter.atTop (nhds μ) := by
    simpa using hupper.mul tendsto_criticalBranchingProb_zero_atTop
  have hlog_lim : Filter.Tendsto (fun t : ℝ ↦ ((m t + 1 : ℕ) : ℝ) * Real.log (1 + 1 / t))
      Filter.atTop (nhds μ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have h1 : 0 < 1 + 1 / t := by positivity
      have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
      rw [Real.log_inv] at hlog_inv
      have hlow_log : 1 / (1 + t) ≤ Real.log (1 + 1 / t) := by
        have : (1 + 1 / t)⁻¹ - 1 = -(1 / (1 + t)) := by field_simp; ring
        linarith
      refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hlow_log (Nat.cast_nonneg (m t + 1)))
      push_cast; field_simp
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have hup_log : Real.log (1 + 1 / t) ≤ 1 / t := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / t)]
      refine (mul_le_mul_of_nonneg_left hup_log (Nat.cast_nonneg (m t + 1))).trans_eq ?_
      push_cast; ring
  have hexp_lim : Filter.Tendsto
      (fun t : ℝ ↦ Real.exp (-(((m t + 1 : ℕ) : ℝ) * Real.log (1 + 1 / t))))
      Filter.atTop (nhds (Real.exp (-μ))) :=
    (Real.continuous_exp.tendsto (-μ)).comp hlog_lim.neg
  refine hexp_lim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hm] with t ht hmt
  obtain ⟨n, hn⟩ : ∃ n, m t = n + 1 := Nat.exists_eq_add_of_le' hmt
  have h1t : 0 < 1 + t := by linarith
  have hlog_eq : Real.log (t / (1 + t)) = -Real.log (1 + 1 / t) := by
    rw [show t / (1 + t) = (1 + 1 / t)⁻¹ by field_simp; ring, Real.log_inv]
  have hexp_eq : Real.exp (-(((m t + 1 : ℕ) : ℝ) * Real.log (1 + 1 / t))) =
      (t / (1 + t)) ^ (m t + 1) := by
    rw [show -(((m t + 1 : ℕ) : ℝ) * Real.log (1 + 1 / t)) =
      ((m t + 1 : ℕ) : ℝ) * Real.log (t / (1 + t)) by rw [hlog_eq]; ring,
      Real.exp_nat_mul, Real.exp_log (div_pos ht h1t)]
  rw [hexp_eq, hn, criticalBranchingProb_succ, div_pow]; field_simp; ring

/-- Classical scaling limit for $\mu > 0$: if $m(t) / t \to \mu > 0$ as $t \to \infty$, then
$t^2 P_{m(t)}(t) \to e^{-\mu}$. -/
theorem tendsto_sq_mul_criticalBranchingProb_of_tendsto_div_pos {m : ℝ → ℕ} {μ : ℝ}
    (hμ : 0 < μ)
    (hlim : Filter.Tendsto (fun t : ℝ ↦ (m t : ℝ) / t) Filter.atTop (nhds μ)) :
    Filter.Tendsto (fun t : ℝ ↦ t ^ 2 * criticalBranchingProb (m t) t)
      Filter.atTop (nhds (Real.exp (-μ))) := by
  have hm : ∀ᶠ t in Filter.atTop, 1 ≤ m t := by
    filter_upwards [(tendsto_order.mp hlim).1 0 hμ, Filter.eventually_gt_atTop (0 : ℝ)]
      with t hdiv ht
    have hm_pos : (0 : ℝ) < (m t : ℝ) := (div_pos_iff_of_pos_right ht).mp hdiv
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hm_pos)
  exact tendsto_sq_mul_criticalBranchingProb_aux hm hlim

/-- Classical scaling limit for $\mu \ge 0$: if $m(t) \ge 1$ eventually and $m(t) / t \to \mu \ge 0$
as $t \to \infty$, then $t^2 P_{m(t)}(t) \to e^{-\mu}$. -/
theorem tendsto_sq_mul_criticalBranchingProb_of_tendsto_div_nonneg {m : ℝ → ℕ} {μ : ℝ}
    (hμ : 0 ≤ μ) (hm : ∀ᶠ t in Filter.atTop, 1 ≤ m t)
    (hlim : Filter.Tendsto (fun t : ℝ ↦ (m t : ℝ) / t) Filter.atTop (nhds μ)) :
    Filter.Tendsto (fun t : ℝ ↦ t ^ 2 * criticalBranchingProb (m t) t)
      Filter.atTop (nhds (Real.exp (-μ))) := by
  rcases hμ.eq_or_lt with rfl | hμ_pos
  · exact tendsto_sq_mul_criticalBranchingProb_aux hm hlim
  · exact tendsto_sq_mul_criticalBranchingProb_of_tendsto_div_pos hμ_pos hlim

end Papers.arxiv_2101_04498

end
