module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, Péter Maga, "Generic power
   series on subsets of the unit disk", arXiv:2101.08654, https://arxiv.org/abs/2101.08654.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2101_08654.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Proof-Text Errata Counterexamples for `arXiv:2101.08654`

Formal counterexamples verifying three proof-text discrepancies identified during the formalization
of `main.tex` (`arXiv:2101.08654`, 2021-01-21). Every theorem
here works on the genuine complex-plane carriers (`unitDisk`, `Metric.ball`, `convexHull ℝ`,
pointwise Minkowski sum `+`).

## Main declarations

* `Papers.arxiv_2101_08654.errata_exact_modulus_counterexample`: exhibits an open set
  `U ⊆ unitDisk` accumulating at both `-1` and `1` such that `‖τ‖ ^ M ≠ 1 / 2` for all `τ ∈ U`
  and all integers `M ≥ 1` (`main.tex` lines 429 and 461).
* `Papers.arxiv_2101_08654.errata_disk_not_subset_finite`: proves no open disk `Metric.ball 0 r`
  (`r > 0`) can be contained in a finite set `V ⊆ ℂ` (`main.tex` line 454).
* `Papers.arxiv_2101_08654.errata_minkowski_sum_counterexample`: exhibits the 3-point set
  `V = {1, Complex.I, -1 - Complex.I}` whose convex hull `P = convexHull ℝ V` satisfies
  `0 ∈ P + P` while `0 ∉ V + P` (`main.tex` line 456).

## Source correspondence

* `README.md#formalization-notes` and `main.tex`
  (lines 429, 454, 456, and 461).

## Formalization Notes

Documents and proves counterexamples to the three proof-text discrepancies listed in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2101_08654

open Bornology Filter Metric Set Topology
open scoped Pointwise

/-! ### Discrepancy 1: exact modulus `‖τ‖ ^ M = ε₀` for `M ∈ ℕ` -/

private lemma half_rpow_inv_pow (n : ℕ) :
    ((1 / 2 : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ (n + 1) = 1 / 2 := by
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    one_div_mul_cancel hn_pos.ne', Real.rpow_one]

private lemma half_rpow_inv_pos (n : ℕ) : (0 : ℝ) < (1 / 2 : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) :=
  Real.rpow_pos_of_pos (by norm_num) _

private lemma half_rpow_inv_lt_one (n : ℕ) : (1 / 2 : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)

private lemma half_rpow_inv_strictMono :
    StrictMono (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))) := by
  intro m n hmn
  refine Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) ?_
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 1)

private lemma half_rpow_inv_tendsto_one :
    Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
  have hexp : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hpow : Tendsto (fun y : ℝ ↦ (1 / 2 : ℝ) ^ y) (𝓝 0) (𝓝 ((1 / 2 : ℝ) ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto
  have hcomp : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.rpow_zero] using hpow.comp hexp
  simpa [Nat.cast_add, Nat.cast_one] using hcomp

/-- **Counterexample to exact integer-power equality `|τ|^M = ε₀` (`main.tex` lines 429, 461)**:
Taking `ε₀ = 1 / 2` and `U = unitDisk \ ⋃ M ≥ 1, {z : ℂ | ‖z‖ ^ M = 1 / 2}`, the set `U` is open
in `ℂ`, contained in `unitDisk`, and accumulates at both `-1` and `1`, yet no `τ ∈ U` and integer
`M ≥ 1` satisfy `‖τ‖ ^ M = 1 / 2`. -/
theorem errata_exact_modulus_counterexample :
    ∃ U : Set ℂ, IsOpen U ∧ U ⊆ unitDisk ∧ (-1 : ℂ) ∈ closure U ∧ (1 : ℂ) ∈ closure U ∧
      ∀ τ ∈ U, ∀ M : ℕ, 1 ≤ M → ‖τ‖ ^ M ≠ 1 / 2 := by
  let S_bad : Set ℂ := ⋃ M ∈ Set.Ici (1 : ℕ), {z : ℂ | ‖z‖ ^ M = (1 / 2 : ℝ)}
  let U : Set ℂ := unitDisk \ S_bad
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzD, hz_not⟩
    have hz_lt : ‖z‖ < 1 := mem_unitDisk_iff.mp hzD
    let r_lim : ℝ := max ‖z‖ (1 / 2)
    have hr_lim_lt : r_lim < 1 := max_lt hz_lt (by norm_num)
    let r_mid : ℝ := (r_lim + 1) / 2
    have hr_mid_pos : 0 < r_mid := by
      have : (1 / 2 : ℝ) ≤ r_lim := le_max_right _ _
      dsimp [r_mid]
      linarith
    have hr_mid_lt : r_mid < 1 := by dsimp [r_mid]; linarith
    have hK_ex : ∃ K : ℕ, r_mid ^ K < 1 / 2 :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_mid_pos.le hr_mid_lt).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    obtain ⟨K, hK⟩ := hK_ex
    let F : Finset ℕ := Finset.Ico 1 (K + 1)
    let B : Set ℂ := ⋃ M ∈ F, {w : ℂ | ‖w‖ ^ M = (1 / 2 : ℝ)}
    have hB_closed : IsClosed B := by
      refine F.finite_toSet.isClosed_biUnion fun M _ ↦ ?_
      exact isClosed_eq (continuous_norm.pow M) continuous_const
    have hz_not_B : z ∉ B := by
      intro hzB
      rw [Set.mem_iUnion₂] at hzB
      obtain ⟨M, hMF, hM_eq⟩ := hzB
      have hM_ge : 1 ≤ M := (Finset.mem_Ico.mp hMF).1
      exact hz_not (Set.mem_iUnion₂.mpr ⟨M, hM_ge, hM_eq⟩)
    obtain ⟨δ₁, hδ₁, hB_ball⟩ :=
      Metric.isOpen_iff.mp hB_closed.isOpen_compl z hz_not_B
    let δ : ℝ := min (min δ₁ (r_mid - r_lim)) (1 - ‖z‖)
    have hδ_pos : 0 < δ := by
      have h1 : 0 < r_mid - r_lim := by dsimp [r_mid]; linarith
      have h2 : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
      exact lt_min (lt_min hδ₁ h1) h2
    refine ⟨δ, hδ_pos, fun w hw ↦ ⟨?_, ?_⟩⟩
    · have hw_dist : ‖w - z‖ < 1 - ‖z‖ := by
        have h := Metric.mem_ball.mp hw
        rw [dist_eq_norm] at h
        exact h.trans_le (min_le_right _ _)
      have hnorm : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
        simpa [sub_add_cancel] using norm_add_le (w - z) z
      rw [mem_unitDisk_iff]
      linarith
    · intro hw_bad
      rw [Set.mem_iUnion₂] at hw_bad
      obtain ⟨M, hM1, hMw⟩ := hw_bad
      rw [Set.mem_ofPred_eq] at hMw
      by_cases hMK : M < K + 1
      · have hwB : w ∈ B := Set.mem_iUnion₂.mpr ⟨M, Finset.mem_Ico.mpr ⟨hM1, hMK⟩, hMw⟩
        have hw_compl := hB_ball (Metric.ball_subset_ball
          ((min_le_left _ _).trans (min_le_left _ _)) hw)
        exact hw_compl hwB
      · have hM_ge_K : K ≤ M := by omega
        have hw_dist : ‖w - z‖ < r_mid - r_lim := by
          have h := Metric.mem_ball.mp hw
          rw [dist_eq_norm] at h
          exact h.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        have hw_norm_lt : ‖w‖ < r_mid := by
          have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
            simpa [sub_add_cancel] using norm_add_le (w - z) z
          have hz_le_lim : ‖z‖ ≤ r_lim := le_max_left _ _
          linarith
        have hpow_le : ‖w‖ ^ M ≤ r_mid ^ M :=
          pow_le_pow_left₀ (norm_nonneg w) hw_norm_lt.le M
        have hpow_dec : r_mid ^ M ≤ r_mid ^ K :=
          pow_le_pow_of_le_one hr_mid_pos.le hr_mid_lt.le hM_ge_K
        have hlt : ‖w‖ ^ M < 1 / 2 := (hpow_le.trans hpow_dec).trans_lt hK
        linarith
  let b : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))
  let a : ℕ → ℝ := fun k ↦ (b k + b (k + 1)) / 2
  have ha_bounds : ∀ k : ℕ, b k < a k ∧ a k < b (k + 1) := by
    intro k
    have hlt := half_rpow_inv_strictMono (Nat.lt_succ_self k)
    dsimp [a, b]
    constructor <;> linarith
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ (half_rpow_inv_pos k).trans (ha_bounds k).1
  have ha_lt_one : ∀ k : ℕ, a k < 1 :=
    fun k ↦ (ha_bounds k).2.trans (half_rpow_inv_lt_one (k + 1))
  have ha_not_half : ∀ k : ℕ, ∀ M : ℕ, 1 ≤ M → a k ^ M ≠ 1 / 2 := by
    intro k M hM
    rcases le_or_gt M (k + 1) with hle | hgt
    · have hpow1 : (b k) ^ (k + 1) ≤ (b k) ^ M :=
        pow_le_pow_of_le_one (half_rpow_inv_pos k).le (half_rpow_inv_lt_one k).le hle
      have hpow2 : (b k) ^ M < (a k) ^ M :=
        pow_lt_pow_left₀ (ha_bounds k).1 (half_rpow_inv_pos k).le (Nat.pos_iff_ne_zero.mp hM)
      have hhalf : (b k) ^ (k + 1) = 1 / 2 := half_rpow_inv_pow k
      linarith
    · have hpow1 : (a k) ^ M < (b (k + 1)) ^ M :=
        pow_lt_pow_left₀ (ha_bounds k).2 (ha_pos k).le (Nat.pos_iff_ne_zero.mp hM)
      have hpow2 : (b (k + 1)) ^ M ≤ (b (k + 1)) ^ (k + 2) :=
        pow_le_pow_of_le_one (half_rpow_inv_pos (k + 1)).le (half_rpow_inv_lt_one (k + 1)).le
          (by omega)
      have hhalf : (b (k + 1)) ^ (k + 2) = 1 / 2 := half_rpow_inv_pow (k + 1)
      linarith
  have ha_tend : Tendsto a atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le half_rpow_inv_tendsto_one tendsto_const_nhds
      (fun k ↦ (ha_bounds k).1.le) (fun k ↦ (ha_lt_one k).le)
  have hpos_U : ∀ k : ℕ, ((a k : ℝ) : ℂ) ∈ U := by
    intro k
    refine ⟨?_, ?_⟩
    · rw [mem_unitDisk_iff, Complex.norm_real, Real.norm_of_nonneg (ha_pos k).le]
      exact ha_lt_one k
    · intro hmem
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨M, hM, hMeq⟩ := hmem
      rw [Set.mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg (ha_pos k).le] at hMeq
      exact ha_not_half k M hM hMeq
  have hneg_U : ∀ k : ℕ, ((-(a k : ℝ) : ℝ) : ℂ) ∈ U := by
    intro k
    refine ⟨?_, ?_⟩
    · rw [mem_unitDisk_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (ha_pos k).le]
      exact ha_lt_one k
    · intro hmem
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨M, hM, hMeq⟩ := hmem
      rw [Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (ha_pos k).le] at hMeq
      exact ha_not_half k M hM hMeq
  have h1_cl : (1 : ℂ) ∈ closure U := by
    have ht : Tendsto (fun k : ℕ ↦ ((a k : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp ha_tend).congr'
        (Eventually.of_forall fun _ ↦ rfl)
    exact mem_closure_of_tendsto ht (Eventually.of_forall hpos_U)
  have hneg1_cl : (-1 : ℂ) ∈ closure U := by
    have ht1 : Tendsto (fun k : ℕ ↦ -(a k)) atTop (𝓝 (-1 : ℝ)) := ha_tend.neg
    have ht : Tendsto (fun k : ℕ ↦ ((-(a k : ℝ) : ℝ) : ℂ)) atTop (𝓝 (-1 : ℂ)) := by
      have h0 : Tendsto (Complex.ofReal ∘ fun k : ℕ ↦ -(a k)) atTop (𝓝 (((-1 : ℝ) : ℂ))) :=
        (Complex.continuous_ofReal.tendsto (-1 : ℝ)).comp ht1
      simpa [Function.comp_def] using h0
    exact mem_closure_of_tendsto ht (Eventually.of_forall hneg_U)
  refine ⟨U, hU_open, Set.sdiff_subset, hneg1_cl, h1_cl, fun τ hτ M hM hpow ↦ ?_⟩
  exact hτ.2 (Set.mem_iUnion₂.mpr ⟨M, hM, hpow⟩)

/-! ### Discrepancy 2: `D_r ⊆ V` vs `D_r ⊆ P` for finite `V` -/

/-- **No positive-radius open disk lies inside a finite subset of `ℂ` (`main.tex` line 454)**:
For any finite set `V ⊆ ℂ` and any `r > 0`, `Metric.ball 0 r` is infinite and therefore not
contained in `V`. -/
theorem errata_disk_not_subset_finite {V : Set ℂ} (hV : V.Finite) {r : ℝ} (hr : 0 < r) :
    ¬ Metric.ball (0 : ℂ) r ⊆ V := by
  intro hsub
  have hinf : (Metric.ball (0 : ℂ) r).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((r / ((n : ℝ) + 2) : ℝ) : ℂ))
      ?_ fun n ↦ ?_
    · intro m n hmn
      have hre := congrArg Complex.re hmn
      simp only [Complex.ofReal_re] at hre
      have h1 : (m : ℝ) + 2 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have heq : (m : ℝ) + 2 = (n : ℝ) + 2 := by
        have hmul : r * ((n : ℝ) + 2) = r * ((m : ℝ) + 2) := (div_eq_div_iff h1 h2).mp hre
        exact (mul_left_cancel₀ hr.ne' hmul).symm
      exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact div_lt_self hr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact hinf (hV.subset hsub)

/-! ### Discrepancy 3: Minkowski sum identity `P + P = V + P` -/

/-- **Counterexample to `∑_{i=1}^m P = V + ∑_{i=1}^{m-1} P` (`main.tex` line 456)**:
For `V = {1, Complex.I, -1 - Complex.I}` and `P = convexHull ℝ V`, we have `0 ∈ P + P` (in fact
`0 ∈ P`), whereas `0 ∉ V + P`. -/
theorem errata_minkowski_sum_counterexample :
    let V : Set ℂ := {1, Complex.I, -1 - Complex.I}
    let P : Set ℂ := convexHull ℝ V
    (0 : ℂ) ∈ P + P ∧ (0 : ℂ) ∉ V + P := by
  intro V P
  have h0P : (0 : ℂ) ∈ P := by
    have hV_sub : V ⊆ P := subset_convexHull ℝ V
    have h1P : (1 : ℂ) ∈ P := hV_sub (by simp [V])
    have hIP : (Complex.I : ℂ) ∈ P := hV_sub (by simp [V])
    have h3P : (-1 - Complex.I : ℂ) ∈ P := hV_sub (by simp [V])
    have hcomb12 : ((1 / 2 : ℝ) • (1 : ℂ) + (1 / 2 : ℝ) • Complex.I) ∈ P :=
      (convex_convexHull ℝ V) h1P hIP (by norm_num) (by norm_num) (by norm_num)
    have hcomb : ((2 / 3 : ℝ) • ((1 / 2 : ℝ) • (1 : ℂ) + (1 / 2 : ℝ) • Complex.I) +
        (1 / 3 : ℝ) • (-1 - Complex.I)) ∈ P :=
      (convex_convexHull ℝ V) hcomb12 h3P (by norm_num) (by norm_num) (by norm_num)
    have hzero : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • (1 : ℂ) + (1 / 2 : ℝ) • Complex.I) +
        (1 / 3 : ℝ) • (-1 - Complex.I) = 0 := by
      simp only [Complex.real_smul]
      push_cast
      ring
    rwa [hzero] at hcomb
  refine ⟨Set.mem_add.mpr ⟨0, h0P, 0, h0P, add_zero 0⟩, ?_⟩
  intro h0VP
  obtain ⟨v, hv, p, hp, hvp⟩ := Set.mem_add.mp h0VP
  have hp_neg : p = -v := eq_neg_of_add_eq_zero_right hvp
  subst hp_neg
  let S : Set ℂ := {z : ℂ | -1 ≤ 2 * z.re - z.im ∧ -1 ≤ 2 * z.im - z.re ∧ z.re + z.im ≤ 1}
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx1, hx2, hx3⟩
    rcases hy with ⟨hy1, hy2, hy3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul]
      nlinarith
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul]
      nlinarith
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul]
      nlinarith
  have hVS : V ⊆ S := by
    intro z hz
    rcases hz with rfl | rfl | hz3
    · norm_num [S]
    · norm_num [S]
    · rw [Set.mem_singleton_iff] at hz3
      subst hz3
      norm_num [S]
  have hPS : P ⊆ S := convexHull_min hVS hS_conv
  have hnegv : -v ∈ S := hPS hp
  rcases hv with rfl | rfl | hv3
  · norm_num [S] at hnegv
  · norm_num [S] at hnegv
  · rw [Set.mem_singleton_iff] at hv3
    subst hv3
    norm_num [S] at hnegv

end Papers.arxiv_2101_08654
