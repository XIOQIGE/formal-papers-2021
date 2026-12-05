/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Weak and Strong Convergence of
   Generalized Proximal Point Algorithms with Relaxed Parameters", arXiv:2110.07015,
   https://arxiv.org/abs/2110.07015. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07015.StrongConvergence

import Mathlib.Analysis.PSeries

/-!
# Specific Strong-Convergence Examples and Literature Comparisons

Formalization of `example:SpecificInstances` and `reamark:StrongConvergence` in Section 4
(*Convergence of generalized proximal point algorithms*, subsection *Strong convergence*) of
Hui Ouyang, *Weak and Strong Convergence of Generalized Proximal Point Algorithms with Relaxed
Parameters* (`arXiv:2110.07015`):

- `example:SpecificInstances` (1)–(3):
  - `tendsto_nearestPointProj_zeroSet_example1` and
    `tendsto_nearestPointProj_zeroSet_example1_tail`: repaired formulations of (1) with
    `c_k = k + 1` or positive `c_0` and `c_k = k` for `k ≥ 1`, together with
    `not_pos_stepsize_example1_verbatim` showing `c_0 = 0` violates `∀ k, 0 < c_k`;
  - `tendsto_nearestPointProj_zeroSet_example2`: verbatim formalization of (2);
  - `tendsto_nearestPointProj_zeroSet_example3`: repaired formulation of (3) with
    `β_k = γ_k = (k + 1) / (2 * (k + 2))`, together with
    `not_summable_psi_example3_verbatim`, `tendsto_ratio_example3_verbatim`, and
    `counterexample_example3_verbatim` on `H = ℝ`, `A = ofFun 0` for the verbatim choice
    `β_k = γ_k = k / (2 * (k + 2))`.
- `reamark:StrongConvergence` (1)–(5):
  - `tendsto_nearestPointProj_zeroSet_xu2002` (Xu 2002 Theorem 5.1);
  - `tendsto_nearestPointProj_zeroSet_yaonoor2008` (Yao–Noor 2008 Theorem 3.3);
  - `tendsto_nearestPointProj_zeroSet_wang2011` (Wang 2011 Theorem 4 / Xu 2006 Theorem 3.3) and
    `tendsto_nearestPointProj_zeroSet_boikanyoMorosanu2010` (Boikanyo–Moroșanu 2010 Theorem 1);
  - `tendsto_nearestPointProj_zeroSet_marinoXu2004` (Marino–Xu 2004 Theorem 4.1);
  - `tendsto_nearestPointProj_zeroSet_yaoShahzad2012` (Yao–Shahzad 2012 Theorem 3.1).
-/

@[expose] public section

open Bornology Filter Metric MonotoneOperator Set Topology VariationalAnalysis
open scoped InnerProductSpace

namespace Papers.arxiv_2110_07015

section AuxiliaryBounds

private lemma not_summable_one_div_add_two : ¬ Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 2) := by
  intro h
  have hshift : Summable fun k : ℕ ↦ 1 / ((k + 2 : ℕ) : ℝ) :=
    h.congr fun k ↦ by push_cast; rfl
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun k : ℕ ↦ 1 / (k : ℝ)) 2).mp hshift)

private lemma summable_one_div_add_two_sq : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 2) ^ 2 := by
  have h2 : Summable fun k : ℕ ↦ 1 / (k : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hshift : Summable fun k : ℕ ↦ 1 / ((k + 2 : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff (f := fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) 2).mpr h2
  exact hshift.congr fun k ↦ by push_cast; rfl

private lemma summable_one_div_add_two_mul_add_three :
    Summable fun k : ℕ ↦ 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    summable_one_div_add_two_sq
  have h1 : ((k : ℝ) + 2) ^ 2 ≤ ((k : ℝ) + 2) * ((k : ℝ) + 3) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact one_div_le_one_div_of_le (by positivity) h1

private lemma not_summable_one_sub_kp1_div_kp2_sq :
    ¬ Summable fun k : ℕ ↦ 1 - (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 := by
  intro h
  have hle : ∀ k : ℕ, 1 / ((k : ℝ) + 2) ≤ 1 - (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 := fun k ↦ by
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    rw [div_le_iff₀ (by positivity)]
    field_simp [hk2]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact not_summable_one_div_add_two
    (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle h)

private lemma tendsto_one_div_add_const (d : ℝ) :
    Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + d)) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ ↦ ((k : ℝ) + d)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa only [one_div] using h

private lemma bddAbove_norm_of_tendsto_zero' {E : Type*} [NormedAddCommGroup E] {e : ℕ → E}
    (he : Tendsto e atTop (𝓝 0)) : BddAbove (range fun k ↦ ‖e k‖) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp he.cauchySeq.isBounded_range
  exact ⟨R, by rintro _ ⟨k, rfl⟩; exact hR (e k) (mem_range_self k)⟩

private lemma rho_half_seq_eq (k : ℕ) :
    let b : ℝ := ((k : ℝ) + 1) / (2 * ((k : ℝ) + 2))
    |b + b / 2| + |b / 2| = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
  intro b
  have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  dsimp only [b]
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hk2]
  ring

private lemma one_div_add_three_add_kp1_div_kp2_le_one (k : ℕ) :
    1 / ((k : ℝ) + 3) + ((k : ℝ) + 1) / ((k : ℝ) + 2) ≤ 1 := by
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
  rw [← sub_nonneg]
  field_simp [hk2, hk3]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma one_sub_half_kp1_div_kp2_eq (k : ℕ) :
    let b : ℝ := ((k : ℝ) + 1) / (2 * ((k : ℝ) + 2))
    1 - b - b = 1 / ((k : ℝ) + 2) := by
  intro b
  dsimp only [b]
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hk2]
  ring

private lemma one_sub_add_three_sub_half_kp1_eq (k : ℕ) :
    let b : ℝ := ((k : ℝ) + 1) / (2 * ((k : ℝ) + 2))
    1 - 1 / ((k : ℝ) + 3) - b - b = 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
  intro b
  dsimp only [b]
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
  field_simp [hk2, hk3]
  ring

private lemma ys_half_seq_bounds :
    let β : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / (2 * ((k : ℝ) + 2))
    (∀ k, |β k + β k / 2| + |β k / 2| < 1) ∧
      (¬ Summable fun k ↦ 1 - (|β k + β k / 2| + |β k / 2|) ^ 2) ∧
      limsup (fun k ↦ |β k|) atTop < 1 ∧
      0 < liminf (fun k ↦ 1 - β k - β k / 2) atTop ∧
      limsup (fun k ↦ 1 - β k - β k / 2) atTop < 1 ∧
      BddAbove (range fun k ↦
        (1 - β k - β k) / (1 - (|β k + β k / 2| + |β k / 2|) ^ 2)) := by
  intro β
  have hρ_eq : ∀ k, |β k + β k / 2| + |β k / 2| = ((k : ℝ) + 1) / ((k : ℝ) + 2) :=
    rho_half_seq_eq
  have hid : ∀ k, 1 - β k - β k / 2 = ((k : ℝ) + 5) / (4 * ((k : ℝ) + 2)) := fun k ↦ by
    dsimp only [β]
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hk2]
    ring
  refine ⟨fun k ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hρ_eq k, div_lt_one (by positivity)]
    linarith
  · simpa only [hρ_eq] using not_summable_one_sub_kp1_div_kp2_sq
  · have hbdL : IsBoundedUnder (· ≥ ·) atTop fun k ↦ |β k| :=
      isBoundedUnder_of ⟨0, fun _ ↦ abs_nonneg _⟩
    have hle : ∀ k, |β k| ≤ 1 / 2 := fun k ↦ by
      have hβ_nn : 0 ≤ β k := by dsimp only [β]; positivity
      rw [abs_of_nonneg hβ_nn]
      dsimp only [β]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact (limsup_le_of_le hbdL.isCoboundedUnder_le (Eventually.of_forall hle)).trans_lt
      (by norm_num)
  · have hbdU : IsBoundedUnder (· ≤ ·) atTop fun k ↦ 1 - β k - β k / 2 :=
      isBoundedUnder_of ⟨1, fun k ↦ by
        rw [hid k, div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) k]⟩
    have hge : ∀ k, (1 / 4 : ℝ) ≤ 1 - β k - β k / 2 := fun k ↦ by
      rw [hid k, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (by norm_num : (0 : ℝ) < 1 / 4).trans_le
      (le_liminf_of_le hbdU.isCoboundedUnder_ge (Eventually.of_forall hge))
  · have hbdL : IsBoundedUnder (· ≥ ·) atTop fun k ↦ 1 - β k - β k / 2 :=
      isBoundedUnder_of ⟨0, fun k ↦ by rw [hid k]; positivity⟩
    have hle : ∀ k, 1 - β k - β k / 2 ≤ 5 / 8 := fun k ↦ by
      rw [hid k, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (limsup_le_of_le hbdL.isCoboundedUnder_le (Eventually.of_forall hle)).trans_lt
      (by norm_num)
  · refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [hρ_eq k]
    dsimp only [β]
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hden : 0 < 1 - (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 := by
      have hlt : (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 < 1 :=
        pow_lt_one₀ (by positivity) (by rw [div_lt_one (by positivity)]; linarith) two_ne_zero
      linarith
    rw [div_le_one hden]
    field_simp [hk2]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma rho_sq_one_sub_ge_of_beta_zero {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Icc (0 : ℝ) 1)
    (hdiv : ¬ Summable α) :
    let γ : ℕ → ℝ := fun k ↦ 1 - α k
    (∀ k, |(0 : ℝ) + γ k / 2| + |γ k / 2| = 1 - α k) ∧
      (∀ k, |α k| + (|(0 : ℝ) + γ k / 2| + |γ k / 2|) ≤ 1) ∧
      (∀ k, 0 ≤ (0 : ℝ) + γ k) ∧
      (∀ k, (|(0 : ℝ) + γ k / 2| + |γ k / 2|) ^ 2 - 0 - γ k ≤ 0) ∧
      (¬ Summable fun k ↦ 1 - (|(0 : ℝ) + γ k / 2| + |γ k / 2|) ^ 2) := by
  intro γ
  have hρ_eq : ∀ k, |(0 : ℝ) + γ k / 2| + |γ k / 2| = 1 - α k := fun k ↦ by
    have hnn : 0 ≤ (1 - α k) / 2 := by linarith [(hα k).2]
    dsimp only [γ]
    rw [zero_add, abs_of_nonneg hnn]
    ring
  refine ⟨hρ_eq, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun hsum ↦ hdiv ?_⟩
  · rw [hρ_eq k, abs_of_nonneg (hα k).1]
    linarith
  · dsimp only [γ]; linarith [(hα k).2]
  · rw [hρ_eq k]
    dsimp only [γ]
    nlinarith [(hα k).1, (hα k).2]
  · refine Summable.of_nonneg_of_le (fun k ↦ (hα k).1) (fun k ↦ ?_) hsum
    rw [hρ_eq k]
    nlinarith [(hα k).1, (hα k).2]

private lemma liminf_limsup_eta_of_Ioo {β γ ε : ℕ → ℝ}
    (hβ : ∀ k, β k ∈ Ioo (0 : ℝ) 1) (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
    (hsum : ∀ k, ε k + β k + γ k = 1) (hε0 : Tendsto ε atTop (𝓝 0))
    (hβ_li : 0 < liminf β atTop) (hβ_ls : limsup β atTop < 1) :
    0 < liminf (fun k ↦ 1 - β k - γ k / 2) atTop ∧
      limsup (fun k ↦ 1 - β k - γ k / 2) atTop < 1 := by
  have hη_eq : ∀ k, 1 - β k - γ k / 2 = 1 / 2 - β k / 2 + ε k / 2 := fun k ↦ by
    linarith [hsum k]
  have hη_bdU : IsBoundedUnder (· ≤ ·) atTop fun k ↦ 1 - β k - γ k / 2 :=
    isBoundedUnder_of ⟨2, fun k ↦ by rw [hη_eq k]; linarith [(hε k).2, (hβ k).1]⟩
  have hη_bdL : IsBoundedUnder (· ≥ ·) atTop fun k ↦ 1 - β k - γ k / 2 :=
    isBoundedUnder_of ⟨0, fun k ↦ by rw [hη_eq k]; linarith [(hε k).1, (hβ k).2]⟩
  have hβ_bdU : IsBoundedUnder (· ≤ ·) atTop β :=
    isBoundedUnder_of ⟨1, fun k ↦ (hβ k).2.le⟩
  have hβ_bdL : IsBoundedUnder (· ≥ ·) atTop β :=
    isBoundedUnder_of ⟨0, fun k ↦ (hβ k).1.le⟩
  refine ⟨?_, ?_⟩
  · set b₁ : ℝ := (limsup β atTop + 1) / 2
    have hb₁_lt : b₁ < 1 := by dsimp only [b₁]; linarith
    have hlt : limsup β atTop < b₁ := by dsimp only [b₁]; linarith
    have hev : ∀ᶠ k in atTop, (1 - b₁) / 2 ≤ 1 - β k - γ k / 2 :=
      (eventually_lt_of_limsup_lt hlt hβ_bdU).mono fun k hk ↦ by
        rw [hη_eq k]
        linarith [(hε k).1]
    exact (by linarith : (0 : ℝ) < (1 - b₁) / 2).trans_le
      (le_liminf_of_le hη_bdU.isCoboundedUnder_ge hev)
  · set b₀ : ℝ := liminf β atTop / 2
    have hb₀_pos : 0 < b₀ := half_pos hβ_li
    have hev_β : ∀ᶠ k in atTop, b₀ < β k := eventually_lt_of_lt_liminf (half_lt_self hβ_li) hβ_bdL
    have hev_ε : ∀ᶠ k in atTop, ε k < b₀ / 2 := hε0.eventually (gt_mem_nhds (half_pos hb₀_pos))
    have hev : ∀ᶠ k in atTop, 1 - β k - γ k / 2 ≤ 1 / 2 - b₀ / 4 :=
      (hev_β.and hev_ε).mono fun k ⟨hkβ, hkε⟩ ↦ by
        rw [hη_eq k]
        linarith
    exact (limsup_le_of_le hη_bdL.isCoboundedUnder_le hev).trans_lt (by linarith)

private lemma tendsto_one_sub_div_succ_of_inf_pos_of_diff_zero {c : ℕ → ℝ}
    (hc : ∀ k, 0 < c k) (hc_inf : 0 < ⨅ k, c k)
    (hc_diff : Tendsto (fun k ↦ c (k + 1) - c k) atTop (𝓝 0)) :
    Tendsto (fun k ↦ 1 - c k / c (k + 1)) atTop (𝓝 0) := by
  set c_bar := ⨅ k, c k
  have hc_bddB : BddBelow (range c) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hc k).le⟩
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) (by simpa only [abs_zero, zero_div] using hc_diff.abs.div_const c_bar))
  rw [Real.norm_eq_abs, show 1 - c k / c (k + 1) = (c (k + 1) - c k) / c (k + 1) by
    field_simp [(hc (k + 1)).ne'], abs_div, abs_of_pos (hc (k + 1))]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hc_inf (ciInf_le hc_bddB (k + 1))

end AuxiliaryBounds

section Examples

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma tendsto_nearestPointProj_zeroSet_example1_general {A : H → Set H}
    (hA : IsMaximalMonotone A) (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc_top : Tendsto c atTop atTop) (u : H) (e : ℕ → H) (x₀ : H)
    (he : ∀ k, ‖e k‖ ≤ 1 / ((k : ℝ) + 2) ^ 2) :
    let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 3)
    let β : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let γ : ℕ → ℝ := fun k ↦ (k : ℝ) / ((k : ℝ) + 2)
    Tendsto (gppaIter u A c α β γ 1 e x₀) atTop (𝓝 (nearestPointProj (zeroSet A) u)) := by
  intro α β γ
  have hρ_eq : ∀ k, |β k + γ k / 2| + |γ k / 2| = ((k : ℝ) + 1) / ((k : ℝ) + 2) := fun k ↦ by
    have h1 : 0 ≤ β k + γ k / 2 := by dsimp only [β, γ]; positivity
    have h2 : 0 ≤ γ k / 2 := by dsimp only [γ]; positivity
    rw [abs_of_nonneg h1, abs_of_nonneg h2]
    dsimp only [β, γ]
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hk2]
    ring
  have hdiv : ¬ Summable fun k ↦ 1 - (|β k + γ k / 2| + |γ k / 2|) ^ 2 := by
    simpa only [hρ_eq] using not_summable_one_sub_kp1_div_kp2_sq
  have hαρ : ∀ k, |α k| + (|β k + γ k / 2| + |γ k / 2|) ≤ 1 := fun k ↦ by
    rw [hρ_eq k, abs_of_nonneg (by dsimp only [α]; positivity)]
    exact one_div_add_three_add_kp1_div_kp2_le_one k
  have hβγ_nn : ∀ k, 0 ≤ β k + γ k := fun k ↦ by dsimp only [β, γ]; positivity
  have hξ_le : ∀ k, (|β k + γ k / 2| + |γ k / 2|) ^ 2 - β k - γ k ≤ 0 := fun k ↦ by
    rw [hρ_eq k]
    dsimp only [β, γ]
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hnum : (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 - 1 / ((k : ℝ) + 2) - (k : ℝ) / ((k : ℝ) + 2) =
        -(((k : ℝ) + 1) / ((k : ℝ) + 2) ^ 2) := by
      field_simp [hk2]
      ring
    rw [hnum]
    exact neg_nonpos.mpr (by positivity)
  have hψ_sum : Summable fun k ↦ |1 - α k - β k - γ k| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
      summable_one_div_add_two_mul_add_three
    have heq : 1 - α k - β k - γ k = 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
      dsimp only [α, β, γ]
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
      field_simp [hk2, hk3]
      ring
    rw [heq, abs_of_nonneg (by positivity)]
  have hδe_sum : Summable fun k ↦ ‖(1 : ℕ → ℝ) k • e k‖ := by
    simpa only [Pi.one_apply, one_smul] using
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) he summable_one_div_add_two_sq
  have hγ1 : Tendsto γ atTop (𝓝 1) := by
    have heq : γ = fun k : ℕ ↦ 1 - 2 * (1 / ((k : ℝ) + 2)) := funext fun k ↦ by
      dsimp only [γ]
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hk2]
      ring
    rw [heq]
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub ((tendsto_one_div_add_const 2).const_mul 2)
  exact tendsto_nearestPointProj_zeroSet hA hzer hc u α β γ 1 e x₀ hdiv
    (Or.inl ⟨hαρ, hβγ_nn, hξ_le, hψ_sum, hδe_sum,
      tendsto_one_div_add_const 3, tendsto_one_div_add_const 2, hγ1, hc_top⟩)

/-- Repaired ``(1) with shifted stepsize `c_k = k + 1`:
strong convergence to `P_{zer A} u` when `α_k = 1/(k+3)`, `β_k = 1/(k+2)`, `γ_k = k/(k+2)`,
`δ_k ≡ 1`, `c_k = k + 1`, and `‖e_k‖ ≤ 1/(k+2)^2`. -/
theorem tendsto_nearestPointProj_zeroSet_example1 {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) (u : H) (e : ℕ → H) (x₀ : H)
    (he : ∀ k, ‖e k‖ ≤ 1 / ((k : ℝ) + 2) ^ 2) :
    let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 3)
    let β : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let γ : ℕ → ℝ := fun k ↦ (k : ℝ) / ((k : ℝ) + 2)
    let c : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    Tendsto (gppaIter u A c α β γ 1 e x₀) atTop (𝓝 (nearestPointProj (zeroSet A) u)) :=
  tendsto_nearestPointProj_zeroSet_example1_general hA hzer (fun _ ↦ by positivity)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) u e x₀ he

/-- Repaired ``(1) with `0 < c_k` for all `k` and `c_k = k` for
all `k ≥ 1`: strong convergence to `P_{zer A} u`. -/
theorem tendsto_nearestPointProj_zeroSet_example1_tail {A : H → Set H}
    (hA : IsMaximalMonotone A) (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc_tail : ∀ k, 1 ≤ k → c k = (k : ℝ)) (u : H) (e : ℕ → H) (x₀ : H)
    (he : ∀ k, ‖e k‖ ≤ 1 / ((k : ℝ) + 2) ^ 2) :
    let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 3)
    let β : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let γ : ℕ → ℝ := fun k ↦ (k : ℝ) / ((k : ℝ) + 2)
    Tendsto (gppaIter u A c α β γ 1 e x₀) atTop (𝓝 (nearestPointProj (zeroSet A) u)) :=
  tendsto_nearestPointProj_zeroSet_example1_general hA hzer hc
    (tendsto_natCast_atTop_atTop.congr'
      (Eventually.mono (eventually_ge_atTop 1) fun k hk ↦ (hc_tail k hk).symm))
    u e x₀ he

/-- Disproof for the verbatim stepsize `c_k = k` in ``(1):
at `k = 0 ∈ ℕ`, `c_0 = 0`, violating `c_k > 0`. -/
theorem not_pos_stepsize_example1_verbatim : ¬ (∀ k : ℕ, (0 : ℝ) < (k : ℝ)) := fun h ↦
  lt_irrefl (0 : ℝ) (by simpa using h 0)

/-- Formalization of ``(2): with `u = 0`, `α_k ≡ 0`,
`β_k = γ_k = (k+1)/(2(k+2))`, `δ_k = 1/(k+3)`, `c_k ≡ c > 0`, and `e_k → 0`,
`(x_k)` converges strongly to `P_{zer A} 0`. -/
theorem tendsto_nearestPointProj_zeroSet_example2 {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {c₀ : ℝ} (hc₀ : 0 < c₀) (e : ℕ → H) (x₀ : H)
    (he0 : Tendsto e atTop (𝓝 0)) :
    let β : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / (2 * ((k : ℝ) + 2))
    let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 3)
    Tendsto (gppaIter 0 A (fun _ ↦ c₀) 0 β β δ e x₀) atTop
      (𝓝 (nearestPointProj (zeroSet A) 0)) := by
  intro β δ
  obtain ⟨hξ_lt1, hdiv, hβ_ls, hη_li, hη_ls, hdiv_bdd⟩ := ys_half_seq_bounds
  have hδe_rat : Tendsto (fun k ↦ (1 - β k - β k)⁻¹ • (δ k • e k)) atTop (𝓝 0) := by
    have hcoeff : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) / ((k : ℝ) + 3)) atTop (𝓝 1) := by
      have heq : (fun k : ℕ ↦ ((k : ℝ) + 2) / ((k : ℝ) + 3)) =
          fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 3) := funext fun k ↦ by
        have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
        field_simp [hk3]
        ring
      rw [heq]
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_one_div_add_const 3)
    have hmul : (fun k : ℕ ↦ (1 - β k - β k)⁻¹ • (δ k • e k)) =
        fun k : ℕ ↦ (((k : ℝ) + 2) / ((k : ℝ) + 3)) • e k := funext fun k ↦ by
      rw [smul_smul]
      congr 1
      dsimp only [β, δ]
      rw [one_sub_half_kp1_div_kp2_eq k]
      field_simp
    rw [hmul]
    simpa only [one_smul] using hcoeff.smul he0
  have hc_ratio : Tendsto (fun _ : ℕ ↦ 1 - c₀ / c₀) atTop (𝓝 0) := by
    rw [div_self hc₀.ne', sub_self]
    exact tendsto_const_nhds
  have he_bdd : BddAbove (range fun k ↦ ‖e k‖) := bddAbove_norm_of_tendsto_zero' he0
  have hφδ_sum : Summable fun k ↦ |1 - β k - β k - δ k| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
      summable_one_div_add_two_mul_add_three
    have heq : 1 - β k - β k - δ k = 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
      rw [show 1 - β k - β k - δ k = 1 - δ k - β k - β k by ring]
      exact one_sub_add_three_sub_half_kp1_eq k
    rw [heq, abs_of_nonneg (by positivity)]
  have hξδ : ∀ k, |β k + β k / 2| + |β k / 2| + |δ k| ≤ 1 := fun k ↦ by
    rw [rho_half_seq_eq k, abs_of_nonneg (by dsimp only [δ]; positivity), add_comm]
    exact one_div_add_three_add_kp1_div_kp2_le_one k
  have hφ0 : Tendsto (fun k ↦ 1 - β k - β k) atTop (𝓝 0) := by
    rw [show (fun k : ℕ ↦ 1 - β k - β k) = fun k : ℕ ↦ 1 / ((k : ℝ) + 2) from
      funext one_sub_half_kp1_div_kp2_eq]
    exact tendsto_one_div_add_const 2
  exact tendsto_nearestPointProj_zeroSet_ys hA hzer (fun _ ↦ hc₀) 0 0 β β δ e x₀
    hξ_lt1 hdiv hβ_ls hη_li hη_ls hδe_rat hc_ratio hdiv_bdd
    (Or.inl (by simpa only [ciInf_const] using hc₀))
    (Or.inl ⟨rfl, hφδ_sum, he_bdd, hξδ, fun _ ↦ rfl, hφ0⟩)

/-- Repaired ``(3): replacing `k/(2(k+2))` by
`β_k = γ_k = (k+1)/(2(k+2))` with `α_k = 1/(k+3)`, `δ_k ≡ 1`, `c_k ≡ c > 0`, and
`‖e_k‖ ≤ 1/(k+2)^2` gives `x_k → P_{zer A} u`. -/
theorem tendsto_nearestPointProj_zeroSet_example3 {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {c₀ : ℝ} (hc₀ : 0 < c₀) (u : H) (e : ℕ → H) (x₀ : H)
    (he : ∀ k, ‖e k‖ ≤ 1 / ((k : ℝ) + 2) ^ 2) :
    let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 3)
    let β : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / (2 * ((k : ℝ) + 2))
    Tendsto (gppaIter u A (fun _ ↦ c₀) α β β 1 e x₀) atTop
      (𝓝 (nearestPointProj (zeroSet A) u)) := by
  intro α β
  obtain ⟨hξ_lt1, hdiv, hβ_ls, hη_li, hη_ls, hdiv_bdd⟩ := ys_half_seq_bounds
  have hφ_eq : ∀ k, 1 - β k - β k = 1 / ((k : ℝ) + 2) := one_sub_half_kp1_div_kp2_eq
  have hδe_rat : Tendsto (fun k ↦ (1 - β k - β k)⁻¹ • ((1 : ℕ → ℝ) k • e k)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (tendsto_one_div_add_const 2))
    rw [Pi.one_apply, one_smul, hφ_eq k, one_div, inv_inv, norm_smul, Real.norm_of_nonneg
      (by positivity)]
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    calc ((k : ℝ) + 2) * ‖e k‖ ≤ ((k : ℝ) + 2) * (1 / ((k : ℝ) + 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (he k) (by positivity)
      _ = ((k : ℝ) + 2)⁻¹ := by rw [one_div]; field_simp [hk2]
  have hc_ratio : Tendsto (fun _ : ℕ ↦ 1 - c₀ / c₀) atTop (𝓝 0) := by
    rw [div_self hc₀.ne', sub_self]
    exact tendsto_const_nhds
  have hαξ : ∀ k, |α k| + (|β k + β k / 2| + |β k / 2|) ≤ 1 := fun k ↦ by
    rw [rho_half_seq_eq k, abs_of_nonneg (by dsimp only [α]; positivity)]
    exact one_div_add_three_add_kp1_div_kp2_le_one k
  have hψ_eq : ∀ k, 1 - α k - β k - β k = 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) :=
    one_sub_add_three_sub_half_kp1_eq
  have hψ_rat : Tendsto (fun k ↦ (1 - α k - β k - β k) / (1 - β k - β k)) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ (1 - α k - β k - β k) / (1 - β k - β k)) =
        fun k : ℕ ↦ 1 / ((k : ℝ) + 3) := funext fun k ↦ by
      rw [hψ_eq k, hφ_eq k]
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
      field_simp [hk2, hk3]
    rw [heq]
    exact tendsto_one_div_add_const 3
  have hδe_sum : Summable fun k ↦ ‖(1 : ℕ → ℝ) k • e k‖ := by
    simpa only [Pi.one_apply, one_smul] using
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) he summable_one_div_add_two_sq
  have hψ_sum : Summable fun k ↦ |1 - α k - β k - β k| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
      summable_one_div_add_two_mul_add_three
    rw [hψ_eq k, abs_of_nonneg (by positivity)]
  exact tendsto_nearestPointProj_zeroSet_ys hA hzer (fun _ ↦ hc₀) u α β β 1 e x₀
    hξ_lt1 hdiv hβ_ls hη_li hη_ls hδe_rat hc_ratio hdiv_bdd
    (Or.inl (by simpa only [ciInf_const] using hc₀))
    (Or.inr (Or.inr ⟨hαξ, tendsto_one_div_add_const 3, hψ_rat, hδe_sum, hψ_sum⟩))

/-- Failure of `∑ |1 - α_k - β_k - γ_k| < ∞` for the verbatim coefficients
`α_k = 1/(k+3)` and `β_k = γ_k = k/(2(k+2))` in ``(3). -/
theorem not_summable_psi_example3_verbatim :
    ¬ Summable fun k : ℕ ↦
      |1 - 1 / ((k : ℝ) + 3) - (k : ℝ) / (2 * ((k : ℝ) + 2)) -
        (k : ℝ) / (2 * ((k : ℝ) + 2))| := by
  intro hsum
  have hle : ∀ k : ℕ, 1 / ((k : ℝ) + 2) ≤
      |1 - 1 / ((k : ℝ) + 3) - (k : ℝ) / (2 * ((k : ℝ) + 2)) -
        (k : ℝ) / (2 * ((k : ℝ) + 2))| := fun k ↦ by
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
    have heq : 1 - 1 / ((k : ℝ) + 3) - (k : ℝ) / (2 * ((k : ℝ) + 2)) -
        (k : ℝ) / (2 * ((k : ℝ) + 2)) =
        ((k : ℝ) + 4) / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
      field_simp [hk2, hk3]
      ring
    rw [heq, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact not_summable_one_div_add_two
    (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsum)

/-- Failure of `(1 - α_k - β_k - γ_k) / (1 - β_k - γ_k) → 0` for the verbatim coefficients
`α_k = 1/(k+3)` and `β_k = γ_k = k/(2(k+2))` in ``(3):
the ratio converges to `1 / 2 ≠ 0`. -/
theorem tendsto_ratio_example3_verbatim :
    Tendsto (fun k : ℕ ↦
        (1 - 1 / ((k : ℝ) + 3) - (k : ℝ) / (2 * ((k : ℝ) + 2)) -
            (k : ℝ) / (2 * ((k : ℝ) + 2))) /
          (1 - (k : ℝ) / (2 * ((k : ℝ) + 2)) - (k : ℝ) / (2 * ((k : ℝ) + 2))))
      atTop (𝓝 (1 / 2)) := by
  have heq : (fun k : ℕ ↦
      (1 - 1 / ((k : ℝ) + 3) - (k : ℝ) / (2 * ((k : ℝ) + 2)) -
          (k : ℝ) / (2 * ((k : ℝ) + 2))) /
        (1 - (k : ℝ) / (2 * ((k : ℝ) + 2)) - (k : ℝ) / (2 * ((k : ℝ) + 2)))) =
      fun k : ℕ ↦ 1 / 2 + (1 / 2 : ℝ) * (1 / ((k : ℝ) + 3)) := funext fun k ↦ by
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
    field_simp [hk2, hk3]
    ring
  rw [heq]
  simpa only [mul_zero, add_zero] using
    tendsto_const_nhds.add ((tendsto_one_div_add_const 3).const_mul (1 / 2))

/-- Compiling counterexample on `H = ℝ`, `A = ofFun 0`, `c_k ≡ 1`, `u = 1`, `x₀ = 1`, `e_k ≡ 0`
showing that under the verbatim parameters `α_k = 1/(k+3)`, `β_k = γ_k = k/(2(k+2))`, `δ_k ≡ 1`
of ``(3), every iterate with `k ≥ 1` stays `≤ 1 / 2` and the
sequence fails to converge to `P_{zer A} 1 = 1`. -/
theorem counterexample_example3_verbatim :
    let A : ℝ → Set ℝ := ofFun (0 : ℝ → ℝ)
    let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 3)
    let β : ℕ → ℝ := fun k ↦ (k : ℝ) / (2 * ((k : ℝ) + 2))
    let x := gppaIter (1 : ℝ) A (fun _ ↦ 1) α β β 1 0 1
    IsMaximalMonotone A ∧ (zeroSet A).Nonempty ∧
      nearestPointProj (zeroSet A) (1 : ℝ) = 1 ∧
      (∀ k, 1 ≤ k → x k ≤ 1 / 2) ∧
      ¬ Tendsto x atTop (𝓝 (nearestPointProj (zeroSet A) (1 : ℝ))) := by
  intro A α β x
  have hA : IsMaximalMonotone A := isMaximalMonotone_zero
  have hzer : (zeroSet A).Nonempty := ⟨0, by simp [A]⟩
  have hproj : nearestPointProj (zeroSet A) (1 : ℝ) = 1 := by
    have hzero : zeroSet A = (Set.univ : Set ℝ) := by simp [A]
    have h0 : (0 : ℝ) ∈ convexNormalCone (zeroSet A) 1 := by simp [hzero]
    simpa only [add_zero] using (mem_convexNormalCone_iff_proj_eq hzer
      hA.isClosed_zeroSet hA.convex_zeroSet (by simp [hzero] : (1 : ℝ) ∈ zeroSet A)).mp h0
  have hJ : ∀ y : ℝ, resolvent A 1 y = y := fun y ↦
    ((hA.eq_resolvent_iff_mem (zero_lt_one : (0 : ℝ) < 1) (x := y) (y := y)).mpr
      (by simp [A])).symm
  have hle : ∀ k, 1 ≤ k → x k ≤ 1 / 2 := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
        have hstep : x (m + 1) =
            1 / ((m : ℝ) + 3) + ((m : ℝ) / ((m : ℝ) + 2)) * x m := by
          dsimp only [x]
          rw [gppaIter_succ, hJ, Pi.one_apply, Pi.zero_apply, smul_zero, add_zero]
          dsimp only [α, β, smul_eq_mul]
          have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hm2]
          ring
        rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm_pos
        · subst hm0
          rw [hstep]
          norm_num
        · have ih' : x m ≤ 1 / 2 := ih hm_pos
          have hm_nn : 0 ≤ (m : ℝ) / ((m : ℝ) + 2) := by positivity
          have h1 : x (m + 1) ≤ 1 / ((m : ℝ) + 3) + (m : ℝ) / ((m : ℝ) + 2) * (1 / 2) := by
            rw [hstep]
            exact add_le_add_right (mul_le_mul_of_nonneg_left ih' hm_nn) _
          have h2 : 1 / ((m : ℝ) + 3) + (m : ℝ) / ((m : ℝ) + 2) * (1 / 2) ≤ 1 / 2 := by
            have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
            have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
            rw [← sub_nonneg]
            field_simp [hm2, hm3]
            linarith
          exact h1.trans h2
  refine ⟨hA, hzer, hproj, hle, fun hlim ↦ ?_⟩
  rw [hproj] at hlim
  have hle1 : (1 : ℝ) ≤ 1 / 2 :=
    le_of_tendsto hlim (Eventually.mono (eventually_ge_atTop 1) fun k hk ↦ hle k hk)
  norm_num at hle1

end Examples

section Remarks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Generalization of Xu (2002) Theorem 5.1 (``(1)):
`u = x₀`, `α_k ∈ [0, 1]`, `β_k = 0`, `γ_k = δ_k = 1 - α_k`, `α_k → 0`, `∑ α_k = ∞`, `c_k → ∞`,
and `∑ ‖e_k‖ < ∞` imply `x_k → P_{zer A} x₀`. -/
theorem tendsto_nearestPointProj_zeroSet_xu2002 {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (hc_top : Tendsto c atTop atTop)
    (α : ℕ → ℝ) (e : ℕ → H) (x₀ : H) (hα : ∀ k, α k ∈ Icc (0 : ℝ) 1)
    (hα0 : Tendsto α atTop (𝓝 0)) (hα_div : ¬ Summable α)
    (he_sum : Summable fun k ↦ ‖e k‖) :
    let γ : ℕ → ℝ := fun k ↦ 1 - α k
    Tendsto (gppaIter x₀ A c α 0 γ γ e x₀) atTop (𝓝 (nearestPointProj (zeroSet A) x₀)) := by
  intro γ
  obtain ⟨_, hαρ, hβγ_nn, hξ_le, hdiv⟩ := rho_sq_one_sub_ge_of_beta_zero hα hα_div
  have hψ_sum : Summable fun k ↦ |1 - α k - 0 - γ k| := by
    have h0 : (fun k ↦ |1 - α k - 0 - γ k|) = fun _ ↦ (0 : ℝ) := funext fun k ↦ by
      rw [show 1 - α k - 0 - γ k = 0 by dsimp only [γ]; ring, abs_zero]
    rw [h0]
    exact summable_zero
  have hδe_sum : Summable fun k ↦ ‖γ k • e k‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) he_sum
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by dsimp only [γ]; linarith [(hα k).2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by dsimp only [γ]; linarith [(hα k).1])
  have hβ0 : Tendsto (0 : ℕ → ℝ) atTop (𝓝 0) := tendsto_const_nhds
  have hγ1 : Tendsto γ atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hα0
  exact tendsto_nearestPointProj_zeroSet hA hzer hc x₀ α 0 γ γ e x₀ hdiv
    (Or.inl ⟨hαρ, hβγ_nn, hξ_le, hψ_sum, hδe_sum, hα0, hβ0, hγ1, hc_top⟩)

/-- Generalization of Yao–Noor (2008) Theorem 3.3 (``(2)):
`α_k, β_k, γ_k ∈ (0, 1)` with `α_k + β_k + γ_k = 1`, `δ_k ≡ 1`, `α_k → 0`, `∑ α_k = ∞`,
`0 < liminf β_k ≤ limsup β_k < 1`, `inf c_k > 0`, `c_{k+1} - c_k → 0`, and `∑ ‖e_k‖ < ∞` imply
`x_k → P_{zer A} u`. -/
theorem tendsto_nearestPointProj_zeroSet_yaonoor2008 {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (hc_inf : 0 < ⨅ k, c k)
    (hc_diff : Tendsto (fun k ↦ c (k + 1) - c k) atTop (𝓝 0))
    (u : H) (α β γ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hα : ∀ k, α k ∈ Ioo (0 : ℝ) 1) (hβ : ∀ k, β k ∈ Ioo (0 : ℝ) 1)
    (hγ : ∀ k, γ k ∈ Ioo (0 : ℝ) 1) (hsum : ∀ k, α k + β k + γ k = 1)
    (hα0 : Tendsto α atTop (𝓝 0)) (hα_div : ¬ Summable α)
    (hβ_li : 0 < liminf β atTop) (hβ_ls : limsup β atTop < 1)
    (he_sum : Summable fun k ↦ ‖e k‖) :
    Tendsto (gppaIter u A c α β γ 1 e x₀) atTop (𝓝 (nearestPointProj (zeroSet A) u)) := by
  have hρ_eq : ∀ k, |β k + γ k / 2| + |γ k / 2| = 1 - α k := fun k ↦ by
    have h1 : 0 ≤ β k + γ k / 2 := by linarith [(hβ k).1, (hγ k).1]
    have h2 : 0 ≤ γ k / 2 := by linarith [(hγ k).1]
    rw [abs_of_nonneg h1, abs_of_nonneg h2]
    linarith [hsum k]
  have hdiv : ¬ Summable fun k ↦ 1 - (|β k + γ k / 2| + |γ k / 2|) ^ 2 := fun h ↦
    hα_div (Summable.of_nonneg_of_le (fun k ↦ (hα k).1.le) (fun k ↦ by
      rw [hρ_eq k]
      nlinarith [(hα k).1, (hα k).2]) h)
  have hαρ : ∀ k, |α k| + (|β k + γ k / 2| + |γ k / 2|) ≤ 1 := fun k ↦ by
    rw [hρ_eq k, abs_of_pos (hα k).1]
    linarith
  have hβγ_nn : ∀ k, 0 ≤ β k + γ k := fun k ↦ by linarith [(hβ k).1, (hγ k).1]
  have hξ_le : ∀ k, (|β k + γ k / 2| + |γ k / 2|) ^ 2 - β k - γ k ≤ 0 := fun k ↦ by
    rw [hρ_eq k]
    have hbg : β k + γ k = 1 - α k := by linarith [hsum k]
    nlinarith [(hα k).1, (hα k).2]
  have hψ_sum : Summable fun k ↦ |1 - α k - β k - γ k| := by
    have h0 : (fun k ↦ |1 - α k - β k - γ k|) = fun _ ↦ (0 : ℝ) := funext fun k ↦ by
      rw [show 1 - α k - β k - γ k = 0 by linarith [hsum k], abs_zero]
    rw [h0]
    exact summable_zero
  have hδe_sum : Summable fun k ↦ ‖(1 : ℕ → ℝ) k • e k‖ := by
    simpa only [Pi.one_apply, one_smul] using he_sum
  have hβ_abs_ls : limsup (fun k ↦ |β k|) atTop < 1 := by
    have heq : (fun k ↦ |β k|) = β := funext fun k ↦ abs_of_pos (hβ k).1
    rw [heq]
    exact hβ_ls
  obtain ⟨hη_li, hη_ls⟩ := liminf_limsup_eta_of_Ioo hβ hα hsum hα0 hβ_li hβ_ls
  exact tendsto_nearestPointProj_zeroSet hA hzer hc u α β γ 1 e x₀ hdiv
    (Or.inr (Or.inl ⟨hαρ, hβγ_nn, hξ_le, hψ_sum, hδe_sum, hα0, hβ_abs_ls, hη_li, hη_ls,
      tendsto_one_sub_div_succ_of_inf_pos_of_diff_zero hc hc_inf hc_diff, Or.inl hc_inf⟩))

/-- Improvement of Wang (2011) Theorem 4 and Xu (2006) Theorem 3.3
(``(3)): `α_k ∈ (0, 1)`, `β_k = 0`, `γ_k = 1 - α_k`, `δ_k ≡ 1`,
`α_k → 0`, `∑ α_k = ∞`, `∑ ‖e_k‖ < ∞`, `1 - c_k / c_{k+1} → 0`, and `inf c_k > 0 ∨ c_k → ∞`
imply `x_k → P_{zer A} u`. -/
theorem tendsto_nearestPointProj_zeroSet_wang2011 {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc_ratio : Tendsto (fun k ↦ 1 - c k / c (k + 1)) atTop (𝓝 0))
    (hc_cond : 0 < ⨅ k, c k ∨ Tendsto c atTop atTop)
    (u : H) (α : ℕ → ℝ) (e : ℕ → H) (x₀ : H) (hα : ∀ k, α k ∈ Ioo (0 : ℝ) 1)
    (hα0 : Tendsto α atTop (𝓝 0)) (hα_div : ¬ Summable α)
    (he_sum : Summable fun k ↦ ‖e k‖) :
    let γ : ℕ → ℝ := fun k ↦ 1 - α k
    Tendsto (gppaIter u A c α 0 γ 1 e x₀) atTop (𝓝 (nearestPointProj (zeroSet A) u)) := by
  intro γ
  have hα_cc : ∀ k, α k ∈ Icc (0 : ℝ) 1 := fun k ↦ ⟨(hα k).1.le, (hα k).2.le⟩
  obtain ⟨_, hαρ, hβγ_nn, hξ_le, hdiv⟩ := rho_sq_one_sub_ge_of_beta_zero hα_cc hα_div
  have hψ_sum : Summable fun k ↦ |1 - α k - 0 - γ k| := by
    have h0 : (fun k ↦ |1 - α k - 0 - γ k|) = fun _ ↦ (0 : ℝ) := funext fun k ↦ by
      rw [show 1 - α k - 0 - γ k = 0 by dsimp only [γ]; ring, abs_zero]
    rw [h0]
    exact summable_zero
  have hδe_sum : Summable fun k ↦ ‖(1 : ℕ → ℝ) k • e k‖ := by
    simpa only [Pi.one_apply, one_smul] using he_sum
  have hβ_ls : limsup (fun k : ℕ ↦ |(0 : ℕ → ℝ) k|) atTop < 1 := by
    simpa only [Pi.zero_apply, abs_zero, limsup_const] using zero_lt_one
  have hη_lim : Tendsto (fun k : ℕ ↦ 1 - (0 : ℕ → ℝ) k - γ k / 2) atTop (𝓝 (1 / 2)) := by
    have heq : (fun k : ℕ ↦ 1 - (0 : ℕ → ℝ) k - γ k / 2) = fun k : ℕ ↦ (1 + α k) / 2 :=
      funext fun k ↦ by dsimp only [γ]; simp only [Pi.zero_apply]; ring
    rw [heq]
    simpa only [add_zero] using (tendsto_const_nhds.add hα0).div_const 2
  have hη_li : 0 < liminf (fun k : ℕ ↦ 1 - (0 : ℕ → ℝ) k - γ k / 2) atTop := by
    rw [hη_lim.liminf_eq]; norm_num
  have hη_ls : limsup (fun k : ℕ ↦ 1 - (0 : ℕ → ℝ) k - γ k / 2) atTop < 1 := by
    rw [hη_lim.limsup_eq]; norm_num
  exact tendsto_nearestPointProj_zeroSet hA hzer hc u α 0 γ 1 e x₀ hdiv
    (Or.inr (Or.inl ⟨hαρ, hβγ_nn, hξ_le, hψ_sum, hδe_sum, hα0, hβ_ls,
      hη_li, hη_ls, hc_ratio, hc_cond⟩))

/-- Improvement of Boikanyo–Moroșanu (2010) Theorem 1 (``(3)):
`α_k ∈ (0, 1)`, `β_k = 0`, `γ_k = 1 - α_k`, `δ_k ≡ 1`, `α_k → 0`, `∑ α_k = ∞`, `c_k → ∞`,
and `(α_k)⁻¹ • e_k → 0` imply `x_k → P_{zer A} u`. -/
theorem tendsto_nearestPointProj_zeroSet_boikanyoMorosanu2010 {A : H → Set H}
    (hA : IsMaximalMonotone A) (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc_top : Tendsto c atTop atTop) (u : H) (α : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hα : ∀ k, α k ∈ Ioo (0 : ℝ) 1) (hα0 : Tendsto α atTop (𝓝 0))
    (hα_div : ¬ Summable α) (he_rat : Tendsto (fun k ↦ (α k)⁻¹ • e k) atTop (𝓝 0)) :
    let γ : ℕ → ℝ := fun k ↦ 1 - α k
    Tendsto (gppaIter u A c α 0 γ 1 e x₀) atTop (𝓝 (nearestPointProj (zeroSet A) u)) := by
  intro γ
  have hα_cc : ∀ k, α k ∈ Icc (0 : ℝ) 1 := fun k ↦ ⟨(hα k).1.le, (hα k).2.le⟩
  obtain ⟨hρ_eq, _, _, _, hdiv⟩ := rho_sq_one_sub_ge_of_beta_zero hα_cc hα_div
  have hα_oc : ∀ k, α k ∈ Ioc (0 : ℝ) 1 := fun k ↦ ⟨(hα k).1, (hα k).2.le⟩
  have hαρ : ∀ k, α k + (|(0 : ℝ) + γ k / 2| + |γ k / 2|) ≤ 1 := fun k ↦ by
    rw [hρ_eq k]
    linarith
  have hβ0 : Tendsto (0 : ℕ → ℝ) atTop (𝓝 0) := tendsto_const_nhds
  have hγ1 : Tendsto γ atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hα0
  have hδe_rat : Tendsto (fun k ↦ (α k)⁻¹ • ((1 : ℕ → ℝ) k • e k)) atTop (𝓝 0) := by
    simpa only [Pi.one_apply, one_smul] using he_rat
  have hψ_rat : Tendsto (fun k ↦ (1 - α k - 0 - γ k) / α k) atTop (𝓝 0) := by
    have h0 : (fun k ↦ (1 - α k - 0 - γ k) / α k) = fun _ ↦ (0 : ℝ) := funext fun k ↦ by
      rw [show 1 - α k - 0 - γ k = 0 by dsimp only [γ]; ring, zero_div]
    rw [h0]
    exact tendsto_const_nhds
  exact tendsto_nearestPointProj_zeroSet hA hzer hc u α 0 γ 1 e x₀ hdiv
    (Or.inr (Or.inr (Or.inr ⟨hα_oc, hαρ, hα0, hβ0, hγ1, hδe_rat, hψ_rat, hc_top⟩)))

/-- Generalization of Marino–Xu (2004) Theorem 4.1 (``(4)):
`α_k ∈ (0, 1]`, `β_k = 0`, `γ_k = 1 - α_k`, `δ_k ≡ 1`, `α_k → 0`, `∑ α_k = ∞`,
`∑ |α_{k+1} - α_k| < ∞ ∨ α_k / α_{k+1} → 1`, `inf c_k > 0`, `∑ |c_{k+1} - c_k| < ∞`, and
`∑ ‖e_k‖ < ∞` imply `x_k → P_{zer A} u`. -/
theorem tendsto_nearestPointProj_zeroSet_marinoXu2004 {A : H → Set H}
    (hA : IsMaximalMonotone A) (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc_inf : 0 < ⨅ k, c k) (hc_var : Summable fun k ↦ |c (k + 1) - c k|)
    (u : H) (α : ℕ → ℝ) (e : ℕ → H) (x₀ : H) (hα : ∀ k, α k ∈ Ioc (0 : ℝ) 1)
    (hα0 : Tendsto α atTop (𝓝 0)) (hα_div : ¬ Summable α)
    (hα_var : (Summable fun k ↦ |α (k + 1) - α k|) ∨
      Tendsto (fun k ↦ α k / α (k + 1)) atTop (𝓝 1))
    (he_sum : Summable fun k ↦ ‖e k‖) :
    let γ : ℕ → ℝ := fun k ↦ 1 - α k
    Tendsto (gppaIter u A c α 0 γ 1 e x₀) atTop (𝓝 (nearestPointProj (zeroSet A) u)) := by
  intro γ
  have hα_cc : ∀ k, α k ∈ Icc (0 : ℝ) 1 := fun k ↦ ⟨(hα k).1.le, (hα k).2⟩
  obtain ⟨_, hαρ, hβγ_nn, hξ_le, hdiv⟩ := rho_sq_one_sub_ge_of_beta_zero hα_cc hα_div
  have hγ_abs : ∀ k, |γ k| = 1 - α k := fun k ↦
    abs_of_nonneg (by dsimp only [γ]; linarith [(hα k).2])
  have hγ_le : ∀ k, |γ k| ≤ 1 := fun k ↦ by rw [hγ_abs k]; linarith [(hα k).1]
  have hαγ_var : Summable fun k ↦ |(α (k + 1) + γ (k + 1)) - (α k + γ k)| := by
    simpa only [γ, add_sub_cancel, sub_self, abs_zero] using
      (summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ))
  have hψ_sum : Summable fun k ↦ |1 - α k - 0 - γ k| := by
    have h0 : (fun k ↦ |1 - α k - 0 - γ k|) = fun _ ↦ (0 : ℝ) := funext fun k ↦ by
      rw [show 1 - α k - 0 - γ k = 0 by dsimp only [γ]; ring, abs_zero]
    rw [h0]
    exact summable_zero
  have hβ_sum : Summable fun _ : ℕ ↦ |(0 : ℝ)| := by
    simpa only [abs_zero] using (summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ))
  have hγ_div : ¬ Summable fun k ↦ 1 - |γ k| := by
    simpa only [hγ_abs, sub_sub_cancel] using hα_div
  have hδe_sum : Summable fun k ↦ ‖(1 : ℕ → ℝ) k • e k‖ := by
    simpa only [Pi.one_apply, one_smul] using he_sum
  have hα_cond : (Summable fun k ↦ |α (k + 1) - α k|) ∨
      ((∀ k, |γ k| ≠ 1) ∧ Tendsto (fun k ↦ |α (k + 1) - α k| / (1 - |γ (k + 1)|)) atTop (𝓝 0)) :=
    hα_var.elim Or.inl fun hrat ↦ Or.inr ⟨fun k ↦ by rw [hγ_abs k]; linarith [(hα k).1], by
      have heq : (fun k ↦ |α (k + 1) - α k| / (1 - |γ (k + 1)|)) =
          fun k ↦ |1 - α k / α (k + 1)| := funext fun k ↦ by
        rw [hγ_abs (k + 1), sub_sub_cancel]
        have hpos : 0 < α (k + 1) := (hα (k + 1)).1
        calc |α (k + 1) - α k| / α (k + 1)
            = |α (k + 1) - α k| / |α (k + 1)| := by rw [abs_of_pos hpos]
          _ = |(α (k + 1) - α k) / α (k + 1)| := (abs_div _ _).symm
          _ = |1 - α k / α (k + 1)| := by rw [sub_div, div_self hpos.ne']
      rw [heq]
      simpa only [sub_self, abs_zero] using (tendsto_const_nhds (x := (1 : ℝ)).sub hrat).abs⟩
  have hαγ_lim : Tendsto (fun k ↦ α k + γ k) atTop (𝓝 1) := by
    simpa only [γ, add_sub_cancel] using tendsto_const_nhds
  exact tendsto_nearestPointProj_zeroSet hA hzer hc u α 0 γ 1 e x₀ hdiv
    (Or.inr (Or.inr (Or.inl ⟨hαρ, hβγ_nn, hξ_le, hγ_le, hαγ_var, hψ_sum, hβ_sum, hγ_div,
      hδe_sum, hα_cond, hα0, hαγ_lim, hc_inf, hc_var⟩)))

/-- Generalization of Yao–Shahzad (2012) Theorem 3.1 (``(5)):
`u = 0`, `α_k ≡ 0`, `β_k, γ_k, δ_k ∈ (0, 1)` with `β_k + γ_k + δ_k = 1`, `δ_k → 0`, `∑ δ_k = ∞`,
`0 < liminf β_k ≤ limsup β_k < 1`, `1 - c_k / c_{k+1} → 0`, `inf c_k > 0 ∨ c_k → ∞`, and
`e_k → 0` imply `x_k → P_{zer A} 0`. -/
theorem tendsto_nearestPointProj_zeroSet_yaoShahzad2012 {A : H → Set H}
    (hA : IsMaximalMonotone A) (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc_ratio : Tendsto (fun k ↦ 1 - c k / c (k + 1)) atTop (𝓝 0))
    (hc_cond : 0 < ⨅ k, c k ∨ Tendsto c atTop atTop)
    (β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hβ : ∀ k, β k ∈ Ioo (0 : ℝ) 1) (hγ : ∀ k, γ k ∈ Ioo (0 : ℝ) 1)
    (hδ : ∀ k, δ k ∈ Ioo (0 : ℝ) 1) (hsum : ∀ k, β k + γ k + δ k = 1)
    (hδ0 : Tendsto δ atTop (𝓝 0)) (hδ_div : ¬ Summable δ)
    (hβ_li : 0 < liminf β atTop) (hβ_ls : limsup β atTop < 1)
    (he0 : Tendsto e atTop (𝓝 0)) :
    Tendsto (gppaIter 0 A c 0 β γ δ e x₀) atTop (𝓝 (nearestPointProj (zeroSet A) 0)) := by
  have hξ_eq : ∀ k, |β k + γ k / 2| + |γ k / 2| = 1 - δ k := fun k ↦ by
    have h1 : 0 ≤ β k + γ k / 2 := by linarith [(hβ k).1, (hγ k).1]
    have h2 : 0 ≤ γ k / 2 := by linarith [(hγ k).1]
    rw [abs_of_nonneg h1, abs_of_nonneg h2]
    linarith [hsum k]
  have hξ_lt1 : ∀ k, |β k + γ k / 2| + |γ k / 2| < 1 := fun k ↦ by
    rw [hξ_eq k]; linarith [(hδ k).1]
  have hdiv : ¬ Summable fun k ↦ 1 - (|β k + γ k / 2| + |γ k / 2|) ^ 2 := fun h ↦
    hδ_div (Summable.of_nonneg_of_le (fun k ↦ (hδ k).1.le) (fun k ↦ by
      rw [hξ_eq k]
      nlinarith [(hδ k).1, (hδ k).2]) h)
  have hβ_abs_ls : limsup (fun k ↦ |β k|) atTop < 1 := by
    have heq : (fun k ↦ |β k|) = β := funext fun k ↦ abs_of_pos (hβ k).1
    rw [heq]
    exact hβ_ls
  obtain ⟨hη_li, hη_ls⟩ := liminf_limsup_eta_of_Ioo (γ := γ) hβ hδ
    (fun k ↦ by linarith [hsum k]) hδ0 hβ_li hβ_ls
  have hδe_rat : Tendsto (fun k ↦ (1 - β k - γ k)⁻¹ • (δ k • e k)) atTop (𝓝 0) := by
    have heq : (fun k ↦ (1 - β k - γ k)⁻¹ • (δ k • e k)) = e := funext fun k ↦ by
      rw [show 1 - β k - γ k = δ k by linarith [hsum k], smul_smul,
        inv_mul_cancel₀ (hδ k).1.ne', one_smul]
    rw [heq]
    exact he0
  have hdiv_bdd : BddAbove (range fun k ↦
      (1 - β k - γ k) / (1 - (|β k + γ k / 2| + |γ k / 2|) ^ 2)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [hξ_eq k, show 1 - β k - γ k = δ k by linarith [hsum k],
      show 1 - (1 - δ k) ^ 2 = δ k * (2 - δ k) by ring]
    have hpos : 0 < δ k * (2 - δ k) := mul_pos (hδ k).1 (by linarith [(hδ k).2])
    rw [div_le_one hpos]
    nlinarith [(hδ k).1, (hδ k).2]
  have hφδ_sum : Summable fun k ↦ |1 - β k - γ k - δ k| := by
    have h0 : (fun k ↦ |1 - β k - γ k - δ k|) = fun _ ↦ (0 : ℝ) := funext fun k ↦ by
      rw [show 1 - β k - γ k - δ k = 0 by linarith [hsum k], abs_zero]
    rw [h0]
    exact summable_zero
  have he_bdd : BddAbove (range fun k ↦ ‖e k‖) := bddAbove_norm_of_tendsto_zero' he0
  have hξδ : ∀ k, |β k + γ k / 2| + |γ k / 2| + |δ k| ≤ 1 := fun k ↦ by
    rw [hξ_eq k, abs_of_pos (hδ k).1]
    linarith
  have hφ0 : Tendsto (fun k ↦ 1 - β k - γ k) atTop (𝓝 0) := by
    have heq : (fun k ↦ 1 - β k - γ k) = δ := funext fun k ↦ by linarith [hsum k]
    rw [heq]
    exact hδ0
  exact tendsto_nearestPointProj_zeroSet_ys hA hzer hc 0 0 β γ δ e x₀
    hξ_lt1 hdiv hβ_abs_ls hη_li hη_ls hδe_rat hc_ratio hdiv_bdd hc_cond
    (Or.inl ⟨rfl, hφδ_sum, he_bdd, hξδ, fun _ ↦ rfl, hφ0⟩)

end Remarks

end Papers.arxiv_2110_07015
