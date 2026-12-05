module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Martin Lind,
"A sharp estimate of the discrepancy of a certain numerical sequence",
arXiv:2107.13086v1, https://arxiv.org/abs/2107.13086.
Original paper copyright (c) 2021 Martin Lind, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import PaperLib.NumberTheory.Analytic.ErdosTuran
import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound

/-!
# Incomplete Kloosterman Exponential Sums and Prime-Inverse Interval Discrepancy

This module establishes the incomplete Kloosterman exponential-sum bound and the one-dimensional
Erdős–Turán interval discrepancy estimate for modular inverses modulo a prime $p$, forming the
exponential-sum engine for the block discrepancy analysis of Martin Lind, *A sharp estimate of the
discrepancy of a certain numerical sequence*, `arXiv:2107.13086v1`:

- **Incomplete Kloosterman sum bound**: for every prime $p$, nonzero frequency
  $1 \le h \le p - 1$, and truncation length $1 \le k \le p - 1$, discrete Fourier completion
  modulo $p$ expresses $\sum_{j = 1}^k e(h \overline{j} / p)$ as an average of complete prime
  Kloosterman sums $S(t, h; p)$ weighted by geometric progressions, yielding
  $\bigl\|\sum_{j = 1}^k e(h \overline{j} / p)\bigr\| \le 8 \sqrt{p} \log p$ via Weil's Kloosterman
  bound.
- **Prime-inverse interval discrepancy bound**: combining the incomplete Kloosterman estimate with
  the one-dimensional Erdős–Turán inequality bounds the discrepancy of the normalized modular
  inverses $\{\overline{j} / p : 1 \le j \le k\}$ in $[0, r]$ ($0 \le r \le 1$) by
  $60 \sqrt{p} (\log p)^2$.

## Main declarations

- `Papers.arxiv_2107_13086.norm_sum_stdExp_inv_val_le`,
  `Papers.arxiv_2107_13086.exists_norm_sum_stdExp_inv_val_le`: explicit and
  existential $O(\sqrt{p} \log p)$ bounds for incomplete prime-modulus Kloosterman sums.
- `Papers.arxiv_2107_13086.abs_card_Icc_inv_val_div_sub_le`,
  `Papers.arxiv_2107_13086.exists_abs_card_Icc_inv_val_div_sub_le`: explicit and
  existential $O(\sqrt{p} (\log p)^2)$ interval discrepancy bounds for
  $\{\overline{j} / p\}_{j=1}^k$ in $[0, r]$.
- `Papers.arxiv_2107_13086.card_Icc_inv_val_div_prime_five`: concrete evaluation and
  discrepancy verification at $p = 5$, $k = 2$, and $r = 1/2$.

## Source correspondence

- `main.tex` (`arXiv:2107.13086v1`), Section 2, proof of Lemma 4
  (`\label{inverseLemma}`) and equation `(8)` (`\label{restEstimate}`, citing Niederreiter and
  Winterhof, *Applied Number Theory*, Theorem 5.3.25):
  `Papers.arxiv_2107_13086.norm_sum_stdExp_inv_val_le`,
  `Papers.arxiv_2107_13086.exists_norm_sum_stdExp_inv_val_le`,
  `Papers.arxiv_2107_13086.abs_card_Icc_inv_val_div_sub_le`,
  `Papers.arxiv_2107_13086.exists_abs_card_Icc_inv_val_div_sub_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_13086

/-! ### 1. Harmonic Sum and Prime Logarithm Auxiliaries -/

private lemma sum_Icc_one_div_le_two_mul_log (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (1 / (m : ℝ)) ≤ 2 * Real.log (1 + (M : ℝ)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    have hM1 : (0 : ℝ) < 1 + (M : ℝ) := by positivity
    have hM2 : (0 : ℝ) < 1 + ((M + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hM1 hM2)
    rw [Real.log_div hM1.ne' hM2.ne', show (1 + (M : ℝ)) / (1 + ((M + 1 : ℕ) : ℝ)) - 1 =
      -(1 / (1 + ((M + 1 : ℕ) : ℝ))) by push_cast; field_simp [hM2.ne']; ring] at hlog
    have hle : 1 / ((M + 1 : ℕ) : ℝ) ≤ 2 * (1 / (1 + ((M + 1 : ℕ) : ℝ))) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hM2]; push_cast; linarith
    linarith

private lemma sum_Icc_pred_one_div_le_two_mul_log {p : ℕ} (hp : p.Prime) :
    ∑ m ∈ Finset.Icc 1 (p - 1), (1 / (m : ℝ)) ≤ 2 * Real.log (p : ℝ) := by
  have hp1 : 1 + ((p - 1 : ℕ) : ℝ) = (p : ℝ) := by
    rw [Nat.cast_sub hp.one_le]; ring
  rw [← hp1]
  exact sum_Icc_one_div_le_two_mul_log (p - 1)

private lemma one_le_two_mul_log_of_prime {p : ℕ} (hp : p.Prime) :
    (1 : ℝ) ≤ 2 * Real.log (p : ℝ) := by
  have h2 : (1 : ℝ) ≤ 2 * Real.log (2 : ℝ) := by
    simpa using sum_Icc_pred_one_div_le_two_mul_log Nat.prime_two
  exact h2.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)) zero_le_two)

/-! ### 2. Incomplete Kloosterman Exponential Sum Bound -/

private lemma distInt_neg_div_eq_min_div {p t : ℕ} (ht : t ∈ Finset.Icc 1 (p - 1)) :
    Real.distInt (-((t : ℝ) / (p : ℝ))) = ((min t (p - t) : ℕ) : ℝ) / (p : ℝ) := by
  rw [Finset.mem_Icc] at ht
  have hp2 : 2 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  rw [Real.distInt_neg]
  rcases le_or_gt (2 * t) p with h2t | h2t
  · have hmin : min t (p - t) = t := Nat.min_eq_left (by omega)
    have hle_half : (t : ℝ) / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hp_pos two_pos]
      have h2tR : (2 : ℝ) * (t : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2t
      linarith
    have hnn : 0 ≤ (t : ℝ) / (p : ℝ) := by positivity
    rw [hmin, Real.distInt_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith, hle_half⟩),
      abs_of_nonneg hnn]
  · have hmin : min t (p - t) = p - t := Nat.min_eq_right (by omega)
    have htp : t ≤ p := by omega
    have hsub : (t : ℝ) / (p : ℝ) - 1 = -(((p - t : ℕ) : ℝ) / (p : ℝ)) := by
      rw [Nat.cast_sub htp]; field_simp [hp_pos.ne']; ring
    have hle_half : ((p - t : ℕ) : ℝ) / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hp_pos two_pos]
      have h2pt : 2 * (p - t) ≤ p := by omega
      have h2ptR : (2 : ℝ) * ((p - t : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2pt
      linarith
    have hnn : 0 ≤ ((p - t : ℕ) : ℝ) / (p : ℝ) := by positivity
    rw [hmin, ← Real.distInt_sub_one, hsub, Real.distInt_neg,
      Real.distInt_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith, hle_half⟩),
      abs_of_nonneg hnn]

private lemma sum_Icc_pow_eq_mul_sum_range (z : ℂ) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, z ^ j = z * ∑ j ∈ Finset.range k, z ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ih, Finset.sum_range_succ, pow_succ']
    ring

private lemma norm_sum_Icc_stdExp_neg_mul_div_le {p t : ℕ} (ht : t ∈ Finset.Icc 1 (p - 1))
    (k : ℕ) :
    ‖∑ j ∈ Finset.Icc 1 k, CircleMethod.stdExp (-((t : ℝ) * (j : ℝ)) / (p : ℝ))‖ ≤
      (p : ℝ) / (2 * ((min t (p - t) : ℕ) : ℝ)) := by
  have ht_bounds := Finset.mem_Icc.mp ht
  have hp2 : 2 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hmin_pos : 1 ≤ min t (p - t) := Nat.le_min.mpr ⟨ht_bounds.1, by omega⟩
  have hminR_pos : (0 : ℝ) < ((min t (p - t) : ℕ) : ℝ) := Nat.cast_pos.mpr hmin_pos
  set β : ℝ := -((t : ℝ) / (p : ℝ))
  have hdist : Real.distInt β = ((min t (p - t) : ℕ) : ℝ) / (p : ℝ) :=
    distInt_neg_div_eq_min_div ht
  have hdist_pos : 0 < Real.distInt β := by rw [hdist]; positivity
  have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one β
  have hz1 : CircleMethod.stdExp β ≠ 1 := fun heq ↦ by
    rw [heq, sub_self, norm_zero] at h4; linarith
  have hrew : (∑ j ∈ Finset.Icc 1 k, CircleMethod.stdExp (-((t : ℝ) * (j : ℝ)) / (p : ℝ))) =
      ∑ j ∈ Finset.Icc 1 k, CircleMethod.stdExp β ^ j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← CircleMethod.stdExp_nat_mul]
      exact congrArg CircleMethod.stdExp (by dsimp [β]; ring)
  rw [hrew, sum_Icc_pow_eq_mul_sum_range, geom_sum_eq hz1, norm_mul, CircleMethod.norm_stdExp,
    one_mul, norm_div]
  have hnum : ‖CircleMethod.stdExp β ^ k - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by norm_num [norm_pow])
  have hstep : ‖CircleMethod.stdExp β ^ k - 1‖ / ‖CircleMethod.stdExp β - 1‖ ≤
      2 / (4 * Real.distInt β) :=
    div_le_div₀ zero_le_two hnum (by positivity) h4
  refine hstep.trans_eq ?_
  rw [hdist]
  field_simp [hp_pos.ne', hminR_pos.ne']
  ring

private lemma sum_range_norm_stdExp_neg_mul_div_le {p k : ℕ} (hp : p.Prime)
    (hk : k ∈ Finset.Icc 1 (p - 1)) :
    (1 / (p : ℝ)) * ∑ t ∈ Finset.range p,
        ‖∑ j ∈ Finset.Icc 1 k, CircleMethod.stdExp (-((t : ℝ) * (j : ℝ)) / (p : ℝ))‖ ≤
      4 * Real.log (p : ℝ) := by
  have hk_bounds := Finset.mem_Icc.mp hk
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hsplit : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
    ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; have := hp.pos; omega
  rw [hsplit, Finset.sum_insert (by simp), mul_add]
  have ht0 : (1 / (p : ℝ)) *
      ‖∑ j ∈ Finset.Icc 1 k, CircleMethod.stdExp (-((0 : ℝ) * (j : ℝ)) / (p : ℝ))‖ ≤ 1 := by
    simp only [zero_mul, neg_zero, zero_div, CircleMethod.stdExp_zero,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
      Complex.norm_natCast]
    rw [one_div_mul_eq_div, div_le_one hp_pos]
    exact_mod_cast (show k ≤ p by omega)
  have hterm : ∀ t ∈ Finset.Icc 1 (p - 1),
      (1 / (p : ℝ)) *
        ‖∑ j ∈ Finset.Icc 1 k, CircleMethod.stdExp (-((t : ℝ) * (j : ℝ)) / (p : ℝ))‖ ≤
      1 / (2 * (t : ℝ)) + 1 / (2 * ((p - t : ℕ) : ℝ)) := by
    intro t ht
    have h1 := mul_le_mul_of_nonneg_left
      (norm_sum_Icc_stdExp_neg_mul_div_le ht k) (one_div_nonneg.mpr hp_pos.le)
    have hsimp : (1 / (p : ℝ)) * ((p : ℝ) / (2 * ((min t (p - t) : ℕ) : ℝ))) =
        1 / (2 * ((min t (p - t) : ℕ) : ℝ)) := by
      field_simp [hp_pos.ne']
    rw [hsimp] at h1
    rcases min_choice t (p - t) with hmin | hmin
    · rw [hmin] at h1
      exact h1.trans (le_add_of_nonneg_right (by positivity))
    · rw [hmin] at h1
      exact h1.trans (le_add_of_nonneg_left (by positivity))
  have hrev : (∑ t ∈ Finset.Icc 1 (p - 1), (1 / (2 * ((p - t : ℕ) : ℝ)))) =
      ∑ t ∈ Finset.Icc 1 (p - 1), (1 / (2 * (t : ℝ))) := by
    refine Finset.sum_nbij' (fun t ↦ p - t) (fun t ↦ p - t) ?_ ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
    · intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
    · intro t ht; rw [Finset.mem_Icc] at ht; omega
    · intro t ht; rw [Finset.mem_Icc] at ht; omega
    · intro t _; rfl
  have hsum_tail : (1 / (p : ℝ)) * ∑ t ∈ Finset.Icc 1 (p - 1),
        ‖∑ j ∈ Finset.Icc 1 k, CircleMethod.stdExp (-((t : ℝ) * (j : ℝ)) / (p : ℝ))‖ ≤
      2 * Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, hrev, ← two_mul, Finset.mul_sum]
    have hcongr : (∑ t ∈ Finset.Icc 1 (p - 1), 2 * (1 / (2 * (t : ℝ)))) =
        ∑ t ∈ Finset.Icc 1 (p - 1), (1 / (t : ℝ)) :=
      Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hcongr]
    exact sum_Icc_pred_one_div_le_two_mul_log hp
  linarith [one_le_two_mul_log_of_prime hp]

private lemma sum_Icc_stdExp_add_inv_val_eq_kloostermanSum {p : ℕ} (hp : p.Prime) (t h : ℕ) :
    (∑ x ∈ Finset.Icc 1 (p - 1),
        CircleMethod.stdExp
          (((t : ℝ) * (x : ℝ) + (h : ℝ) * (((x : ZMod p)⁻¹).val : ℝ)) / (p : ℝ))) =
      Int.kloostermanSum (t : ℤ) (h : ℤ) p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Int.kloostermanSum_eq_sum]
  refine (Finset.sum_nbij (fun u : (ZMod p)ˣ ↦ (u : ZMod p).val) ?_ ?_ ?_ ?_).symm
  · intro u _
    rw [Finset.mem_Icc]
    have hne : (u : ZMod p).val ≠ 0 := fun h0 ↦
      u.ne_zero (by rw [← ZMod.natCast_zmod_val (u : ZMod p), h0, Nat.cast_zero])
    have hlt : (u : ZMod p).val < p := ZMod.val_lt (u : ZMod p)
    omega
  · intro u₁ _ u₂ _ hval
    exact Units.ext (ZMod.val_injective p hval)
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_Icc] at hx
    have hxp : x < p := by have := hp.two_le; omega
    have hx_val : ((x : ZMod p)).val = x := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxp]
    have hx_ne : (x : ZMod p) ≠ 0 := fun h0 ↦ by rw [h0, ZMod.val_zero] at hx_val; omega
    exact ⟨Units.mk0 (x : ZMod p) hx_ne, Finset.mem_coe.mpr (Finset.mem_univ _), hx_val⟩
  · intro u _
    let x : ℕ := (u : ZMod p).val
    let y : ℕ := ((x : ZMod p)⁻¹).val
    have hx : (x : ZMod p) = (u : ZMod p) := ZMod.natCast_zmod_val (u : ZMod p)
    have hy : (y : ZMod p) = ↑u⁻¹ := by
      dsimp [y]
      rw [hx, ← Units.val_inv_eq_inv_val, ZMod.natCast_zmod_val]
    have hcast : ((t : ℤ) : ZMod p) * (u : ZMod p) + ((h : ℤ) : ZMod p) * ↑u⁻¹ =
        ((t * x + h * y : ℕ) : ZMod p) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Int.cast_natCast, Int.cast_natCast, hx, hy]
    rw [hcast, ZMod.stdExpChar_natCast]
    push_cast
    rfl

private lemma sum_Icc_stdExp_inv_val_eq_fourier {p h k : ℕ} (hp : p.Prime)
    (hk : k ∈ Finset.Icc 1 (p - 1)) :
    (∑ j ∈ Finset.Icc 1 k,
        CircleMethod.stdExp (((h : ℝ) * (((j : ZMod p)⁻¹).val : ℝ)) / (p : ℝ))) =
      (1 / (p : ℂ)) * ∑ t ∈ Finset.range p,
        (∑ j ∈ Finset.Icc 1 k, CircleMethod.stdExp (-((t : ℝ) * (j : ℝ)) / (p : ℝ))) *
          Int.kloostermanSum (t : ℤ) (h : ℤ) p := by
  have hk_bounds := Finset.mem_Icc.mp hk
  have hpC_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let f : ℕ → ℂ := fun x ↦
    CircleMethod.stdExp (((h : ℝ) * (((x : ZMod p)⁻¹).val : ℝ)) / (p : ℝ))
  have horth : ∀ j ∈ Finset.Icc 1 k,
      f j = (1 / (p : ℂ)) * ∑ x ∈ Finset.Icc 1 (p - 1),
        ∑ t ∈ Finset.range p,
          CircleMethod.stdExp (-((t : ℝ) * (j : ℝ)) / (p : ℝ)) *
            CircleMethod.stdExp
              (((t : ℝ) * (x : ℝ) + (h : ℝ) * (((x : ZMod p)⁻¹).val : ℝ)) / (p : ℝ)) := by
    intro j hj
    have hj_bounds := Finset.mem_Icc.mp hj
    have hj_mem : j ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨hj_bounds.1, by omega⟩
    have hdelta : ∀ x ∈ Finset.Icc 1 (p - 1),
        (1 / (p : ℂ)) * (∑ t ∈ Finset.range p,
          CircleMethod.stdExp (((t : ℝ) * (((x : ℤ) - (j : ℤ) : ℤ) : ℝ)) / (p : ℝ))) * f x =
          if x = j then f j else 0 := by
      intro x hx
      have hx_bounds := Finset.mem_Icc.mp hx
      rw [CircleMethod.sum_range_stdExp_int_mul_div]
      by_cases hxj : x = j
      · subst hxj
        simp [hpC_ne]
      · have hndvd : ¬ ((p : ℤ) ∣ ((x : ℤ) - (j : ℤ))) := fun hdvd ↦
          hxj (by
            have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; omega)
            omega)
        simp [hndvd, hxj]
    have hf_sum : f j = ∑ x ∈ Finset.Icc 1 (p - 1), if x = j then f j else 0 := by
      rw [Finset.sum_ite_eq' (Finset.Icc 1 (p - 1)) j (fun _ ↦ f j), ite_eq_left hj_mem]
    rw [hf_sum, ← Finset.sum_congr rfl hdelta, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp [f]
    rw [← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
    exact congrArg CircleMethod.stdExp (by push_cast; ring)
  change (∑ j ∈ Finset.Icc 1 k, f j) = _
  rw [Finset.sum_congr rfl horth, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← sum_Icc_stdExp_add_inv_val_eq_kloostermanSum hp t h, Finset.sum_mul_sum]
  exact Finset.sum_comm

/-- **Incomplete prime-modulus Kloosterman sum bound (explicit constant)**: for every prime $p$,
nonzero frequency $1 \le h \le p - 1$, and truncation length $1 \le k \le p - 1$,
$\bigl\|\sum_{j = 1}^k e(h \overline{j} / p)\bigr\| \le 8 \sqrt{p} \log p$, where $\overline{j}$
denotes the canonical representative in $\{0, \dots, p - 1\}$ of $j^{-1} \bmod p$. -/
theorem norm_sum_stdExp_inv_val_le {p : ℕ} (hp : p.Prime)
    {h : ℕ} (hh : h ∈ Finset.Icc 1 (p - 1)) {k : ℕ} (hk : k ∈ Finset.Icc 1 (p - 1)) :
    ‖∑ j ∈ Finset.Icc 1 k,
      CircleMethod.stdExp (((h : ℝ) * (((j : ZMod p)⁻¹).val : ℝ)) / (p : ℝ))‖ ≤
      8 * Real.sqrt (p : ℝ) * Real.log (p : ℝ) := by
  have hh_bounds := Finset.mem_Icc.mp hh
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hndvd_h : ¬ ((p : ℤ) ∣ (h : ℤ)) := fun hdvd ↦ by
    have hdvdN : p ∣ h := Int.ofNat_dvd.mp hdvd
    have hle : p ≤ h := Nat.le_of_dvd hh_bounds.1 hdvdN
    omega
  rw [sum_Icc_stdExp_inv_val_eq_fourier hp hk, norm_mul]
  have hp_inv_norm : ‖(1 / (p : ℂ))‖ = 1 / (p : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [hp_inv_norm]
  have htri : (1 / (p : ℝ)) *
      ‖∑ t ∈ Finset.range p,
        (∑ j ∈ Finset.Icc 1 k, CircleMethod.stdExp (-((t : ℝ) * (j : ℝ)) / (p : ℝ))) *
          Int.kloostermanSum (t : ℤ) (h : ℤ) p‖ ≤
      (2 * Real.sqrt (p : ℝ)) *
        ((1 / (p : ℝ)) * ∑ t ∈ Finset.range p,
          ‖∑ j ∈ Finset.Icc 1 k, CircleMethod.stdExp (-((t : ℝ) * (j : ℝ)) / (p : ℝ))‖) := by
    have hsum_le :
        ‖∑ t ∈ Finset.range p,
          (∑ j ∈ Finset.Icc 1 k, CircleMethod.stdExp (-((t : ℝ) * (j : ℝ)) / (p : ℝ))) *
            Int.kloostermanSum (t : ℤ) (h : ℤ) p‖ ≤
        (2 * Real.sqrt (p : ℝ)) * ∑ t ∈ Finset.range p,
          ‖∑ j ∈ Finset.Icc 1 k, CircleMethod.stdExp (-((t : ℝ) * (j : ℝ)) / (p : ℝ))‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Int.norm_kloostermanSum_prime_le_of_not_dvd hp (fun ⟨_, hh_dvd⟩ ↦ hndvd_h hh_dvd))
        (norm_nonneg _)
    calc (1 / (p : ℝ)) * _
        ≤ (1 / (p : ℝ)) * ((2 * Real.sqrt (p : ℝ)) * ∑ t ∈ Finset.range p,
            ‖∑ j ∈ Finset.Icc 1 k, CircleMethod.stdExp (-((t : ℝ) * (j : ℝ)) / (p : ℝ))‖) :=
          mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hp_pos.le)
      _ = _ := by ring
  refine htri.trans ?_
  have hgeom := sum_range_norm_stdExp_neg_mul_div_le hp hk
  have hmul := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 2 * Real.sqrt (p : ℝ))
  linarith

/-- **Incomplete prime-modulus Kloosterman sum bound**: there exists an absolute constant
$C_0 > 0$ such that for every prime $p$, every $1 \le h \le p - 1$, and every $1 \le k \le p - 1$,
$\bigl\|\sum_{j = 1}^k e(h \overline{j} / p)\bigr\| \le C_0 \sqrt{p} \log p$. -/
theorem exists_norm_sum_stdExp_inv_val_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {p : ℕ}, p.Prime →
      ∀ h ∈ Finset.Icc 1 (p - 1), ∀ k ∈ Finset.Icc 1 (p - 1),
        ‖∑ j ∈ Finset.Icc 1 k,
          CircleMethod.stdExp (((h : ℝ) * (((j : ZMod p)⁻¹).val : ℝ)) / (p : ℝ))‖ ≤
          C₀ * Real.sqrt (p : ℝ) * Real.log (p : ℝ) :=
  ⟨8, by norm_num, fun hp h hh k hk ↦ norm_sum_stdExp_inv_val_le hp hh hk⟩

/-! ### 3. Prime-Inverse Interval Discrepancy via Erdős–Turán -/

/-- **Prime-inverse interval discrepancy bound (explicit constant)**: for every prime $p$,
truncation length $1 \le k \le p - 1$, and endpoint $r \in [0, 1]$, the number of indices
$1 \le j \le k$ with $\overline{j} / p \in [0, r]$ deviates from $k r$ by at most
$60 \sqrt{p} (\log p)^2$. -/
theorem abs_card_Icc_inv_val_div_sub_le {p : ℕ} (hp : p.Prime)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (p - 1)) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    [DecidablePred fun j : ℕ ↦ (((j : ZMod p)⁻¹).val : ℝ) / (p : ℝ) ∈ Set.Icc 0 r] :
    |((((Finset.Icc 1 k).filter
        fun j : ℕ ↦ (((j : ZMod p)⁻¹).val : ℝ) / (p : ℝ) ∈ Set.Icc 0 r).card : ℝ) -
        (k : ℝ) * r)| ≤
      60 * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2 := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hk_bounds := Finset.mem_Icc.mp hk
  have hr_bounds := Set.mem_Icc.mp hr
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let x : ℕ → ℝ := fun j ↦ (((j : ZMod p)⁻¹).val : ℝ) / (p : ℝ)
  have hfract : ∀ j : ℕ, Int.fract (x j) = x j := fun j ↦ by
    refine Int.fract_eq_self.mpr ⟨by dsimp [x]; positivity, ?_⟩
    dsimp [x]
    rw [div_lt_one hp_pos]
    exact_mod_cast ZMod.val_lt ((j : ZMod p)⁻¹)
  have hfilt : ((Finset.Icc 1 k).filter fun j : ℕ ↦ x j ∈ Set.Icc 0 r) =
      (Finset.Icc 1 k).filter fun j : ℕ ↦ Int.fract (x j) ∈ Set.Icc 0 r :=
    Finset.filter_congr fun j _ ↦ by rw [hfract j]
  change |((((Finset.Icc 1 k).filter fun j : ℕ ↦ x j ∈ Set.Icc 0 r).card : ℝ) - (k : ℝ) * r)| ≤ _
  rw [hfilt, show (k : ℝ) * r = (r - 0) * ((Finset.Icc 1 k).card : ℝ) by
    rw [Nat.card_Icc, Nat.add_sub_cancel]; ring]
  refine (CircleMethod.abs_card_filter_fract_mem_Icc_le_erdos_turan
    (Finset.Icc 1 k) x le_rfl hr_bounds.1 hr_bounds.2 (p - 1)).trans ?_
  have hlead : ((Finset.Icc 1 k).card : ℝ) / (((p - 1 : ℕ) : ℝ) + 1) ≤ 1 := by
    rw [Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_sub hp.one_le, Nat.cast_one, sub_add_cancel,
      div_le_one hp_pos]
    exact_mod_cast (show k ≤ p by omega)
  have hexp_sum : ∑ h ∈ Finset.Icc 1 (p - 1),
        (1 / (h : ℝ)) * ‖∑ j ∈ Finset.Icc 1 k, CircleMethod.stdExp ((h : ℝ) * x j)‖ ≤
      16 * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2 := by
    have hpoint : ∀ h ∈ Finset.Icc 1 (p - 1),
        (1 / (h : ℝ)) * ‖∑ j ∈ Finset.Icc 1 k, CircleMethod.stdExp ((h : ℝ) * x j)‖ ≤
          (1 / (h : ℝ)) * (8 * Real.sqrt (p : ℝ) * Real.log (p : ℝ)) := by
      intro h hh
      have hrew : (∑ j ∈ Finset.Icc 1 k, CircleMethod.stdExp ((h : ℝ) * x j)) =
          ∑ j ∈ Finset.Icc 1 k,
            CircleMethod.stdExp (((h : ℝ) * (((j : ZMod p)⁻¹).val : ℝ)) / (p : ℝ)) :=
        Finset.sum_congr rfl fun j _ ↦ by dsimp [x]; rw [mul_div_assoc]
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (norm_sum_stdExp_inv_val_le hp hh hk) (by positivity)
    have hlog_pos : 0 ≤ Real.log (p : ℝ) := by linarith [one_le_two_mul_log_of_prime hp]
    calc ∑ h ∈ Finset.Icc 1 (p - 1),
          (1 / (h : ℝ)) * ‖∑ j ∈ Finset.Icc 1 k, CircleMethod.stdExp ((h : ℝ) * x j)‖
        ≤ ∑ h ∈ Finset.Icc 1 (p - 1),
            (1 / (h : ℝ)) * (8 * Real.sqrt (p : ℝ) * Real.log (p : ℝ)) :=
          Finset.sum_le_sum hpoint
      _ = (∑ h ∈ Finset.Icc 1 (p - 1), (1 / (h : ℝ))) *
            (8 * Real.sqrt (p : ℝ) * Real.log (p : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * Real.log (p : ℝ)) * (8 * Real.sqrt (p : ℝ) * Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_right (sum_Icc_pred_one_div_le_two_mul_log hp) (by positivity)
      _ = 16 * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2 := by ring
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hp.one_le)
  have h1_le_log_sq : (1 : ℝ) ≤ 4 * (Real.log (p : ℝ)) ^ 2 := by
    have hlog := one_le_two_mul_log_of_prime hp
    nlinarith
  have h1_le_prod : (1 : ℝ) ≤ 4 * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (Real.log (p : ℝ))]
  linarith

/-- **Prime-inverse interval discrepancy bound**: there exists an absolute constant $C > 0$ such
that for every prime $p$, every $1 \le k \le p - 1$, and every $r \in [0, 1]$,
$\bigl|\#\{1 \le j \le k : \overline{j} / p \in [0, r]\} - k r\bigr| \le C \sqrt{p} (\log p)^2$. -/
theorem exists_abs_card_Icc_inv_val_div_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ}, p.Prime →
      ∀ k ∈ Finset.Icc 1 (p - 1), ∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 →
      ∀ [DecidablePred fun j : ℕ ↦ (((j : ZMod p)⁻¹).val : ℝ) / (p : ℝ) ∈ Set.Icc 0 r],
        |((((Finset.Icc 1 k).filter
            fun j : ℕ ↦ (((j : ZMod p)⁻¹).val : ℝ) / (p : ℝ) ∈ Set.Icc 0 r).card : ℝ) -
            (k : ℝ) * r)| ≤
          C * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2 :=
  ⟨60, by norm_num, fun hp k hk r hr _ ↦ abs_card_Icc_inv_val_div_sub_le hp hk hr⟩

/-- Concrete prime-inverse interval check at $p = 5$, $k = 2$, and $r = 1/2$: since
$1^{-1} \equiv 1 \pmod 5$ gives $1/5 \in [0, 1/2]$ while $2^{-1} \equiv 3 \pmod 5$ gives
$3/5 \notin [0, 1/2]$, the filtered prefix has cardinality $1$ and satisfies the discrepancy bound
against $2 \cdot (1/2) = 1$. -/
theorem card_Icc_inv_val_div_prime_five
    [DecidablePred fun j : ℕ ↦ (((j : ZMod 5)⁻¹).val : ℝ) / (5 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2)] :
    ((Finset.Icc 1 2).filter
        fun j : ℕ ↦ (((j : ZMod 5)⁻¹).val : ℝ) / (5 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2)).card = 1 ∧
      |((((Finset.Icc 1 2).filter
          fun j : ℕ ↦ (((j : ZMod 5)⁻¹).val : ℝ) / (5 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2)).card : ℝ) -
          (2 : ℝ) * (1 / 2))| ≤
        60 * Real.sqrt (5 : ℝ) * (Real.log (5 : ℝ)) ^ 2 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨?_, abs_card_Icc_inv_val_div_sub_le Nat.prime_five (by simp)
    (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)⟩
  have h1 : (((1 : ZMod 5)⁻¹).val : ℝ) / (5 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    have hv1 : ((1 : ZMod 5)⁻¹).val = 1 := by
      rw [inv_one, ← Nat.cast_one, ZMod.val_natCast]
    rw [hv1]
    exact Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  have h2 : (((2 : ZMod 5)⁻¹).val : ℝ) / (5 : ℝ) ∉ Set.Icc (0 : ℝ) (1 / 2) := by
    have hinv2 : (2 : ZMod 5)⁻¹ = ((3 : ℕ) : ZMod 5) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [show (2 : ZMod 5) * ((3 : ℕ) : ZMod 5) = ((5 + 1 : ℕ) : ZMod 5) by push_cast; ring,
        Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    have hv2 : ((2 : ZMod 5)⁻¹).val = 3 := by
      rw [hinv2, ZMod.val_natCast]
    rw [hv2, Set.mem_Icc]
    norm_num
  have hset : ((Finset.Icc 1 2).filter
      fun j : ℕ ↦ (((j : ZMod 5)⁻¹).val : ℝ) / (5 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2)) = {1} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hmem⟩
      have hcases : j = 1 ∨ j = 2 := by omega
      rcases hcases with rfl | rfl
      · rfl
      · exact False.elim (h2 hmem)
    · rintro rfl
      exact ⟨⟨le_rfl, by omega⟩, h1⟩
  rw [hset, Finset.card_singleton]

end Papers.arxiv_2107_13086

end
