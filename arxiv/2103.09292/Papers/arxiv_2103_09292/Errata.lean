module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "Second Order Transfer
   Equations; and Generalizations to Arbitrary Orders", arXiv:2103.09292,
   https://arxiv.org/abs/2103.09292. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2103_09292.Examples
public import Papers.arxiv_2103_09292.InfiniteComposition
public import Papers.arxiv_2103_09292.TransferEquationCore

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Formalization Notes Counterexamples for `arXiv:2103.09292v1`

This module provides compiling counterexamples on nonempty preconnected open domains in
$\mathbb{C}$ illustrating statement discrepancies in James David Nixon's preprint *Second Order
Transfer Equations; and Generalizations to Arbitrary Orders* (`arXiv:2103.09292v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_09292.thmACounterH` and
  `Papers.arxiv_2103_09292.erratum_thmA_uniform_false_puncturedPlane`: failure of unguarded
  global uniform convergence on `ball 1 1 ×ˢ {1}` for `thmACounterH` on `{z : ℂ | z ≠ 0}`.
* `Papers.arxiv_2103_09292.mainCounterF` and
  `Papers.arxiv_2103_09292.erratum_mainTheorem_requires_A_mem_G`: necessity of `A ∈ G` for
  `mainCounterF` on `{s : ℂ | |s.im| < 1}` and `{z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}` with `A = 0 ∉ G`.
* `Papers.arxiv_2103_09292.example2Domain` and
  `Papers.arxiv_2103_09292.erratum_example2_pole_in_domain`: inclusion of the poles `±i`
  (`m = 0`) in `example2Domain`.

## Source correspondence

* Section 1 (``), `main.tex` lines 84–98: `erratum_thmA_uniform_false_puncturedPlane`.
* Section 4 (``), `main.tex` lines 349–361: `erratum_mainTheorem_requires_A_mem_G`.
* `Some Examples`, `main.tex` lines 381–389: `erratum_example2_pole_in_domain`.

## Formalization Notes

Each theorem in this module certifies one of the statement discrepancies documented in
`README.md#formalization-notes` (with the fourth discrepancy, the Gaussian sign in the third
example, certified by `example3_not_pos_exp_asymptotic`).
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2103_09292

/-! ### Counterexample 1: Failure of uniform convergence on `S ×ˢ N` for proper `G` -/

/-- Counterexample holomorphic factor sequence on `Metric.ball (1 : ℂ) 1 ×ˢ {z : ℂ | z ≠ 0}`. -/
noncomputable def thmACounterH (j : ℕ) (s z : ℂ) : ℂ :=
  match j with
  | 1 => Complex.exp (1 / z)
  | 2 => s * Complex.exp (z - 1)
  | _ => Complex.exp ((2 : ℂ) ^ (-(j : ℤ)) * z)

/-- Definitional equality for `thmACounterH`. -/
theorem thmACounterH_def :
    thmACounterH = fun j s z ↦
      match j with
      | 1 => Complex.exp (1 / z)
      | 2 => s * Complex.exp (z - 1)
      | _ => Complex.exp ((2 : ℂ) ^ (-(j : ℤ)) * z) := by unfold thmACounterH; rfl

/-- Evaluation of `thmACounterH` at index `0`. -/
@[simp] theorem thmACounterH_zero (s z : ℂ) : thmACounterH 0 s z = Complex.exp z := by
  unfold thmACounterH; simp

/-- Evaluation of `thmACounterH` at index `1`. -/
@[simp] theorem thmACounterH_one (s z : ℂ) : thmACounterH 1 s z = Complex.exp (1 / z) := by
  unfold thmACounterH; rfl

/-- Evaluation of `thmACounterH` at index `2`. -/
@[simp] theorem thmACounterH_two (s z : ℂ) : thmACounterH 2 s z = s * Complex.exp (z - 1) := by
  unfold thmACounterH; rfl

/-- Evaluation of `thmACounterH` for all indices `j ≥ 3`. -/
@[simp] theorem thmACounterH_of_three_le {j : ℕ} (hj : 3 ≤ j) (s z : ℂ) :
    thmACounterH j s z = Complex.exp ((2 : ℂ) ^ (-(j : ℤ)) * z) := by
  unfold thmACounterH; rcases j with _ | _ | _ | k <;> [omega; omega; omega; rfl]

/-- The punctured complex plane `{z : ℂ | z ≠ 0}` is preconnected, as the continuous image of
`ℂ` under `Complex.exp`. -/
theorem isPreconnected_puncturedPlane : IsPreconnected {z : ℂ | z ≠ 0} := by
  have himg : Complex.exp '' Set.univ = {z : ℂ | z ≠ 0} := by
    ext z; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ Complex.exp_ne_zero w, fun hz ↦ ⟨Complex.log z, Complex.exp_log hz⟩⟩
  exact himg ▸ isPreconnected_univ.image Complex.exp Complex.continuous_exp.continuousOn

private noncomputable def thmARealComp (n : ℕ) : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => Real.exp ((2 : ℝ) ^ (-(n : ℤ)) * thmARealComp (n + 1) k x)

private theorem thmARealComp_succ_right (n k : ℕ) (x : ℝ) :
    thmARealComp n (k + 1) x =
      thmARealComp n k (Real.exp ((2 : ℝ) ^ (-((n + k : ℕ) : ℤ)) * x)) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change Real.exp ((2 : ℝ) ^ (-(n : ℤ)) * thmARealComp (n + 1) (k + 1) x) =
      Real.exp ((2 : ℝ) ^ (-(n : ℤ)) *
        thmARealComp (n + 1) k (Real.exp ((2 : ℝ) ^ (-((n + (k + 1) : ℕ) : ℤ)) * x)))
    rw [ih (n + 1), add_assoc n 1 k, add_comm 1 k]

private theorem thmARealComp_strictMono (n k : ℕ) : StrictMono (thmARealComp n k) := by
  induction k generalizing n with
  | zero => exact strictMono_id
  | succ k ih => exact fun x y hxy ↦
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (ih (n + 1) hxy) (by positivity))

private theorem thmARealComp_coe {n k : ℕ} (hn : 3 ≤ n) (s : ℂ) (x : ℝ) :
    (thmARealComp n k x : ℂ) = compLen thmACounterH n k s (x : ℂ) := by
  induction k generalizing n with
  | zero => simp [thmARealComp]
  | succ k ih =>
    rw [compLen_succ, thmACounterH_of_three_le hn, ← ih (by omega)]; dsimp [thmARealComp]
    push_cast; rfl

private theorem thmARealComp_le_two {n k : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    thmARealComp n k x ≤ 2 := by
  induction k generalizing n with
  | zero => exact hx2
  | succ k ih =>
    have hinner : 0 ≤ thmARealComp (n + 1) k x := by
      cases k with | zero => exact hx0 | succ _ => exact (Real.exp_pos _).le
    have hpow : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(3 : ℤ)) := by
      rw [zpow_neg, zpow_neg, inv_le_inv₀ (by positivity) (by positivity)]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
    let arg : ℝ := (2 : ℝ) ^ (-(n : ℤ)) * thmARealComp (n + 1) k x
    have harg : arg ≤ 1 / 4 :=
      (mul_le_mul hpow (ih (by omega)) hinner (by positivity)).trans (by norm_num)
    have hexp_inv : (3 / 4 : ℝ) ≤ Real.exp (-arg) := by linarith [Real.add_one_le_exp (-arg)]
    change Real.exp arg ≤ 2
    rw [show Real.exp arg = (Real.exp (-arg))⁻¹ by rw [Real.exp_neg, inv_inv]]
    exact (inv_anti₀ (by norm_num) hexp_inv).trans (by norm_num)

/-- Counterexample to unguarded global uniform convergence of infinite compositions on proper
domains: on `S = Metric.ball (1 : ℂ) 1` and `G = {z : ℂ | z ≠ 0}`, `thmACounterH` satisfies
every hypothesis with `A = 1 ∈ G`, yet `compLen thmACounterH 1 n` does not converge uniformly on
`S ×ˢ {1}`. -/
theorem erratum_thmA_uniform_false_puncturedPlane :
    IsOpen (Metric.ball (1 : ℂ) 1) ∧
    IsPreconnected (Metric.ball (1 : ℂ) 1) ∧
    (Metric.ball (1 : ℂ) 1).Nonempty ∧
    IsOpen ({z : ℂ | z ≠ 0} : Set ℂ) ∧
    IsPreconnected ({z : ℂ | z ≠ 0} : Set ℂ) ∧
    ({z : ℂ | z ≠ 0} : Set ℂ).Nonempty ∧
    (1 : ℂ) ∈ ({z : ℂ | z ≠ 0} : Set ℂ) ∧
    (∀ j ≥ 1, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ thmACounterH j p.1 p.2)
      (Metric.ball (1 : ℂ) 1 ×ˢ {z : ℂ | z ≠ 0})) ∧
    (∀ j ≥ 1, ∀ s ∈ Metric.ball (1 : ℂ) 1, ∀ z ∈ ({z : ℂ | z ≠ 0} : Set ℂ),
      thmACounterH j s z ∈ ({z : ℂ | z ≠ 0} : Set ℂ)) ∧
    (∀ N ⊆ ({z : ℂ | z ≠ 0} : Set ℂ), IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧
        ∀ j ≥ 1, ∀ s ∈ Metric.ball (1 : ℂ) 1, ∀ z ∈ N,
          ‖thmACounterH j s z - 1‖ ≤ c j) ∧
    (∀ N ⊆ ({z : ℂ | z ≠ 0} : Set ℂ), IsCompact N →
      (∀ j ≥ 1, BddAbove {r : ℝ | ∃ s ∈ Metric.ball (1 : ℂ) 1,
        ∃ z ∈ N, ‖thmACounterH j s z - 1‖ = r}) ∧
      Summable (fun j : ℕ ↦
        if 1 ≤ j then sSup {r : ℝ | ∃ s ∈ Metric.ball (1 : ℂ) 1,
          ∃ z ∈ N, ‖thmACounterH j s z - 1‖ = r} else 0)) ∧
    IsCompact ({1} : Set ℂ) ∧
    ({1} : Set ℂ) ⊆ ({z : ℂ | z ≠ 0} : Set ℂ) ∧
    ¬ ∃ F : ℂ → ℂ, TendstoUniformlyOn
      (fun n (p : ℂ × ℂ) ↦ compLen thmACounterH 1 n p.1 p.2)
      (fun p ↦ F p.1) atTop (Metric.ball (1 : ℂ) 1 ×ˢ ({1} : Set ℂ)) := by
  let S : Set ℂ := Metric.ball (1 : ℂ) 1
  let G : Set ℂ := {z : ℂ | z ≠ 0}
  have hS_ne : S.Nonempty := ⟨1, mem_ball_self zero_lt_one⟩
  have hdiff : ∀ j ≥ 1, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ thmACounterH j p.1 p.2) (S ×ˢ G) := by
    intro j hj
    rcases Nat.lt_trichotomy j 2 with hj1 | rfl | hj3
    · obtain rfl : j = 1 := by omega
      intro p hp
      have hz0 : p.2 ≠ 0 := hp.2
      have hdiv : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ (1 : ℂ) / q.2) p := by
        fun_prop (disch := exact hz0)
      simpa only [thmACounterH_one] using hdiv.cexp.differentiableWithinAt
    · rw [show (fun p : ℂ × ℂ ↦ thmACounterH 2 p.1 p.2) =
        (fun p : ℂ × ℂ ↦ p.1 * Complex.exp (p.2 - 1)) by ext; simp]
      exact Differentiable.differentiableOn (by fun_prop)
    · rw [show (fun p : ℂ × ℂ ↦ thmACounterH j p.1 p.2) =
        (fun p : ℂ × ℂ ↦ Complex.exp ((2 : ℂ) ^ (-(j : ℤ)) * p.2)) by
          ext p; exact thmACounterH_of_three_le (by omega) p.1 p.2]
      exact Differentiable.differentiableOn (by fun_prop)
  have hmaps : ∀ j ≥ 1, ∀ s ∈ S, ∀ z ∈ G, thmACounterH j s z ∈ G := fun j hj s hs z _ ↦ by
    rcases Nat.lt_trichotomy j 2 with hj1 | rfl | hj3
    · rw [show j = 1 by omega, thmACounterH_one]; exact Complex.exp_ne_zero _
    · rw [thmACounterH_two]
      exact mul_ne_zero (fun h0 ↦ by
        have hdist : dist s 1 < 1 := hs
        rw [h0, dist_zero_left, norm_one] at hdist
        exact lt_irrefl _ hdist) (Complex.exp_ne_zero _)
    · rw [thmACounterH_of_three_le (by omega)]; exact Complex.exp_ne_zero _
  have hsum : ∀ N ⊆ G, IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j ≥ 1, ∀ s ∈ S, ∀ z ∈ N, ‖thmACounterH j s z - 1‖ ≤ c j := by
    intro N hNG hN
    by_cases hN_ne : N.Nonempty
    · obtain ⟨z₁, _, hz₁⟩ := hN.exists_isMaxOn hN_ne
        (by fun_prop (disch := intro z hz; exact hNG hz) :
          ContinuousOn (fun z : ℂ ↦ ‖Complex.exp (1 / z) - 1‖) N)
      obtain ⟨z₂, _, hz₂⟩ := hN.exists_isMaxOn hN_ne
        (by fun_prop : ContinuousOn (fun z : ℂ ↦ ‖Complex.exp (z - 1)‖) N)
      obtain ⟨z₃, _, hz₃⟩ := hN.exists_isMaxOn hN_ne continuous_norm.continuousOn
      let B₁ : ℝ := ‖Complex.exp (1 / z₁) - 1‖
      let B₂' : ℝ := ‖Complex.exp (z₂ - 1)‖
      let R : ℝ := ‖z₃‖
      let M : ℝ := max (2 * R) ((Real.exp R + 1) * R)
      let c : ℕ → ℝ := fun j ↦ match j with
        | 0 => 0 | 1 => B₁ | 2 => 2 * B₂' + 1 | _ => M * (2⁻¹ : ℝ) ^ j
      refine ⟨c, ?_, fun j hj s hs z hz ↦ ?_⟩
      · rw [← summable_nat_add_iff 3, show (fun n : ℕ ↦ c (n + 3)) =
            fun n : ℕ ↦ (M * (2⁻¹ : ℝ) ^ 3) * (2⁻¹ : ℝ) ^ n by
          ext n; have hc_eq : c (n + 3) = M * (2⁻¹ : ℝ) ^ (n + 3) := rfl
          rw [hc_eq, pow_add]; ring]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      · rcases Nat.lt_trichotomy j 2 with hj1 | rfl | hj3
        · rw [show j = 1 by omega, thmACounterH_one]; exact (hz₁ hz).trans_eq (rfl : B₁ = c 1)
        · rw [thmACounterH_two]
          have hs_norm : ‖s‖ ≤ 2 := by
            have hds : ‖s - 1‖ < 1 := by simpa [S, dist_eq_norm] using hs
            calc ‖s‖ = ‖(s - 1) + 1‖ := by ring_nf
              _ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
              _ ≤ 2 := by rw [norm_one]; linarith
          have hmul := mul_le_mul hs_norm (hz₂ hz) (norm_nonneg _) (by norm_num)
          exact ((norm_sub_le _ _).trans (by rw [norm_mul, norm_one]; linarith)).trans_eq
            (rfl : 2 * B₂' + 1 = c 2)
        · have hc_eq : c j = M * (2⁻¹ : ℝ) ^ j := by
            rcases j with _ | _ | _ | k <;> [omega; omega; omega; rfl]
          rw [thmACounterH_of_three_le (by omega), hc_eq]
          let w : ℂ := (2 : ℂ) ^ (-(j : ℤ)) * z
          have hw_norm : ‖w‖ ≤ R * (2⁻¹ : ℝ) ^ j := by
            have hpow : ‖(2 : ℂ) ^ (-(j : ℤ))‖ = (2⁻¹ : ℝ) ^ j := by
              rw [zpow_neg, norm_inv, zpow_natCast, norm_pow, Complex.norm_ofNat, ← inv_pow]
            rw [norm_mul, hpow, mul_comm]
            exact mul_le_mul_of_nonneg_right (hz₃ hz) (by positivity)
          have hw_le_R : ‖w‖ ≤ R := hw_norm.trans ((mul_le_mul_of_nonneg_left
            (pow_le_one₀ (by norm_num) (by norm_num)) (norm_nonneg z₃)).trans_eq (mul_one R))
          by_cases hw1 : ‖w‖ ≤ 1
          · exact (Complex.norm_exp_sub_one_le hw1).trans ((by linarith : 2 * ‖w‖ ≤ (2 * R) *
              (2⁻¹ : ℝ) ^ j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
          · push Not at hw1
            have h1_lt : 1 < R * (2⁻¹ : ℝ) ^ j := hw1.trans_le hw_norm
            have hre_le : Real.exp w.re ≤ Real.exp R :=
              Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans hw_le_R)
            have hexp_bd : ‖Complex.exp w - 1‖ ≤ Real.exp R + 1 :=
              (norm_sub_le _ _).trans (by rw [Complex.norm_exp, norm_one]; linarith)
            exact (by nlinarith [Real.exp_pos R] : ‖Complex.exp w - 1‖ ≤
              ((Real.exp R + 1) * R) * (2⁻¹ : ℝ) ^ j).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · rcases not_nonempty_iff_eq_empty.mp hN_ne with rfl
      exact ⟨0, summable_zero, fun _ _ _ _ _ hz ↦ False.elim hz⟩
  have hsum_sSup : ∀ N ⊆ G, IsCompact N →
      (∀ j ≥ 1, BddAbove {r : ℝ | ∃ s ∈ S, ∃ z ∈ N, ‖thmACounterH j s z - 1‖ = r}) ∧
      Summable (fun j : ℕ ↦ if 1 ≤ j then sSup {r : ℝ | ∃ s ∈ S, ∃ z ∈ N,
        ‖thmACounterH j s z - 1‖ = r} else 0) := fun N hNG hN ↦ by
    by_cases hN_ne : N.Nonempty
    · exact (summable_sSup_iff_exists_summable_bound hS_ne hN_ne).mpr (hsum N hNG hN)
    · rcases not_nonempty_iff_eq_empty.mp hN_ne with rfl
      exact ⟨fun _ _ ↦ by simp [bddAbove_empty], by simp [summable_zero]⟩
  refine ⟨isOpen_ball, (convex_ball (1 : ℂ) 1).isPreconnected, hS_ne, isOpen_ne,
    isPreconnected_puncturedPlane, ⟨1, one_ne_zero⟩, one_ne_zero, hdiff, hmaps, hsum, hsum_sSup,
    isCompact_singleton, Set.singleton_subset_iff.mpr one_ne_zero, ?_⟩
  rintro ⟨F, hF_unif⟩
  let a : ℕ → ℝ := fun m ↦ thmARealComp 3 m 1
  have ha_strict : StrictMono a := strictMono_nat_of_lt_succ fun m ↦ by
    dsimp only [a]; rw [thmARealComp_succ_right]
    exact thmARealComp_strictMono 3 _ (Real.one_lt_exp_iff.mpr (by positivity))
  let a_inf : ℝ := ⨆ m : ℕ, a m
  have ha_bdd : BddAbove (Set.range a) := ⟨2, by
    rintro _ ⟨m, rfl⟩; exact thmARealComp_le_two le_rfl zero_le_one (by norm_num)⟩
  have ha_tendsto : Tendsto a atTop (𝓝 a_inf) := tendsto_atTop_ciSup ha_strict.monotone ha_bdd
  let c_seq : ℕ → ℝ := fun m ↦ Real.exp (1 - a m)
  let c_inf : ℝ := Real.exp (1 - a_inf)
  have hc_lt : ∀ m : ℕ, c_inf < c_seq m := fun m ↦ Real.exp_lt_exp.mpr (by
    linarith [(ha_strict (Nat.lt_succ_self m)).trans_le (le_ciSup ha_bdd (m + 1))])
  have hxS : ∀ x : ℝ, 0 < x → x < 1 → (x : ℂ) ∈ S := fun x hx0 hx1 ↦ by
    rw [Metric.mem_ball, dist_eq_norm, show ((x : ℂ) - 1) = ((x - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hcomp_eq : ∀ (m : ℕ) (x : ℝ),
      compLen thmACounterH 1 (m + 2) (x : ℂ) 1 = ((Real.exp (c_seq m / x) : ℝ) : ℂ) := by
    intro m x
    have hsplit : compLen thmACounterH 1 (m + 2) (x : ℂ) 1 = thmACounterH 1 (x : ℂ)
        (thmACounterH 2 (x : ℂ) (compLen thmACounterH 3 m (x : ℂ) 1)) := by
      rw [Nat.add_comm m 2, compLen_add]; simp [compLen_succ, compLen_zero]
    have hcoe : compLen thmACounterH 3 m (x : ℂ) 1 = (a m : ℂ) := by
      simpa [a] using (thmARealComp_coe (n := 3) le_rfl (x : ℂ) 1).symm
    have hdiv_real : (1 : ℝ) / (x * Real.exp (a m - 1)) = c_seq m / x := by
      dsimp only [c_seq]; rw [show (1 - a m : ℝ) = -(a m - 1) by ring, Real.exp_neg]; ring
    rw [hsplit, hcoe, thmACounterH_two, thmACounterH_one,
      show (x : ℂ) * Complex.exp ((a m : ℂ) - 1) = ((x * Real.exp (a m - 1) : ℝ) : ℂ) by
        push_cast; rfl,
      show (1 : ℂ) / ((x * Real.exp (a m - 1) : ℝ) : ℂ) = ((c_seq m / x : ℝ) : ℂ) by
        rw [← hdiv_real]; push_cast; rfl]
    push_cast; rfl
  have hF_eq : ∀ x : ℝ, 0 < x → x < 1 → F (x : ℂ) = ((Real.exp (c_inf / x) : ℝ) : ℂ) := by
    intro x hx0 hx1
    have h2 : Tendsto (fun m ↦ compLen thmACounterH 1 (m + 2) (x : ℂ) 1) atTop
        (𝓝 ((Real.exp (c_inf / x) : ℝ) : ℂ)) := by
      simp_rw [hcomp_eq]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_exp.continuousAt.tendsto.comp
          ((Real.continuous_exp.continuousAt.tendsto.comp
            (tendsto_const_nhds.sub ha_tendsto)).div_const x))
    exact tendsto_nhds_unique ((hF_unif.tendsto_at (x := ((x : ℂ), 1))
      ⟨hxS x hx0 hx1, mem_singleton 1⟩).comp (tendsto_add_atTop_nat 2)) h2
  rw [Metric.tendstoUniformlyOn_iff] at hF_unif
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hF_unif 1 zero_lt_one)
  let δ : ℝ := c_seq N - c_inf
  have hδ : 0 < δ := sub_pos.mpr (hc_lt N)
  let x : ℝ := min (1 / 2) (δ / 2)
  have hx0 : 0 < x := lt_min (by norm_num) (half_pos hδ)
  have hx1 : x < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hclose : dist (F (x : ℂ)) (compLen thmACounterH 1 (N + 2) (x : ℂ) 1) < 1 :=
    hN (N + 2) (by omega) ((x : ℂ), 1) ⟨hxS x hx0 hx1, mem_singleton 1⟩
  rw [dist_comm, dist_eq_norm, hcomp_eq N x, hF_eq x hx0 hx1] at hclose
  have hdiff_norm : ‖((Real.exp (c_seq N / x) : ℝ) : ℂ) - ((Real.exp (c_inf / x) : ℝ) : ℂ)‖ =
      Real.exp (c_inf / x) * (Real.exp (δ / x) - 1) := by
    rw [show ((Real.exp (c_seq N / x) : ℝ) : ℂ) - ((Real.exp (c_inf / x) : ℝ) : ℂ) =
      ((Real.exp (c_seq N / x) - Real.exp (c_inf / x) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (hc_lt N) hx0))),
      show c_seq N / x = c_inf / x + δ / x by dsimp [δ]; ring, Real.exp_add]
    ring
  have hδx_ge_two : 2 ≤ δ / x :=
    (le_div_iff₀ hx0).mpr (by linarith [min_le_right (1 / 2) (δ / 2)])
  have hmul_ge : 2 ≤ Real.exp (c_inf / x) * (Real.exp (δ / x) - 1) := by
    simpa only [one_mul] using mul_le_mul
      (Real.one_le_exp (div_nonneg (Real.exp_pos _).le hx0.le))
      (by linarith [Real.add_one_le_exp (δ / x)] : 2 ≤ Real.exp (δ / x) - 1)
      (by norm_num) (Real.exp_pos _).le
  linarith [hdiff_norm, hmul_ge, hclose]

/-! ### Counterexample 2: Necessity of `A ∈ G` in the main transfer theorem -/

/-- Counterexample kernel `F(s, z) = z 0 / (1 + exp (-s))` for order `k ≥ 1`. -/
noncomputable def mainCounterF {k : ℕ} (hk : 1 ≤ k) (s : ℂ) (z : Fin k → ℂ) : ℂ :=
  z ⟨0, hk⟩ / (1 + Complex.exp (-s))

/-- Definitional equality for `mainCounterF`. -/
theorem mainCounterF_def {k : ℕ} (hk : 1 ≤ k) :
    mainCounterF hk = fun s z ↦ z ⟨0, hk⟩ / (1 + Complex.exp (-s)) := by unfold mainCounterF; rfl

/-- Evaluation lemma for `mainCounterF`. -/
@[simp] theorem mainCounterF_apply {k : ℕ} (hk : 1 ≤ k) (s : ℂ) (z : Fin k → ℂ) :
    mainCounterF hk s z = z ⟨0, hk⟩ / (1 + Complex.exp (-s)) := by unfold mainCounterF; rfl

/-- The punctured open unit disk `{z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}` is open. -/
theorem isOpen_puncturedUnitDisk : IsOpen {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The punctured open unit disk `{z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}` is preconnected, being the
continuous image of `{w : ℂ | w.re < 0}` under `Complex.exp`. -/
theorem isPreconnected_puncturedUnitDisk : IsPreconnected {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} := by
  have himg : Complex.exp '' {w : ℂ | w.re < 0} = {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨w, hw, hw'⟩ ↦ hw' ▸ ?_, fun ⟨hz0, hz1⟩ ↦
      ⟨Complex.log z, by rw [Complex.log_re]; exact Real.log_neg hz0 hz1,
        Complex.exp_log (norm_pos_iff.mp hz0)⟩⟩
    rw [Complex.norm_exp]; exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr hw⟩
  have hconv : Convex ℝ {w : ℂ | w.re < 0} := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
    have hre : (a • w₁ + b • w₂).re = a * w₁.re + b * w₂.re := by simp
    rw [Set.mem_ofPred_eq, hre]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_mul, zero_add, show b = 1 by linarith, one_mul]; exact hw₂
    · linarith [mul_neg_of_pos_of_neg ha_pos hw₁,
        mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt hw₂)]
  rw [← himg]
  exact hconv.isPreconnected.image Complex.exp Complex.continuous_exp.continuousOn

private theorem one_add_exp_neg_norm_ge {s : ℂ} (hs : |s.im| < 1) :
    1 + Real.exp (-s.re) * Real.cos 1 ≤ ‖1 + Complex.exp (-s)‖ := by
  have hcos_le : Real.cos 1 ≤ Real.cos s.im := by
    rw [← Real.cos_abs s.im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.two_le_pi]) hs.le
  have hre : (1 + Complex.exp (-s)).re = 1 + Real.exp (-s.re) * Real.cos s.im := by
    simp [Complex.exp_re, Real.cos_neg]
  have hmul := mul_le_mul_of_nonneg_left hcos_le (Real.exp_pos (-s.re)).le
  exact (by linarith : 1 + Real.exp (-s.re) * Real.cos 1 ≤ (1 + Complex.exp (-s)).re).trans
    (Complex.re_le_norm _)

/-- Counterexample showing that `A ∈ G` cannot be relaxed to `A ∈ ℂ` in the main transfer
existence theorem: for every `k ≥ 1`, on `{s | |s.im| < 1}` and `{z | 0 < ‖z‖ ∧ ‖z‖ < 1}`,
`mainCounterF hk` satisfies every hypothesis with `A = 0 ∉ G`, yet admits no solution
`y : S → G`. -/
theorem erratum_mainTheorem_requires_A_mem_G {k : ℕ} (hk : 1 ≤ k) :
    IsHorizontalStrip ({s : ℂ | |s.im| < 1} : Set ℂ) ∧
    IsOpen ({s : ℂ | |s.im| < 1} : Set ℂ) ∧
    IsPreconnected ({s : ℂ | |s.im| < 1} : Set ℂ) ∧
    ({s : ℂ | |s.im| < 1} : Set ℂ).Nonempty ∧
    IsOpen ({z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} : Set ℂ) ∧
    IsPreconnected ({z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} : Set ℂ) ∧
    ({z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} : Set ℂ).Nonempty ∧
    (0 : ℂ) ∉ ({z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} : Set ℂ) ∧
    DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ mainCounterF hk p.1 p.2)
      ({s : ℂ | |s.im| < 1} ×ˢ Set.univ.pi fun _ ↦ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}) ∧
    (∀ s ∈ ({s : ℂ | |s.im| < 1} : Set ℂ), ∀ z : Fin k → ℂ,
      (∀ i, z i ∈ ({z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} : Set ℂ)) →
      mainCounterF hk s z ∈ ({z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} : Set ℂ)) ∧
    (∀ K ⊆ ({s : ℂ | |s.im| < 1} : Set ℂ), IsCompact K →
      ∀ N ⊆ ({z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} : Set ℂ), IsCompact N →
        ∃ c : ℕ → ℝ, Summable c ∧
          ∀ j : ℕ, 1 ≤ j → ∀ s ∈ K, ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) →
            ‖mainCounterF hk (s - j) z - 0‖ ≤ c j) ∧
    (∀ K ⊆ ({s : ℂ | |s.im| < 1} : Set ℂ), IsCompact K →
      ∀ N ⊆ ({z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} : Set ℂ), IsCompact N →
        (∀ j : ℕ, BddAbove
          ((fun p : ℂ × (Fin k → ℂ) ↦
            ‖mainCounterF hk (p.1 - ((j + 1 : ℕ) : ℂ)) p.2 - 0‖) ''
            (K ×ˢ Set.univ.pi fun _ ↦ N))) ∧
        Summable (fun j : ℕ ↦ sSup
          ((fun p : ℂ × (Fin k → ℂ) ↦
            ‖mainCounterF hk (p.1 - ((j + 1 : ℕ) : ℂ)) p.2 - 0‖) ''
            (K ×ˢ Set.univ.pi fun _ ↦ N)))) ∧
    ¬ ∃ y : ℂ → ℂ, MapsTo y {s : ℂ | |s.im| < 1} {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} ∧
      ∀ s ∈ ({s : ℂ | |s.im| < 1} : Set ℂ),
        y (s + k) = mainCounterF hk s (fun i ↦ y (s + i)) := by
  let S : Set ℂ := {s : ℂ | |s.im| < 1}
  let G : Set ℂ := {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}
  have hS_strip : IsHorizontalStrip S := isHorizontalStrip_symm one_pos
  have hdenom_gt : ∀ s ∈ S, 1 < ‖1 + Complex.exp (-s)‖ := fun s hs ↦ by
    linarith [one_add_exp_neg_norm_ge hs,
      mul_pos (Real.exp_pos (-s.re)) (Real.cos_pos_of_le_one (x := 1) (by norm_num))]
  have hdiff : DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ mainCounterF hk p.1 p.2)
      (S ×ˢ Set.univ.pi fun _ ↦ G) := fun p hp ↦ by
    have hden0 : 1 + Complex.exp (-p.1) ≠ 0 := fun h0 ↦ by
      have hgt := hdenom_gt p.1 hp.1; rw [h0, norm_zero] at hgt; linarith
    rw [show (fun q : ℂ × (Fin k → ℂ) ↦ mainCounterF hk q.1 q.2) =
      (fun q : ℂ × (Fin k → ℂ) ↦ q.2 ⟨0, hk⟩ / (1 + Complex.exp (-q.1))) by ext; simp]
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := exact hden0))
  have hmaps : ∀ s ∈ S, ∀ z : Fin k → ℂ, (∀ i, z i ∈ G) → mainCounterF hk s z ∈ G :=
    fun s hs z hz ↦ by
      have hden_gt := hdenom_gt s hs
      have hden_pos : 0 < ‖1 + Complex.exp (-s)‖ := by linarith
      rw [mainCounterF_apply, Set.mem_ofPred_eq, norm_div]
      exact ⟨div_pos (hz ⟨0, hk⟩).1 hden_pos,
        (div_lt_one hden_pos).mpr ((hz ⟨0, hk⟩).2.trans hden_gt)⟩
  have hsum : ∀ K ⊆ S, IsCompact K → ∀ N ⊆ G, IsCompact N → ∃ c : ℕ → ℝ, Summable c ∧
      ∀ j : ℕ, 1 ≤ j → ∀ s ∈ K, ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) →
        ‖mainCounterF hk (s - j) z - 0‖ ≤ c j := by
    intro K hKS hK N hNG _
    by_cases hK_ne : K.Nonempty
    · obtain ⟨s₀, _, hs₀⟩ := hK.exists_isMaxOn hK_ne
        (Real.continuous_exp.comp Complex.continuous_re).continuousOn
      let M : ℝ := Real.exp s₀.re
      have hM_pos : 0 < M := Real.exp_pos _
      have hcos_pos : 0 < Real.cos 1 := Real.cos_pos_of_le_one (by norm_num)
      refine ⟨fun j ↦ (M / Real.cos 1) * (Real.exp (-1)) ^ j,
        (summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _, fun j _ s hs z hz ↦ ?_⟩
      have hden_ge : Real.exp (j : ℝ) * (M⁻¹ * Real.cos 1) ≤ ‖1 + Complex.exp (-(s - j))‖ := by
        have h1 := one_add_exp_neg_norm_ge (by simpa [S] using hKS hs : |(s - (j : ℂ)).im| < 1)
        rw [show -(s - (j : ℂ)).re = (j : ℝ) + (-s.re) by simp; ring, Real.exp_add] at h1
        have hexp_s : M⁻¹ ≤ Real.exp (-s.re) := by
          rw [Real.exp_neg, inv_le_inv₀ hM_pos (Real.exp_pos _)]; exact hs₀ hs
        have h2 : Real.exp (j : ℝ) * (M⁻¹ * Real.cos 1) ≤
            Real.exp (j : ℝ) * Real.exp (-s.re) * Real.cos 1 := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_s hcos_pos.le)
            (Real.exp_pos _).le
        linarith
      rw [sub_zero, mainCounterF_apply, norm_div]
      calc ‖z ⟨0, hk⟩‖ / ‖1 + Complex.exp (-(s - j))‖
          ≤ 1 / (Real.exp (j : ℝ) * (M⁻¹ * Real.cos 1)) :=
            div_le_div₀ zero_le_one (hNG (hz ⟨0, hk⟩)).2.le (by positivity) hden_ge
        _ = (M / Real.cos 1) * (Real.exp (-1)) ^ j := by
            rw [← Real.exp_nat_mul, show (j : ℝ) * -1 = -(j : ℝ) by ring, Real.exp_neg]
            field_simp [hM_pos.ne', hcos_pos.ne']
    · rcases not_nonempty_iff_eq_empty.mp hK_ne with rfl
      exact ⟨0, summable_zero, fun _ _ _ hs ↦ False.elim hs⟩
  have hsum_sSup : ∀ K ⊆ S, IsCompact K → ∀ N ⊆ G, IsCompact N →
      (∀ j : ℕ, BddAbove ((fun p : ℂ × (Fin k → ℂ) ↦
        ‖mainCounterF hk (p.1 - ((j + 1 : ℕ) : ℂ)) p.2 - 0‖) '' (K ×ˢ Set.univ.pi fun _ ↦ N))) ∧
      Summable (fun j : ℕ ↦ sSup ((fun p : ℂ × (Fin k → ℂ) ↦
        ‖mainCounterF hk (p.1 - ((j + 1 : ℕ) : ℂ)) p.2 - 0‖) ''
        (K ×ˢ Set.univ.pi fun _ ↦ N))) := fun K hKS hK N hNG hN ↦
    summable_sSup_transfer_iff.mpr (hsum K hKS hK N hNG hN)
  refine ⟨hS_strip, hS_strip.isOpen, hS_strip.isPreconnected, hS_strip.nonempty,
    isOpen_puncturedUnitDisk, isPreconnected_puncturedUnitDisk,
    ⟨(1 / 2 : ℂ), by simp only [Set.mem_ofPred_eq]; norm_num⟩, by simp,
    hdiff, hmaps, hsum, hsum_sSup, ?_⟩
  rintro ⟨y, hy_maps, hy_eq⟩
  have hstep : ∀ m : ℕ, 2 * ‖y (-(((m * k : ℕ) : ℂ)))‖ ≤
      ‖y (-((((m + 1) * k : ℕ) : ℂ)))‖ := fun m ↦ by
    let s : ℂ := -((((m + 1) * k : ℕ) : ℂ))
    have heq := hy_eq s (by simp [s])
    rw [show s + (k : ℂ) = -(((m * k : ℕ) : ℂ)) by dsimp only [s]; push_cast; ring,
      mainCounterF_apply, show s + ((⟨0, hk⟩ : Fin k) : ℂ) = s by simp] at heq
    have hden_ge : 2 ≤ ‖1 + Complex.exp (-s)‖ := by
      have hr : (1 : ℝ) ≤ ((m + 1) * k : ℕ) := by exact_mod_cast Nat.mul_pos (Nat.succ_pos m) hk
      rw [show -s = ((((m + 1) * k : ℕ) : ℝ) : ℂ) by dsimp only [s]; push_cast; ring,
        show (1 + Complex.exp ((((m + 1) * k : ℕ) : ℝ) : ℂ)) =
          ((1 + Real.exp (((m + 1) * k : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [Real.add_one_le_exp (((m + 1) * k : ℕ) : ℝ)]
    have hden0 : 1 + Complex.exp (-s) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hden_ge; linarith
    have hnorm := congrArg (fun w : ℂ ↦ ‖1 + Complex.exp (-s)‖ * ‖w‖) heq
    rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hden0)] at hnorm
    exact (mul_le_mul_of_nonneg_right hden_ge (norm_nonneg _)).trans_eq hnorm
  have hpow : ∀ n : ℕ, (2 : ℝ) ^ n * ‖y 0‖ ≤ ‖y (-(((n * k : ℕ) : ℂ)))‖ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      calc (2 : ℝ) ^ (n + 1) * ‖y 0‖ = 2 * ((2 : ℝ) ^ n * ‖y 0‖) := by ring
        _ ≤ 2 * ‖y (-(((n * k : ℕ) : ℂ)))‖ := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ ‖y (-((((n + 1) * k : ℕ) : ℂ)))‖ := hstep n
  have hy0_pos : 0 < ‖y 0‖ := (hy_maps (by simp [S] : (0 : ℂ) ∈ S)).1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ‖y 0‖) (by norm_num : (1 : ℝ) < 2)
  linarith [hpow n, (hy_maps (by simp [S] : -(((n * k : ℕ) : ℂ)) ∈ S)).2,
    (div_lt_iff₀ hy0_pos).mp hn]

/-! ### Counterexample 3: Unexcluded poles `±i` in the rational example domain -/

/-- The complex domain obtained by excluding `{m ± i : m ∈ ℕ, 1 ≤ m}`, leaving the `m = 0`
poles `±i` inside the domain. -/
def example2Domain : Set ℂ :=
  (Set.univ : Set ℂ) \ {s : ℂ | ∃ m : ℕ, 1 ≤ m ∧ (s = m + Complex.I ∨ s = m - Complex.I)}

/-- Definitional equality for `example2Domain`. -/
theorem example2Domain_def :
    example2Domain = (Set.univ : Set ℂ) \
      {s : ℂ | ∃ m : ℕ, 1 ≤ m ∧ (s = m + Complex.I ∨ s = m - Complex.I)} := by
  unfold example2Domain; rfl

/-- Membership characterization for `example2Domain`. -/
@[simp] theorem mem_example2Domain_iff (s : ℂ) :
    s ∈ example2Domain ↔
      ∀ m : ℕ, 1 ≤ m → s ≠ (m : ℂ) + Complex.I ∧ s ≠ (m : ℂ) - Complex.I := by
  unfold example2Domain; simp [not_or]

private theorem not_continuousAt_inv_one_add_sq {z : ℂ} (hz : 1 + z ^ 2 = 0) :
    ¬ ContinuousAt (fun s : ℂ ↦ (1 : ℂ) / (1 + s ^ 2)) z := by
  intro hcont
  have hz_norm : ‖z‖ = 1 := by
    have hnorm2 : ‖z‖ ^ 2 = 1 := by
      simpa [norm_pow, norm_neg, norm_one] using
        congrArg norm (show z ^ 2 = -1 by linear_combination hz)
    nlinarith [norm_nonneg z]
  let r : ℕ → ℂ := fun n ↦ Complex.ofReal (((n : ℝ) + 2)⁻¹)
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    rw [Complex.ofReal_zero] at hcomp; exact hcomp
  have hprod_cont : ContinuousAt (fun s : ℂ ↦ (1 + s ^ 2) * ((1 : ℂ) / (1 + s ^ 2))) z :=
    (continuous_const.add (continuous_pow 2)).continuousAt.mul hcont
  have hlim0 : Tendsto (fun n : ℕ ↦ (1 + (z + r n) ^ 2) * ((1 : ℂ) / (1 + (z + r n) ^ 2)))
      atTop (𝓝 0) := by
    rw [← show (1 + z ^ 2) * ((1 : ℂ) / (1 + z ^ 2)) = 0 by rw [hz, zero_mul]]
    exact hprod_cont.tendsto.comp (by simpa using tendsto_const_nhds.add hr_tendsto)
  have hconst1 : (fun n : ℕ ↦ (1 + (z + r n) ^ 2) * ((1 : ℂ) / (1 + (z + r n) ^ 2))) =
      fun _ ↦ 1 := funext fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hr_norm : ‖r n‖ ≤ 1 / 2 := by
      change ‖Complex.ofReal (((n : ℝ) + 2)⁻¹)‖ ≤ 1 / 2
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h2zr_ne : 2 * z + r n ≠ 0 := fun h0 ↦ by
      have h2z : ‖2 * z‖ = 2 := by rw [norm_mul, Complex.norm_ofNat, hz_norm, mul_one]
      have hnorm_eq : ‖2 * z‖ = ‖r n‖ := by rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
      linarith
    rw [mul_div_cancel₀ 1 (by
      rw [show 1 + (z + r n) ^ 2 = r n * (2 * z + r n) by linear_combination hz]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hpos.ne')) h2zr_ne)]
  rw [hconst1] at hlim0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim0)

private theorem ball_I_half_subset_example2Domain :
    Metric.ball Complex.I (1 / 2) ⊆ example2Domain := fun s hs ↦ by
  rw [mem_example2Domain_iff]
  have hre_le : |s.re| ≤ ‖s - Complex.I‖ := by
    simpa using Complex.abs_re_le_norm (s - Complex.I)
  have hs_re : |s.re| < 1 / 2 :=
    hre_le.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hs)
  intro m hm; have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · intro heq; have hre := congrArg Complex.re heq; simp at hre; linarith [le_abs_self s.re]
  · intro heq; have hre := congrArg Complex.re heq; simp at hre; linarith [le_abs_self s.re]

/-- Counterexample for the rational transfer equation domain: `example2Domain` omits `m = 0`, so
both `Complex.I` and `-Complex.I` belong to `example2Domain`, while `1 + s ^ 2` vanishes there
and `(1 + s ^ 2)⁻¹` is not continuous (hence not holomorphic) on `example2Domain`. -/
theorem erratum_example2_pole_in_domain :
    Complex.I ∈ example2Domain ∧ (-Complex.I) ∈ example2Domain ∧
    1 + Complex.I ^ 2 = 0 ∧ 1 + (-Complex.I) ^ 2 = 0 ∧
    ¬ ContinuousAt (fun s : ℂ ↦ (1 : ℂ) / (1 + s ^ 2)) Complex.I ∧
    ¬ ContinuousAt (fun s : ℂ ↦ (1 : ℂ) / (1 + s ^ 2)) (-Complex.I) ∧
    ¬ DifferentiableOn ℂ (fun s : ℂ ↦ (1 : ℂ) / (1 + s ^ 2)) example2Domain := by
  have him_mem : ∀ z : ℂ, z.re = 0 → z ∈ example2Domain := fun z hz ↦ by
    rw [mem_example2Domain_iff]; intro m hm; have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    constructor <;> (intro h; have hre := congrArg Complex.re h; simp [hz] at hre; linarith)
  have hI_sq : 1 + Complex.I ^ 2 = 0 := by rw [Complex.I_sq]; ring
  have hnegI_sq : 1 + (-Complex.I) ^ 2 = 0 := by rw [neg_sq, Complex.I_sq]; ring
  have hnotI := not_continuousAt_inv_one_add_sq hI_sq
  refine ⟨him_mem Complex.I (by simp), him_mem (-Complex.I) (by simp), hI_sq, hnegI_sq, hnotI,
    not_continuousAt_inv_one_add_sq hnegI_sq, fun hdiff ↦ ?_⟩
  exact hnotI (hdiff.differentiableAt
    (Filter.mem_of_superset (Metric.ball_mem_nhds _ (by norm_num))
      ball_I_half_subset_example2Domain)).continuousAt

/-- For every order `k ≥ 1`, the rational transfer kernel `example2F k` itself fails to be
holomorphic on `example2Domain ×ˢ ℂ^k` because `Complex.I ∈ example2Domain` is a pole when
`z = fun _ ↦ 1`. -/
theorem erratum_example2F_not_differentiableOn {k : ℕ} (hk : 1 ≤ k) :
    ¬ DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ example2F k p.1 p.2)
        (example2Domain ×ˢ Set.univ.pi fun _ ↦ Set.univ) := by
  intro hdiff
  have hslice : DifferentiableOn ℂ (fun s : ℂ ↦ example2F k s (fun _ ↦ 1)) example2Domain :=
    hdiff.comp (differentiable_id.prodMk (differentiable_const _)).differentiableOn
      fun s hs ↦ ⟨hs, fun _ _ ↦ mem_univ _⟩
  have hcont : ContinuousAt (fun s : ℂ ↦ example2F k s (fun _ ↦ 1)) Complex.I :=
    (hslice.differentiableAt
      (Filter.mem_of_superset (Metric.ball_mem_nhds _ (by norm_num))
        ball_I_half_subset_example2Domain)).continuousAt
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcont_inv : ContinuousAt (fun s : ℂ ↦ (1 : ℂ) / (1 + s ^ 2)) Complex.I := by
    have heq : (fun s : ℂ ↦ (1 : ℂ) / (1 + s ^ 2)) =
        fun s : ℂ ↦ (k : ℂ)⁻¹ * example2F k s (fun _ ↦ 1) := by
      ext s; simp [example2F_apply, hk_ne, div_eq_mul_inv]
    rw [heq]
    exact continuousAt_const.mul hcont
  exact not_continuousAt_inv_one_add_sq (by rw [Complex.I_sq]; ring) hcont_inv

end Papers.arxiv_2103_09292
