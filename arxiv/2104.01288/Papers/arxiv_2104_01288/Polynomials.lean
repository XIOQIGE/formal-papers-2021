module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Jianping Li, "Distance signless
   Laplacian spectral radius and perfect matching in graphs and bipartite graphs",
   arXiv:2104.01288, https://arxiv.org/abs/2104.01288. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectral Polynomials and Algebraic Bounds for Perfect-Matching Thresholds

This module formalizes the characteristic polynomials, largest real root thresholds, and
determinant inequalities used to relate the distance signless Laplacian spectral radius of a graph
or balanced bipartite graph to the existence of a perfect matching.

## Main declarations

* `Papers.arxiv_2104_01288.cubicThetaPoly`: cubic quotient characteristic polynomial `f(x)` for
  the graph family `K_s ∨ K_{n-2s-1} ∨ \overline{K_{s+1}}`.
* `Papers.arxiv_2104_01288.thetaPoly`, `Papers.arxiv_2104_01288.theta`: the extremal cubic
  polynomial at `s = 1` and its largest real root `θ(n)`.
* `Papers.arxiv_2104_01288.bipartiteCliqueThreshold`,
  `Papers.arxiv_2104_01288.matchingThreshold`: the threshold `2n + \sqrt{n(n+2)/2} - 2` and the
  combined perfect-matching threshold `min (theta n) (bipartiteCliqueThreshold n)` for even `n ≥ 4`.
* `Papers.arxiv_2104_01288.doublePrimeQuotient`, `Papers.arxiv_2104_01288.rLower`: the `3 × 3`
  equitable quotient matrix of `G''` and the determinant bound proving `η₁(G'') > 2n - s - 4 + r`.
* `Papers.arxiv_2104_01288.hGammaPoly`, `Papers.arxiv_2104_01288.kappaPoly`,
  `Papers.arxiv_2104_01288.kappa`: the amended quartic quotient characteristic polynomials for
  the balanced bipartite family `Γ_{s,s-1}` and the closed-form largest root `κ(n)`.
* `Papers.arxiv_2104_01288.kappaPaperPoly`, `Papers.arxiv_2104_01288.kappaPaper`: the
  unamended quartic polynomial from the source preprint, shown to satisfy `21 < kappaPaper 3`
  whereas `kappa 3 < 21`.

## Source correspondence

Corresponds to `main.tex`:
* Section 1 (``) and Section 3: `cubicThetaPoly`, `thetaPoly`, `theta`,
  `bipartiteCliqueThreshold`, `matchingThreshold`, `doublePrimeQuotient`, `rLower`,
  `det_rLower_sub_doublePrimeQuotient_lt_zero`, `gPoly`, `theta_four_eq`,
  `bipartiteCliqueThreshold_lt_theta_of_six_eight_ten`,
  `theta_lt_bipartiteCliqueThreshold_of_twelve_le`.
* Section 1 (``, amended) and Section 4 (amended): `hGammaPoly`, `kappaPoly`,
  `kappa`, `kappa_eq_closed_form`, `kappaPaperPoly`, `kappaPaper`,
  `twentyOne_lt_kappaPaper_three`, `kappa_three_lt_twentyOne`.

## Formalization Notes

See `README.md#formalization-notes` §1 regarding `kappaPaperPoly`/`kappaPaper` vs the
amended `hGammaPoly`/`kappaPoly`/`kappa`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace Papers.arxiv_2104_01288

/-! ### Generic Real Polynomial Root Helpers -/

private lemma isGreatest_roots_of_ne_zero {p : ℝ[X]} (hp : p ≠ 0)
    (hne : {x : ℝ | p.IsRoot x}.Nonempty) :
    IsGreatest {x : ℝ | p.IsRoot x} (sSup {x : ℝ | p.IsRoot x}) := by
  classical
  have hfin : {x : ℝ | p.IsRoot x}.Finite := p.finite_setOfPred_isRoot hp
  have hSne : hfin.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  set m : ℝ := hfin.toFinset.max' hSne
  have hm : IsGreatest {x : ℝ | p.IsRoot x} m := by
    refine ⟨hfin.mem_toFinset.mp (Finset.max'_mem _ hSne), fun y hy => ?_⟩
    exact Finset.le_max' _ y (hfin.mem_toFinset.mpr hy)
  rwa [hm.csSup_eq]

private lemma lt_sSup_roots_of_neg_of_pos {p : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (ha : p.eval a < 0) (hb : 0 < p.eval b) :
    a < sSup {x : ℝ | p.IsRoot x} ∧
      IsGreatest {x : ℝ | p.IsRoot x} (sSup {x : ℝ | p.IsRoot x}) := by
  have hp : p ≠ 0 := fun h => by simp [h] at hb
  have h0 : (0 : ℝ) ∈ Set.Icc (p.eval a) (p.eval b) := ⟨ha.le, hb.le⟩
  obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc hab p.continuousOn h0
  have hax : a < x := lt_of_le_of_ne hxIcc.1 (fun h => by subst h; linarith)
  have hgreat : IsGreatest {y : ℝ | p.IsRoot y} (sSup {y : ℝ | p.IsRoot y}) :=
    isGreatest_roots_of_ne_zero hp ⟨x, hx0⟩
  exact ⟨lt_of_lt_of_le hax (hgreat.2 hx0), hgreat⟩

private lemma eval_cubic_monic_pos (a b c d : ℝ)
    (hd : max 1 (|a| + |b| + |c| + 1) ≤ d) :
    0 < d ^ 3 + a * d ^ 2 + b * d + c := by
  have hd1 : 1 ≤ d := le_trans (le_max_left _ _) hd
  have hdabc : |a| + |b| + |c| + 1 ≤ d := le_trans (le_max_right _ _) hd
  have hna : -a ≤ |a| := neg_le_abs a
  have hnb : -b ≤ |b| := neg_le_abs b
  have hnc : -c ≤ |c| := neg_le_abs c
  have hd2 : 0 < d ^ 2 := by nlinarith
  nlinarith [sq_nonneg d, abs_nonneg a, abs_nonneg b, abs_nonneg c]

/-! ### Cubic Theta Polynomials and General-Graph Matching Threshold -/

/-- Cubic quotient characteristic polynomial `f(x)` for `K_s ∨ K_{n-2s-1} ∨ \overline{K_{s+1}}`. -/
def cubicThetaPoly (n s : ℕ) : ℝ[X] :=
  X ^ 3 + C (6 - (s : ℝ) - 5 * n) * X ^ 2 +
    C (8 * (n : ℝ) ^ 2 - (n : ℝ) * s - 24 * n + 8 * s ^ 2 + 8 * s + 16) * X +
    C (-4 * (n : ℝ) ^ 3 + 2 * n ^ 2 * s + 20 * n ^ 2 - 8 * n * s ^ 2 - 14 * n * s -
      32 * n - 2 * s ^ 3 + 14 * s ^ 2 + 20 * s + 16)

/-- Definitional expansion of `cubicThetaPoly`. -/
theorem cubicThetaPoly_def (n s : ℕ) :
    cubicThetaPoly n s =
      X ^ 3 + C (6 - (s : ℝ) - 5 * n) * X ^ 2 +
        C (8 * (n : ℝ) ^ 2 - (n : ℝ) * s - 24 * n + 8 * s ^ 2 + 8 * s + 16) * X +
        C (-4 * (n : ℝ) ^ 3 + 2 * n ^ 2 * s + 20 * n ^ 2 - 8 * n * s ^ 2 - 14 * n * s -
          32 * n - 2 * s ^ 3 + 14 * s ^ 2 + 20 * s + 16) :=
  rfl

/-- Evaluation formula for `cubicThetaPoly`. -/
@[simp]
theorem eval_cubicThetaPoly (n s : ℕ) (x : ℝ) :
    (cubicThetaPoly n s).eval x =
      x ^ 3 + (6 - (s : ℝ) - 5 * n) * x ^ 2 +
        (8 * (n : ℝ) ^ 2 - (n : ℝ) * s - 24 * n + 8 * s ^ 2 + 8 * s + 16) * x +
        (-4 * (n : ℝ) ^ 3 + 2 * n ^ 2 * s + 20 * n ^ 2 - 8 * n * s ^ 2 - 14 * n * s -
          32 * n - 2 * s ^ 3 + 14 * s ^ 2 + 20 * s + 16) := by
  simp [cubicThetaPoly]

/-- The extremal cubic polynomial at `s = 1`, whose largest real root is `theta n`. -/
def thetaPoly (n : ℕ) : ℝ[X] :=
  cubicThetaPoly n 1

/-- Definitional identity `thetaPoly n = cubicThetaPoly n 1`. -/
theorem thetaPoly_def (n : ℕ) : thetaPoly n = cubicThetaPoly n 1 :=
  rfl

/-- Simplified coefficient expansion of `thetaPoly n`. -/
theorem thetaPoly_eq (n : ℕ) :
    thetaPoly n =
      X ^ 3 + C (5 - 5 * (n : ℝ)) * X ^ 2 + C (8 * (n : ℝ) ^ 2 - 25 * n + 32) * X +
        C (-4 * (n : ℝ) ^ 3 + 22 * n ^ 2 - 54 * n + 48) := by
  apply Polynomial.funext
  intro x
  simp [thetaPoly]
  ring

/-- Evaluation formula for `thetaPoly`. -/
@[simp]
theorem eval_thetaPoly (n : ℕ) (x : ℝ) :
    (thetaPoly n).eval x =
      x ^ 3 + (5 - 5 * (n : ℝ)) * x ^ 2 + (8 * (n : ℝ) ^ 2 - 25 * n + 32) * x +
        (-4 * (n : ℝ) ^ 3 + 22 * n ^ 2 - 54 * n + 48) := by
  rw [thetaPoly_eq]
  simp

/-- The largest real root `θ(n)` of `thetaPoly n`. -/
def theta (n : ℕ) : ℝ :=
  sSup {x : ℝ | (thetaPoly n).IsRoot x}

/-- Definitional formula for `theta n`. -/
theorem theta_def (n : ℕ) : theta n = sSup {x : ℝ | (thetaPoly n).IsRoot x} :=
  rfl

/-- The spectral radius `2n + \sqrt{n(n+2)/2} - 2` of `K_{n/2 - 1} ∨ \overline{K_{n/2 + 1}}`. -/
def bipartiteCliqueThreshold (n : ℕ) : ℝ :=
  2 * (n : ℝ) + Real.sqrt ((n : ℝ) * ((n : ℝ) + 2) / 2) - 2

/-- Definitional formula for `bipartiteCliqueThreshold n`. -/
theorem bipartiteCliqueThreshold_def (n : ℕ) :
    bipartiteCliqueThreshold n =
      2 * (n : ℝ) + Real.sqrt ((n : ℝ) * ((n : ℝ) + 2) / 2) - 2 :=
  rfl

/-- Spectral threshold ensuring a perfect matching in a general graph of even order `n`. -/
def matchingThreshold (n : ℕ) : ℝ :=
  if n = 4 ∨ 12 ≤ n then theta n else bipartiteCliqueThreshold n

/-- Definitional formula for `matchingThreshold n`. -/
theorem matchingThreshold_def (n : ℕ) :
    matchingThreshold n =
      if n = 4 ∨ 12 ≤ n then theta n else bipartiteCliqueThreshold n :=
  rfl

/-- Exact value of `thetaPoly n` at `2 * n`. -/
theorem eval_thetaPoly_two_mul (n : ℕ) :
    (thetaPoly n).eval (2 * (n : ℝ)) = -8 * (n : ℝ) ^ 2 + 10 * n + 48 := by
  simp
  ring

/-- For `4 ≤ n`, `thetaPoly n` is strictly negative at `2 * n`. -/
theorem eval_thetaPoly_two_mul_lt_zero {n : ℕ} (hn : 4 ≤ n) :
    (thetaPoly n).eval (2 * (n : ℝ)) < 0 := by
  rw [eval_thetaPoly_two_mul]
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- For all `n`, `thetaPoly n` is strictly positive at `3 * n`. -/
theorem eval_thetaPoly_three_mul_pos (n : ℕ) :
    0 < (thetaPoly n).eval (3 * (n : ℝ)) := by
  have hring :
      (thetaPoly n).eval (3 * (n : ℝ)) =
        2 * (n : ℝ) * ((n : ℝ) - 2) ^ 2 + 34 * n + 48 := by
    simp
    ring
  rw [hring]
  positivity

/-- For `4 ≤ n`, `theta n` is the greatest real root of `thetaPoly n`. -/
theorem isGreatest_theta {n : ℕ} (hn : 4 ≤ n) :
    IsGreatest {x : ℝ | (thetaPoly n).IsRoot x} (theta n) := by
  have hle : 2 * (n : ℝ) ≤ 3 * (n : ℝ) := by linarith
  exact (lt_sSup_roots_of_neg_of_pos hle (eval_thetaPoly_two_mul_lt_zero hn)
    (eval_thetaPoly_three_mul_pos n)).2

/-- For `4 ≤ n`, `2 * n < theta n`. -/
theorem two_mul_lt_theta {n : ℕ} (hn : 4 ≤ n) : 2 * (n : ℝ) < theta n := by
  have hle : 2 * (n : ℝ) ≤ 3 * (n : ℝ) := by linarith
  exact (lt_sSup_roots_of_neg_of_pos hle (eval_thetaPoly_two_mul_lt_zero hn)
    (eval_thetaPoly_three_mul_pos n)).1

/-- Exact decomposition comparing `(cubicThetaPoly n s).eval x` to `(thetaPoly n).eval x`. -/
theorem eval_cubicThetaPoly_eq_thetaPoly_add (n s : ℕ) (x : ℝ) :
    (cubicThetaPoly n s).eval x =
      (thetaPoly n).eval x +
        (1 - (s : ℝ)) *
          (x ^ 2 + ((n : ℝ) - 8 * s - 16) * x - 2 * n ^ 2 +
            2 * n * (4 * s + 11) + 2 * s * (s - 6) - 32) := by
  simp
  ring

/-- For `2 ≤ s` and `2 * s + 4 ≤ n`, `cubicThetaPoly n s` is negative at `theta n`. -/
theorem eval_cubicThetaPoly_theta_lt_zero {n s : ℕ} (hs : 2 ≤ s) (hn : 2 * s + 4 ≤ n) :
    (cubicThetaPoly n s).eval (theta n) < 0 := by
  have hn4 : 4 ≤ n := by omega
  have hroot : (thetaPoly n).eval (theta n) = 0 := (isGreatest_theta hn4).1
  have htheta : 2 * (n : ℝ) < theta n := two_mul_lt_theta hn4
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hnR : 2 * (s : ℝ) + 4 ≤ n := by exact_mod_cast hn
  set d : ℝ := theta n - 2 * (n : ℝ)
  have hd : 0 < d := sub_pos.mpr htheta
  set k : ℝ := (n : ℝ) - (2 * s + 4)
  have hk : 0 ≤ k := sub_nonneg.mpr hnR
  have hquad :
      (theta n) ^ 2 + ((n : ℝ) - 8 * s - 16) * theta n - 2 * n ^ 2 +
          2 * n * (4 * s + 11) + 2 * s * (s - 6) - 32 =
        d ^ 2 + d * (2 * s + 4 + 5 * k) + 4 * k ^ 2 + (8 * s + 22) * k + 2 * (s ^ 2 - 4) := by
    dsimp [d, k]
    ring
  have hs2 : 0 ≤ (s : ℝ) ^ 2 - 4 := by nlinarith
  have hpos :
      0 <
        (theta n) ^ 2 + ((n : ℝ) - 8 * s - 16) * theta n - 2 * n ^ 2 +
          2 * n * (4 * s + 11) + 2 * s * (s - 6) - 32 := by
    rw [hquad]
    have hterm1 : 0 < d ^ 2 := sq_pos_of_pos hd
    have hterm2 : 0 ≤ d * (2 * (s : ℝ) + 4 + 5 * k) := by positivity
    have hterm3 : 0 ≤ 4 * k ^ 2 + (8 * (s : ℝ) + 22) * k := by positivity
    linarith
  rw [eval_cubicThetaPoly_eq_thetaPoly_add, hroot, zero_add]
  have h1s : 1 - (s : ℝ) < 0 := by linarith
  exact mul_neg_of_neg_of_pos h1s hpos

/-- For `2 ≤ s` and `2 * s + 4 ≤ n`, `cubicThetaPoly n s` has a real root exceeding `theta n`. -/
theorem theta_lt_sSup_cubicThetaPoly {n s : ℕ} (hs : 2 ≤ s) (hn : 2 * s + 4 ≤ n) :
    theta n < sSup {x : ℝ | (cubicThetaPoly n s).IsRoot x} := by
  let a : ℝ := 6 - (s : ℝ) - 5 * n
  let b : ℝ := 8 * (n : ℝ) ^ 2 - (n : ℝ) * s - 24 * n + 8 * s ^ 2 + 8 * s + 16
  let c : ℝ :=
    -4 * (n : ℝ) ^ 3 + 2 * n ^ 2 * s + 20 * n ^ 2 - 8 * n * s ^ 2 - 14 * n * s -
      32 * n - 2 * s ^ 3 + 14 * s ^ 2 + 20 * s + 16
  let M : ℝ := max (theta n + 1) (max 1 (|a| + |b| + |c| + 1))
  have hle : theta n ≤ M := le_trans (by linarith) (le_max_left _ _)
  have hposM : 0 < (cubicThetaPoly n s).eval M := by
    rw [eval_cubicThetaPoly]
    exact eval_cubic_monic_pos a b c M (le_max_right _ _)
  exact (lt_sSup_roots_of_neg_of_pos hle (eval_cubicThetaPoly_theta_lt_zero hs hn) hposM).1

/-- The quadratic quotient characteristic polynomial `g(x)` of `K_s ∨ \overline{K_{s+2}}`. -/
def gPoly (n s : ℕ) : ℝ[X] :=
  X ^ 2 - C ((n : ℝ) + 6 * s + 2) * X +
    C (4 * (n : ℝ) - 8 * s + 5 * n * s + 4 * s ^ 2 - 8)

/-- Definitional expansion of `gPoly`. -/
theorem gPoly_def (n s : ℕ) :
    gPoly n s =
      X ^ 2 - C ((n : ℝ) + 6 * s + 2) * X +
        C (4 * (n : ℝ) - 8 * s + 5 * n * s + 4 * s ^ 2 - 8) :=
  rfl

/-- Evaluation formula for `gPoly`. -/
@[simp]
theorem eval_gPoly (n s : ℕ) (x : ℝ) :
    (gPoly n s).eval x =
      x ^ 2 - ((n : ℝ) + 6 * s + 2) * x + (4 * (n : ℝ) - 8 * s + 5 * n * s + 4 * s ^ 2 - 8) := by
  simp [gPoly]

/-- For `n = 2 * s + 2`, `bipartiteCliqueThreshold n` is the max root of `gPoly n s`. -/
theorem isGreatest_gPoly {n s : ℕ} (hn : n = 2 * s + 2) :
    IsGreatest {x : ℝ | (gPoly n s).IsRoot x} (bipartiteCliqueThreshold n) := by
  subst hn
  set t : ℝ := Real.sqrt ((2 * (s : ℝ) + 2) * (2 * (s : ℝ) + 2 + 2) / 2)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have harg : 0 ≤ (2 * (s : ℝ) + 2) * (2 * (s : ℝ) + 2 + 2) / 2 := by positivity
  have ht_sq : t ^ 2 = 2 * (s : ℝ) ^ 2 + 6 * s + 4 := by
    dsimp [t]
    rw [Real.sq_sqrt harg]
    ring
  have hR : bipartiteCliqueThreshold (2 * s + 2) = 4 * (s : ℝ) + 2 + t := by
    rw [bipartiteCliqueThreshold_def]
    push_cast
    change 2 * (2 * (s : ℝ) + 2) + t - 2 = 4 * (s : ℝ) + 2 + t
    ring
  have hfac :
      gPoly (2 * s + 2) s =
        (X - C (4 * (s : ℝ) + 2 - t)) * (X - C (4 * (s : ℝ) + 2 + t)) := by
    apply Polynomial.funext
    intro x
    simp [eval_gPoly]
    linear_combination ht_sq
  rw [hR]
  refine ⟨?_, fun x hx => ?_⟩
  · change (gPoly (2 * s + 2) s).eval (4 * (s : ℝ) + 2 + t) = 0
    rw [hfac]
    simp
  · change (gPoly (2 * s + 2) s).eval x = 0 at hx
    rw [hfac, eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C, mul_eq_zero] at hx
    rcases hx with h1 | h2 <;> linarith

/-- Exact value of `2 * (thetaPoly n).eval (bipartiteCliqueThreshold n)`. -/
theorem eval_thetaPoly_bipartiteCliqueThreshold (n : ℕ) :
    2 * (thetaPoly n).eval (bipartiteCliqueThreshold n) =
      ((n : ℝ) - 4) * ((n : ℝ) ^ 2 - 11 * n + 2) +
        ((n : ℝ) - 4) * ((n : ℝ) - 12) * Real.sqrt ((n : ℝ) * ((n : ℝ) + 2) / 2) := by
  set t : ℝ := Real.sqrt ((n : ℝ) * ((n : ℝ) + 2) / 2)
  have harg : 0 ≤ (n : ℝ) * ((n : ℝ) + 2) / 2 := by positivity
  have ht_sq : 2 * t ^ 2 = (n : ℝ) ^ 2 + 2 * n := by
    dsimp [t]
    rw [Real.sq_sqrt harg]
    ring
  rw [bipartiteCliqueThreshold_def, eval_thetaPoly]
  change
    2 * ((2 * (n : ℝ) + t - 2) ^ 3 + (5 - 5 * n) * (2 * n + t - 2) ^ 2 +
        (8 * n ^ 2 - 25 * n + 32) * (2 * n + t - 2) +
        (-4 * n ^ 3 + 22 * n ^ 2 - 54 * n + 48)) =
      (n - 4) * (n ^ 2 - 11 * n + 2) + (n - 4) * (n - 12) * t
  linear_combination (t + ((n : ℝ) - 1)) * ht_sq

/-- Factorization of `thetaPoly 4`. -/
theorem thetaPoly_four_eq :
    thetaPoly 4 = (X - C 3) * (X ^ 2 - C 12 * X + C 24) := by
  apply Polynomial.funext
  intro x
  simp [thetaPoly_eq]
  ring

/-- Exact closed form `theta 4 = 6 + 2 * Real.sqrt 3`. -/
theorem theta_four_eq : theta 4 = 6 + 2 * Real.sqrt 3 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hfac :
      thetaPoly 4 =
        (X - C 3) * (X - C (6 - 2 * Real.sqrt 3)) * (X - C (6 + 2 * Real.sqrt 3)) := by
    apply Polynomial.funext
    intro x
    rw [thetaPoly_four_eq]
    simp
    linear_combination 4 * (x - 3) * hsq
  have hgreat : IsGreatest {x : ℝ | (thetaPoly 4).IsRoot x} (6 + 2 * Real.sqrt 3) := by
    refine ⟨?_, fun x hx => ?_⟩
    · change (thetaPoly 4).eval (6 + 2 * Real.sqrt 3) = 0
      rw [hfac]
      simp
    · change (thetaPoly 4).eval x = 0 at hx
      rw [hfac] at hx
      simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero] at hx
      have h3 : (3 : ℝ) < 2 * Real.sqrt 3 := by nlinarith [hsq, Real.sqrt_nonneg 3]
      rcases hx with (h1 | h2) | h3' <;> linarith
  exact hgreat.csSup_eq

/-- At `n = 4`, `theta 4` agrees with `bipartiteCliqueThreshold 4`. -/
theorem theta_four_eq_bipartiteCliqueThreshold : theta 4 = bipartiteCliqueThreshold 4 := by
  rw [theta_four_eq, bipartiteCliqueThreshold_def]
  have h12 : Real.sqrt ((4 : ℝ) * (4 + 2) / 2) = 2 * Real.sqrt 3 := by
    have h : (4 : ℝ) * (4 + 2) / 2 = 2 ^ 2 * 3 := by norm_num
    rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  push_cast
  linarith

/-- For `n ∈ {6, 8, 10}`, `bipartiteCliqueThreshold n < theta n`. -/
theorem bipartiteCliqueThreshold_lt_theta_of_six_eight_ten {n : ℕ}
    (hn : n ∈ ({6, 8, 10} : Finset ℕ)) :
    bipartiteCliqueThreshold n < theta n := by
  have hneg : (thetaPoly n).eval (bipartiteCliqueThreshold n) < 0 := by
    have h2 := eval_thetaPoly_bipartiteCliqueThreshold n
    have hrhs :
        ((n : ℝ) - 4) * ((n : ℝ) ^ 2 - 11 * n + 2) +
          ((n : ℝ) - 4) * ((n : ℝ) - 12) * Real.sqrt ((n : ℝ) * ((n : ℝ) + 2) / 2) < 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl <;> norm_num
      · linarith [Real.sqrt_nonneg 24]
      · linarith [Real.sqrt_nonneg 40]
      · linarith [Real.sqrt_nonneg 60]
    linarith
  have hR_lt : bipartiteCliqueThreshold n ≤ 3 * (n : ℝ) := by
    rw [bipartiteCliqueThreshold_def]
    have hpos : 0 < (n : ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl <;> norm_num
    have hsq :
        Real.sqrt ((n : ℝ) * ((n : ℝ) + 2) / 2) ≤ (n : ℝ) + 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      nlinarith
    linarith
  exact (lt_sSup_roots_of_neg_of_pos hR_lt hneg (eval_thetaPoly_three_mul_pos n)).1

/-- For `12 ≤ n`, `thetaPoly n` stays strictly positive on `[bipartiteCliqueThreshold n, ∞)`. -/
theorem eval_thetaPoly_pos_of_twelve_le {n : ℕ} (hn : 12 ≤ n) {x : ℝ}
    (hx : bipartiteCliqueThreshold n ≤ x) :
    0 < (thetaPoly n).eval x := by
  set R : ℝ := bipartiteCliqueThreshold n
  set d : ℝ := x - R
  have hd : 0 ≤ d := sub_nonneg.mpr hx
  have hxR : x = R + d := by ring
  set t : ℝ := Real.sqrt ((n : ℝ) * ((n : ℝ) + 2) / 2)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have harg : 0 ≤ (n : ℝ) * ((n : ℝ) + 2) / 2 := by positivity
  have ht_sq : 2 * t ^ 2 = (n : ℝ) ^ 2 + 2 * n := by
    dsimp [t]
    rw [Real.sq_sqrt harg]
    ring
  have hn12 : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have hevalR : 0 < (thetaPoly n).eval R := by
    have h2 := eval_thetaPoly_bipartiteCliqueThreshold n
    have hq1 : 0 < (n : ℝ) - 4 := by linarith
    have hq2 : 0 < (n : ℝ) ^ 2 - 11 * n + 2 := by nlinarith
    have hquad : 0 < ((n : ℝ) - 4) * ((n : ℝ) ^ 2 - 11 * n + 2) := mul_pos hq1 hq2
    have htail : 0 ≤ ((n : ℝ) - 4) * ((n : ℝ) - 12) * t :=
      mul_nonneg (mul_nonneg hq1.le (by linarith)) ht_nonneg
    linarith
  let a : ℝ := 5 - 5 * (n : ℝ)
  let b : ℝ := 8 * (n : ℝ) ^ 2 - 25 * n + 32
  have hderiv1 : 0 < 3 * R ^ 2 + 2 * a * R + b := by
    have hid :
        2 * (3 * R ^ 2 + 2 * a * R + b) =
          3 * ((n : ℝ) - 2) ^ 2 + 36 + 4 * ((n : ℝ) - 1) * t := by
      dsimp [R, a, b]
      rw [bipartiteCliqueThreshold_def]
      change
        2 * (3 * (2 * (n : ℝ) + t - 2) ^ 2 + 2 * (5 - 5 * n) * (2 * n + t - 2) +
            (8 * n ^ 2 - 25 * n + 32)) =
          3 * (n - 2) ^ 2 + 36 + 4 * (n - 1) * t
      linear_combination 3 * ht_sq
    have hrhs : 0 < 3 * ((n : ℝ) - 2) ^ 2 + 36 + 4 * ((n : ℝ) - 1) * t := by
      have h1 : 0 < 3 * ((n : ℝ) - 2) ^ 2 + 36 := by positivity
      have h2 : 0 ≤ 4 * ((n : ℝ) - 1) * t := mul_nonneg (by linarith) ht_nonneg
      linarith
    linarith
  have hderiv2 : 0 < 3 * R + a := by
    have hid : 3 * R + a = (n : ℝ) - 1 + 3 * t := by
      dsimp [R, a]
      rw [bipartiteCliqueThreshold_def]
      change 3 * (2 * (n : ℝ) + t - 2) + (5 - 5 * n) = n - 1 + 3 * t
      ring
    linarith
  have htaylor :
      (thetaPoly n).eval x =
        (thetaPoly n).eval R + (3 * R ^ 2 + 2 * a * R + b) * d +
          (3 * R + a) * d ^ 2 + d ^ 3 := by
    rw [hxR, eval_thetaPoly, eval_thetaPoly]
    dsimp [a, b]
    ring
  rw [htaylor]
  have h1 : 0 ≤ (3 * R ^ 2 + 2 * a * R + b) * d := mul_nonneg hderiv1.le hd
  have h2 : 0 ≤ (3 * R + a) * d ^ 2 := mul_nonneg hderiv2.le (sq_nonneg d)
  have h3 : 0 ≤ d ^ 3 := pow_nonneg hd 3
  linarith

/-- For `12 ≤ n`, `theta n < bipartiteCliqueThreshold n`. -/
theorem theta_lt_bipartiteCliqueThreshold_of_twelve_le {n : ℕ} (hn : 12 ≤ n) :
    theta n < bipartiteCliqueThreshold n := by
  by_contra hle
  push Not at hle
  have hroot : (thetaPoly n).eval (theta n) = 0 := (isGreatest_theta (by omega)).1
  have hpos := eval_thetaPoly_pos_of_twelve_le hn hle
  linarith

/-- For every even `n ≥ 4`, `matchingThreshold n = min (theta n) (bipartiteCliqueThreshold n)`. -/
theorem matchingThreshold_eq_min {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    matchingThreshold n = min (theta n) (bipartiteCliqueThreshold n) := by
  rw [matchingThreshold_def]
  split_ifs with hcond
  · rcases hcond with rfl | h12
    · rw [theta_four_eq_bipartiteCliqueThreshold, min_self]
    · exact (min_eq_left (theta_lt_bipartiteCliqueThreshold_of_twelve_le h12).le).symm
  · have hmem : n ∈ ({6, 8, 10} : Finset ℕ) := by
      rcases heven with ⟨k, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (min_eq_right (bipartiteCliqueThreshold_lt_theta_of_six_eight_ten hmem).le).symm

/-! ### Quotient Matrix Determinant Bound -/

/-- Equitable `3 × 3` quotient matrix of `G''` for parts of sizes `q-1`, `n-s-q+1`, `s`. -/
def doublePrimeQuotient (n s q : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 2 * (n : ℝ) - s + 2 * q - 6
    | 0, 1 => 2 * ((n : ℝ) - s - q + 1)
    | 0, 2 => s
    | 1, 0 => 2 * ((q : ℝ) - 1)
    | 1, 1 => 2 * (n : ℝ) - s - 2
    | 1, 2 => s
    | 2, 0 => (q : ℝ) - 1
    | 2, 1 => (n : ℝ) - s - q + 1
    | 2, 2 => (n : ℝ) + s - 2

/-- Definitional expansion of `doublePrimeQuotient`. -/
theorem doublePrimeQuotient_def (n s q : ℕ) :
    doublePrimeQuotient n s q =
      Matrix.of fun i j =>
        match i, j with
        | 0, 0 => 2 * (n : ℝ) - s + 2 * q - 6
        | 0, 1 => 2 * ((n : ℝ) - s - q + 1)
        | 0, 2 => s
        | 1, 0 => 2 * ((q : ℝ) - 1)
        | 1, 1 => 2 * (n : ℝ) - s - 2
        | 1, 2 => s
        | 2, 0 => (q : ℝ) - 1
        | 2, 1 => (n : ℝ) - s - q + 1
        | 2, 2 => (n : ℝ) + s - 2 :=
  rfl

/-- Entry-wise formula for `doublePrimeQuotient`. -/
@[simp, grind =]
theorem doublePrimeQuotient_apply (n s q : ℕ) (i j : Fin 3) :
    doublePrimeQuotient n s q i j =
      match i, j with
      | 0, 0 => 2 * (n : ℝ) - s + 2 * q - 6
      | 0, 1 => 2 * ((n : ℝ) - s - q + 1)
      | 0, 2 => s
      | 1, 0 => 2 * ((q : ℝ) - 1)
      | 1, 1 => 2 * (n : ℝ) - s - 2
      | 1, 2 => s
      | 2, 0 => (q : ℝ) - 1
      | 2, 1 => (n : ℝ) - s - q + 1
      | 2, 2 => (n : ℝ) + s - 2 :=
  rfl

/-- Auxiliary quantity `r(m) = m / (\sqrt{(m + 2)/2} - 1)`. -/
def rLower (m : ℕ) : ℝ :=
  (m : ℝ) / (Real.sqrt (((m : ℝ) + 2) / 2) - 1)

/-- Definitional formula for `rLower`. -/
theorem rLower_def (m : ℕ) :
    rLower m = (m : ℝ) / (Real.sqrt (((m : ℝ) + 2) / 2) - 1) :=
  rfl

/-- For `0 < m`, `rLower m = 2 * \sqrt{(m + 2)/2} + 2`. -/
theorem rLower_eq {m : ℕ} (hm : 0 < m) :
    rLower m = 2 * Real.sqrt (((m : ℝ) + 2) / 2) + 2 := by
  set t : ℝ := Real.sqrt (((m : ℝ) + 2) / 2)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have harg : 0 ≤ ((m : ℝ) + 2) / 2 := by positivity
  have ht_sq : t ^ 2 = ((m : ℝ) + 2) / 2 := Real.sq_sqrt harg
  have ht_gt : 1 < t := by
    have : (1 : ℝ) < t ^ 2 := by linarith
    nlinarith [Real.sqrt_nonneg (((m : ℝ) + 2) / 2)]
  have hne : t - 1 ≠ 0 := sub_ne_zero.mpr ht_gt.ne'
  have hm_eq : (m : ℝ) = 2 * (t - 1) * (t + 1) := by linarith
  rw [rLower_def]
  change (m : ℝ) / (t - 1) = 2 * t + 2
  rw [hm_eq, div_eq_iff hne]
  ring

/-- Determinant bound showing the spectral radius of `doublePrimeQuotient` exceeds `2n-s-4+r`. -/
theorem det_rLower_sub_doublePrimeQuotient_lt_zero {n s q : ℕ}
    (hs : 1 ≤ s) (hq : s + 2 ≤ q) (hn : s + q + 4 ≤ n) :
    ((2 * (n : ℝ) - s - 4 + rLower (n - s - q)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      doublePrimeQuotient n s q).det < 0 := by
  set m : ℕ := n - s - q
  have hm4 : 4 ≤ m := by omega
  have hm0 : 0 < m := by omega
  have hnsqm : (n : ℝ) = (s : ℝ) + q + m := by
    have hnat : n = s + q + m := by omega
    exact_mod_cast hnat
  set t : ℝ := Real.sqrt (((m : ℝ) + 2) / 2)
  have harg : 0 ≤ ((m : ℝ) + 2) / 2 := by positivity
  have ht_sq : t ^ 2 = ((m : ℝ) + 2) / 2 := Real.sq_sqrt harg
  have hm_sq : (m : ℝ) = 2 * t ^ 2 - 2 := by linarith
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  have ht2_ge : 3 ≤ t ^ 2 := by linarith
  have ht_pos : 0 < t := by
    have : 0 < ((m : ℝ) + 2) / 2 := by linarith
    exact Real.sqrt_pos.mpr this
  have hr : rLower m = 2 * t + 2 := rLower_eq hm0
  let b : ℝ := (q : ℝ) - s - 2
  let c : ℝ := (s : ℝ) - 1
  have hb : 0 ≤ b := by
    have hqR : (s : ℝ) + 2 ≤ q := by exact_mod_cast hq
    linarith
  have hc : 0 ≤ c := by
    have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  let Q : ℝ := b + c + 2
  let S : ℝ := c + 1
  let M : ℝ := 2 * t ^ 2 - 1
  let D : ℝ := 2 * t ^ 2 + 2 * t + b
  have hdet :
      ((2 * (n : ℝ) - s - 4 + rLower m) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
          doublePrimeQuotient n s q).det =
        4 * D * (t * (t + 1) - (M + t) * Q) - 2 * S * ((t + 1) * M + (M + t) * Q) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      doublePrimeQuotient_apply]
    norm_num [Fin.isValue]
    rw [hr, hnsqm, hm_sq]
    dsimp [Q, S, M, D, b, c]
    ring
  rw [hdet]
  have hD : 0 < D := by dsimp [D]; nlinarith
  have hM : 0 < M := by dsimp [M]; linarith
  have hMt : 0 < M + t := by linarith
  have hS : 1 ≤ S := by dsimp [S]; linarith
  have hQ : 2 ≤ Q := by dsimp [Q]; linarith
  have hfactor : t * (t + 1) - (M + t) * Q < 0 := by
    have heq :
        t * (t + 1) - (M + t) * Q =
          (-3 * t ^ 2 - t + 2) - (2 * t ^ 2 + t - 1) * (b + c) := by
      dsimp [M, Q]
      ring
    rw [heq]
    have h1 : -3 * t ^ 2 - t + 2 < 0 := by nlinarith
    have h2 : 0 ≤ (2 * t ^ 2 + t - 1) * (b + c) := by nlinarith
    linarith
  have hterm1 : 4 * D * (t * (t + 1) - (M + t) * Q) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hfactor
  have hterm2 : 0 < 2 * S * ((t + 1) * M + (M + t) * Q) := by
    have hinner : 0 < (t + 1) * M + (M + t) * Q :=
      add_pos (mul_pos (by linarith) hM) (mul_pos hMt (by linarith))
    exact mul_pos (by linarith) hinner
  linarith

/-! ### Quartic Polynomials and Kappa Threshold -/

/-- The amended quartic quotient characteristic polynomial `h(x)` of `Γ_{s,s-1}`. -/
def hGammaPoly (n s : ℕ) : ℝ[X] :=
  X ^ 4 + C (14 - 18 * (n : ℝ)) * X ^ 3 +
    C (119 * (n : ℝ) ^ 2 - 12 * n * s - 190 * n + 12 * s ^ 2 - 12 * s + 72) * X ^ 2 +
    C (-342 * (n : ℝ) ^ 3 + 84 * n ^ 2 * s + 844 * n ^ 2 - 84 * n * s ^ 2 - 12 * n * s -
      656 * n + 96 * s ^ 2 - 96 * s + 160) * X +
    C (360 * (n : ℝ) ^ 4 - 144 * n ^ 3 * s - 1224 * n ^ 3 + 144 * n ^ 2 * s ^ 2 +
      192 * n ^ 2 * s + 1472 * n ^ 2 - 336 * n * s ^ 2 + 144 * n * s - 736 * n +
      192 * s ^ 2 - 192 * s + 128)

/-- Definitional expansion of `hGammaPoly`. -/
theorem hGammaPoly_def (n s : ℕ) :
    hGammaPoly n s =
      X ^ 4 + C (14 - 18 * (n : ℝ)) * X ^ 3 +
        C (119 * (n : ℝ) ^ 2 - 12 * n * s - 190 * n + 12 * s ^ 2 - 12 * s + 72) * X ^ 2 +
        C (-342 * (n : ℝ) ^ 3 + 84 * n ^ 2 * s + 844 * n ^ 2 - 84 * n * s ^ 2 - 12 * n * s -
          656 * n + 96 * s ^ 2 - 96 * s + 160) * X +
        C (360 * (n : ℝ) ^ 4 - 144 * n ^ 3 * s - 1224 * n ^ 3 + 144 * n ^ 2 * s ^ 2 +
          192 * n ^ 2 * s + 1472 * n ^ 2 - 336 * n * s ^ 2 + 144 * n * s - 736 * n +
          192 * s ^ 2 - 192 * s + 128) :=
  rfl

/-- Evaluation formula for `hGammaPoly`. -/
@[simp]
theorem eval_hGammaPoly (n s : ℕ) (x : ℝ) :
    (hGammaPoly n s).eval x =
      x ^ 4 + (14 - 18 * (n : ℝ)) * x ^ 3 +
        (119 * (n : ℝ) ^ 2 - 12 * n * s - 190 * n + 12 * s ^ 2 - 12 * s + 72) * x ^ 2 +
        (-342 * (n : ℝ) ^ 3 + 84 * n ^ 2 * s + 844 * n ^ 2 - 84 * n * s ^ 2 - 12 * n * s -
          656 * n + 96 * s ^ 2 - 96 * s + 160) * x +
        (360 * (n : ℝ) ^ 4 - 144 * n ^ 3 * s - 1224 * n ^ 3 + 144 * n ^ 2 * s ^ 2 +
          192 * n ^ 2 * s + 1472 * n ^ 2 - 336 * n * s ^ 2 + 144 * n * s - 736 * n +
          192 * s ^ 2 - 192 * s + 128) := by
  simp [hGammaPoly]

/-- Exact factorization of `hGammaPoly n s` into two linear factors and a quadratic factor. -/
theorem hGammaPoly_eq_factor (n s : ℕ) :
    hGammaPoly n s =
      (X - C (3 * (n : ℝ) - 4)) * (X - C (4 * (n : ℝ) - 4)) *
        (X ^ 2 - C (11 * (n : ℝ) - 6) * X +
          C (30 * (n : ℝ) ^ 2 - 32 * n + 8 - 12 * s * ((n : ℝ) + 1 - s))) := by
  apply Polynomial.funext
  intro x
  simp
  ring

/-- The amended extremal quartic polynomial `hGammaPoly n (n - 1)` for `Γ_{n-1,n-2}`. -/
def kappaPoly (n : ℕ) : ℝ[X] :=
  hGammaPoly n (n - 1)

/-- Definitional identity `kappaPoly n = hGammaPoly n (n - 1)`. -/
theorem kappaPoly_def (n : ℕ) : kappaPoly n = hGammaPoly n (n - 1) :=
  rfl

/-- Expanded form of `kappaPoly n` for `1 ≤ n`. -/
theorem kappaPoly_eq {n : ℕ} (hn : 1 ≤ n) :
    kappaPoly n =
      X ^ 4 + C (14 - 18 * (n : ℝ)) * X ^ 3 +
        C (119 * (n : ℝ) ^ 2 - 214 * n + 96) * X ^ 2 -
        C (342 * (n : ℝ) ^ 3 - 1012 * n ^ 2 + 1016 * n - 352) * X +
        C (360 * (n : ℝ) ^ 4 - 1512 * n ^ 3 + 2432 * n ^ 2 - 1792 * n + 512) := by
  apply Polynomial.funext
  intro x
  simp only [kappaPoly, eval_hGammaPoly, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  rw [Nat.cast_sub hn, Nat.cast_one]
  ring

/-- Evaluation formula for `kappaPoly n` when `1 ≤ n`. -/
theorem eval_kappaPoly {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (kappaPoly n).eval x =
      x ^ 4 + (14 - 18 * (n : ℝ)) * x ^ 3 + (119 * (n : ℝ) ^ 2 - 214 * n + 96) * x ^ 2 -
        (342 * (n : ℝ) ^ 3 - 1012 * n ^ 2 + 1016 * n - 352) * x +
        (360 * (n : ℝ) ^ 4 - 1512 * n ^ 3 + 2432 * n ^ 2 - 1792 * n + 512) := by
  rw [kappaPoly_eq hn]
  simp

/-- The largest real root `κ(n)` of `kappaPoly n`. -/
def kappa (n : ℕ) : ℝ :=
  sSup {x : ℝ | (kappaPoly n).IsRoot x}

/-- Definitional formula for `kappa n`. -/
theorem kappa_def (n : ℕ) : kappa n = sSup {x : ℝ | (kappaPoly n).IsRoot x} :=
  rfl

/-- Greatest real root of `hGammaPoly n s` for `3 ≤ n` and `1 ≤ s ≤ n`. -/
theorem isGreatest_hGammaPoly {n s : ℕ} (hn : 3 ≤ n) (hs1 : 1 ≤ s) (hs2 : s ≤ n) :
    IsGreatest {x : ℝ | (hGammaPoly n s).IsRoot x}
      ((11 * (n : ℝ) - 6 +
        Real.sqrt (((n : ℝ) - 2) ^ 2 + 48 * s * ((n : ℝ) + 1 - s))) / 2) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1R : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hs2R : (s : ℝ) ≤ n := by exact_mod_cast hs2
  have hprod : 0 ≤ (s : ℝ) * ((n : ℝ) + 1 - s) :=
    mul_nonneg (by linarith) (by linarith)
  set Δ : ℝ := ((n : ℝ) - 2) ^ 2 + 48 * s * ((n : ℝ) + 1 - s)
  have hΔ : 0 ≤ Δ := by
    dsimp [Δ]
    nlinarith [sq_nonneg ((n : ℝ) - 2)]
  set t : ℝ := Real.sqrt Δ
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg Δ
  have ht_sq : t ^ 2 = Δ := Real.sq_sqrt hΔ
  set r₁ : ℝ := (11 * (n : ℝ) - 6 - t) / 2
  set r₂ : ℝ := (11 * (n : ℝ) - 6 + t) / 2
  have hfac :
      hGammaPoly n s =
        (X - C (3 * (n : ℝ) - 4)) * (X - C (4 * (n : ℝ) - 4)) *
          (X - C r₁) * (X - C r₂) := by
    apply Polynomial.funext
    intro x
    rw [hGammaPoly_eq_factor]
    simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C]
    dsimp [r₁, r₂]
    have hD : t ^ 2 = ((n : ℝ) - 2) ^ 2 + 48 * s * ((n : ℝ) + 1 - s) := ht_sq
    linear_combination (1 / 4 : ℝ) * (x - (3 * (n : ℝ) - 4)) * (x - (4 * (n : ℝ) - 4)) * hD
  refine ⟨?_, fun x hx => ?_⟩
  · change (hGammaPoly n s).eval r₂ = 0
    rw [hfac]
    simp
  · change (hGammaPoly n s).eval x = 0 at hx
    rw [hfac] at hx
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero] at hx
    rcases hx with ((h1 | h2) | h3) | h4 <;> dsimp [r₁, r₂] at * <;> linarith

/-- For `3 ≤ n`, `kappa n` is the greatest real root of `kappaPoly n`. -/
theorem isGreatest_kappa {n : ℕ} (hn : 3 ≤ n) :
    IsGreatest {x : ℝ | (kappaPoly n).IsRoot x} (kappa n) := by
  have h1 : 1 ≤ n - 1 := by omega
  have h2 : n - 1 ≤ n := Nat.sub_le n 1
  have hgreat := isGreatest_hGammaPoly hn h1 h2
  change IsGreatest {x : ℝ | (kappaPoly n).IsRoot x} _ at hgreat
  rwa [← hgreat.csSup_eq] at hgreat

/-- Closed-form expression for `kappa n` when `3 ≤ n`. -/
theorem kappa_eq_closed_form {n : ℕ} (hn : 3 ≤ n) :
    kappa n = (11 * (n : ℝ) - 6 + Real.sqrt ((n : ℝ) ^ 2 + 92 * n - 92)) / 2 := by
  have h1 : 1 ≤ n - 1 := by omega
  have h2 : n - 1 ≤ n := Nat.sub_le n 1
  have hgreat := isGreatest_hGammaPoly hn h1 h2
  change IsGreatest {x : ℝ | (kappaPoly n).IsRoot x} _ at hgreat
  rw [kappa_def, hgreat.csSup_eq]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]
  have harg :
      ((n : ℝ) - 2) ^ 2 + 48 * ((n : ℝ) - 1) * ((n : ℝ) + 1 - ((n : ℝ) - 1)) =
        (n : ℝ) ^ 2 + 92 * n - 92 := by
    ring
  rw [harg]

/-- For `3 ≤ n` and `2 ≤ s ≤ n - 1`, `kappa n` is at most the largest root of `hGammaPoly n s`. -/
theorem kappa_le_root_hGammaPoly {n s : ℕ} (hn : 3 ≤ n) (hs1 : 2 ≤ s) (hs2 : s ≤ n - 1) :
    kappa n ≤ sSup {x : ℝ | (hGammaPoly n s).IsRoot x} := by
  have hgreat := isGreatest_hGammaPoly hn (by omega) (le_trans hs2 (Nat.sub_le n 1))
  rw [kappa_eq_closed_form hn, hgreat.csSup_eq]
  have hs1R : (2 : ℝ) ≤ s := by exact_mod_cast hs1
  have hs2R : (s : ℝ) ≤ (n : ℝ) - 1 := by
    have : s + 1 ≤ n := by omega
    have hR : (s : ℝ) + 1 ≤ n := by exact_mod_cast this
    linarith
  have hineq :
      (n : ℝ) ^ 2 + 92 * n - 92 ≤
        ((n : ℝ) - 2) ^ 2 + 48 * s * ((n : ℝ) + 1 - s) := by
    have hdiff :
        ((n : ℝ) - 2) ^ 2 + 48 * s * ((n : ℝ) + 1 - s) - ((n : ℝ) ^ 2 + 92 * n - 92) =
          48 * ((s : ℝ) - 2) * ((n : ℝ) - 1 - s) := by
      ring
    have hnn : 0 ≤ 48 * ((s : ℝ) - 2) * ((n : ℝ) - 1 - s) := by
      exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    linarith
  have hsqrt :
      Real.sqrt ((n : ℝ) ^ 2 + 92 * n - 92) ≤
        Real.sqrt (((n : ℝ) - 2) ^ 2 + 48 * s * ((n : ℝ) + 1 - s)) :=
    Real.sqrt_le_sqrt hineq
  linarith

/-- The unamended quartic polynomial from the source preprint. -/
def kappaPaperPoly (n : ℕ) : ℝ[X] :=
  X ^ 4 + C (12 - 18 * (n : ℝ)) * X ^ 3 + C (119 * (n : ℝ) ^ 2 - 190 * n + 76) * X ^ 2 -
    C (342 * (n : ℝ) ^ 3 - 915 * n ^ 2 + 826 * n - 252) * X +
    C (360 * (n : ℝ) ^ 4 - 1383 * n ^ 3 + 2026 * n ^ 2 - 1362 * n + 364)

/-- Definitional expansion of `kappaPaperPoly`. -/
theorem kappaPaperPoly_def (n : ℕ) :
    kappaPaperPoly n =
      X ^ 4 + C (12 - 18 * (n : ℝ)) * X ^ 3 + C (119 * (n : ℝ) ^ 2 - 190 * n + 76) * X ^ 2 -
        C (342 * (n : ℝ) ^ 3 - 915 * n ^ 2 + 826 * n - 252) * X +
        C (360 * (n : ℝ) ^ 4 - 1383 * n ^ 3 + 2026 * n ^ 2 - 1362 * n + 364) :=
  rfl

/-- Evaluation formula for `kappaPaperPoly`. -/
@[simp]
theorem eval_kappaPaperPoly (n : ℕ) (x : ℝ) :
    (kappaPaperPoly n).eval x =
      x ^ 4 + (12 - 18 * (n : ℝ)) * x ^ 3 + (119 * (n : ℝ) ^ 2 - 190 * n + 76) * x ^ 2 -
        (342 * (n : ℝ) ^ 3 - 915 * n ^ 2 + 826 * n - 252) * x +
        (360 * (n : ℝ) ^ 4 - 1383 * n ^ 3 + 2026 * n ^ 2 - 1362 * n + 364) := by
  simp [kappaPaperPoly]

/-- Largest real root of the unamended quartic polynomial `kappaPaperPoly n`. -/
def kappaPaper (n : ℕ) : ℝ :=
  sSup {x : ℝ | (kappaPaperPoly n).IsRoot x}

/-- Definitional formula for `kappaPaper n`. -/
theorem kappaPaper_def (n : ℕ) : kappaPaper n = sSup {x : ℝ | (kappaPaperPoly n).IsRoot x} :=
  rfl

/-- At `n = 3`, the unamended threshold `kappaPaper 3` strictly exceeds `21`. -/
theorem twentyOne_lt_kappaPaper_three : 21 < kappaPaper 3 := by
  have heval21 : (kappaPaperPoly 3).eval 21 < 0 := by
    rw [eval_kappaPaperPoly]
    norm_num
  have heval42 : 0 < (kappaPaperPoly 3).eval 42 := by
    rw [eval_kappaPaperPoly]
    norm_num
  exact (lt_sSup_roots_of_neg_of_pos (by norm_num) heval21 heval42).1

/-- At `n = 3`, the amended threshold `kappa 3` is strictly less than `21`. -/
theorem kappa_three_lt_twentyOne : kappa 3 < 21 := by
  rw [kappa_eq_closed_form (by omega)]
  have hsqrt : Real.sqrt 193 < 15 := by
    calc
      Real.sqrt 193 < Real.sqrt (15 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 15 := Real.sqrt_sq (by norm_num)
  norm_num
  linarith

end Papers.arxiv_2104_01288
