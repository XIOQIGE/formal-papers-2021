/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoxu Cen, Jason Li, Danupon Nanongkai,
   Debmalya Panigrahi, Thatchaphol Saranurak, "Minimum Cuts in Directed Graphs via $\sqrt{n}$
   Max-Flows", arXiv:2104.07898, https://arxiv.org/abs/2104.07898. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF
public import Papers.arxiv_2104_07898.Expander

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed Cut Sparsification with Expander Overlay (Section 3, Lemma `thm:sparsification`)

This module formalizes Lemma `thm:sparsification` (`main.tex:168-200`) of Cen, Li, Nanongkai,
Panigrahi, and Saranurak (`arXiv:2104.07898`), unconditionally under standard Lean axioms.

Given a weighted digraph `G` on `Fin n` with positive global mincut `λ`, an estimate
`λ̃ ∈ [λ, 2λ]`, and `ε ∈ (0, 1)`:
* If `λ̃ ≤ 2√n`, we set `p = 1` and `H = G`.
* If `λ̃ > 2√n`, we set `p = √n / λ̃ ∈ (0, 1]`, sample each directed edge weight independently
  from `Binomial(w(e), p)` (`binomialFinPMF`, `edgeSamplePMF`), and overlay `α · X` where
  `X = expanderGraph n` is the degree-`≤ 9` `expanderAlpha`-expander from `Expander.lean`.

## Main definitions

* `Papers.arxiv_2104_07898.binomialFinPMF`, `edgeSamplePMF`: independent binomial edge
  reweighting distribution over finite sample space `EdgeSample w`.
* `Papers.arxiv_2104_07898.sparsifyParam`, `sparsifyR`, `sparsifyAlpha`, `sparsifyTheta`:
  explicit sparsification parameters (`main.tex:180-181`).
* `Papers.arxiv_2104_07898.sparsifyGraph`, `sparsifyPMF`: the randomized sparsifier `H`.

## Main results

* `Papers.arxiv_2104_07898.two_mul_div_two_add_le_log_one_add`: elementary Padé bound
  `2y / (2 + y) ≤ log (1 + y)` for `y ≥ 0` (also reused in Section 4).
* `Papers.arxiv_2104_07898.chernoff_sum_binomial_two_sided`: multiplicative two-sided Chernoff
  bound `Pr[|X - μ| > δ μ] ≤ 2 exp(-δ^2 μ / 3)` for sums of independent binomials.
* `Papers.arxiv_2104_07898.lemma_sparsification`: Lemma `thm:sparsification`
  (`main.tex:168-200`) establishing both cut preservation for unbalanced cuts
  (`min(|S|, |V \ S|) ≤ θ √n / ln n`) and the global lower bound `δ_H(S) ≥ (1 - ε) p λ` with
  probability at least `1 - 4 exp(-ε^2 √n / 48)`, edge count `≤ 10 m`, and minimum positive edge
  weight `≥ 1`.
* `Papers.arxiv_2104_07898.sparsification_param_discrepancy_witness`: compiling witness for the
  statement/proof parameter note on `main.tex:171` (`p = min(√n / λ, 1)` vs `main.tex:181`
  `p = √n / λ̃`).
-/

public section

namespace Papers.arxiv_2104_07898

open Cslib.WeightedCut
open Cslib.Probability.PMF

section ElementaryLogBounds

/-- Elementary Padé lower bound: `2y / (2 + y) ≤ log (1 + y)` for all `y ≥ 0`. -/
theorem two_mul_div_two_add_le_log_one_add {y : ℝ} (hy : 0 ≤ y) :
    2 * y / (2 + y) ≤ Real.log (1 + y) := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - 2 * x / (2 + x)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g ((1 + x)⁻¹ - 4 / (2 + x) ^ 2) x := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    have h1 : 1 + x ≠ 0 := by linarith
    have h2 : 2 + x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 + x)⁻¹ x := by
      have h := ((hasDerivAt_id x).const_add 1).log h1
      simpa [div_eq_mul_inv] using h
    have hd2 : HasDerivAt (fun t : ℝ => 2 * t / (2 + t))
        ((2 * (2 + x) - 2 * x * 1) / (2 + x) ^ 2) x := by
      have hnum : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have hden : HasDerivAt (fun t : ℝ => 2 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add (2 : ℝ)
      exact hnum.div hden h2
    have hsimp : (2 * (2 + x) - 2 * x * 1) / (2 + x) ^ 2 = 4 / (2 + x) ^ 2 := by ring
    rw [hsimp] at hd2
    exact hd1.sub hd2
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hderiv x hx0).deriv]
      have h1 : 0 < 1 + x := by linarith
      have h2 : 0 < (2 + x) ^ 2 := by positivity
      rw [sub_nonneg, div_le_iff₀ h2, inv_mul_eq_div, le_div_iff₀ h1]
      nlinarith
  have h0 : g 0 ≤ g y := hmono le_rfl hy hy
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  dsimp only [g] at h0
  linarith

/-- Elementary upper bound: `log (1 + x) ≤ x (2 + x) / (2 (1 + x))` for all `x ≥ 0`. -/
theorem log_one_add_le_quad {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x * (2 + x) / (2 * (1 + x)) := by
  let g : ℝ → ℝ := fun t => t * (2 + t) / (2 * (1 + t)) - Real.log (1 + t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (t ^ 2 / (2 * (1 + t) ^ 2)) t := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := ht
    have h1 : 1 + t ≠ 0 := by linarith
    have h2 : 2 * (1 + t) ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun s : ℝ => s * (2 + s) / (2 * (1 + s)))
        (((1 * (2 + t) + t * 1) * (2 * (1 + t)) - t * (2 + t) * 2) / (2 * (1 + t)) ^ 2) t := by
      have hnum : HasDerivAt (fun s : ℝ => s * (2 + s)) (1 * (2 + t) + t * 1) t :=
        (hasDerivAt_id t).mul ((hasDerivAt_id t).const_add 2)
      have hden : HasDerivAt (fun s : ℝ => 2 * (1 + s)) 2 t := by
        simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).const_mul (2 : ℝ)
      exact hnum.div hden h2
    have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + t)⁻¹) t := by
      have h := ((hasDerivAt_id t).const_add 1).log h1
      simpa [div_eq_mul_inv] using h
    have hsub := hd1.sub hd2
    have heq :
        ((1 * (2 + t) + t * 1) * (2 * (1 + t)) - t * (2 + t) * 2) / (2 * (1 + t)) ^ 2 -
          (1 + t)⁻¹ = t ^ 2 / (2 * (1 + t) ^ 2) := by
      field_simp
      ring
    rwa [heq] at hsub
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hderiv t ht0).deriv]
      positivity
  have h0 : g 0 ≤ g x := hmono le_rfl hx hx
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  dsimp only [g] at h0
  linarith

/-- Chernoff upper-tail exponent bound: `δ - (1 + δ) log (1 + δ) ≤ -δ^2 / 3` for `δ ∈ [0, 1]`. -/
theorem chernoff_upper_exponent_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    δ - (1 + δ) * Real.log (1 + δ) ≤ -(δ ^ 2 / 3) := by
  have hlog := two_mul_div_two_add_le_log_one_add h0
  have hmul : (1 + δ) * (2 * δ / (2 + δ)) ≤ (1 + δ) * Real.log (1 + δ) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  have h2 : 0 < 2 + δ := by linarith
  have hrat : δ ^ 2 / 3 ≤ (1 + δ) * (2 * δ / (2 + δ)) - δ := by
    rw [le_sub_iff_add_le]
    have hlhs : δ ^ 2 / 3 + δ = (δ ^ 2 + 3 * δ) / 3 := by ring
    have hrhs : (1 + δ) * (2 * δ / (2 + δ)) = (2 * δ + 2 * δ ^ 2) / (2 + δ) := by ring
    rw [hlhs, hrhs, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) h2]
    nlinarith
  linarith

/-- Chernoff lower-tail exponent bound: `-δ - (1 - δ) log (1 - δ) ≤ -δ^2 / 2` for `δ ∈ [0, 1)`. -/
theorem chernoff_lower_exponent_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    -δ - (1 - δ) * Real.log (1 - δ) ≤ -(δ ^ 2 / 2) := by
  let g : ℝ → ℝ := fun t => -t - (1 - t) * Real.log (1 - t) + t ^ 2 / 2
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (Real.log (1 - t) + t) t := by
    intro t ht
    have hpos : 0 < 1 - t := by linarith [ht.2]
    have hne : 1 - t ≠ 0 := ne_of_gt hpos
    have hd_sub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have h01 : (0 : ℝ) - 1 = -1 := by ring
      rwa [h01] at h
    have hd_log : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t :=
      hd_sub.log hne
    have hd_prod : HasDerivAt (fun s : ℝ => (1 - s) * Real.log (1 - s))
        ((-1) * Real.log (1 - t) + (1 - t) * (-1 / (1 - t))) t :=
      hd_sub.mul hd_log
    have hd_sq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have h := ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
      simpa [mul_comm] using h
    have hcomb := ((hasDerivAt_id t).neg.sub hd_prod).add hd_sq
    have heq : -1 - ((-1) * Real.log (1 - t) + (1 - t) * (-1 / (1 - t))) + t =
        Real.log (1 - t) + t := by
      field_simp
      ring
    rwa [heq] at hcomb
  have hanti : AntitoneOn g (Set.Ico 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Set.Ico (0 : ℝ) 1 := interior_subset ht
      rw [(hderiv t hmem).deriv]
      have hpos : 0 < 1 - t := by linarith [hmem.2]
      have hlog := Real.log_le_sub_one_of_pos hpos
      linarith
  have hle : g δ ≤ g 0 := hanti ⟨le_rfl, by norm_num⟩ ⟨h0, h1⟩ h0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hle
  dsimp only [g] at hle
  linarith

end ElementaryLogBounds

section BinomialProductChernoff

private theorem sum_choose_mul_pow_eq_one (N : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) = 1 := by
  have h := (add_pow p (1 - p) N).symm
  rw [add_sub_cancel, one_pow] at h
  calc
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)
        = ∑ k ∈ Finset.range (N + 1), p ^ k * (1 - p) ^ (N - k) * (N.choose k : ℝ) :=
      Finset.sum_congr rfl fun k _ => by ring
    _ = 1 := h

/-- Binomial distribution `Binomial(N, p)` supported on `Fin (N + 1)`. -/
noncomputable def binomialFinPMF (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Fin (N + 1)) :=
  PMF.ofFintype
    (fun k => ENNReal.ofReal ((N.choose k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (N - k.1)))
    (by
      have hnn : ∀ k : Fin (N + 1),
          0 ≤ (N.choose k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (N - k.1) := fun k => by
        have h1 : 0 ≤ 1 - p := by linarith
        positivity
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hnn k)]
      have hsum : (∑ k : Fin (N + 1),
          (N.choose k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (N - k.1)) = 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k))]
        exact sum_choose_mul_pow_eq_one N p
      rw [hsum, ENNReal.ofReal_one])

theorem binomialFinPMF_apply_toReal (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (k : Fin (N + 1)) :
    (binomialFinPMF N p hp0 hp1 k).toReal =
      (N.choose k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (N - k.1) := by
  have h1 : 0 ≤ 1 - p := by linarith
  have hnn : 0 ≤ (N.choose k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (N - k.1) := by positivity
  simp [binomialFinPMF, ENNReal.toReal_ofReal hnn]

theorem binomialFinPMF_mgf (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    ∑ k : Fin (N + 1), (binomialFinPMF N p hp0 hp1 k).toReal * Real.exp (t * (k.1 : ℝ)) =
      (p * Real.exp t + (1 - p)) ^ N := by
  simp_rw [binomialFinPMF_apply_toReal]
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * Real.exp (t * (k : ℝ)))]
  rw [add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  ring_nf

/-- Finite sample space of independent binomial edge weights `wHat(u, v) ≤ w(u, v)`. -/
abbrev EdgeSample {V : Type*} (w : V → V → ℕ) : Type _ :=
  ∀ e : V × V, Fin (w e.1 e.2 + 1)

/-- Independent binomial edge-sampling distribution over `EdgeSample w`. (`main.tex:183`) -/
noncomputable def edgeSamplePMF {V : Type*} [Fintype V] (w : V → V → ℕ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (EdgeSample w) :=
  Cslib.Probability.PMF.pi (fun e : V × V => binomialFinPMF (w e.1 e.2) p hp0 hp1)

/-- Moment generating function of the sampled weight sum over any subset of arcs `A`. -/
private theorem edgeSamplePMF_mgf {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Finset (V × V)) (t : ℝ) :
    ∑ ω : EdgeSample w,
        (edgeSamplePMF w p hp0 hp1 ω).toReal *
          Real.exp (t * ∑ e ∈ A, ((ω e).1 : ℝ)) =
      (p * Real.exp t + (1 - p)) ^ (∑ e ∈ A, w e.1 e.2) := by
  have hterm : ∀ ω : EdgeSample w,
      (edgeSamplePMF w p hp0 hp1 ω).toReal * Real.exp (t * ∑ e ∈ A, ((ω e).1 : ℝ)) =
        ∏ e : V × V, ((binomialFinPMF (w e.1 e.2) p hp0 hp1 (ω e)).toReal *
          if e ∈ A then Real.exp (t * ((ω e).1 : ℝ)) else 1) := by
    intro ω
    rw [edgeSamplePMF, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext e
    simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun e k =>
    (binomialFinPMF (w e.1 e.2) p hp0 hp1 k).toReal *
      if e ∈ A then Real.exp (t * (k.1 : ℝ)) else 1)]
  have hfactor : ∀ e : V × V,
      (∑ k : Fin (w e.1 e.2 + 1),
        (binomialFinPMF (w e.1 e.2) p hp0 hp1 k).toReal *
          if e ∈ A then Real.exp (t * (k.1 : ℝ)) else 1) =
        if e ∈ A then (p * Real.exp t + (1 - p)) ^ (w e.1 e.2) else 1 := by
    intro e
    by_cases he : e ∈ A
    · simp only [he, ite_true]
      exact binomialFinPMF_mgf (w e.1 e.2) p hp0 hp1 t
    · simp only [he, ite_false, mul_one]
      simp_rw [binomialFinPMF_apply_toReal]
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        ((w e.1 e.2).choose k : ℝ) * p ^ k * (1 - p) ^ (w e.1 e.2 - k))]
      exact sum_choose_mul_pow_eq_one (w e.1 e.2) p
  simp_rw [hfactor]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pow_eq_pow_sum]

/-- Two-sided multiplicative Chernoff bound for a sum of independent binomial edge weights:
`Pr[X < (1 - δ) μ ∨ (1 + δ) μ < X] ≤ 2 exp(-δ^2 μ / 3)` for `δ ∈ (0, 1)`. (`main.tex:184`) -/
theorem chernoff_sum_binomial_two_sided {V : Type*} [Fintype V]
    (w : V → V → ℕ) {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Finset (V × V)) :
    let μ : ℝ := p * ((∑ e ∈ A, w e.1 e.2 : ℕ) : ℝ)
    ((edgeSamplePMF w p hp0 hp1).toOuterMeasure
      {ω | (∑ e ∈ A, ((ω e).1 : ℝ)) < (1 - δ) * μ ∨
           (1 + δ) * μ < (∑ e ∈ A, ((ω e).1 : ℝ))}).toReal ≤
      2 * Real.exp (-(δ ^ 2 * μ / 3)) := by
  classical
  set N : ℕ := ∑ e ∈ A, w e.1 e.2
  set μ : ℝ := p * (N : ℝ)
  have hμ_nn : 0 ≤ μ := by positivity
  let X : EdgeSample w → ℝ := fun ω => ∑ e ∈ A, ((ω e).1 : ℝ)
  set P := edgeSamplePMF w p hp0 hp1
  -- Upper tail: `Pr[X ≥ (1 + δ) μ] ≤ exp(-δ^2 μ / 3)`
  have hupper : (P.toOuterMeasure {ω | (1 + δ) * μ < X ω}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / 3)) := by
    set t : ℝ := Real.log (1 + δ)
    have ht_pos : 0 < t := Real.log_pos (by linarith)
    have hmarkov : Real.exp (t * ((1 + δ) * μ)) *
        (P.toOuterMeasure {ω | (1 + δ) * μ < X ω}).toReal ≤
        ∑ ω : EdgeSample w, (P ω).toReal * Real.exp (t * X ω) := by
      rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases hω : (1 + δ) * μ < X ω
      · simp only [Set.mem_ofPred_eq, hω, ite_true]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le ht_pos.le))
          ENNReal.toReal_nonneg
      · simp only [Set.mem_ofPred_eq, hω, ite_false, mul_zero]
        positivity
    have hmgf : ∑ ω : EdgeSample w, (P ω).toReal * Real.exp (t * X ω) ≤
        Real.exp (δ * μ) := by
      rw [edgeSamplePMF_mgf w p hp0 hp1 A t]
      have hexpt : Real.exp t = 1 + δ := Real.exp_log (by linarith)
      rw [hexpt]
      have hbase : p * (1 + δ) + (1 - p) ≤ Real.exp (p * δ) := by
        have h := Real.add_one_le_exp (p * δ)
        linarith
      have hbase_nn : 0 ≤ p * (1 + δ) + (1 - p) := by nlinarith
      calc
        (p * (1 + δ) + (1 - p)) ^ N ≤ (Real.exp (p * δ)) ^ N :=
          pow_le_pow_left₀ hbase_nn hbase N
        _ = Real.exp ((N : ℝ) * (p * δ)) := (Real.exp_nat_mul (p * δ) N).symm
        _ = Real.exp (δ * μ) := by congr 1; dsimp only [μ]; ring
    have hcomb : (P.toOuterMeasure {ω | (1 + δ) * μ < X ω}).toReal ≤
        Real.exp ((δ - (1 + δ) * t) * μ) := by
      have hle := hmarkov.trans hmgf
      have hpos : 0 < Real.exp (t * ((1 + δ) * μ)) := Real.exp_pos _
      rw [← le_div_iff₀' hpos, ← Real.exp_sub] at hle
      exact hle.trans_eq (by congr 1; ring)
    exact hcomb.trans (Real.exp_le_exp.mpr (by
      have hexp := chernoff_upper_exponent_le hδ0.le hδ1.le
      nlinarith))
  -- Lower tail: `Pr[X < (1 - δ) μ] ≤ exp(-δ^2 μ / 3)`
  have hlower : (P.toOuterMeasure {ω | X ω < (1 - δ) * μ}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / 3)) := by
    set t : ℝ := Real.log (1 - δ)
    have ht_neg : t < 0 := Real.log_neg (by linarith) (by linarith)
    have hmarkov : Real.exp (t * ((1 - δ) * μ)) *
        (P.toOuterMeasure {ω | X ω < (1 - δ) * μ}).toReal ≤
        ∑ ω : EdgeSample w, (P ω).toReal * Real.exp (t * X ω) := by
      rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases hω : X ω < (1 - δ) * μ
      · simp only [Set.mem_ofPred_eq, hω, ite_true]
        rw [mul_comm]
        have hmul : t * ((1 - δ) * μ) ≤ t * X ω :=
          mul_le_mul_of_nonpos_left hω.le ht_neg.le
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) ENNReal.toReal_nonneg
      · simp only [Set.mem_ofPred_eq, hω, ite_false, mul_zero]
        positivity
    have hmgf : ∑ ω : EdgeSample w, (P ω).toReal * Real.exp (t * X ω) ≤
        Real.exp (-(δ * μ)) := by
      rw [edgeSamplePMF_mgf w p hp0 hp1 A t]
      have hexpt : Real.exp t = 1 - δ := Real.exp_log (by linarith)
      rw [hexpt]
      have hbase : p * (1 - δ) + (1 - p) ≤ Real.exp (-(p * δ)) := by
        have h := Real.add_one_le_exp (-(p * δ))
        linarith
      have hbase_nn : 0 ≤ p * (1 - δ) + (1 - p) := by nlinarith
      calc
        (p * (1 - δ) + (1 - p)) ^ N ≤ (Real.exp (-(p * δ))) ^ N :=
          pow_le_pow_left₀ hbase_nn hbase N
        _ = Real.exp ((N : ℝ) * (-(p * δ))) := (Real.exp_nat_mul (-(p * δ)) N).symm
        _ = Real.exp (-(δ * μ)) := by congr 1; dsimp only [μ]; ring
    have hcomb : (P.toOuterMeasure {ω | X ω < (1 - δ) * μ}).toReal ≤
        Real.exp ((-δ - (1 - δ) * t) * μ) := by
      have hle := hmarkov.trans hmgf
      have hpos : 0 < Real.exp (t * ((1 - δ) * μ)) := Real.exp_pos _
      rw [← le_div_iff₀' hpos, ← Real.exp_sub] at hle
      exact hle.trans_eq (by congr 1; ring)
    exact hcomb.trans (Real.exp_le_exp.mpr (by
      have hexp := chernoff_lower_exponent_le hδ0.le hδ1
      nlinarith))
  -- Union bound of lower and upper tails
  have hunion : (P.toOuterMeasure {ω | X ω < (1 - δ) * μ ∨ (1 + δ) * μ < X ω}).toReal ≤
      (P.toOuterMeasure {ω | X ω < (1 - δ) * μ}).toReal +
        (P.toOuterMeasure {ω | (1 + δ) * μ < X ω}).toReal := by
    have h1 : P.toOuterMeasure {ω | X ω < (1 - δ) * μ ∨ (1 + δ) * μ < X ω} ≤
        P.toOuterMeasure {ω | X ω < (1 - δ) * μ} +
          P.toOuterMeasure {ω | (1 + δ) * μ < X ω} := by
      change P.toOuterMeasure ({ω | X ω < (1 - δ) * μ} ∪ {ω | (1 + δ) * μ < X ω}) ≤ _
      exact MeasureTheory.measure_union_le _ _
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩) h1
    rwa [ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)] at h2
  linarith

end BinomialProductChernoff

section SmallCutCounting

/-- Sum of binomial coefficients `∑_{j=1}^k C(n, j) ≤ n^k` for `n ≥ 2` and `k ≥ 1`. -/
private theorem sum_choose_Icc_le_pow {n : ℕ} (hn : 2 ≤ n) :
    ∀ k : ℕ, 1 ≤ k → ∑ j ∈ Finset.Icc 1 k, n.choose j ≤ n ^ k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := sum_choose_Icc_le_pow hn (k + 1) (by omega)
    have hsplit : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 2 ∉ Finset.Icc 1 (k + 1) := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hch : 2 * n.choose (k + 2) ≤ n ^ (k + 2) := by
      have hle : n.choose (k + 2) * (k + 2).factorial ≤ n ^ (k + 2) := by
        rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow n (k + 2)
      have h2fac : 2 ≤ (k + 2).factorial := by
        have h1 : 2 = (2 : ℕ).factorial := by decide
        rw [h1]
        exact Nat.factorial_le (by omega)
      calc
        2 * n.choose (k + 2) = n.choose (k + 2) * 2 := Nat.mul_comm _ _
        _ ≤ n.choose (k + 2) * (k + 2).factorial := Nat.mul_le_mul_left _ h2fac
        _ ≤ n ^ (k + 2) := hle
    have h2pow : 2 * n ^ (k + 1) ≤ n ^ (k + 2) := by
      have hpow : n ^ (k + 2) = n * n ^ (k + 1) := by ring
      rw [hpow]
      exact Nat.mul_le_mul_right (n ^ (k + 1)) hn
    omega

/-- Number of non-trivial cuts `S` of `Fin n` with `min(|S|, |V \ S|) ≤ r` is at most
`2 * (n : ℝ) ^ r` for `n ≥ 2` and `r ≥ 0`. (`main.tex:185`) -/
theorem card_small_cuts_le {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r)
    [DecidablePred fun S : Finset (Fin n) =>
      IsNonTrivialCut S ∧ (min S.card (Finset.univ \ S).card : ℝ) ≤ r] :
    ((Finset.univ.filter fun S : Finset (Fin n) =>
        IsNonTrivialCut S ∧ (min S.card (Finset.univ \ S).card : ℝ) ≤ r).card : ℝ) ≤
      2 * Real.exp (r * Real.log n) := by
  set k : ℕ := ⌊r⌋₊
  have hk_le_r : (k : ℝ) ≤ r := Nat.floor_le hr
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  by_cases hk0 : k = 0
  · have hempty : (Finset.univ.filter fun S : Finset (Fin n) =>
        IsNonTrivialCut S ∧ (min S.card (Finset.univ \ S).card : ℝ) ≤ r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S _ ⟨hnt, hle⟩
      have h1 : 1 ≤ min S.card (Finset.univ \ S).card := by
        have hcard := (isNonTrivialCut_iff_card S).mp hnt
        have hcompl := (isNonTrivialCut_iff_card (Finset.univ \ S)).mp (isNonTrivialCut_compl hnt)
        omega
      have h1R : (1 : ℝ) ≤ min (S.card : ℝ) ((Finset.univ \ S).card : ℝ) := by
        rw [← Nat.cast_min]
        exact_mod_cast h1
      have hlt : r < 1 := by
        have h := Nat.lt_floor_add_one r
        rw [show ⌊r⌋₊ = 0 from hk0, Nat.cast_zero, zero_add] at h
        exact h
      linarith
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hk1 : 1 ≤ k := by omega
    set Small : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ k
    have hSmall_card : Small.card ≤ n ^ k := by
      have hbi : Small = (Finset.Icc 1 k).biUnion (fun j => Finset.powersetCard j Finset.univ) := by
        ext S
        simp only [Small, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ]
        exact ⟨fun ⟨h1, h2⟩ => ⟨S.card, ⟨h1, h2⟩, rfl⟩,
          fun ⟨j, ⟨h1, h2⟩, hj⟩ => ⟨hj ▸ h1, hj ▸ h2⟩⟩
      calc
        Small.card ≤ ∑ j ∈ Finset.Icc 1 k,
            (Finset.powersetCard j (Finset.univ : Finset (Fin n))).card := by
          rw [hbi]
          exact Finset.card_biUnion_le
        _ = ∑ j ∈ Finset.Icc 1 k, n.choose j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp
        _ ≤ n ^ k := sum_choose_Icc_le_pow hn k hk1
    have hsub : (Finset.univ.filter fun S : Finset (Fin n) =>
        IsNonTrivialCut S ∧ (min S.card (Finset.univ \ S).card : ℝ) ≤ r) ⊆
        Small ∪ Small.image (fun S => Finset.univ \ S) := by
      intro S hS
      obtain ⟨hnt, hle⟩ := (Finset.mem_filter.mp hS).2
      have hmin_nat : min S.card (Finset.univ \ S).card ≤ k := by
        rw [← Nat.cast_min] at hle
        exact Nat.le_floor hle
      have hposS : 1 ≤ S.card := by
        have := (isNonTrivialCut_iff_card S).mp hnt; omega
      have hposC : 1 ≤ (Finset.univ \ S).card := by
        have := (isNonTrivialCut_iff_card (Finset.univ \ S)).mp (isNonTrivialCut_compl hnt); omega
      by_cases hleSC : S.card ≤ (Finset.univ \ S).card
      · rw [min_eq_left hleSC] at hmin_nat
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hposS, hmin_nat⟩)
      · rw [min_eq_right (le_of_not_ge hleSC)] at hmin_nat
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨Finset.univ \ S, ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hposC, hmin_nat⟩
        · exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)
    have hcard_nat : (Finset.univ.filter fun S : Finset (Fin n) =>
        IsNonTrivialCut S ∧ (min S.card (Finset.univ \ S).card : ℝ) ≤ r).card ≤ 2 * n ^ k := by
      calc
        _ ≤ (Small ∪ Small.image (fun S => Finset.univ \ S)).card := Finset.card_le_card hsub
        _ ≤ Small.card + (Small.image (fun S => Finset.univ \ S)).card := Finset.card_union_le _ _
        _ ≤ Small.card + Small.card := add_le_add le_rfl Finset.card_image_le
        _ ≤ n ^ k + n ^ k := add_le_add hSmall_card hSmall_card
        _ = 2 * n ^ k := by ring
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hpow_le : ((n ^ k : ℕ) : ℝ) ≤ Real.exp (r * Real.log n) := by
      calc
        ((n ^ k : ℕ) : ℝ) = (n : ℝ) ^ k := Nat.cast_pow n k
        _ = (Real.exp (Real.log n)) ^ k := by rw [Real.exp_log hn_pos]
        _ = Real.exp ((k : ℝ) * Real.log n) := (Real.exp_nat_mul (Real.log n) k).symm
        _ ≤ Real.exp (r * Real.log n) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk_le_r hlog_nn)
    have hcardR : ((Finset.univ.filter fun S : Finset (Fin n) =>
        IsNonTrivialCut S ∧ (min S.card (Finset.univ \ S).card : ℝ) ≤ r).card : ℝ) ≤
        2 * ((n ^ k : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    linarith

end SmallCutCounting

section Sparsifier

/-- Sampling probability `p` used in the proof of Lemma `thm:sparsification`: `p = 1` when
`lamHat ≤ 2√n`, and `p = √n / lamHat` otherwise. (`main.tex:180-181`) -/
noncomputable def sparsifyParam (n : ℕ) (lamHat : ℝ) : ℝ :=
  if lamHat ≤ 2 * Real.sqrt n then 1 else Real.sqrt n / lamHat

/-- Positivity of `sparsifyParam n lamHat` for `n ≥ 1`. -/
theorem sparsifyParam_pos {n : ℕ} (hn : 1 ≤ n) (lamHat : ℝ) :
    0 < sparsifyParam n lamHat := by
  unfold sparsifyParam
  split_ifs with h
  · norm_num
  · have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hpos : 0 < lamHat := by linarith
    positivity

/-- Upper bound `sparsifyParam n lamHat ≤ 1`. -/
theorem sparsifyParam_le_one {n : ℕ} {lamHat : ℝ} :
    sparsifyParam n lamHat ≤ 1 := by
  unfold sparsifyParam
  split_ifs with h
  · exact le_rfl
  · have hsqrt : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
    have hpos : 0 < lamHat := by linarith
    rw [div_le_one hpos]
    linarith

/-- Concentration threshold `r = (ε/2)^2 / 12 · √n / ln n`. (`main.tex:181`) -/
noncomputable def sparsifyR (n : ℕ) (ε : ℝ) : ℝ :=
  (ε / 2) ^ 2 / 12 * Real.sqrt n / Real.log n

/-- Expander overlay weight `α = √n / (α₀ · r)`. (`main.tex:181`) -/
noncomputable def sparsifyAlpha (n : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt n / (expanderAlpha * sparsifyR n ε)

/-- Unbalanced-cut threshold constant `θ = (ε/2) · α₀ / 18 · ((ε/2)^2 / 12) > 0`.
(`main.tex:174, 181`) -/
noncomputable def sparsifyTheta (ε : ℝ) : ℝ :=
  (ε / 2) * expanderAlpha / 18 * ((ε / 2) ^ 2 / 12)

/-- Positivity of `sparsifyTheta ε` for `ε > 0`. -/
theorem sparsifyTheta_pos {ε : ℝ} (hε : 0 < ε) : 0 < sparsifyTheta ε := by
  unfold sparsifyTheta
  have hα := expanderAlpha_pos
  positivity

/-- Every overlay weight `sparsifyAlpha n ε` is at least `1` for `n ≥ 2` and `ε ∈ (0, 1)`. -/
theorem sparsifyAlpha_ge_one {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 ≤ sparsifyAlpha n ε := by
  have hn_gt_one : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn_gt_one
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h := two_mul_div_two_add_le_log_one_add (y := 1) (by norm_num)
    norm_num at h
    linarith
  have hlog_ge : (1 / 2 : ℝ) < Real.log n :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hα_pos : 0 < expanderAlpha := expanderAlpha_pos
  have hR_pos : 0 < sparsifyR n ε := by
    unfold sparsifyR
    positivity
  unfold sparsifyAlpha
  rw [one_le_div (mul_pos hα_pos hR_pos)]
  unfold sparsifyR
  have hα_le : expanderAlpha ≤ 1 / 800 := expanderAlpha_le
  have hε_sq : (ε / 2) ^ 2 < 1 / 4 := by nlinarith
  have hmul : expanderAlpha * ((ε / 2) ^ 2 / 12 * Real.sqrt n / Real.log n) ≤
      (1 / 800 : ℝ) * ((1 / 4) / 12 * Real.sqrt n / (1 / 2)) := by
    gcongr
  linarith

/-- Sparsified digraph `H` produced from edge sample `ω`: equal to `G` when `lamHat ≤ 2√n`, and
`wHat + α · X` otherwise. (`main.tex:180-188`) -/
noncomputable def sparsifyGraph {n : ℕ} (w : Fin n → Fin n → ℕ) (lamHat ε : ℝ)
    (ω : EdgeSample w) : Fin n → Fin n → ℝ :=
  if lamHat ≤ 2 * Real.sqrt n then
    fun u v => (w u v : ℝ)
  else
    fun u v =>
      ((ω (u, v)).1 : ℝ) + if (expanderGraph n).Adj u v then sparsifyAlpha n ε else 0

/-- Randomized cut sparsifier distribution `H` of Lemma `thm:sparsification`.
(`main.tex:168-200`) -/
noncomputable def sparsifyPMF {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin n → ℕ) (lamHat ε : ℝ) :
    PMF (Fin n → Fin n → ℝ) :=
  (edgeSamplePMF w (sparsifyParam n lamHat)
    (sparsifyParam_pos hn lamHat).le sparsifyParam_le_one).map
    (sparsifyGraph w lamHat ε)

/-- The support of `sparsifyPMF` is finite (image of the finite sample space `EdgeSample w`). -/
theorem sparsifyPMF_support_finite {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin n → ℕ) (lamHat ε : ℝ) :
    Set.Finite (sparsifyPMF hn w lamHat ε).support := by
  have hsub : (sparsifyPMF hn w lamHat ε).support ⊆ Set.range (sparsifyGraph w lamHat ε) := by
    intro H hH
    rw [sparsifyPMF, PMF.mem_support_map_iff] at hH
    obtain ⟨ω, _, rfl⟩ := hH
    exact ⟨ω, rfl⟩
  exact (Set.finite_range _).subset hsub

/-- Every realization `H = sparsifyGraph w lamHat ε ω` has nonnegative edge weights. -/
theorem sparsifyGraph_nonneg {n : ℕ} (hn : 2 ≤ n) (w : Fin n → Fin n → ℕ) (lamHat : ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (ω : EdgeSample w) (u v : Fin n) :
    0 ≤ sparsifyGraph w lamHat ε ω u v := by
  by_cases h : lamHat ≤ 2 * Real.sqrt n
  · simp only [sparsifyGraph, h, ite_true]
    exact Nat.cast_nonneg _
  · simp only [sparsifyGraph, h, ite_false]
    have hα := sparsifyAlpha_ge_one hn hε0 hε1
    split_ifs <;> positivity

/-- Every nonzero edge of `H = sparsifyGraph w lamHat ε ω` has weight at least `1`. -/
theorem one_le_sparsifyGraph_of_ne_zero {n : ℕ} (hn : 2 ≤ n) (w : Fin n → Fin n → ℕ) (lamHat : ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (ω : EdgeSample w) {u v : Fin n}
    (hne : sparsifyGraph w lamHat ε ω u v ≠ 0) :
    1 ≤ sparsifyGraph w lamHat ε ω u v := by
  by_cases h : lamHat ≤ 2 * Real.sqrt n
  · simp only [sparsifyGraph, h, ite_true] at hne ⊢
    have hpos : 0 < w u v := Nat.pos_of_ne_zero (by exact_mod_cast hne)
    exact_mod_cast hpos
  · simp only [sparsifyGraph, h, ite_false] at hne ⊢
    have hα := sparsifyAlpha_ge_one hn hε0 hε1
    by_cases hadj : (expanderGraph n).Adj u v
    · simp only [hadj, ite_true]
      linarith [Nat.cast_nonneg (α := ℝ) (ω (u, v)).1]
    · simp only [hadj, ite_false, add_zero] at hne ⊢
      have hpos : 0 < (ω (u, v)).1 := Nat.pos_of_ne_zero (by exact_mod_cast hne)
      exact_mod_cast hpos

/-- Edge count bound (`main.tex:199`): every realization `H` has at most `m + 9n` directed edges,
and hence at most `10m` edges whenever the global mincut `λ > 0`. -/
theorem edgeCount_sparsifyGraph_le {n : ℕ} (w : Fin n → Fin n → ℕ) (lamHat ε : ℝ)
    (ω : EdgeSample w) :
    edgeCount (sparsifyGraph w lamHat ε ω) ≤ edgeCount w + 9 * n := by
  classical
  rw [edgeCount_eq_card_filter, edgeCount_eq_card_filter]
  by_cases hcase : lamHat ≤ 2 * Real.sqrt n
  · have hEq : sparsifyGraph w lamHat ε ω = fun u v => (w u v : ℝ) := by
      simp [sparsifyGraph, hcase]
    rw [hEq]
    have hfilt : (Finset.univ.filter fun e : Fin n × Fin n => (w e.1 e.2 : ℝ) ≠ 0) =
        Finset.univ.filter fun e : Fin n × Fin n => w e.1 e.2 ≠ 0 := by
      ext e; simp
    rw [hfilt]
    omega
  · have hsub : (Finset.univ.filter fun e : Fin n × Fin n =>
          sparsifyGraph w lamHat ε ω e.1 e.2 ≠ 0) ⊆
        (Finset.univ.filter fun e : Fin n × Fin n => w e.1 e.2 ≠ 0) ∪
        (Finset.univ.filter fun e : Fin n × Fin n =>
          (if (expanderGraph n).Adj e.1 e.2 then (1 : ℝ) else 0) ≠ 0) := by
      intro e he
      have hne := (Finset.mem_filter.mp he).2
      simp only [sparsifyGraph, hcase, ite_false] at hne
      by_cases hadj : (expanderGraph n).Adj e.1 e.2
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hadj]⟩)
      · simp only [hadj, ite_false, add_zero] at hne
        have hpos : 0 < (ω e).1 := Nat.pos_of_ne_zero (by exact_mod_cast hne)
        have hlt : (ω e).1 < w e.1 e.2 + 1 := (ω e).2
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    calc
      (Finset.univ.filter fun e : Fin n × Fin n => sparsifyGraph w lamHat ε ω e.1 e.2 ≠ 0).card
          ≤ ((Finset.univ.filter fun e : Fin n × Fin n => w e.1 e.2 ≠ 0) ∪
             (Finset.univ.filter fun e : Fin n × Fin n =>
               (if (expanderGraph n).Adj e.1 e.2 then (1 : ℝ) else 0) ≠ 0)).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun e : Fin n × Fin n => w e.1 e.2 ≠ 0).card +
          (Finset.univ.filter fun e : Fin n × Fin n =>
            (if (expanderGraph n).Adj e.1 e.2 then (1 : ℝ) else 0) ≠ 0).card :=
        Finset.card_union_le _ _
      _ ≤ (Finset.univ.filter fun e : Fin n × Fin n => w e.1 e.2 ≠ 0).card + 9 * n := by
        have hX := expanderGraph_directedEdgeCount_le n
        rw [edgeCount_eq_card_filter] at hX
        omega

/-- **Good sparsifier event** (`main.tex:173-176`): both cut-preservation conditions of Lemma
`thm:sparsification` hold for `H` with parameter `p` and constant `θ = sparsifyTheta ε`. -/
def IsGoodSparsifier {n : ℕ} (w : Fin n → Fin n → ℕ) (p ε : ℝ)
    (H : Fin n → Fin n → ℝ) : Prop :=
  (∀ S : Finset (Fin n), IsNonTrivialCut S →
    (min S.card (Finset.univ \ S).card : ℝ) ≤ sparsifyTheta ε * Real.sqrt n / Real.log n →
      (1 - ε) * p * ((cutWeight w S : ℕ) : ℝ) ≤ cutWeight H S ∧
      cutWeight H S ≤ (1 + ε) * p * ((cutWeight w S : ℕ) : ℝ)) ∧
  (∀ S : Finset (Fin n), IsNonTrivialCut S →
    (1 - ε) * p * ((minCut w : ℕ) : ℝ) ≤ cutWeight H S)

/-- Cut-preservation guarantee of `IsGoodSparsifier` on unbalanced cuts. -/
theorem IsGoodSparsifier.small_cut {n : ℕ} {w : Fin n → Fin n → ℕ} {p ε : ℝ}
    {H : Fin n → Fin n → ℝ} (hH : IsGoodSparsifier w p ε H)
    {S : Finset (Fin n)} (hS : IsNonTrivialCut S)
    (hbal : (min S.card (Finset.univ \ S).card : ℝ) ≤
      sparsifyTheta ε * Real.sqrt n / Real.log n) :
    (1 - ε) * p * ((cutWeight w S : ℕ) : ℝ) ≤ cutWeight H S ∧
      cutWeight H S ≤ (1 + ε) * p * ((cutWeight w S : ℕ) : ℝ) :=
  hH.1 S hS hbal

/-- Global lower-bound guarantee of `IsGoodSparsifier` on every non-trivial cut. -/
theorem IsGoodSparsifier.lower_bound {n : ℕ} {w : Fin n → Fin n → ℕ} {p ε : ℝ}
    {H : Fin n → Fin n → ℝ} (hH : IsGoodSparsifier w p ε H)
    {S : Finset (Fin n)} (hS : IsNonTrivialCut S) :
    (1 - ε) * p * ((minCut w : ℕ) : ℝ) ≤ cutWeight H S :=
  hH.2 S hS

/-- **Lemma `thm:sparsification` (`main.tex:168-200`)**:
Given a digraph `w` on `Fin n` (`n ≥ 2`) with positive mincut `λ = minCut w`, an estimate
`lamHat ∈ [λ, 2λ]`, and `ε ∈ (0, 1)`, the randomized sparsifier `H ~ sparsifyPMF` with parameter
`p = sparsifyParam n lamHat` satisfies:
1. `p ∈ (0, 1]` and `p * λ ≤ 2 * √n` (and `p * λ ≤ √n` whenever `lamHat > 2√n`);
2. every realization `H` in the support has at most `10 * edgeCount w` edges and every positive
   edge weight is at least `1`;
3. `IsGoodSparsifier w p ε H` holds with probability at least `1 - 4 * exp(-ε^2 * √n / 48)`. -/
theorem lemma_sparsification {n : ℕ} (hn : 2 ≤ n) (w : Fin n → Fin n → ℕ)
    (hlam_pos : 0 < minCut w) {lamHat ε : ℝ}
    (hlamHat_lo : ((minCut w : ℕ) : ℝ) ≤ lamHat)
    (hlamHat_hi : lamHat ≤ 2 * ((minCut w : ℕ) : ℝ))
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let p := sparsifyParam n lamHat
    (0 < p ∧ p ≤ 1 ∧ p * ((minCut w : ℕ) : ℝ) ≤ 2 * Real.sqrt n) ∧
    (∀ H ∈ (sparsifyPMF (by omega : 1 ≤ n) w lamHat ε).support,
      edgeCount H ≤ 10 * edgeCount w ∧
      (∀ u v, 0 ≤ H u v) ∧
      (∀ u v, H u v ≠ 0 → 1 ≤ H u v)) ∧
    1 - 4 * Real.exp (-(ε ^ 2 * Real.sqrt n / 48)) ≤
      ((sparsifyPMF (by omega : 1 ≤ n) w lamHat ε).toOuterMeasure
        {H | IsGoodSparsifier w p ε H}).toReal := by
  classical
  have hlamR_pos : (0 : ℝ) < (minCut w : ℕ) := Nat.cast_pos.mpr hlam_pos
  have hn1 : 1 ≤ n := by omega
  set p : ℝ := sparsifyParam n lamHat
  have hp0 : 0 < p := sparsifyParam_pos hn1 lamHat
  have hp1 : p ≤ 1 := sparsifyParam_le_one
  have hp_lam_le : p * ((minCut w : ℕ) : ℝ) ≤ 2 * Real.sqrt n := by
    dsimp only [p, sparsifyParam]
    split_ifs with h
    · linarith only [h, hlamHat_lo]
    · have hlamHat_pos : 0 < lamHat := by linarith only [hlamR_pos, hlamHat_lo]
      rw [div_mul_eq_mul_div, div_le_iff₀ hlamHat_pos]
      have hsqrt_nn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
      nlinarith only [hlamHat_lo, hsqrt_nn]
  have hsupp : ∀ H ∈ (sparsifyPMF hn1 w lamHat ε).support,
      edgeCount H ≤ 10 * edgeCount w ∧ (∀ u v, 0 ≤ H u v) ∧
        (∀ u v, H u v ≠ 0 → 1 ≤ H u v) := by
    intro H hH
    rw [sparsifyPMF, PMF.mem_support_map_iff] at hH
    obtain ⟨ω, _, rfl⟩ := hH
    have hn_le_m : n ≤ edgeCount w := by
      simpa [Fintype.card_fin] using
        card_le_edgeCount_of_minCut_pos (V := Fin n) (by simpa) hlam_pos
    have hE := edgeCount_sparsifyGraph_le w lamHat ε ω
    refine ⟨by omega, sparsifyGraph_nonneg hn w lamHat hε0 hε1 ω,
      fun u v hne => one_le_sparsifyGraph_of_ne_zero hn w lamHat hε0 hε1 ω hne⟩
  refine ⟨⟨hp0, hp1, hp_lam_le⟩, hsupp, ?_⟩
  -- Split on whether `lamHat ≤ 2√n` (trivial deterministic case `H = G`, `p = 1`) or `lamHat > 2√n`
  by_cases hsmall : lamHat ≤ 2 * Real.sqrt n
  · have hp_eq : p = 1 := by simp [p, sparsifyParam, hsmall]
    have hgood_all : ∀ ω : EdgeSample w,
        IsGoodSparsifier w p ε (sparsifyGraph w lamHat ε ω) := by
      intro ω
      have hH_eq : sparsifyGraph w lamHat ε ω = fun u v => (w u v : ℝ) := by
        simp [sparsifyGraph, hsmall]
      have hcut_eq : ∀ S : Finset (Fin n),
          cutWeight (sparsifyGraph w lamHat ε ω) S = ((cutWeight w S : ℕ) : ℝ) := by
        intro S; rw [hH_eq]; simp [cutWeight]
      refine ⟨fun S _ _ => ?_, fun S hS => ?_⟩
      · rw [hcut_eq S, hp_eq, mul_one]
        have hnn : (0 : ℝ) ≤ (cutWeight w S : ℕ) := Nat.cast_nonneg _
        constructor <;> nlinarith only [hε0, hnn]
      · rw [hcut_eq S, hp_eq, mul_one]
        have hle : ((minCut w : ℕ) : ℝ) ≤ ((cutWeight w S : ℕ) : ℝ) := by
          exact_mod_cast minCut_le_cutWeight w hS
        nlinarith only [hε0, hlamR_pos, hle]
    have hprob1 : ((sparsifyPMF hn1 w lamHat ε).toOuterMeasure
        {H | IsGoodSparsifier w p ε H}).toReal = 1 := by
      rw [sparsifyPMF, PMF.toOuterMeasure_map_apply]
      have huniv : sparsifyGraph w lamHat ε ⁻¹' {H | IsGoodSparsifier w p ε H} = Set.univ :=
        Set.eq_univ_of_forall hgood_all
      rw [huniv]
      have hadd := toOuterMeasure_toReal_add_compl
        (edgeSamplePMF w (sparsifyParam n lamHat) (sparsifyParam_pos hn1 lamHat).le
          sparsifyParam_le_one) Set.univ
      rw [Set.compl_univ, MeasureTheory.measure_empty, ENNReal.toReal_zero, add_zero] at hadd
      exact hadd
    rw [hprob1]
    have : 0 ≤ 4 * Real.exp (-(ε ^ 2 * Real.sqrt n / 48)) := by positivity
    linarith only [this]
  · -- Main case `lamHat > 2√n`: `p = √n / lamHat`, `p * λ ∈ [√n / 2, √n]`
    have hlamHat_gt : 2 * Real.sqrt n < lamHat := lt_of_not_ge hsmall
    have hp_eq : p = Real.sqrt n / lamHat := by simp [p, sparsifyParam, hsmall]
    have hlamHat_pos : 0 < lamHat := by linarith only [hlamHat_gt, Real.sqrt_nonneg n]
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hp_lam_ge : Real.sqrt n / 2 ≤ p * ((minCut w : ℕ) : ℝ) := by
      rw [hp_eq, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hlamHat_pos]
      nlinarith only [hlamHat_hi, hsqrt_pos]
    have hp_lam_le_sqrt : p * ((minCut w : ℕ) : ℝ) ≤ Real.sqrt n := by
      rw [hp_eq, div_mul_eq_mul_div, div_le_iff₀ hlamHat_pos]
      nlinarith only [hlamHat_lo, hsqrt_pos]
    set ε' : ℝ := ε / 2
    have hε'0 : 0 < ε' := by dsimp [ε']; linarith only [hε0]
    have hε'1 : ε' < 1 := by dsimp [ε']; linarith only [hε1]
    set r : ℝ := sparsifyR n ε
    have hr_pos : 0 < r := by dsimp [r, sparsifyR]; positivity
    set α : ℝ := sparsifyAlpha n ε
    have hα_pos : 0 < α := by
      dsimp [α, sparsifyAlpha]
      have := expanderAlpha_pos
      positivity
    set θ : ℝ := sparsifyTheta ε
    set P := edgeSamplePMF w p hp0.le hp1
    let cutArcs : Finset (Fin n) → Finset (Fin n × Fin n) :=
      fun S => S ×ˢ (Finset.univ \ S)
    have hsum_w : ∀ S : Finset (Fin n), ∑ e ∈ cutArcs S, w e.1 e.2 = cutWeight w S := by
      intro S
      rw [cutWeight, Finset.sum_product]
    have hsum_hat : ∀ (ω : EdgeSample w) (S : Finset (Fin n)),
        cutWeight (sparsifyGraph w lamHat ε ω) S =
          (∑ e ∈ cutArcs S, ((ω e).1 : ℝ)) + α * (simpleGraphCut (expanderGraph n) S : ℝ) := by
      intro ω S
      have hH_eq : sparsifyGraph w lamHat ε ω =
          fun u v => ((ω (u, v)).1 : ℝ) +
            if (expanderGraph n).Adj u v then α else 0 := by
        simp [sparsifyGraph, hsmall, α]
      rw [hH_eq, cutWeight]
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_product]
      · rw [simpleGraphCut_eq_sum, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> simp
    -- Small cuts set and bad event
    set SmallCuts : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun S : Finset (Fin n) =>
        IsNonTrivialCut S ∧ (min S.card (Finset.univ \ S).card : ℝ) ≤ r
    let BadCut : Finset (Fin n) → Set (EdgeSample w) := fun S =>
      {ω | (∑ e ∈ cutArcs S, ((ω e).1 : ℝ)) < (1 - ε') * (p * ((cutWeight w S : ℕ) : ℝ)) ∨
           (1 + ε') * (p * ((cutWeight w S : ℕ) : ℝ)) < (∑ e ∈ cutArcs S, ((ω e).1 : ℝ))}
    let GoodEvent : Set (EdgeSample w) :=
      {ω | ∀ S ∈ SmallCuts, ω ∉ BadCut S}
    -- Deterministic implication: `GoodEvent` implies `IsGoodSparsifier`
    have hgood_imp : ∀ ω ∈ GoodEvent,
        IsGoodSparsifier w p ε (sparsifyGraph w lamHat ε ω) := by
      intro ω hω
      have hconc : ∀ S : Finset (Fin n), IsNonTrivialCut S →
          (min S.card (Finset.univ \ S).card : ℝ) ≤ r →
          (1 - ε') * p * ((cutWeight w S : ℕ) : ℝ) ≤ (∑ e ∈ cutArcs S, ((ω e).1 : ℝ)) ∧
          (∑ e ∈ cutArcs S, ((ω e).1 : ℝ)) ≤ (1 + ε') * p * ((cutWeight w S : ℕ) : ℝ) := by
        intro S hS hle
        have hmem : S ∈ SmallCuts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, hle⟩
        have hnotbad := hω S hmem
        simp only [BadCut, Set.mem_ofPred_eq, not_or, not_lt] at hnotbad
        constructor <;> linarith only [hnotbad.1, hnotbad.2]
      have htheta_eq : θ * Real.sqrt n / Real.log n = (ε' * expanderAlpha / 18) * r := by
        dsimp only [θ, sparsifyTheta, r, sparsifyR, ε']
        ring
      have htheta_le_r : θ * Real.sqrt n / Real.log n ≤ r := by
        rw [htheta_eq]
        have hcoef : ε' * expanderAlpha / 18 ≤ 1 := by
          have := expanderAlpha_le
          nlinarith only [hε'0, hε'1, this]
        nlinarith only [hcoef, hr_pos]
      refine ⟨fun S hS hbal => ?_, fun S hS => ?_⟩
      · have hle_r : (min S.card (Finset.univ \ S).card : ℝ) ≤ r := hbal.trans htheta_le_r
        obtain ⟨hlo, hhi⟩ := hconc S hS hle_r
        rw [hsum_hat ω S]
        have hX_nn : 0 ≤ α * (simpleGraphCut (expanderGraph n) S : ℝ) := by positivity
        have hX_le : (simpleGraphCut (expanderGraph n) S : ℝ) ≤
            9 * min (S.card : ℝ) ((Finset.univ \ S).card : ℝ) := by
          have hnat := simpleGraphCut_le_mul_min_card (expanderGraph n)
            (expanderGraph_degree_le n) S
          have hR : (simpleGraphCut (expanderGraph n) S : ℝ) ≤
              9 * ((min S.card (Finset.univ \ S).card : ℕ) : ℝ) := by exact_mod_cast hnat
          rwa [Nat.cast_min] at hR
        have hα_mul : α * (9 * (θ * Real.sqrt n / Real.log n)) = ε' * Real.sqrt n / 2 := by
          rw [htheta_eq]
          have hα_eq : α = Real.sqrt n / (expanderAlpha * r) := rfl
          rw [hα_eq]
          have hα0_ne : expanderAlpha ≠ 0 := ne_of_gt expanderAlpha_pos
          have hr_ne : r ≠ 0 := ne_of_gt hr_pos
          field_simp
          ring
        have hcut_ge_lam : ((minCut w : ℕ) : ℝ) ≤ ((cutWeight w S : ℕ) : ℝ) := by
          exact_mod_cast minCut_le_cutWeight w hS
        have hp_cut_ge : Real.sqrt n / 2 ≤ p * ((cutWeight w S : ℕ) : ℝ) :=
          hp_lam_ge.trans (mul_le_mul_of_nonneg_left hcut_ge_lam hp0.le)
        have hX_term : α * (simpleGraphCut (expanderGraph n) S : ℝ) ≤
            ε' * p * ((cutWeight w S : ℕ) : ℝ) := by
          calc
            α * (simpleGraphCut (expanderGraph n) S : ℝ)
                ≤ α * (9 * min (S.card : ℝ) ((Finset.univ \ S).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hX_le hα_pos.le
            _ ≤ α * (9 * (θ * Real.sqrt n / Real.log n)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hbal (by norm_num)) hα_pos.le
            _ = ε' * Real.sqrt n / 2 := hα_mul
            _ ≤ ε' * (p * ((cutWeight w S : ℕ) : ℝ)) := by
              have h1 := mul_le_mul_of_nonneg_left hp_cut_ge hε'0.le
              linarith only [h1]
            _ = ε' * p * ((cutWeight w S : ℕ) : ℝ) := by ring
        have hpcut_nn : 0 ≤ p * ((cutWeight w S : ℕ) : ℝ) :=
          mul_nonneg hp0.le (Nat.cast_nonneg _)
        constructor
        · have hsub : (1 - ε) * p * ((cutWeight w S : ℕ) : ℝ) ≤
              (1 - ε') * p * ((cutWeight w S : ℕ) : ℝ) := by
            have h1 : 1 - ε ≤ 1 - ε' := by dsimp only [ε']; linarith only [hε0]
            have h2 := mul_le_mul_of_nonneg_right h1 hpcut_nn
            linarith only [h2]
          linarith only [hsub, hlo, hX_nn]
        · have hadd : (1 + ε') * p * ((cutWeight w S : ℕ) : ℝ) +
              ε' * p * ((cutWeight w S : ℕ) : ℝ) =
              (1 + ε) * p * ((cutWeight w S : ℕ) : ℝ) := by
            dsimp only [ε']; ring
          linarith only [hhi, hX_term, hadd]
      · rw [hsum_hat ω S]
        by_cases hle : (min S.card (Finset.univ \ S).card : ℝ) ≤ r
        · obtain ⟨hlo, _⟩ := hconc S hS hle
          have hX_nn : 0 ≤ α * (simpleGraphCut (expanderGraph n) S : ℝ) := by positivity
          have hcut_ge : ((minCut w : ℕ) : ℝ) ≤ ((cutWeight w S : ℕ) : ℝ) := by
            exact_mod_cast minCut_le_cutWeight w hS
          have h1 : (1 - ε) * p ≤ (1 - ε') * p :=
            mul_le_mul_of_nonneg_right (by dsimp only [ε']; linarith only [hε0]) hp0.le
          have h2 : 0 ≤ (1 - ε') * p :=
            mul_nonneg (by dsimp only [ε']; linarith only [hε1]) hp0.le
          have hstep : (1 - ε) * p * ((minCut w : ℕ) : ℝ) ≤
              (1 - ε') * p * ((cutWeight w S : ℕ) : ℝ) :=
            (mul_le_mul_of_nonneg_right h1 hlamR_pos.le).trans
              (mul_le_mul_of_nonneg_left hcut_ge h2)
          linarith only [hstep, hlo, hX_nn]
        · have hgt : r < min (S.card : ℝ) ((Finset.univ \ S).card : ℝ) := lt_of_not_ge hle
          have hexp := isExpander_iff.mp (isExpander_expanderGraph n) S
          have hhat_nn : (0 : ℝ) ≤ ∑ e ∈ cutArcs S, ((ω e).1 : ℝ) :=
            Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          have hα_prod : α * (expanderAlpha * r) = Real.sqrt n := by
            have hα_eq : α = Real.sqrt n / (expanderAlpha * r) := rfl
            rw [hα_eq]
            have hne : expanderAlpha * r ≠ 0 := ne_of_gt (mul_pos expanderAlpha_pos hr_pos)
            exact div_mul_cancel₀ (Real.sqrt n) hne
          have hX_ge : Real.sqrt n ≤ α * (simpleGraphCut (expanderGraph n) S : ℝ) := by
            calc
              Real.sqrt n = α * (expanderAlpha * r) := hα_prod.symm
              _ ≤ α * (expanderAlpha * min (S.card : ℝ) ((Finset.univ \ S).card : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hgt.le expanderAlpha_pos.le) hα_pos.le
              _ ≤ α * (simpleGraphCut (expanderGraph n) S : ℝ) :=
                mul_le_mul_of_nonneg_left hexp hα_pos.le
          have h1 : (1 - ε) * (p * ((minCut w : ℕ) : ℝ)) ≤ Real.sqrt n := by
            have h1_le : (1 - ε) * (p * ((minCut w : ℕ) : ℝ)) ≤ 1 * Real.sqrt n :=
              mul_le_mul (by linarith only [hε0]) hp_lam_le_sqrt
                (mul_nonneg hp0.le hlamR_pos.le) (by norm_num)
            linarith only [h1_le]
          linarith only [h1, hX_ge, hhat_nn]
    -- Union bound for `P(GoodEventᶜ)`
    have hbad_single : ∀ S ∈ SmallCuts,
        (P.toOuterMeasure (BadCut S)).toReal ≤ 2 * Real.exp (-(ε' ^ 2 * Real.sqrt n / 6)) := by
      intro S hS
      have hnt : IsNonTrivialCut S := (Finset.mem_filter.mp hS).2.1
      have hch := chernoff_sum_binomial_two_sided w hp0.le hp1 hε'0 hε'1 (cutArcs S)
      dsimp only at hch
      rw [hsum_w S] at hch
      have hμ_ge : Real.sqrt n / 2 ≤ p * ((cutWeight w S : ℕ) : ℝ) := by
        have hcut_ge : ((minCut w : ℕ) : ℝ) ≤ ((cutWeight w S : ℕ) : ℝ) := by
          exact_mod_cast minCut_le_cutWeight w hnt
        exact hp_lam_ge.trans (mul_le_mul_of_nonneg_left hcut_ge hp0.le)
      refine hch.trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hμ_ge (sq_nonneg ε')
      linarith only [hmul]
    have hbad_compl : (P.toOuterMeasure GoodEventᶜ).toReal ≤
        ∑ S ∈ SmallCuts, (P.toOuterMeasure (BadCut S)).toReal := by
      have hsub : GoodEventᶜ ⊆ ⋃ S ∈ SmallCuts, BadCut S := by
        intro ω hω
        simp only [GoodEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hω
        obtain ⟨S, hS, hbad⟩ := hω
        exact Set.mem_biUnion hS hbad
      have hle_enn : P.toOuterMeasure GoodEventᶜ ≤
          ∑ S ∈ SmallCuts, P.toOuterMeasure (BadCut S) := by
        have h1 : P.toOuterMeasure GoodEventᶜ ≤ P.toOuterMeasure (⋃ S ∈ SmallCuts, BadCut S) :=
          MeasureTheory.measure_mono hsub
        exact h1.trans (MeasureTheory.measure_biUnion_finset_le SmallCuts BadCut)
      have hle_R := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun S _ => toOuterMeasure_ne_top _ _) hle_enn
      rwa [ENNReal.toReal_sum fun S _ => toOuterMeasure_ne_top _ _] at hle_R
    have hbad_le : (P.toOuterMeasure GoodEventᶜ).toReal ≤
        4 * Real.exp (-(ε ^ 2 * Real.sqrt n / 48)) := by
      have hsum_le : ∑ S ∈ SmallCuts, (P.toOuterMeasure (BadCut S)).toReal ≤
          (SmallCuts.card : ℝ) * (2 * Real.exp (-(ε' ^ 2 * Real.sqrt n / 6))) := by
        calc
          ∑ S ∈ SmallCuts, (P.toOuterMeasure (BadCut S)).toReal
              ≤ ∑ _S ∈ SmallCuts, (2 * Real.exp (-(ε' ^ 2 * Real.sqrt n / 6))) :=
            Finset.sum_le_sum hbad_single
          _ = (SmallCuts.card : ℝ) * (2 * Real.exp (-(ε' ^ 2 * Real.sqrt n / 6))) := by
            simp
      have hcard := card_small_cuts_le hn hr_pos.le
      have hexp_prod : Real.exp (r * Real.log n) * Real.exp (-(ε' ^ 2 * Real.sqrt n / 6)) =
          Real.exp (-(ε ^ 2 * Real.sqrt n / 48)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [r, sparsifyR, ε']
        have hlog_ne : Real.log n ≠ 0 := ne_of_gt hlog_pos
        field_simp
        ring
      calc
        (P.toOuterMeasure GoodEventᶜ).toReal
            ≤ (SmallCuts.card : ℝ) * (2 * Real.exp (-(ε' ^ 2 * Real.sqrt n / 6))) :=
          hbad_compl.trans hsum_le
        _ ≤ (2 * Real.exp (r * Real.log n)) * (2 * Real.exp (-(ε' ^ 2 * Real.sqrt n / 6))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 4 * (Real.exp (r * Real.log n) * Real.exp (-(ε' ^ 2 * Real.sqrt n / 6))) := by ring
        _ = 4 * Real.exp (-(ε ^ 2 * Real.sqrt n / 48)) := by rw [hexp_prod]
    have hgood_prob : 1 - 4 * Real.exp (-(ε ^ 2 * Real.sqrt n / 48)) ≤
        (P.toOuterMeasure GoodEvent).toReal := by
      have hadd := toOuterMeasure_toReal_add_compl P GoodEvent
      linarith only [hadd, hbad_le]
    have hmap_ge : (P.toOuterMeasure GoodEvent).toReal ≤
        ((sparsifyPMF hn1 w lamHat ε).toOuterMeasure
          {H | IsGoodSparsifier w p ε H}).toReal := by
      rw [sparsifyPMF, PMF.toOuterMeasure_map_apply]
      refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_
      exact P.toOuterMeasure.mono fun ω hω => hgood_imp ω hω
    linarith only [hgood_prob, hmap_ge]

/-- Witness for the `## Formalization Notes` discrepancy on `main.tex:171` vs `main.tex:181`:
when `λ̃ = 2λ` and `λ > √n`, the statement's literal value `p_stmt = min(√n / λ, 1)` equals
`2 * sparsifyParam n λ̃`, so for any `ε < 1 / 2`, the expected sampled cut weight
`(sparsifyParam n λ̃) * δ_G(S)` falls strictly below `(1 - ε) * p_stmt * δ_G(S)`. -/
theorem sparsification_param_discrepancy_witness :
    let n : ℕ := 16
    let lam : ℝ := 100
    let lamTilde : ℝ := 200
    let ε : ℝ := 1 / 4
    let pStmt : ℝ := min (Real.sqrt n / lam) 1
    let pProof : ℝ := sparsifyParam n lamTilde
    lam ≤ lamTilde ∧ lamTilde ≤ 2 * lam ∧
      pProof * lam < (1 - ε) * pStmt * lam := by
  have hsq : Real.sqrt (16 : ℕ) = 4 := by
    norm_num
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [sparsifyParam, hsq]
  norm_num

end Sparsifier

end Papers.arxiv_2104_07898
