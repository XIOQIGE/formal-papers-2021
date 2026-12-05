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

public import Papers.arxiv_2104_07898.Sparsification

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Young Packing Framework and Edmonds–Gabow Arborescence Duality (Section 4)

This module proves the two foundational packing theorems used in Section 4 (`main.tex:235-261`) of
Cen, Li, Nanongkai, Panigrahi, and Saranurak (`arXiv:2104.07898`), unconditionally under standard
Lean axioms:

1. **Young's packing lemma** (`main.tex:235-255`, Corollary 6.3 of [Young1995]):
   `IsPackingOracle`, `youngWeights`, `youngIterate`, `youngAvg`, and `lemma_packing`.
2. **Edmonds–Gabow arborescence packing duality** (`main.tex:259-261`, Corollary 2.1 of
   [Gabow1995] and [Edmonds73]): proved unconditionally via Lovász's submodularity proof for
   integral capacities (`edmonds_extract_one_arborescence`, `edmonds_integral_arborescence_packing`)
   and a compact limiting argument for arbitrary nonnegative real capacities
   (`lemma_gabow_duality`).

## Main definitions

* `Papers.arxiv_2104_07898.IsPackingOracle`, `youngWeights`, `youngIterate`, `youngAvg`:
  Young's multiplicative-weights packing algorithm (`main.tex:235-250`).
* `Papers.arxiv_2104_07898.SArb`: finite carrier of spanning `s`-arborescences via parent maps.
* `Papers.arxiv_2104_07898.IsFractionalArbPacking`, `packingValue`: fractional `s`-arborescence
  packings and their total value (`main.tex:239-245`).

## Main results

* `Papers.arxiv_2104_07898.lemma_packing`: Corollary 6.3 of [Young1995] (`main.tex:252-255`).
* `Papers.arxiv_2104_07898.lemma_gabow_duality`: Corollary 2.1 of [Gabow1995]
  (`main.tex:259-261`).
-/

public section

namespace Papers.arxiv_2104_07898

open Cslib.WeightedCut
open Filter Topology

section YoungPacking

/-- Linear minimization oracle over a convex feasible set `P`: given positive dual weights
`y : Fin m → ℝ`, `oracle y ∈ P` minimizes `∑ j, y j * f j x` over all `x ∈ P`.
(`main.tex:249`) -/
def IsPackingOracle {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (P : Set E) (f : Fin m → (E →ₗ[ℝ] ℝ)) (oracle : (Fin m → ℝ) → E) : Prop :=
  ∀ y : Fin m → ℝ, (∀ j, 0 < y j) →
    oracle y ∈ P ∧
      ∀ x ∈ P, ∑ j : Fin m, y j * f j (oracle y) ≤ ∑ j : Fin m, y j * f j x

/-- Unfolding lemma for `IsPackingOracle`. -/
theorem isPackingOracle_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    {P : Set E} {f : Fin m → (E →ₗ[ℝ] ℝ)} {oracle : (Fin m → ℝ) → E} :
    IsPackingOracle P f oracle ↔
      ∀ y : Fin m → ℝ, (∀ j, 0 < y j) →
        oracle y ∈ P ∧
          ∀ x ∈ P, ∑ j : Fin m, y j * f j (oracle y) ≤ ∑ j : Fin m, y j * f j x :=
  Iff.rfl

/-- Dual weight vector `y^{(k)} ∈ ℝ^m` maintained by Young's packing algorithm (`main.tex:248-249`),
initialized at `y^{(0)} = 1` and updated via `y^{(k+1)}_j = y^{(k)}_j (1 + ε f_j(x^{(k)}) / ω)`. -/
noncomputable def youngWeights {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (f : Fin m → (E →ₗ[ℝ] ℝ)) (oracle : (Fin m → ℝ) → E) (ε ω : ℝ) : ℕ → (Fin m → ℝ)
  | 0 => fun _ => 1
  | k + 1 =>
    let y := youngWeights f oracle ε ω k
    let x := oracle y
    fun j => y j * (1 + ε * f j x / ω)

/-- Initial dual weights equal `1`. -/
theorem youngWeights_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (f : Fin m → (E →ₗ[ℝ] ℝ)) (oracle : (Fin m → ℝ) → E) (ε ω : ℝ) (j : Fin m) :
    youngWeights f oracle ε ω 0 j = 1 := by
  rfl

/-- Multiplicative update equation for `youngWeights`. -/
theorem youngWeights_succ {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (f : Fin m → (E →ₗ[ℝ] ℝ)) (oracle : (Fin m → ℝ) → E) (ε ω : ℝ) (k : ℕ) (j : Fin m) :
    youngWeights f oracle ε ω (k + 1) j =
      youngWeights f oracle ε ω k j *
        (1 + ε * f j (oracle (youngWeights f oracle ε ω k)) / ω) := by
  rfl

/-- Primal iterate `x^{(k)} = oracle y^{(k)}` produced in round `k` of Young's packing algorithm.
(`main.tex:249`) -/
noncomputable def youngIterate {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (f : Fin m → (E →ₗ[ℝ] ℝ)) (oracle : (Fin m → ℝ) → E) (ε ω : ℝ) (k : ℕ) : E :=
  oracle (youngWeights f oracle ε ω k)

/-- Evaluation equation for `youngIterate`. -/
theorem youngIterate_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (f : Fin m → (E →ₗ[ℝ] ℝ)) (oracle : (Fin m → ℝ) → E) (ε ω : ℝ) (k : ℕ) :
    youngIterate f oracle ε ω k = oracle (youngWeights f oracle ε ω k) := by
  rfl

/-- Empirical average `x̄ = (1 / T) ∑_{k < T} x^{(k)}` returned after `T` iterations of Young's
packing algorithm. (`main.tex:250`) -/
noncomputable def youngAvg {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (f : Fin m → (E →ₗ[ℝ] ℝ)) (oracle : (Fin m → ℝ) → E) (ε ω : ℝ) (T : ℕ) : E :=
  ((1 : ℝ) / (T : ℝ)) • ∑ k : Fin T, youngIterate f oracle ε ω k.1

/-- Evaluation equation for `youngAvg`. -/
theorem youngAvg_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (f : Fin m → (E →ₗ[ℝ] ℝ)) (oracle : (Fin m → ℝ) → E) (ε ω : ℝ) (T : ℕ) :
    youngAvg f oracle ε ω T =
      ((1 : ℝ) / (T : ℝ)) • ∑ k : Fin T, youngIterate f oracle ε ω k.1 := by
  rfl

/-- Strict positivity of the denominator `(1 + ε) log(1 + ε) - ε` for all `ε > 0`. -/
theorem young_denom_pos {ε : ℝ} (hε : 0 < ε) :
    0 < (1 + ε) * Real.log (1 + ε) - ε := by
  have hlog := two_mul_div_two_add_le_log_one_add hε.le
  have hmul : (1 + ε) * (2 * ε / (2 + ε)) ≤ (1 + ε) * Real.log (1 + ε) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  have h2 : 0 < 2 + ε := by linarith
  have hpos : 0 < ε ^ 2 / (2 + ε) := by positivity
  have heq : (1 + ε) * (2 * ε / (2 + ε)) - ε = ε ^ 2 / (2 + ε) := by
    field_simp
    ring
  linarith

/-- Convexity inequality `exp(z * log(1 + r)) ≤ 1 + r * z` for `r > 0` and `z ∈ [0, 1]`. -/
private theorem exp_mul_log_one_add_le {r z : ℝ} (hr : 0 < r) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.exp (z * Real.log (1 + r)) ≤ 1 + r * z := by
  have hconv := convexOn_exp.2 (Set.mem_univ (Real.log (1 + r))) (Set.mem_univ (0 : ℝ))
    hz0 (by linarith : 0 ≤ 1 - z) (by ring : z + (1 - z) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, Real.exp_log (by linarith : 0 < 1 + r)]
    at hconv
  linarith

/-- Key Padé inequality handling arbitrary nonnegative lower offset `t = ε a / ω ∈ [0, 1)` in
Young's packing proof: setting `ε' = ε / (1 + t)`,
`((1 + ε) log(1 + ε) - ε) / (1 + ε) + (ε / (t + ε)) (ε' - log(1 + ε')) ≤ ε log(1 + ε')`. -/
private theorem young_log_ineq {ε t : ℝ} (hε : 0 < ε) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    let ε' := ε / (1 + t)
    ((1 + ε) * Real.log (1 + ε) - ε) / (1 + ε) +
      (ε / (t + ε)) * (ε' - Real.log (1 + ε')) ≤ ε * Real.log (1 + ε') := by
  intro ε'
  have h1t : 0 < 1 + t := by linarith
  have h1ε : 0 < 1 + ε := by linarith
  have htε : 0 < t + ε := by linarith
  have hε'0 : 0 < ε' := div_pos hε h1t
  have h2ε' : 0 < 2 + ε' := by linarith
  have h2tε : 0 < 2 + 2 * t + ε := by linarith
  have hlog_up : ((1 + ε) * Real.log (1 + ε) - ε) / (1 + ε) ≤ ε ^ 2 / (2 * (1 + ε)) := by
    have hq := log_one_add_le_quad hε.le
    have h1 : (1 + ε) * Real.log (1 + ε) - ε ≤ ε ^ 2 / 2 := by
      have hm := mul_le_mul_of_nonneg_left hq h1ε.le
      have heq : (1 + ε) * (ε * (2 + ε) / (2 * (1 + ε))) - ε = ε ^ 2 / 2 := by
        field_simp
        ring
      linarith
    have hdiv := div_le_div_of_nonneg_right h1 h1ε.le
    have heq2 : ε ^ 2 / 2 / (1 + ε) = ε ^ 2 / (2 * (1 + ε)) := div_div _ _ _
    rwa [heq2] at hdiv
  have hlog_lo : 2 * ε' / (2 + ε') ≤ Real.log (1 + ε') :=
    two_mul_div_two_add_le_log_one_add hε'0.le
  have hdiff_up : ε' - Real.log (1 + ε') ≤ ε' ^ 2 / (2 + ε') := by
    have heq : ε' - 2 * ε' / (2 + ε') = ε' ^ 2 / (2 + ε') := by
      field_simp
      ring
    linarith
  have hterm2 : (ε / (t + ε)) * (ε' - Real.log (1 + ε')) ≤
      (ε / (t + ε)) * (ε' ^ 2 / (2 + ε')) :=
    mul_le_mul_of_nonneg_left hdiff_up (by positivity)
  have hrhs_lo : ε * (2 * ε' / (2 + ε')) ≤ ε * Real.log (1 + ε') :=
    mul_le_mul_of_nonneg_left hlog_lo hε.le
  have hrat : ε ^ 2 / (2 * (1 + ε)) + (ε / (t + ε)) * (ε' ^ 2 / (2 + ε')) ≤
      ε * (2 * ε' / (2 + ε')) := by
    rw [← sub_nonneg]
    have hcomb : ε * (2 * ε' / (2 + ε')) -
        (ε ^ 2 / (2 * (1 + ε)) + (ε / (t + ε)) * (ε' ^ 2 / (2 + ε'))) =
        ε ^ 2 * (2 * t * (1 - t) * (1 + t) + (3 * t + t ^ 2) * ε + (1 + 3 * t) * ε ^ 2) /
          (2 * (1 + ε) * (t + ε) * (1 + t) * (2 + 2 * t + ε)) := by
      dsimp only [ε']
      have h1t_ne : 1 + t ≠ 0 := ne_of_gt h1t
      have h2ε'_eq : 2 + ε / (1 + t) = (2 + 2 * t + ε) / (1 + t) := by
        field_simp
      rw [h2ε'_eq]
      field_simp
      ring
    rw [hcomb]
    have h1mt : 0 ≤ 1 - t := by linarith
    positivity
  linarith

/-- **Lemma `lem:packing` (`main.tex:252-255`, Corollary 6.3 of [Young1995])**:
For a convex set `P ⊆ E`, linear functions `f : Fin m → (E →ₗ[ℝ] ℝ)` taking values in
`[a, a + ω]` on `P` (`0 ≤ a`, `0 < ω`), an optimal value `γStar > 0` witnessed by `xStar ∈ P`
with `∀ j, f j xStar ≤ γStar`, and `ε > 0`, running `T ≥ 1` iterations of Young's packing
algorithm with `T ≥ ((1 + ε) * ω * log m) / (γStar * ((1 + ε) * log(1 + ε) - ε))` produces
`x̄ = youngAvg f oracle ε ω T ∈ P` satisfying `∀ j, f j x̄ ≤ (1 + ε) * γStar`. -/
theorem lemma_packing {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ} (hm : 1 ≤ m)
    {P : Set E} (hP_conv : Convex ℝ P) {f : Fin m → (E →ₗ[ℝ] ℝ)}
    {oracle : (Fin m → ℝ) → E} (horacle : IsPackingOracle P f oracle)
    {a ω γStar ε : ℝ} (ha : 0 ≤ a) (hω : 0 < ω) (hγ : 0 < γStar) (hε : 0 < ε)
    (hbounds : ∀ j : Fin m, ∀ x ∈ P, a ≤ f j x ∧ f j x ≤ a + ω)
    (hopt : ∃ xStar ∈ P, ∀ j : Fin m, f j xStar ≤ γStar)
    {T : ℕ} (hT_pos : 1 ≤ T)
    (hT_ge : ((1 + ε) * ω * Real.log m) /
        (γStar * ((1 + ε) * Real.log (1 + ε) - ε)) ≤ (T : ℝ)) :
    youngAvg f oracle ε ω T ∈ P ∧
      ∀ j : Fin m, f j (youngAvg f oracle ε ω T) ≤ (1 + ε) * γStar := by
  have hT_Rpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hy_pos_and_mem : ∀ k : ℕ,
      (∀ j : Fin m, 0 < youngWeights f oracle ε ω k j) ∧
        youngIterate f oracle ε ω k ∈ P := by
    intro k
    induction k with
    | zero =>
      have hy0 : ∀ j : Fin m, 0 < youngWeights f oracle ε ω 0 j := fun _ => by
        simp [youngWeights]
      exact ⟨hy0, (horacle _ hy0).1⟩
    | succ k ih =>
      obtain ⟨hyk, hxk⟩ := ih
      have hy1 : ∀ j : Fin m, 0 < youngWeights f oracle ε ω (k + 1) j := by
        intro j
        have hfj : 0 ≤ f j (youngIterate f oracle ε ω k) :=
          ha.trans (hbounds j _ hxk).1
        have hfac : 0 < 1 + ε * f j (youngIterate f oracle ε ω k) / ω := by
          have : 0 ≤ ε * f j (youngIterate f oracle ε ω k) / ω := by positivity
          linarith
        exact mul_pos (hyk j) hfac
      exact ⟨hy1, (horacle _ hy1).1⟩
  have havg_mem : youngAvg f oracle ε ω T ∈ P := by
    have hsum : ∑ k : Fin T, ((1 : ℝ) / (T : ℝ)) • youngIterate f oracle ε ω k.1 ∈ P :=
      hP_conv.sum_mem (fun _ _ => by positivity)
        (by simp [ne_of_gt hT_Rpos])
        (fun k _ => (hy_pos_and_mem k.1).2)
    rwa [← Finset.smul_sum] at hsum
  refine ⟨havg_mem, ?_⟩
  -- Trivial case: `a + ω ≤ (1 + ε) * γStar`
  by_cases htriv : a + ω ≤ (1 + ε) * γStar
  · intro j
    exact (hbounds j _ havg_mem).2.trans htriv
  -- Main case: `(1 + ε) * γStar < a + ω`
  have hlt_top : (1 + ε) * γStar < a + ω := lt_of_not_ge htriv
  obtain ⟨xStar, hxStarP, hxStar_le⟩ := hopt
  have hj0 : Fin m := ⟨0, hm⟩
  have ha_le_γ : a ≤ γStar := (hbounds hj0 xStar hxStarP).1.trans (hxStar_le hj0)
  have hγ_lt_top : γStar < a + ω := by nlinarith
  set t : ℝ := ε * a / ω
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by
    dsimp only [t]
    rw [div_lt_one hω]
    nlinarith
  set lam : ℝ := 1 + t
  have hlam_pos : 0 < lam := by linarith
  set ε' : ℝ := ε / lam
  have hε'0 : 0 < ε' := div_pos hε hlam_pos
  have hlog1ε'_pos : 0 < Real.log (1 + ε') := Real.log_pos (by linarith)
  -- Potential function `Φ k = ∑ j, y k j`
  let Φ : ℕ → ℝ := fun k => ∑ j : Fin m, youngWeights f oracle ε ω k j
  have hΦ_step : ∀ k : ℕ,
      Φ (k + 1) ≤ Φ k * lam * Real.exp (ε' * (γStar - a) / ω) := by
    intro k
    obtain ⟨hyk, _⟩ := hy_pos_and_mem k
    have horc := (horacle _ hyk).2 xStar hxStarP
    have hΦ_nn : 0 ≤ Φ k := Finset.sum_nonneg fun j _ => (hyk j).le
    have hsum_le : ∑ j : Fin m, youngWeights f oracle ε ω k j *
        f j (youngIterate f oracle ε ω k) ≤ γStar * Φ k := by
      calc
        ∑ j : Fin m, youngWeights f oracle ε ω k j * f j (youngIterate f oracle ε ω k)
            ≤ ∑ j : Fin m, youngWeights f oracle ε ω k j * f j xStar := horc
        _ ≤ ∑ j : Fin m, youngWeights f oracle ε ω k j * γStar :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxStar_le j) (hyk j).le
        _ = γStar * Φ k := by rw [← Finset.sum_mul, mul_comm]
    have hΦ_eq : Φ (k + 1) = Φ k + (ε / ω) *
        ∑ j : Fin m, youngWeights f oracle ε ω k j * f j (youngIterate f oracle ε ω k) := by
      dsimp only [Φ, youngWeights, youngIterate]
      simp_rw [mul_add, Finset.sum_add_distrib, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    have hlin : Φ (k + 1) ≤ Φ k * (1 + ε * γStar / ω) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_le (div_nonneg hε.le hω.le)
      have heq : Φ k + ε / ω * (γStar * Φ k) = Φ k * (1 + ε * γStar / ω) := by ring
      linarith
    have hfac_eq : 1 + ε * γStar / ω = lam * (1 + ε' * (γStar - a) / ω) := by
      dsimp only [lam, t, ε']
      have hω_ne : ω ≠ 0 := ne_of_gt hω
      have hlam_ne : 1 + ε * a / ω ≠ 0 := ne_of_gt hlam_pos
      field_simp
      ring
    have hexp := Real.add_one_le_exp (ε' * (γStar - a) / ω)
    calc
      Φ (k + 1) ≤ Φ k * (lam * (1 + ε' * (γStar - a) / ω)) := by rwa [hfac_eq] at hlin
      _ = Φ k * lam * (1 + ε' * (γStar - a) / ω) := by ring
      _ ≤ Φ k * lam * Real.exp (ε' * (γStar - a) / ω) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hΦ_nn hlam_pos.le)
  have hΦ_upper : ∀ k : ℕ,
      Φ k ≤ (m : ℝ) * lam ^ k * Real.exp ((k : ℝ) * (ε' * (γStar - a) / ω)) := by
    intro k
    induction k with
    | zero =>
      simp [Φ, youngWeights]
    | succ k ih =>
      have hstep := hΦ_step k
      have hmul : Φ k * lam * Real.exp (ε' * (γStar - a) / ω) ≤
          ((m : ℝ) * lam ^ k * Real.exp ((k : ℝ) * (ε' * (γStar - a) / ω))) *
            lam * Real.exp (ε' * (γStar - a) / ω) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right ih hlam_pos.le
      refine hstep.trans (hmul.trans_eq ?_)
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.exp_add, pow_succ]
      ring
  -- Lower bound on each coordinate `y T j`
  intro j
  have hy_lower : ∀ k : ℕ,
      lam ^ k * Real.exp ((∑ i ∈ Finset.range k,
        ((f j (youngIterate f oracle ε ω i) - a) / ω)) * Real.log (1 + ε')) ≤
        youngWeights f oracle ε ω k j := by
    intro k
    induction k with
    | zero =>
      simp [youngWeights]
    | succ k ih =>
      set z : ℝ := (f j (youngIterate f oracle ε ω k) - a) / ω
      have hxk := (hy_pos_and_mem k).2
      have hzb := hbounds j _ hxk
      have hz0 : 0 ≤ z := div_nonneg (by linarith [hzb.1]) hω.le
      have hz1 : z ≤ 1 := by
        dsimp only [z]
        rw [div_le_one hω]
        linarith [hzb.2]
      have hconv := exp_mul_log_one_add_le hε'0 hz0 hz1
      have hfac_eq : 1 + ε * f j (youngIterate f oracle ε ω k) / ω = lam * (1 + ε' * z) := by
        dsimp only [lam, t, ε', z]
        have hω_ne : ω ≠ 0 := ne_of_gt hω
        have hlam_ne : 1 + ε * a / ω ≠ 0 := ne_of_gt hlam_pos
        field_simp
        ring
      have hstep_lo : lam * Real.exp (z * Real.log (1 + ε')) ≤
          1 + ε * f j (youngIterate f oracle ε ω k) / ω := by
        rw [hfac_eq]
        exact mul_le_mul_of_nonneg_left hconv hlam_pos.le
      -- Combine exponentials cleanly
      have hcomb : lam ^ (k + 1) * Real.exp ((∑ i ∈ Finset.range (k + 1),
          ((f j (youngIterate f oracle ε ω i) - a) / ω)) * Real.log (1 + ε')) =
          (lam ^ k * Real.exp ((∑ i ∈ Finset.range k,
            ((f j (youngIterate f oracle ε ω i) - a) / ω)) * Real.log (1 + ε'))) *
          (lam * Real.exp (z * Real.log (1 + ε'))) := by
        rw [Finset.sum_range_succ, add_mul, Real.exp_add, pow_succ]
        dsimp only [z]
        ring
      rw [hcomb]
      exact mul_le_mul ih hstep_lo (by positivity) ((hy_pos_and_mem k).1 j).le
  have hy_le_Φ : youngWeights f oracle ε ω T j ≤ Φ T :=
    Finset.single_le_sum (fun i _ => ((hy_pos_and_mem T).1 i).le) (Finset.mem_univ j)
  have hsum_avg : ∑ i ∈ Finset.range T, ((f j (youngIterate f oracle ε ω i) - a) / ω) =
      (T : ℝ) * ((f j (youngAvg f oracle ε ω T) - a) / ω) := by
    have hmap : f j (youngAvg f oracle ε ω T) =
        ((1 : ℝ) / (T : ℝ)) * ∑ i : Fin T, f j (youngIterate f oracle ε ω i.1) := by
      simp [youngAvg, map_smul, map_sum, smul_eq_mul]
    rw [hmap, ← Fin.sum_univ_eq_sum_range]
    simp_rw [sub_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div]
    have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt hT_Rpos
    have hω_ne : ω ≠ 0 := ne_of_gt hω
    field_simp
  have hmain_exp : Real.exp ((T : ℝ) * ((f j (youngAvg f oracle ε ω T) - a) / ω) *
      Real.log (1 + ε')) ≤ (m : ℝ) * Real.exp ((T : ℝ) * (ε' * (γStar - a) / ω)) := by
    have h1 := (hy_lower T).trans (hy_le_Φ.trans (hΦ_upper T))
    rw [hsum_avg] at h1
    have hlamT_pos : 0 < lam ^ T := pow_pos hlam_pos T
    have h2 : lam ^ T * Real.exp ((T : ℝ) * ((f j (youngAvg f oracle ε ω T) - a) / ω) *
        Real.log (1 + ε')) ≤
        lam ^ T * ((m : ℝ) * Real.exp ((T : ℝ) * (ε' * (γStar - a) / ω))) := by
      linarith
    exact le_of_mul_le_mul_left h2 hlamT_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog_main : (T : ℝ) * ((f j (youngAvg f oracle ε ω T) - a) / ω) * Real.log (1 + ε') ≤
      Real.log m + (T : ℝ) * (ε' * (γStar - a) / ω) := by
    have hlog := Real.log_le_log (Real.exp_pos _) hmain_exp
    rw [Real.log_exp, Real.log_mul (ne_of_gt hm_pos) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp] at hlog
    exact hlog
  -- Use `young_log_ineq` + `hT_ge` to show RHS ≤ `T * (((1 + ε) γStar - a) / ω) * log(1 + ε')`
  have hden_pos : 0 < (1 + ε) * Real.log (1 + ε) - ε := young_denom_pos hε
  have hT_mul : ω * Real.log m ≤
      (T : ℝ) * γStar * (((1 + ε) * Real.log (1 + ε) - ε) / (1 + ε)) := by
    have h1 : ((1 + ε) * ω * Real.log m) ≤
        (T : ℝ) * (γStar * ((1 + ε) * Real.log (1 + ε) - ε)) :=
      (div_le_iff₀ (mul_pos hγ hden_pos)).mp hT_ge
    have h1ε : 0 < 1 + ε := by linarith
    have h2 := div_le_div_of_nonneg_right h1 h1ε.le
    have hleft : (1 + ε) * ω * Real.log m / (1 + ε) = ω * Real.log m := by
      field_simp
    have hright : (T : ℝ) * (γStar * ((1 + ε) * Real.log (1 + ε) - ε)) / (1 + ε) =
        (T : ℝ) * γStar * (((1 + ε) * Real.log (1 + ε) - ε) / (1 + ε)) := by ring
    linarith
  have hgap_le : γStar - a ≤ (ε / (t + ε)) * γStar := by
    have htε_pos : 0 < t + ε := by linarith
    rw [← mul_le_mul_iff_left₀ htε_pos]
    have h1 : (t + ε) * (γStar - a) = t * γStar + ε * γStar - a * (t + ε) := by ring
    have h2 : (t + ε) * ((ε / (t + ε)) * γStar) = ε * γStar := by
      field_simp
    have h3 : t * γStar ≤ a * (t + ε) := by
      have ha_eq : a * (t + ε) = t * (a + ω) := by
        dsimp only [t]
        have hω_ne : ω ≠ 0 := ne_of_gt hω
        field_simp
      rw [ha_eq]
      exact mul_le_mul_of_nonneg_left hγ_lt_top.le ht0
    linarith
  have hε'_sub_nn : 0 ≤ ε' - Real.log (1 + ε') := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ε')
    linarith
  have hineq := young_log_ineq hε ht0 ht1
  have hcomb_rate : ((1 + ε) * Real.log (1 + ε) - ε) / (1 + ε) * γStar ≤
      ε * γStar * Real.log (1 + ε') - (γStar - a) * (ε' - Real.log (1 + ε')) := by
    have h1 : (γStar - a) * (ε' - Real.log (1 + ε')) ≤
        ((ε / (t + ε)) * γStar) * (ε' - Real.log (1 + ε')) :=
      mul_le_mul_of_nonneg_right hgap_le hε'_sub_nn
    have h2 : (((1 + ε) * Real.log (1 + ε) - ε) / (1 + ε) +
        (ε / (t + ε)) * (ε' - Real.log (1 + ε'))) * γStar ≤
        (ε * Real.log (1 + ε')) * γStar :=
      mul_le_mul_of_nonneg_right hineq hγ.le
    linarith
  have hlogm_le : Real.log m ≤
      (T : ℝ) / ω * (ε * γStar * Real.log (1 + ε') -
        (γStar - a) * (ε' - Real.log (1 + ε'))) := by
    have h1 : ω * Real.log m ≤
        (T : ℝ) * (ε * γStar * Real.log (1 + ε') -
          (γStar - a) * (ε' - Real.log (1 + ε'))) := by
      calc
        ω * Real.log m ≤ (T : ℝ) * γStar * (((1 + ε) * Real.log (1 + ε) - ε) / (1 + ε)) :=
          hT_mul
        _ = (T : ℝ) * ((((1 + ε) * Real.log (1 + ε) - ε) / (1 + ε)) * γStar) := by ring
        _ ≤ (T : ℝ) * (ε * γStar * Real.log (1 + ε') -
              (γStar - a) * (ε' - Real.log (1 + ε'))) :=
          mul_le_mul_of_nonneg_left hcomb_rate hT_Rpos.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hω]
    linarith
  have hfinal_mul : (T : ℝ) * ((f j (youngAvg f oracle ε ω T) - a) / ω) * Real.log (1 + ε') ≤
      (T : ℝ) * (((1 + ε) * γStar - a) / ω) * Real.log (1 + ε') := by
    have heq : (T : ℝ) / ω * (ε * γStar * Real.log (1 + ε') -
          (γStar - a) * (ε' - Real.log (1 + ε'))) +
        (T : ℝ) * (ε' * (γStar - a) / ω) =
        (T : ℝ) * (((1 + ε) * γStar - a) / ω) * Real.log (1 + ε') := by
      have hω_ne : ω ≠ 0 := ne_of_gt hω
      field_simp
      ring
    linarith
  have hcoef_pos : 0 < (T : ℝ) * (Real.log (1 + ε') / ω) := by positivity
  have hfinal2 : ((T : ℝ) * (Real.log (1 + ε') / ω)) * (f j (youngAvg f oracle ε ω T) - a) ≤
      ((T : ℝ) * (Real.log (1 + ε') / ω)) * ((1 + ε) * γStar - a) := by
    have hL : ((T : ℝ) * (Real.log (1 + ε') / ω)) * (f j (youngAvg f oracle ε ω T) - a) =
        (T : ℝ) * ((f j (youngAvg f oracle ε ω T) - a) / ω) * Real.log (1 + ε') := by ring
    have hR : ((T : ℝ) * (Real.log (1 + ε') / ω)) * ((1 + ε) * γStar - a) =
        (T : ℝ) * (((1 + ε) * γStar - a) / ω) * Real.log (1 + ε') := by ring
    linarith
  have hsub_le := le_of_mul_le_mul_left hfinal2 hcoef_pos
  linarith

end YoungPacking

section EdmondsGabowDuality

/-- Canonical carrier for spanning `s`-arborescences on `V`, represented via their parent map
`parent : V → V` with `parent s = s` and every vertex reaching `s` by iterating `parent`. -/
@[ext]
structure SArb (V : Type*) (s : V) where
  /-- Parent map: for `v ≠ s`, `(parent v, v)` is the unique incoming arc of `v`. -/
  parent : V → V
  /-- The root is fixed by `parent`. -/
  parent_root : parent s = s
  /-- Every vertex reaches `s` in finitely many parent steps. -/
  reaches_root : ∀ v : V, ∃ n : ℕ, parent^[n] v = s

/-- The spanning `s`-arborescence digraph `outParentDigraph s A.parent`. -/
def SArb.toDigraph {V : Type*} {s : V} (A : SArb V s) : Digraph V :=
  Digraph.outParentDigraph s A.parent

/-- Arc membership predicate `v ≠ s ∧ A.parent v = u` for `A : SArb V s`. -/
@[expose] def SArb.hasArc {V : Type*} {s : V} (A : SArb V s) (u v : V) : Prop :=
  v ≠ s ∧ A.parent v = u

instance SArb.instDecidableHasArc {V : Type*} [DecidableEq V] {s : V} (A : SArb V s) :
    DecidableRel A.hasArc := fun u v => inferInstanceAs (Decidable (v ≠ s ∧ A.parent v = u))

/-- `A.toDigraph.Adj u v` is equivalent to `A.hasArc u v`. -/
theorem SArb.toDigraph_adj_iff {V : Type*} {s : V} (A : SArb V s) (u v : V) :
    A.toDigraph.Adj u v ↔ A.hasArc u v :=
  Digraph.outParentDigraph_adj

instance SArb.instDecidableToDigraphAdj {V : Type*} [DecidableEq V] {s : V} (A : SArb V s) :
    DecidableRel A.toDigraph.Adj :=
  fun u v => decidable_of_iff (A.hasArc u v) (A.toDigraph_adj_iff u v).symm

/-- Every `A : SArb V s` induces a valid `s`-arborescence (`Digraph.IsOutArborescence`). -/
theorem SArb.isSArborescence {V : Type*} {s : V} (A : SArb V s) :
    IsSArborescence A.toDigraph s :=
  Digraph.isOutArborescence_outParentDigraph_iff.mpr A.reaches_root

/-- Default star `s`-arborescence with `parent v = s` for all `v`. -/
@[expose] def SArb.star {V : Type*} (s : V) : SArb V s where
  parent _ := s
  parent_root := rfl
  reaches_root _ := ⟨1, rfl⟩

instance SArb.instFinite {V : Type*} [Finite V] {s : V} : Finite (SArb V s) :=
  Finite.of_injective SArb.parent (fun _ _ h => SArb.ext h)

/-- Canonical `Fintype` instance on `SArb V s` for finite vertex sets `V`. -/
noncomputable instance SArb.instFintype {V : Type*} [Fintype V] {s : V} : Fintype (SArb V s) :=
  Fintype.ofFinite (SArb V s)

/-- Total weight of directed arcs entering a vertex subset `X ⊆ V`:
`inWeight w X = cutWeight w (univ \ X)`. -/
def inWeight {V M : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid M]
    (w : V → V → M) (X : Finset V) : M :=
  cutWeight w (Finset.univ \ X)

private theorem inWeight_eq_sum {V M : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid M]
    (w : V → V → M) (X : Finset V) :
    inWeight w X = ∑ u ∈ Finset.univ \ X, ∑ v ∈ X, w u v := by
  simp [inWeight, cutWeight, Finset.sdiff_sdiff_eq_self (Finset.subset_univ X)]

private theorem inWeight_submodular {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (X Y : Finset V) :
    inWeight w (X ∩ Y) + inWeight w (X ∪ Y) ≤ inWeight w X + inWeight w Y := by
  have h1 : Finset.univ \ (X ∩ Y) = (Finset.univ \ X) ∪ (Finset.univ \ Y) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_union]
    tauto
  have h2 : Finset.univ \ (X ∪ Y) = (Finset.univ \ X) ∩ (Finset.univ \ Y) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_union]
    tauto
  simp only [inWeight, h1, h2]
  exact cutWeight_union_add_cutWeight_inter_le_of_nonneg w (fun _ _ => Nat.zero_le _) _ _

/-- Residual weight matrix after subtracting `1` from each arc `(p v, v)` with `v ∈ U \ {s}`. -/
private def remWeight {V : Type*} [DecidableEq V] (w : V → V → ℕ) (s : V)
    (U : Finset V) (p : V → V) (u v : V) : ℕ :=
  w u v - if v ∈ U ∧ v ≠ s ∧ p v = u then 1 else 0

private theorem remWeight_update {V : Type*} [DecidableEq V] (w : V → V → ℕ) {s : V}
    {U : Finset V} (hsU : s ∈ U) {p : V → V} {u v : V} (hv : v ∉ U) (a b : V) :
    remWeight w s (insert v U) (Function.update p v u) a b =
      remWeight w s U p a b - if a = u ∧ b = v then 1 else 0 := by
  have hvs : v ≠ s := fun h => hv (h ▸ hsU)
  by_cases hbv : b = v
  · subst hbv
    have hL : (b ∈ insert b U ∧ b ≠ s ∧ Function.update p b u b = a) ↔ a = u := by
      simp [hvs, eq_comm]
    have hR : ¬(b ∈ U ∧ b ≠ s ∧ p b = a) := fun h => hv h.1
    dsimp only [remWeight]
    simp only [hL, hR, ite_false, Nat.sub_zero, and_true]
  · have hmem : b ∈ insert v U ↔ b ∈ U := by simp [hbv]
    have hupd : Function.update p v u b = p b := Function.update_of_ne hbv u p
    dsimp only [remWeight]
    simp only [hmem, hupd, hbv, and_false, ite_false, Nat.sub_zero]

private theorem inWeight_remWeight_update {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) {s : V} {U : Finset V} (hsU : s ∈ U) {p : V → V} {u v : V}
    (hv : v ∉ U) (hwuv : 1 ≤ w u v) (X : Finset V) :
    inWeight (remWeight w s (insert v U) (Function.update p v u)) X +
      (if u ∉ X ∧ v ∈ X then 1 else 0) = inWeight (remWeight w s U p) X := by
  have hrem_uv : 1 ≤ remWeight w s U p u v := by
    have : ¬(v ∈ U ∧ v ≠ s ∧ p v = u) := fun h => hv h.1
    simp [remWeight, this, hwuv]
  rw [inWeight_eq_sum, inWeight_eq_sum]
  have hterm : ∀ a ∈ Finset.univ \ X, ∀ b ∈ X,
      remWeight w s (insert v U) (Function.update p v u) a b +
        (if a = u ∧ b = v then 1 else 0) = remWeight w s U p a b := by
    intro a _ b _
    rw [remWeight_update w hsU hv a b]
    by_cases h : a = u ∧ b = v
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ite_true]
      omega
    · simp only [h, ite_false, Nat.sub_zero, add_zero]
  have hsum_add : (∑ a ∈ Finset.univ \ X, ∑ b ∈ X,
      remWeight w s (insert v U) (Function.update p v u) a b) +
      (∑ a ∈ Finset.univ \ X, ∑ b ∈ X, if a = u ∧ b = v then 1 else 0) =
      ∑ a ∈ Finset.univ \ X, ∑ b ∈ X, remWeight w s U p a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b hb => hterm a ha b hb
  have hind : (∑ a ∈ Finset.univ \ X, ∑ b ∈ X, if a = u ∧ b = v then 1 else 0) =
      if u ∉ X ∧ v ∈ X then 1 else 0 := by
    by_cases h : u ∉ X ∧ v ∈ X
    · rcases h with ⟨hu, hvX⟩
      have hu_mem : u ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩
      have hcond : u ∉ X ∧ v ∈ X := ⟨hu, hvX⟩
      simp only [hcond]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro b _ hbv; simp [hbv]
        · intro hnv; exact absurd hvX hnv
      · intro a _ hau
        refine Finset.sum_eq_zero fun b _ => by simp [hau]
      · intro hnu; exact absurd hu_mem hnu
    · simp only [h, ite_false]
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      have ha_not : a ∉ X := (Finset.mem_sdiff.mp ha).2
      split_ifs with hab
      · rcases hab with ⟨rfl, rfl⟩
        exact absurd ⟨ha_not, hb⟩ h
      · rfl
  linarith

/-- Inductive partial-arborescence extension step in Lovász's (1976) proof of Edmonds' disjoint
arborescences theorem. -/
private theorem lovasz_extend {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (s : V) (k : ℕ) (hk : 1 ≤ k)
    (hcut : ∀ X : Finset V, X.Nonempty → s ∉ X → k ≤ inWeight w X) :
    ∀ m : ℕ, ∀ (U : Finset V) (p : V → V),
      Fintype.card V - U.card ≤ m →
      s ∈ U →
      p s = s →
      (∀ v ∈ U, v ≠ s → p v ∈ U) →
      (∀ v ∈ U, ∃ n : ℕ, p^[n] v = s) →
      (∀ v ∈ U, v ≠ s → 1 ≤ w (p v) v) →
      (∀ X : Finset V, X.Nonempty → s ∉ X → k - 1 ≤ inWeight (remWeight w s U p) X) →
      ∃ A : SArb V s,
        (∀ u v, A.hasArc u v → 1 ≤ w u v) ∧
        (∀ X : Finset V, X.Nonempty → s ∉ X →
          k - 1 ≤ inWeight (fun u v => w u v - if A.hasArc u v then 1 else 0) X)
  | m, U, p, hcard, hsU, hp_root, hp_mem, hp_reach, hp_le, hinv => by
    by_cases hfull : U = Finset.univ
    · subst hfull
      refine ⟨⟨p, hp_root, fun v => hp_reach v (Finset.mem_univ v)⟩, ?_, ?_⟩
      · intro u v ⟨hvs, hpv⟩
        subst hpv
        exact hp_le v (Finset.mem_univ v) hvs
      · intro X hX hsX
        have hEq : (fun u v => w u v -
            if (SArb.mk p hp_root (fun v => hp_reach v (Finset.mem_univ v))).hasArc u v
            then 1 else 0) = remWeight w s Finset.univ p := by
          ext u v
          by_cases h : v ≠ s ∧ p v = u <;> simp [SArb.hasArc, remWeight, h]
        rw [hEq]
        exact hinv X hX hsX
    · have hlt_card : U.card < Fintype.card V :=
        lt_of_le_of_ne (Finset.card_le_univ U)
          (fun h => hfull (Finset.eq_univ_of_card U h))
      have hm_pos : 1 ≤ m := by omega
      -- Tight subsets `X` not contained in `U` with `inWeight (remWeight w s U p) X = k - 1`
      let Tight : Finset (Finset V) :=
        Finset.univ.filter fun X : Finset V =>
          s ∉ X ∧ ¬ X ⊆ U ∧ inWeight (remWeight w s U p) X = k - 1
      -- Find `(u, v) ∈ U × (univ \ U)` with `1 ≤ w u v` and no tight set separating `u` from `v`
      have hexists_arc : ∃ u ∈ U, ∃ v ∉ U, 1 ≤ w u v ∧
          ∀ X ∈ Tight, u ∉ X → v ∉ X := by
        by_cases hT_empty : Tight = ∅
        · have hne_compl : (Finset.univ \ U).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hsub : Finset.univ ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp hemp
            exact hfull (Finset.Subset.antisymm (Finset.subset_univ U) hsub)
          have hs_not : s ∉ Finset.univ \ U := by simp [hsU]
          have hge : k ≤ inWeight w (Finset.univ \ U) := hcut _ hne_compl hs_not
          rw [inWeight_eq_sum, Finset.sdiff_sdiff_eq_self (Finset.subset_univ U)] at hge
          have hpos_sum : 0 < ∑ u ∈ U, ∑ v ∈ Finset.univ \ U, w u v := by omega
          obtain ⟨u, huU, hu_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos_sum)
          obtain ⟨v, hv_compl, hv_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu_pos
          have hv_not : v ∉ U := (Finset.mem_sdiff.mp hv_compl).2
          refine ⟨u, huU, v, hv_not, Nat.pos_of_ne_zero hv_pos, ?_⟩
          intro X hX; rw [hT_empty] at hX; exact absurd hX (Finset.notMem_empty X)
        · have hT_ne : Tight.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT_empty
          obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image Tight Finset.card hT_ne
          obtain ⟨hsA, hnot_sub, hA_wt⟩ := (Finset.mem_filter.mp hA_mem).2
          have hdiff_ne : (A \ U).Nonempty := Finset.sdiff_nonempty.mpr hnot_sub
          have hs_not_diff : s ∉ A \ U := fun h => hsA (Finset.mem_sdiff.mp h).1
          -- Show `∑ u ∈ U ∩ A, ∑ v ∈ A \ U, w u v ≥ 1`
          have hcross_pos : 0 < ∑ u ∈ U ∩ A, ∑ v ∈ A \ U, w u v := by
            by_contra hzero
            have hzero_all : ∀ u ∈ U ∩ A, ∀ v ∈ A \ U, w u v = 0 := by
              intro u hu v hv
              have hsum0 : ∑ x ∈ U ∩ A, ∑ y ∈ A \ U, w x y = 0 := by omega
              have h1 := (Finset.sum_eq_zero_iff.mp hsum0) u hu
              exact (Finset.sum_eq_zero_iff.mp h1) v hv
            have hsplit : Finset.univ \ (A \ U) = (Finset.univ \ A) ∪ (U ∩ A) := by
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_inter]
              tauto
            have hdisj : Disjoint (Finset.univ \ A) (U ∩ A) := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
            have hin_le : inWeight w (A \ U) ≤ inWeight (remWeight w s U p) A := by
              rw [inWeight_eq_sum, inWeight_eq_sum, hsplit, Finset.sum_union hdisj]
              have hpart2 : ∑ x ∈ U ∩ A, ∑ y ∈ A \ U, w x y = 0 :=
                Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => hzero_all x hx y hy
              rw [hpart2, add_zero]
              refine Finset.sum_le_sum fun x _ => ?_
              have hsubA : A \ U ⊆ A := Finset.sdiff_subset
              refine (Finset.sum_congr rfl fun y hy => ?_).trans_le
                (Finset.sum_le_sum_of_subset hsubA)
              have hy_notU : y ∉ U := (Finset.mem_sdiff.mp hy).2
              have hnot_ind : ¬(y ∈ U ∧ y ≠ s ∧ p y = x) := fun h => hy_notU h.1
              simp [remWeight, hnot_ind]
            have hge := hcut (A \ U) hdiff_ne hs_not_diff
            omega
          obtain ⟨u, hu_inter, hu_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hcross_pos)
          obtain ⟨v, hv_diff, hv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu_ne
          have huU : u ∈ U := (Finset.mem_inter.mp hu_inter).1
          have huA : u ∈ A := (Finset.mem_inter.mp hu_inter).2
          have hvA : v ∈ A := (Finset.mem_sdiff.mp hv_diff).1
          have hv_notU : v ∉ U := (Finset.mem_sdiff.mp hv_diff).2
          refine ⟨u, huU, v, hv_notU, Nat.pos_of_ne_zero hv_ne, ?_⟩
          intro X hX hu_notX hvX
          obtain ⟨hsX, _, hX_wt⟩ := (Finset.mem_filter.mp hX).2
          have hv_inter : v ∈ A ∩ X := Finset.mem_inter.mpr ⟨hvA, hvX⟩
          have hv_union : v ∈ A ∪ X := Finset.mem_union_left _ hvA
          have hs_inter : s ∉ A ∩ X := fun h => hsA (Finset.mem_inter.mp h).1
          have hs_union : s ∉ A ∪ X := fun h =>
            (Finset.mem_union.mp h).elim hsA hsX
          have hinv_inter := hinv (A ∩ X) ⟨v, hv_inter⟩ hs_inter
          have hinv_union := hinv (A ∪ X) ⟨v, hv_union⟩ hs_union
          have hsubm := inWeight_submodular (remWeight w s U p) A X
          have hinter_wt : inWeight (remWeight w s U p) (A ∩ X) = k - 1 := by omega
          have hinter_not_sub : ¬ (A ∩ X) ⊆ U := fun h => hv_notU (h hv_inter)
          have hinter_mem : A ∩ X ∈ Tight :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_inter, hinter_not_sub, hinter_wt⟩
          have hssub : A ∩ X ⊂ A := by
            rw [Finset.ssubset_iff_of_subset Finset.inter_subset_left]
            exact ⟨u, huA, fun h => hu_notX (Finset.mem_inter.mp h).2⟩
          have hlt := Finset.card_lt_card hssub
          have hle := hA_min (A ∩ X) hinter_mem
          omega
      obtain ⟨u, huU, v, hv_notU, hwuv, hno_tight⟩ := hexists_arc
      let U' : Finset V := insert v U
      let p' : V → V := Function.update p v u
      have hvs : v ≠ s := fun h => hv_notU (h ▸ hsU)
      have hp'_iter_U : ∀ n : ℕ, ∀ x ∈ U, p'^[n] x ∈ U ∧ p'^[n] x = p^[n] x := by
        intro n
        induction n with
        | zero => intro x hx; exact ⟨hx, rfl⟩
        | succ n ih =>
          intro x hx
          have hx_ne : x ≠ v := fun h => hv_notU (h ▸ hx)
          have hstep : p' x = p x := Function.update_of_ne hx_ne u p
          have hpxU : p x ∈ U := by
            by_cases hxs : x = s
            · subst hxs; rwa [hp_root]
            · exact hp_mem x hx hxs
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep]
          exact ih (p x) hpxU
      have hm1 : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨m', rfl⟩ := hm1
      refine lovasz_extend w s k hk hcut m' U' p' ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · have hcardU' : U'.card = U.card + 1 := Finset.card_insert_of_notMem hv_notU
        omega
      · exact Finset.mem_insert_of_mem hsU
      · dsimp only [p']
        rw [Function.update_of_ne hvs.symm u p, hp_root]
      · intro x hx hxs
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · dsimp only [p']; rw [Function.update_self]; exact Finset.mem_insert_of_mem huU
        · have hxv : x ≠ v := fun h => hv_notU (h ▸ hxU)
          dsimp only [p']; rw [Function.update_of_ne hxv u p]
          exact Finset.mem_insert_of_mem (hp_mem x hxU hxs)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · obtain ⟨n, hn⟩ := hp_reach u huU
          refine ⟨n + 1, ?_⟩
          rw [Function.iterate_succ_apply]
          dsimp only [p']; rw [Function.update_self]
          exact (hp'_iter_U n u huU).2.trans hn
        · obtain ⟨n, hn⟩ := hp_reach x hxU
          exact ⟨n, (hp'_iter_U n x hxU).2.trans hn⟩
      · intro x hx hxs
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · dsimp only [p']; rw [Function.update_self]; exact hwuv
        · have hxv : x ≠ v := fun h => hv_notU (h ▸ hxU)
          dsimp only [p']; rw [Function.update_of_ne hxv u p]
          exact hp_le x hxU hxs
      · intro X hX hsX
        have hupd := inWeight_remWeight_update w hsU (p := p) hv_notU hwuv X
        have hbase := hinv X hX hsX
        dsimp only [U', p']
        by_cases hcross : u ∉ X ∧ v ∈ X
        · rcases hcross with ⟨hu_notX, hvX⟩
          have hnot_sub : ¬ X ⊆ U := fun h => hv_notU (h hvX)
          have hne_tight : inWeight (remWeight w s U p) X ≠ k - 1 := fun heq =>
            hno_tight X (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsX, hnot_sub, heq⟩) hu_notX hvX
          have hcond : u ∉ X ∧ v ∈ X := ⟨hu_notX, hvX⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)] at hupd
          omega
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hcross), add_zero] at hupd
          omega

/-- **Edmonds' single-arborescence extraction** (Lovász 1976): if every `s`-cut of an
integer-weighted digraph `w` has weight at least `k ≥ 1`, then there is a spanning `s`-arborescence
`A` using only edges of positive weight whose removal leaves every `s`-cut with weight at least
`k - 1`. -/
theorem edmonds_extract_one_arborescence {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (s : V) {k : ℕ} (hk : 1 ≤ k)
    (hcut : ∀ S : Finset V, IsSCut s S → k ≤ cutWeight w S) :
    ∃ A : SArb V s,
      (∀ u v, A.hasArc u v → 1 ≤ w u v) ∧
      (∀ S : Finset V, IsSCut s S →
        k - 1 ≤ cutWeight (fun u v => w u v - if A.hasArc u v then 1 else 0) S) := by
  have hcutX : ∀ X : Finset V, X.Nonempty → s ∉ X → k ≤ inWeight w X := by
    intro X hX hsX
    have hS : IsSCut s (Finset.univ \ X) := by
      rw [isSCut_iff]
      refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsX⟩, fun heq => ?_⟩
      obtain ⟨v, hv⟩ := hX
      have h1 : v ∈ Finset.univ \ X := by rw [heq]; exact Finset.mem_univ v
      exact (Finset.mem_sdiff.mp h1).2 hv
    exact hcut (Finset.univ \ X) hS
  have hbase_inv : ∀ X : Finset V, X.Nonempty → s ∉ X →
      k - 1 ≤ inWeight (remWeight w s {s} (fun _ => s)) X := by
    intro X hX hsX
    have hEq : remWeight w s {s} (fun _ => s) = w := by
      ext u v
      by_cases h : v = s <;> simp [remWeight, h]
    rw [hEq]
    have := hcutX X hX hsX
    omega
  obtain ⟨A, hA_le, hA_cut⟩ := lovasz_extend w s k hk hcutX (Fintype.card V) {s} (fun _ => s)
    (Nat.sub_le _ _) (Finset.mem_singleton_self s) rfl
    (fun v hv hvs => absurd (Finset.mem_singleton.mp hv) hvs)
    (fun v hv => ⟨0, Finset.mem_singleton.mp hv⟩)
    (fun v hv hvs => absurd (Finset.mem_singleton.mp hv) hvs)
    hbase_inv
  refine ⟨A, hA_le, fun S hS => ?_⟩
  have hX_ne : (Finset.univ \ S).Nonempty := by
    obtain ⟨v, hv⟩ := hS.exists_notMem
    exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩
  have hsX : s ∉ Finset.univ \ S := by simp [(isSCut_iff.mp hS).1]
  have hres := hA_cut (Finset.univ \ S) hX_ne hsX
  simpa [inWeight, Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)] using hres

/-- **Edmonds' integral arborescence packing theorem**: if every `s`-cut of `w : V → V → ℕ` has
weight at least `k`, then `w` contains an integral packing of `k` spanning `s`-arborescences. -/
theorem edmonds_integral_arborescence_packing {V : Type*} [Fintype V] [DecidableEq V]
    (s : V) : ∀ k : ℕ, ∀ w : V → V → ℕ,
    (∀ S : Finset V, IsSCut s S → k ≤ cutWeight w S) →
    ∃ c : SArb V s → ℕ,
      (∑ A : SArb V s, c A = k) ∧
      (∀ u v : V, (∑ A : SArb V s, if A.hasArc u v then c A else 0) ≤ w u v)
  | 0, w, _ => ⟨fun _ => 0, by simp, fun u v => by simp⟩
  | k + 1, w, hcut => by
    classical
    obtain ⟨A₀, hA₀_le, hA₀_cut⟩ := edmonds_extract_one_arborescence w s (by omega) hcut
    let w' : V → V → ℕ := fun u v => w u v - if A₀.hasArc u v then 1 else 0
    obtain ⟨c', hc'_sum, hc'_cap⟩ := edmonds_integral_arborescence_packing s k w'
      (fun S hS => by simpa [w'] using hA₀_cut S hS)
    refine ⟨fun A => c' A + if A = A₀ then 1 else 0, ?_, ?_⟩
    · rw [Finset.sum_add_distrib, hc'_sum]
      simp
    · intro u v
      have hsplit : (∑ A : SArb V s, if A.hasArc u v then c' A + if A = A₀ then 1 else 0 else 0) =
          (∑ A : SArb V s, if A.hasArc u v then c' A else 0) +
            (if A₀.hasArc u v then 1 else 0) := by
        have h1 : ∀ A : SArb V s,
            (if A.hasArc u v then c' A + if A = A₀ then 1 else 0 else 0) =
            (if A.hasArc u v then c' A else 0) +
              (if A = A₀ then (if A₀.hasArc u v then 1 else 0) else 0) := by
          intro A
          by_cases hEq : A = A₀
          · subst hEq; split_ifs <;> simp
          · simp [hEq]
        simp_rw [h1, Finset.sum_add_distrib]
        simp
      rw [hsplit]
      have hcap := hc'_cap u v
      dsimp only [w'] at hcap
      by_cases harc : A₀.hasArc u v
      · have hw1 := hA₀_le u v harc
        simp only [harc, ite_true] at hcap ⊢
        omega
      · simp only [harc, ite_false, Nat.sub_zero, add_zero] at hcap ⊢
        exact hcap

/-- A fractional `s`-arborescence packing on a real-weighted digraph `w : V → V → ℝ`: nonnegative
weights `x : SArb V s → ℝ` whose total load on every directed arc `(u, v)` is at most `w u v`.
(`main.tex:240-245`) -/
def IsFractionalArbPacking {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (s : V)
    (x : SArb V s → ℝ) : Prop :=
  (∀ A : SArb V s, 0 ≤ x A) ∧
    ∀ u v : V, (∑ A : SArb V s, if A.hasArc u v then x A else 0) ≤ w u v

/-- Nonnegativity of weights in a fractional `s`-arborescence packing. -/
theorem IsFractionalArbPacking.nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → V → ℝ} {s : V} {x : SArb V s → ℝ} (hx : IsFractionalArbPacking w s x)
    (A : SArb V s) : 0 ≤ x A :=
  hx.1 A

/-- Per-arc capacity bound in a fractional `s`-arborescence packing. -/
theorem IsFractionalArbPacking.arc_load_le {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → V → ℝ} {s : V} {x : SArb V s → ℝ} (hx : IsFractionalArbPacking w s x)
    (u v : V) : (∑ A : SArb V s, if A.hasArc u v then x A else 0) ≤ w u v :=
  hx.2 u v

/-- Total value `∑ A, x A` of a fractional `s`-arborescence packing `x`. (`main.tex:245`) -/
noncomputable def packingValue {V : Type*} [Fintype V] {s : V} (x : SArb V s → ℝ) : ℝ :=
  ∑ A : SArb V s, x A

/-- Sum formula for `packingValue`. -/
theorem packingValue_eq_sum {V : Type*} [Fintype V] {s : V} (x : SArb V s → ℝ) :
    packingValue x = ∑ A : SArb V s, x A := by
  rfl

/-- Weak duality: every fractional `s`-arborescence packing has value at most the weight of every
`s`-cut, and hence at most `sMinCutReal w s`. -/
theorem packingValue_le_cutWeight {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → V → ℝ} {s : V} {x : SArb V s → ℝ} (hx : IsFractionalArbPacking w s x)
    {S : Finset V} (hS : IsSCut s S) :
    packingValue x ≤ cutWeight w S := by
  have hone : ∀ A : SArb V s,
      (1 : ℝ) ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, if A.hasArc u v then (1 : ℝ) else 0 := by
    intro A
    obtain ⟨t, ht⟩ := hS.exists_notMem
    obtain ⟨u, v, hadj, huS, hvS⟩ :=
      exists_crossing_arc_of_isSArborescence A.isSArborescence (isSCut_iff.mp hS).1 ht
    have harc : A.hasArc u v := (A.toDigraph_adj_iff u v).mp hadj
    have hinner : (1 : ℝ) ≤ ∑ v' ∈ Finset.univ \ S, if A.hasArc u v' then (1 : ℝ) else 0 := by
      have hv_mem : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvS⟩
      calc
        (1 : ℝ) = if A.hasArc u v then (1 : ℝ) else 0 := by simp [harc]
        _ ≤ ∑ v' ∈ Finset.univ \ S, if A.hasArc u v' then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun v' => if A.hasArc u v' then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hv_mem
    exact hinner.trans (Finset.single_le_sum
      (f := fun u' => ∑ v' ∈ Finset.univ \ S, if A.hasArc u' v' then (1 : ℝ) else 0)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) huS)
  calc
    packingValue x = ∑ A : SArb V s, x A * 1 := by simp [packingValue]
    _ ≤ ∑ A : SArb V s, x A *
        (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, if A.hasArc u v then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hone A) (hx.1 A)
    _ = ∑ A : SArb V s, ∑ u ∈ S, ∑ v ∈ Finset.univ \ S,
        if A.hasArc u v then x A else 0 := by
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    _ = ∑ u ∈ S, ∑ v ∈ Finset.univ \ S,
        ∑ A : SArb V s, if A.hasArc u v then x A else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, w u v :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hx.2 u v
    _ = cutWeight w S := rfl

/-- Weak duality against the minimum real `s`-cut value `sMinCutReal w s`. -/
theorem packingValue_le_sMinCutReal {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) {w : V → V → ℝ} {s : V} {x : SArb V s → ℝ}
    (hx : IsFractionalArbPacking w s x) :
    packingValue x ≤ sMinCutReal w s := by
  obtain ⟨S, hS_cut, hS_eq⟩ := exists_sMinCutReal_achiever hcard w s
  rw [← hS_eq]
  exact packingValue_le_cutWeight hx hS_cut

/-- **Lemma (Corollary 2.1 of [Gabow1995], `main.tex:259-261`)**:
For any digraph on a finite vertex set `V` with `|V| ≥ 2` and nonnegative real arc weights
`w : V → V → ℝ`, there exists a fractional `s`-arborescence packing whose value equals the minimum
`s`-cut value `sMinCutReal w s`, and every fractional `s`-arborescence packing has value at most
`sMinCutReal w s`. -/
theorem lemma_gabow_duality {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (w : V → V → ℝ) (hw : ∀ u v, 0 ≤ w u v) (s : V) :
    (∃ x : SArb V s → ℝ, IsFractionalArbPacking w s x ∧ packingValue x = sMinCutReal w s) ∧
      (∀ x : SArb V s → ℝ, IsFractionalArbPacking w s x → packingValue x ≤ sMinCutReal w s) := by
  refine ⟨?_, fun x hx => packingValue_le_sMinCutReal hcard hx⟩
  set lam : ℝ := sMinCutReal w s
  have hlam_nn : 0 ≤ lam := by
    obtain ⟨S, _, hS_eq⟩ := exists_sMinCutReal_achiever hcard w s
    dsimp only [lam]
    rw [← hS_eq]
    exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hw u v
  -- Approximate `w` from below by integral weights `wInt M u v = ⌊(M + 1) * w u v⌋₊`
  let wInt : ℕ → V → V → ℕ := fun M u v => ⌊((M + 1 : ℕ) : ℝ) * w u v⌋₊
  have hpackM : ∀ M : ℕ, ∃ x : SArb V s → ℝ,
      IsFractionalArbPacking w s x ∧
      lam - ((Fintype.card V : ℝ) ^ 2) / ((M + 1 : ℕ) : ℝ) ≤ packingValue x := by
    intro M
    have hM_pos : (0 : ℝ) < (M + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos M)
    set kM : ℕ := sMinCutValue (wInt M) s
    have hcut_kM : ∀ S : Finset V, IsSCut s S → kM ≤ cutWeight (wInt M) S :=
      fun S hS => sMinCutValue_le_cutWeight (wInt M) hS
    obtain ⟨c, hc_sum, hc_cap⟩ := edmonds_integral_arborescence_packing s kM (wInt M) hcut_kM
    let x : SArb V s → ℝ := fun A => (c A : ℝ) / ((M + 1 : ℕ) : ℝ)
    have hx_pack : IsFractionalArbPacking w s x := by
      refine ⟨fun A => by positivity, fun u v => ?_⟩
      have hsum_eq : (∑ A : SArb V s, if A.hasArc u v then x A else 0) =
          ((∑ A : SArb V s, if A.hasArc u v then c A else 0 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun A _ => by split_ifs <;> simp [x]
      rw [hsum_eq, div_le_iff₀ hM_pos]
      have h1 : ((∑ A : SArb V s, if A.hasArc u v then c A else 0 : ℕ) : ℝ) ≤
          (wInt M u v : ℝ) := by exact_mod_cast hc_cap u v
      have h2 : (wInt M u v : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * w u v :=
        Nat.floor_le (mul_nonneg hM_pos.le (hw u v))
      linarith
    have hval_eq : packingValue x = (kM : ℝ) / ((M + 1 : ℕ) : ℝ) := by
      simp [packingValue, x, ← Finset.sum_div, ← Nat.cast_sum, hc_sum]
    -- Show `kM / (M + 1) ≥ lam - n^2 / (M + 1)`
    obtain ⟨S₀, hS₀_cut, hS₀_eq⟩ := exists_sMinCutValue_achiever hcard (wInt M) s
    have hlam_le_S₀ : lam ≤ cutWeight w S₀ := sMinCutReal_le_cutWeight w hS₀_cut
    have hcut_diff : ((M + 1 : ℕ) : ℝ) * cutWeight w S₀ - (Fintype.card V : ℝ) ^ 2 ≤
        ((cutWeight (wInt M) S₀ : ℕ) : ℝ) := by
      have hsum_gt : ((M + 1 : ℕ) : ℝ) * cutWeight w S₀ -
          ((S₀.card * (Finset.univ \ S₀).card : ℕ) : ℝ) ≤
          ((cutWeight (wInt M) S₀ : ℕ) : ℝ) := by
        rw [cutWeight, cutWeight, Nat.cast_sum, Finset.mul_sum]
        have hcard_eq : ((S₀.card * (Finset.univ \ S₀).card : ℕ) : ℝ) =
            ∑ _u ∈ S₀, ∑ _v ∈ Finset.univ \ S₀, (1 : ℝ) := by
          simp [Nat.cast_mul]
        rw [hcard_eq, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun u _ => ?_
        rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun v _ => ?_
        have hlt := Nat.lt_floor_add_one (((M + 1 : ℕ) : ℝ) * w u v)
        dsimp only [wInt]
        linarith
      have hprod_le : ((S₀.card * (Finset.univ \ S₀).card : ℕ) : ℝ) ≤
          (Fintype.card V : ℝ) ^ 2 := by
        have h1 : S₀.card ≤ Fintype.card V := Finset.card_le_univ S₀
        have h2 : (Finset.univ \ S₀).card ≤ Fintype.card V := Finset.card_le_univ _
        have hnat : S₀.card * (Finset.univ \ S₀).card ≤ Fintype.card V * Fintype.card V :=
          Nat.mul_le_mul h1 h2
        have hR : ((S₀.card * (Finset.univ \ S₀).card : ℕ) : ℝ) ≤
            ((Fintype.card V * Fintype.card V : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [sq, Nat.cast_mul] using hR
      linarith
    have hval_ge : lam - ((Fintype.card V : ℝ) ^ 2) / ((M + 1 : ℕ) : ℝ) ≤ packingValue x := by
      rw [hval_eq]
      dsimp only [kM]
      rw [← hS₀_eq, le_div_iff₀ hM_pos]
      have hmul : ((M + 1 : ℕ) : ℝ) * lam ≤ ((M + 1 : ℕ) : ℝ) * cutWeight w S₀ :=
        mul_le_mul_of_nonneg_left hlam_le_S₀ hM_pos.le
      have hcancel : (lam - (Fintype.card V : ℝ) ^ 2 / ((M + 1 : ℕ) : ℝ)) *
          ((M + 1 : ℕ) : ℝ) =
          ((M + 1 : ℕ) : ℝ) * lam - (Fintype.card V : ℝ) ^ 2 := by
        field_simp
      linarith
    exact ⟨x, hx_pack, hval_ge⟩
  choose xSeq hxSeq_pack hxSeq_val using hpackM
  -- Every `xSeq M` lies in the compact box `[0, lam]^{SArb V s}`
  let K : Set (SArb V s → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 lam)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hxSeq_mem : ∀ M : ℕ, xSeq M ∈ K := by
    intro M A _
    refine ⟨(hxSeq_pack M).1 A, ?_⟩
    have hle : xSeq M A ≤ packingValue (xSeq M) :=
      Finset.single_le_sum (fun B _ => (hxSeq_pack M).1 B) (Finset.mem_univ A)
    exact hle.trans (packingValue_le_sMinCutReal hcard (hxSeq_pack M))
  obtain ⟨x, hxK, φ, hφ_mono, hx_tendsto⟩ := hK_compact.tendsto_subseq hxSeq_mem
  have hx_coord : ∀ A : SArb V s, Tendsto (fun k => xSeq (φ k) A) atTop (𝓝 (x A)) := fun A =>
    (continuous_apply A).continuousAt.tendsto.comp hx_tendsto
  have tendsto_finset_sum_real : ∀ (t : Finset (SArb V s)) (g : SArb V s → ℕ → ℝ)
      (L : SArb V s → ℝ), (∀ i ∈ t, Tendsto (g i) atTop (𝓝 (L i))) →
      Tendsto (fun k => ∑ i ∈ t, g i k) atTop (𝓝 (∑ i ∈ t, L i)) := by
    intro t
    induction t using Finset.cons_induction with
    | empty => intro _ _ _; simp
    | cons a s ha ih =>
      intro g L hg
      simpa [Finset.sum_cons] using (hg a (Finset.mem_cons_self a s)).add
        (ih g L fun i hi => hg i (Finset.mem_cons_of_mem hi))
  refine ⟨x, ⟨fun A => (hxK A (Set.mem_univ A)).1, fun u v => ?_⟩, ?_⟩
  · have htend : Tendsto
        (fun k => ∑ A : SArb V s, if A.hasArc u v then xSeq (φ k) A else 0)
        atTop
        (𝓝 (∑ A : SArb V s, if A.hasArc u v then x A else 0)) := by
      refine tendsto_finset_sum_real Finset.univ _ _ fun A _ => ?_
      by_cases harc : A.hasArc u v
      · simpa [harc] using hx_coord A
      · simp [harc]
    exact le_of_tendsto htend (Eventually.of_forall fun k => (hxSeq_pack (φ k)).2 u v)
  · have htend_val : Tendsto (fun k => packingValue (xSeq (φ k))) atTop (𝓝 (packingValue x)) :=
      tendsto_finset_sum_real Finset.univ _ _ fun A _ => hx_coord A
    have hupper : packingValue x ≤ lam :=
      le_of_tendsto htend_val (Eventually.of_forall fun k =>
        packingValue_le_sMinCutReal hcard (hxSeq_pack (φ k)))
    have hlower : lam ≤ packingValue x := by
      have htend_lo : Tendsto
          (fun k : ℕ => lam - ((Fintype.card V : ℝ) ^ 2) / ((φ k + 1 : ℕ) : ℝ))
          atTop (𝓝 lam) := by
        have h1 : Tendsto (fun k : ℕ => ((φ k + 1 : ℕ) : ℝ)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).comp
            hφ_mono.tendsto_atTop
        have h2 : Tendsto (fun k : ℕ => ((Fintype.card V : ℝ) ^ 2) / ((φ k + 1 : ℕ) : ℝ))
            atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop h1
        simpa using tendsto_const_nhds.sub h2
      exact le_of_tendsto_of_tendsto htend_lo htend_val
        (Eventually.of_forall fun k => hxSeq_val (φ k))
    exact le_antisymm hupper hlower

end EdmondsGabowDuality

end Papers.arxiv_2104_07898
