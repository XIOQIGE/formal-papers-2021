module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenjian Lu and Igor C. Oliveira, "An
   Efficient Coding Theorem via Probabilistic Representations and Its Applications",
   lipics-icalp-2021-94, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.94. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Foundations.Combinatorics.Expander.Contraction
public import CslibFrontier.Foundations.Combinatorics.Expander.VisitCount
public import CslibFrontier.Probability.Chernoff
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Combinatorics.SpectralGraph.GabberGalil
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Combinatorics.Expander.Reindex
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Technical Tools: Entropy, Chernoff Bounds, and Strongly Explicit Expanders

This module formalizes Section 2 (Definitions 8–9 and Theorems 10, 12, and 13) of
*An Efficient Coding Theorem via Probabilistic Representations and Its Applications*
(`lipics-icalp-2021-94`, doi:10.4230/LIPIcs.ICALP.2021.94):

* **Definition 8 (Entropy)**: `entropy`, recalling `Cslib.Probability.PMF.entropy`.
* **Definition 9 (Expander Graph)**: `IsExpander` on regular undirected multigraphs via
  `Cslib.RotationMap` (spectral expansion `≤ λ`).
* **Theorem 10 (Chernoff Bound)**: `theorem_10_upper` and `theorem_10_lower`, exact
  multiplicative upper and lower Chernoff bounds for sums of independent `0/1` random variables.
* **Theorem 12 ((Strongly) Explicit Expander Graphs)**: `stronglyExplicitExpander` and
  `theorem_12_stronglyExplicitExpander`, constructing a constant-degree (`d = 64`) expander
  family `{G_m}` for all `m` via contracted Gabber–Galil graphs on `ZMod k × ZMod k`,
  whose neighbor map is computable in time polynomial in `log m` (`encNat`).
* **Theorem 13 (Expander Chernoff Bound)**: `theorem_13_expanderChernoff`, Gillman's exact
  one-sided expander Chernoff bound `exp (-(1 - λ) α² t / 4)` for `{0, 1}`-valued functions.
-/

public section

namespace Papers.lipics_icalp_2021_94

open Finset Real
open Cslib Cslib.RotationMap Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators

/-! ### Definitions 8 and 9: Entropy and Expander Graphs -/

/-- Definition 8 (Entropy): binary Shannon entropy `H(D)` of a finite discrete probability
distribution, recalling `Cslib.Probability.PMF.entropy`. -/
noncomputable abbrev entropy {α : Type*} [Fintype α] (D : PMF α) : ℝ :=
  Cslib.Probability.PMF.entropy D

/-- Definition 9 (Expander Graph): an `m`-vertex `d`-regular undirected graph (represented by a
`Cslib.RotationMap`) whose normalized adjacency matrix has second largest eigenvalue in absolute
value at most `λ`. -/
def IsExpander {V D : Type*} [Fintype V] [Fintype D]
    (G : RotationMap V D) (m d : ℕ) (lam : ℝ) : Prop :=
  Fintype.card V = m ∧ Fintype.card D = d ∧ G.spectralExpansion ≤ lam

theorem isExpander_iff {V D : Type*} [Fintype V] [Fintype D]
    (G : RotationMap V D) (m d : ℕ) (lam : ℝ) :
    IsExpander G m d lam ↔
      Fintype.card V = m ∧ Fintype.card D = d ∧ G.spectralExpansion ≤ lam :=
  Iff.rfl

/-! ### Theorem 10: Multiplicative Chernoff Bounds -/

section Theorem10

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Theorem 10(i) (Chernoff upper tail): for independent `[0, 1]`-valued (in particular `{0, 1}`)
random variables with `μ ≥ E[X]` and `γ > 0`,
`Pr[X ≥ (1 + γ) μ] ≤ (e^γ / (1 + γ)^(1 + γ))^μ`. -/
theorem theorem_10_upper (p : ∀ i, PMF (α i)) (X : ∀ i, α i → ℝ)
    (hX : ∀ i a, a ∈ (p i).support → X i a ∈ Set.Icc (0 : ℝ) 1)
    {μ γ : ℝ} (hγ : 0 < γ) (hμ : ∑ i, ∑ a, (p i a).toReal * X i a ≤ μ) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | (1 + γ) * μ ≤ ∑ i, X i (ω i)}).toReal ≤
      (Real.exp γ / (1 + γ) ^ (1 + γ)) ^ μ := by
  have h1 : 0 < 1 + γ := by linarith
  have hbase : 0 < Real.exp γ / (1 + γ) ^ (1 + γ) :=
    div_pos (Real.exp_pos γ) (Real.rpow_pos_of_pos h1 _)
  have heq :
      Real.exp (μ * (γ - (1 + γ) * Real.log (1 + γ))) =
        (Real.exp γ / (1 + γ) ^ (1 + γ)) ^ μ := by
    rw [Real.rpow_def_of_pos hbase, Real.log_div (Real.exp_pos γ).ne'
      (Real.rpow_pos_of_pos h1 _).ne', Real.log_exp, Real.log_rpow h1, mul_comm]
  rw [← heq]
  exact Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log p X hX hμ hγ.le

/-- Theorem 10(ii) (Chernoff lower tail): for independent `[0, 1]`-valued (in particular `{0, 1}`)
random variables with `μ ≤ E[X]` and `0 < γ ≤ 1`,
`Pr[X ≤ (1 - γ) μ] ≤ (e^(-γ) / (1 - γ)^(1 - γ))^μ`. -/
theorem theorem_10_lower (p : ∀ i, PMF (α i)) (X : ∀ i, α i → ℝ)
    (hX : ∀ i a, a ∈ (p i).support → X i a ∈ Set.Icc (0 : ℝ) 1)
    {μ γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hμ : μ ≤ ∑ i, ∑ a, (p i a).toReal * X i a) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | ∑ i, X i (ω i) ≤ (1 - γ) * μ}).toReal ≤
      (Real.exp (-γ) / (1 - γ) ^ (1 - γ)) ^ μ := by
  rcases eq_or_lt_of_le hγ1 with rfl | hγlt
  · -- Edge case `γ = 1`: `0 ^ 0 = 1`, bound reduces to `exp (-μ)`.
    simp only [sub_self, zero_mul, Real.rpow_zero, div_one]
    have hpow : (Real.exp (-1)) ^ μ = Real.exp (-μ) := by
      rw [← Real.exp_mul]; ring_nf
    rw [hpow]
    have hmean : 0 ≤ ∑ i, ∑ a, (p i a).toReal * X i a := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => ?_
      by_cases ha : a ∈ (p i).support
      · exact mul_nonneg ENNReal.toReal_nonneg (hX i a ha).1
      · rw [(PMF.apply_eq_zero_iff (p i) a).mpr ha, ENNReal.toReal_zero, zero_mul]
    -- Apply `pi_sum_le_le_exp` for arbitrary `t < 0` and pass to the limit `t → -∞`.
    have hbound : ∀ n : ℕ, ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | ∑ i, X i (ω i) ≤ 0}).toReal ≤
        Real.exp ((∑ i, ∑ a, (p i a).toReal * X i a) * (Real.exp (-(n : ℝ)) - 1)) := by
      intro n
      have h := Cslib.Probability.PMF.pi_sum_le_le_exp p X hX (t := -(n : ℝ))
        (neg_nonpos.mpr (Nat.cast_nonneg n)) 0
      simpa only [mul_zero, zero_add] using h
    refine le_trans ?_ (Real.exp_le_exp.mpr (neg_le_neg hμ))
    by_contra hlt
    push Not at hlt
    set mean := ∑ i, ∑ a, (p i a).toReal * X i a
    set lhs := ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | ∑ i, X i (ω i) ≤ 0}).toReal
    have hlt' : Real.exp (-mean) < lhs := hlt
    have hlim : Filter.Tendsto (fun n : ℕ => Real.exp (mean * (Real.exp (-(n : ℝ)) - 1)))
        Filter.atTop (nhds (Real.exp (-mean))) := by
      have hexp : Filter.Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      have hsub : Filter.Tendsto (fun n : ℕ => mean * (Real.exp (-(n : ℝ)) - 1))
          Filter.atTop (nhds (-mean)) := by
        simpa only [zero_sub, mul_neg, mul_one] using (hexp.sub_const 1).const_mul mean
      exact (Real.continuous_exp.tendsto _).comp hsub
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hlt')).exists
    exact not_lt_of_ge (hbound n) hn
  · have h1m : 0 < 1 - γ := sub_pos.mpr hγlt
    have ht : Real.log (1 - γ) ≤ 0 := Real.log_nonpos h1m.le (by linarith)
    have hbase : 0 < Real.exp (-γ) / (1 - γ) ^ (1 - γ) :=
      div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h1m _)
    have heq :
        Real.exp (μ * (-γ - (1 - γ) * Real.log (1 - γ))) =
          (Real.exp (-γ) / (1 - γ) ^ (1 - γ)) ^ μ := by
      rw [Real.rpow_def_of_pos hbase, Real.log_div (Real.exp_pos _).ne'
        (Real.rpow_pos_of_pos h1m _).ne', Real.log_exp, Real.log_rpow h1m, mul_comm]
    rw [← heq]
    refine (Cslib.Probability.PMF.pi_sum_le_le_exp p X hX ht ((1 - γ) * μ)).trans ?_
    rw [Real.exp_log h1m, Real.exp_le_exp]
    have hsub : (1 - γ) - 1 = -γ := by ring
    rw [hsub]
    have hmul : (∑ i, ∑ a, (p i a).toReal * X i a) * (-γ) ≤ μ * (-γ) :=
      mul_le_mul_of_nonpos_right hμ (by linarith)
    linarith

end Theorem10

/-! ### Theorem 13: Exact Gillman Expander Chernoff Bound (`1 / 4` Constant) -/

section Theorem13

private theorem exp_le_one_add_sq_of_mem_Icc {x : ℝ} (hx0 : -1 / 2 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have habs : |x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h := Real.abs_exp_sub_one_sub_id_le habs
  linarith [(abs_le.mp h).2]

private theorem exp_le_one_add_half_sq_add_cube_div_three {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 3 := by
  have hbd := Real.exp_bound (x := x) (n := 3) (by rw [abs_of_nonneg hx0]; linarith) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_ofNat, pow_zero, div_one, pow_one, zero_add] at hbd
  have habs := (abs_le.mp hbd).2
  rw [abs_of_nonneg hx0] at habs
  have h3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
  linarith

private theorem exp_le_one_add_four_thirds_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + (4 / 3) * x := by
  have h := exp_le_one_add_half_sq_add_cube_div_three hx0 hx1
  nlinarith [sq_nonneg x]

private theorem cs_two_by_two {A B C D u v : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) :
    (Real.sqrt A * u + Real.sqrt B * v) ^ 2 ≤ (A / C + B / D) * (C * u ^ 2 + D * v ^ 2) := by
  have h1 : Real.sqrt (B * C / D) ^ 2 = B * C / D := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (A * D / C) ^ 2 = A * D / C := Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt (B * C / D) * Real.sqrt (A * D / C) = Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul hA.le]
    congr 1
    field_simp [hC.ne', hD.ne']
  have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB.le
  have hnn : 0 ≤ (Real.sqrt (B * C / D) * u - Real.sqrt (A * D / C) * v) ^ 2 := sq_nonneg _
  have hid :
      (A / C + B / D) * (C * u ^ 2 + D * v ^ 2) - (Real.sqrt A * u + Real.sqrt B * v) ^ 2 =
        (Real.sqrt (B * C / D) * u - Real.sqrt (A * D / C) * v) ^ 2 := by
    have h4 : (A / C + B / D) * (C * u ^ 2 + D * v ^ 2) =
        A * u ^ 2 + (A * D / C) * v ^ 2 + (B * C / D) * u ^ 2 + B * v ^ 2 := by
      field_simp [hC.ne', hD.ne']; ring
    rw [h4]
    linear_combination -(u ^ 2) * h1 - (v ^ 2) * h2 + (2 * u * v) * h3 -
      (u ^ 2) * hsqA - (v ^ 2) * hsqB
  linarith

private theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

/-- Core scalar inequality for Gillman's 2×2 Rayleigh bound: for `s = 1 - λ ∈ (0, 1]`,
`0 ≤ r ≤ s / 2`, `p ∈ [0, 1]`, `q = 1 - p`, `a = exp (r p)`, `b = exp (-r q)`,
`R = exp (r² / s)`, we have `(1 - λ) R (R - (q a + p b)) + λ (R - a)(R - b) ≥ 0`. -/
private theorem gillman_quadratic_nonneg {s r p : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hr0 : 0 ≤ r) (hrs : r ≤ s / 2)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q := 1 - p
    let a := Real.exp (r * p)
    let b := Real.exp (-r * q)
    let R := Real.exp (r ^ 2 / s)
    0 ≤ s * R * (R - (q * a + p * b)) + (1 - s) * (R - a) * (R - b) := by
  intro q a b R
  have hq0 : 0 ≤ q := sub_nonneg.mpr hp1
  have hq1 : q ≤ 1 := by linarith
  have hr12 : r ≤ 1 / 2 := by linarith
  have hM : q * a + p * b ≤ 1 + (2 / 3) * p * q * r ^ 2 := by
    have ha : a ≤ 1 + r * p + (r * p) ^ 2 / 2 + (r * p) ^ 3 / 3 :=
      exp_le_one_add_half_sq_add_cube_div_three (mul_nonneg hr0 hp0) (by nlinarith)
    have hb : b ≤ 1 - r * q + (r * q) ^ 2 / 2 := by
      dsimp only [b]
      rw [show -r * q = -(r * q) by ring]
      exact Real.exp_neg_le_one_sub_add_sq_div_two (mul_nonneg hr0 hq0)
    have hcomb : q * a + p * b ≤
        q * (1 + r * p + (r * p) ^ 2 / 2 + (r * p) ^ 3 / 3) +
        p * (1 - r * q + (r * q) ^ 2 / 2) :=
      add_le_add (mul_le_mul_of_nonneg_left ha hq0) (mul_le_mul_of_nonneg_left hb hp0)
    have hid :
        q * (1 + r * p + (r * p) ^ 2 / 2 + (r * p) ^ 3 / 3) +
          p * (1 - r * q + (r * q) ^ 2 / 2) =
        1 + p * q * r ^ 2 * (1 / 2 + r * p ^ 2 / 3) := by
      simp only [q]; ring
    rw [hid] at hcomb
    have hcoeff : 1 / 2 + r * p ^ 2 / 3 ≤ 2 / 3 := by nlinarith [sq_nonneg p]
    have hpqr : 0 ≤ p * q * r ^ 2 := by positivity
    nlinarith
  have hR_ge : 1 + r ^ 2 / s ≤ R := by
    have := Real.add_one_le_exp (r ^ 2 / s)
    linarith
  have hx_ge : (5 / 6) * (r ^ 2 / s) ≤ R - (q * a + p * b) := by
    have hpq : p * q ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hr2s : r ^ 2 ≤ r ^ 2 / s := le_div_self (sq_nonneg r) hs0 hs1
    nlinarith
  have hF_id :
      s * R * (R - (q * a + p * b)) + (1 - s) * (R - a) * (R - b) =
        (R - (q * a + p * b)) * (R - (1 - s) * (p * a + q * b)) -
          (1 - s) * p * q * (a - b) ^ 2 := by
    simp only [q]; ring
  rw [hF_id]
  have hpaqb : p * a + q * b ≤ 1 + (2 / 3) * p * s := by
    have ha_le : a ≤ 1 + (4 / 3) * r * p := by
      have h := exp_le_one_add_four_thirds_mul (mul_nonneg hr0 hp0) (by nlinarith)
      linarith
    have hb_le : b ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hsum : p * a + q * b ≤ p * (1 + (4 / 3) * r * p) + q * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left ha_le hp0) (mul_le_mul_of_nonneg_left hb_le hq0)
    have hp2 : p ^ 2 ≤ p := by nlinarith
    have hrp : r * p ^ 2 ≤ (s / 2) * p := by nlinarith
    have hqadd : p * 1 + q * 1 = 1 := by simp only [q]; ring
    nlinarith
  have hbracket : s * (1 - (2 / 3) * p) ≤ R - (1 - s) * (p * a + q * b) := by
    have hR1 : 1 ≤ R := Real.one_le_exp (by positivity)
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
    have hmul : (1 - s) * (p * a + q * b) ≤ (1 - s) * (1 + (2 / 3) * p * s) :=
      mul_le_mul_of_nonneg_left hpaqb h1s
    nlinarith [mul_nonneg hs0.le hp0]
  have hab_le : a - b ≤ r * a := by
    have hfactor : a - b = a * (1 - Real.exp (-r)) := by
      rw [show a * (1 - Real.exp (-r)) = a - a * Real.exp (-r) by ring]
      congr 1
      dsimp only [a, b, q]
      rw [← Real.exp_add]
      congr 1; ring
    rw [hfactor]
    have h1me : 1 - Real.exp (-r) ≤ r := by linarith [Real.add_one_le_exp (-r)]
    have ha_pos : 0 ≤ a := (Real.exp_pos _).le
    nlinarith
  have hab_nonneg : 0 ≤ a - b := by
    dsimp only [a, b]
    have : -r * q ≤ r * p := by nlinarith
    linarith [Real.exp_le_exp.mpr this]
  -- Key estimate: `(1 - s) * a^2 ≤ exp (-s) * exp (s * p) = exp (-s * q) ≤ 1`.
  have h1s_a2 : (1 - s) * a ^ 2 ≤ 1 := by
    have h1s_exp : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
    have ha2_eq : a ^ 2 = Real.exp (2 * r * p) := by
      dsimp only [a]; rw [← Real.exp_nat_mul]; congr 1; ring
    have ha2_le : a ^ 2 ≤ Real.exp (s * p) := by
      rw [ha2_eq]; exact Real.exp_le_exp.mpr (by nlinarith)
    calc (1 - s) * a ^ 2
        ≤ Real.exp (-s) * Real.exp (s * p) :=
          mul_le_mul h1s_exp ha2_le (sq_nonneg a) (Real.exp_pos _).le
      _ = Real.exp (-s * q) := by rw [← Real.exp_add]; congr 1; dsimp only [q]; ring
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hterm1 : (5 / 6) * (1 - (2 / 3) * p) * r ^ 2 ≤
      (R - (q * a + p * b)) * (R - (1 - s) * (p * a + q * b)) := by
    have hbr_nn : 0 ≤ s * (1 - (2 / 3) * p) := mul_nonneg hs0.le (by linarith)
    have hmul := mul_le_mul hx_ge hbracket hbr_nn
      (le_trans (by positivity) hx_ge)
    have hsimp : (5 / 6) * (r ^ 2 / s) * (s * (1 - (2 / 3) * p)) =
        (5 / 6) * (1 - (2 / 3) * p) * r ^ 2 := by
      field_simp
    linarith
  have hterm2 : (1 - s) * p * q * (a - b) ^ 2 ≤ p * q * r ^ 2 := by
    have hpq_nn : 0 ≤ p * q := mul_nonneg hp0 hq0
    have h1s_nn : 0 ≤ 1 - s := sub_nonneg.mpr hs1
    have hab_sq : (a - b) ^ 2 ≤ r ^ 2 * a ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ hab_nonneg hab_le 2
    calc (1 - s) * p * q * (a - b) ^ 2
        ≤ (1 - s) * p * q * (r ^ 2 * a ^ 2) :=
          mul_le_mul_of_nonneg_left hab_sq (mul_nonneg (mul_nonneg h1s_nn hp0) hq0)
      _ = ((1 - s) * a ^ 2) * (p * q * r ^ 2) := by ring
      _ ≤ 1 * (p * q * r ^ 2) :=
          mul_le_mul_of_nonneg_right h1s_a2 (mul_nonneg hpq_nn (sq_nonneg r))
      _ = p * q * r ^ 2 := one_mul _
  have hpq : p * q ≤ 1 / 4 := by dsimp only [q]; nlinarith [sq_nonneg (p - 1 / 2)]
  have h56 : (5 / 18 : ℝ) ≤ (5 / 6) * (1 - (2 / 3) * p) := by linarith
  have hcmp : p * q * r ^ 2 ≤ (5 / 6) * (1 - (2 / 3) * p) * r ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg r)
  linarith

/-- Elementary symmetric-operator norm bound: if `T` is symmetric with respect to `𝔼` and
`|𝔼 (x * T x)| ≤ R * 𝔼 (x^2)` for all `x`, then `𝔼 ((T x)^2) ≤ R^2 * 𝔼 (x^2)`. -/
private theorem expect_sq_apply_le_of_symmetric {V : Type*} [Fintype V]
    (T : (V → ℝ) →ₗ[ℝ] (V → ℝ))
    (hsym : ∀ x y : V → ℝ, 𝔼 v, x v * T y v = 𝔼 v, T x v * y v)
    {R : ℝ}
    (hquad : ∀ x : V → ℝ, |𝔼 v, x v * T x v| ≤ R * 𝔼 v, x v ^ 2)
    (x : V → ℝ) :
    𝔼 v, T x v ^ 2 ≤ R ^ 2 * 𝔼 v, x v ^ 2 := by
  have hTx_nn : 0 ≤ 𝔼 v, T x v ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have hx_nn : 0 ≤ 𝔼 v, x v ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hTx_nn with hzero | hTx_pos
  · rw [← hzero]; positivity
  rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
  · -- If `𝔼 x^2 = 0`, then `x = 0`, so `T x = 0`.
    have hxv : x = 0 := by
      funext v
      have hle : (0 : ℝ) ≤ x v ^ 2 := sq_nonneg _
      by_contra hv
      have hpos : 0 < x v ^ 2 := sq_pos_of_ne_zero hv
      have hsum : 0 < 𝔼 u, x u ^ 2 := by
        rw [Fintype.expect_eq_sum_div_card]
        refine div_pos ?_ (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v⟩))
        exact Finset.sum_pos' (fun u _ => sq_nonneg _) ⟨v, Finset.mem_univ v, hpos⟩
      linarith
    simp [hxv] at hTx_pos
  set α : ℝ := Real.sqrt (𝔼 v, T x v ^ 2) / Real.sqrt (𝔼 v, x v ^ 2)
  have hα_pos : 0 < α := div_pos (Real.sqrt_pos.mpr hTx_pos) (Real.sqrt_pos.mpr hx_pos)
  have hα_sq : α ^ 2 * 𝔼 v, x v ^ 2 = 𝔼 v, T x v ^ 2 := by
    dsimp only [α]
    rw [div_pow, Real.sq_sqrt hTx_nn, Real.sq_sqrt hx_nn]
    field_simp [hx_pos.ne']
  set u : V → ℝ := α • x + T x
  set w : V → ℝ := α • x - T x
  have hu := (abs_le.mp (hquad u)).2
  have hw := (abs_le.mp (hquad w)).1
  have hsub : 𝔼 v, u v * T u v - 𝔼 v, w v * T w v = 4 * α * 𝔼 v, T x v ^ 2 := by
    have hTu : T u = α • T x + T (T x) := by simp [u, map_add, map_smul]
    have hTw : T w = α • T x - T (T x) := by simp [w, map_sub, map_smul]
    have hpt (v : V) :
        u v * T u v - w v * T w v =
          2 * α * (x v * T (T x) v + T x v * T x v) := by
      simp only [u, w, hTu, hTw, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [← expect_sub_distrib, hpt, ← mul_expect, expect_add_distrib]
    have hsym' : 𝔼 v, x v * T (T x) v = 𝔼 v, T x v * T x v := hsym x (T x)
    have hsq : 𝔼 v, T x v * T x v = 𝔼 v, T x v ^ 2 :=
      expect_congr rfl fun v _ => (sq (T x v)).symm
    rw [hsym', hsq]; ring
  have hpar : 𝔼 v, u v ^ 2 + 𝔼 v, w v ^ 2 = 4 * 𝔼 v, T x v ^ 2 := by
    have hpt (v : V) : u v ^ 2 + w v ^ 2 = 2 * (α ^ 2 * x v ^ 2 + T x v ^ 2) := by
      simp only [u, w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [← expect_add_distrib, expect_congr rfl fun v _ => hpt v, ← mul_expect,
      expect_add_distrib, ← mul_expect, hα_sq]
    ring
  have hα_le : α ≤ R := by
    have hRw : R * 𝔼 v, u v ^ 2 + R * 𝔼 v, w v ^ 2 = 4 * R * 𝔼 v, T x v ^ 2 := by
      rw [← mul_add, hpar]; ring
    have h4 : 4 * α * 𝔼 v, T x v ^ 2 ≤ 4 * R * 𝔼 v, T x v ^ 2 := by linarith
    nlinarith
  have hsq_le : α ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hα_pos.le hα_le 2
  nlinarith

/-- One-sided MGF bound for a `{0, 1}`-valued function on an expander walk with exact Gillman
constant `1 / (1 - λ)`. -/
private theorem expect_exp_mul_sum_walkAt_gillman {V D : Type*} [Fintype V] [Fintype D]
    [Nonempty D] (G : RotationMap V D) (f : V → Bool) {lam r : ℝ}
    (hlam : G.spectralExpansion ≤ lam) (hlam1 : lam < 1)
    (hr0 : 0 ≤ r) (hrs : r ≤ (1 - lam) / 2) (t : ℕ) :
    let μ : ℝ := 𝔼 v, if f v then (1 : ℝ) else 0
    let g : V → ℝ := fun v => μ - if f v then 1 else 0
    𝔼 p : V × (Fin t → D), Real.exp (r * ∑ i ∈ range (t + 1), g (G.walkAt p i)) ≤
      Real.exp (r ^ 2 * (t + 1) / (1 - lam)) := by
  intro μ g
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [univ_eq_empty, (Real.exp_pos _).le]
  set s : ℝ := 1 - lam
  have hs0 : 0 < s := sub_pos.mpr hlam1
  have hℓ0 : 0 ≤ G.spectralExpansion := G.spectralExpansion_nonneg
  have hlam0 : 0 ≤ lam := hℓ0.trans hlam
  have hs1 : s ≤ 1 := by linarith
  have hμ0 : 0 ≤ μ := expect_nonneg fun v _ => by split_ifs <;> norm_num
  have hμ1 : μ ≤ 1 := expect_le univ_nonempty fun v _ => by split_ifs <;> norm_num
  set P : V → ℝ := fun v => Real.exp (r * g v)
  set Dv : V → ℝ := fun v => Real.exp (r * g v / 2)
  have hDv_pos (v : V) : 0 < Dv v := Real.exp_pos _
  have hDv_sq (v : V) : Dv v ^ 2 = P v := by
    dsimp only [Dv, P]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hmgf : 𝔼 p : V × (Fin t → D), Real.exp (r * ∑ i ∈ range (t + 1), g (G.walkAt p i)) =
      𝔼 v, G.weightedWalk t (fun _ => P) v := by
    rw [G.expect_weightedWalk]
    exact expect_congr rfl fun p _ => by rw [mul_sum, Real.exp_sum]
  rw [hmgf]
  set R : ℝ := Real.exp (r ^ 2 / s)
  have hR_ge1 : 1 ≤ R := Real.one_le_exp (by positivity)
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  -- Define symmetric operator `T x v = Dv v * G.walk (Dv * x) v`.
  let T : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun x v => Dv v * G.walk (fun u => Dv u * x u) v
      map_add' := fun x y => by
        funext v
        have h : (fun u => Dv u * (x + y) u) = (fun u => Dv u * x u) + (fun u => Dv u * y u) :=
          funext fun u => by simp [mul_add]
        rw [h, map_add, Pi.add_apply, mul_add]; rfl
      map_smul' := fun c x => by
        funext v
        have h : (fun u => Dv u * (c • x) u) = c • (fun u => Dv u * x u) :=
          funext fun u => by simp; ring
        rw [h, map_smul, Pi.smul_apply, smul_eq_mul]; simp; ring }
  have hsym : ∀ x y : V → ℝ, 𝔼 v, x v * T y v = 𝔼 v, T x v * y v := fun x y => by
    have h1 : (fun v => x v * T y v) = fun v => (Dv v * x v) * G.walk (fun u => Dv u * y u) v :=
      funext fun v => by dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]; ring
    have h2 : (fun v => T x v * y v) = fun v => G.walk (fun u => Dv u * x u) v * (Dv v * y v) :=
      funext fun v => by dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]; ring
    rw [h1, h2]
    exact G.expect_mul_walk_comm _ _
  -- Show `|𝔼 (x * T x)| ≤ R * 𝔼 (x^2)` for all `x`.
  have hquad : ∀ x : V → ℝ, |𝔼 v, x v * T x v| ≤ R * 𝔼 v, x v ^ 2 := by
    intro x
    set y : V → ℝ := fun v => Dv v * x v
    set c : ℝ := 𝔼 v, y v
    set z : V → ℝ := fun v => y v - c
    have hz0 : 𝔼 v, z v = 0 := Fintype.expect_balance y
    have hwalk : 𝔼 v, x v * T x v = c ^ 2 + 𝔼 v, z v * G.walk z v := by
      have hxy : 𝔼 v, x v * T x v = 𝔼 v, y v * G.walk y v :=
        expect_congr rfl fun v _ => by
          dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk, y]; ring
      rw [hxy]
      have hy : y = (fun _ => c) + z := funext fun v => by simp [z]
      have hGy : G.walk y = (fun _ => c) + G.walk z := by
        rw [hy, map_add, G.walk_const]
      have hpt (v : V) :
          y v * G.walk y v = c ^ 2 + c * z v + c * G.walk z v + z v * G.walk z v := by
        rw [hGy, Pi.add_apply]; dsimp only [z]; ring
      simp only [hpt, expect_add_distrib, Fintype.expect_const, ← mul_expect, hz0,
        G.expect_walk_eq_zero hz0, mul_zero, add_zero]
    have hpyth : 𝔼 v, y v ^ 2 = c ^ 2 + 𝔼 v, z v ^ 2 := by
      have hpt (v : V) : y v ^ 2 = c ^ 2 + 2 * c * z v + z v ^ 2 := by dsimp only [z]; ring
      simp only [hpt, expect_add_distrib, Fintype.expect_const, ← mul_expect, hz0,
        mul_zero, add_zero]
    have hspec : |𝔼 v, z v * G.walk z v| ≤ lam * 𝔼 v, z v ^ 2 :=
      (G.abs_expect_mul_walk_le hz0).trans
        (mul_le_mul_of_nonneg_right hlam (expect_nonneg fun _ _ => sq_nonneg _))
    have hstep1 : |𝔼 v, x v * T x v| ≤ s * c ^ 2 + lam * 𝔼 v, y v ^ 2 := by
      have habs : |c ^ 2 + 𝔼 v, z v * G.walk z v| ≤ c ^ 2 + |𝔼 v, z v * G.walk z v| := by
        calc |c ^ 2 + 𝔼 v, z v * G.walk z v|
            ≤ |c ^ 2| + |𝔼 v, z v * G.walk z v| := abs_add_le _ _
          _ = c ^ 2 + |𝔼 v, z v * G.walk z v| := by rw [abs_of_nonneg (sq_nonneg _)]
      have hs_eq : s = 1 - lam := rfl
      rw [hwalk]
      nlinarith
    refine hstep1.trans ?_
    -- Now reduce to our 2×2 Cauchy-Schwarz inequality!
    set a : ℝ := Real.exp (r * μ)
    set b : ℝ := Real.exp (-r * (1 - μ))
    have ha_pos : 0 < a := Real.exp_pos _
    have hb_pos : 0 < b := Real.exp_pos _
    have hRa : 0 < R - lam * a := by
      have h1 : lam ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
      have h2 : a ≤ Real.exp (s / 2) := Real.exp_le_exp.mpr (by nlinarith)
      have h3 : lam * a ≤ Real.exp (-s / 2) := by
        calc lam * a ≤ Real.exp (-s) * Real.exp (s / 2) :=
              mul_le_mul h1 h2 ha_pos.le (Real.exp_pos _).le
          _ = Real.exp (-s / 2) := by rw [← Real.exp_add]; ring_nf
      have h4 : Real.exp (-s / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hRb : 0 < R - lam * b := by
      have hb1 : b ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
    -- Handle constant `f` (`μ = 0` or `μ = 1`) cleanly.
    rcases eq_or_lt_of_le hμ0 with hμz | hμ_pos
    · have hf0 : ∀ v, f v = false := by
        intro v
        by_contra hv
        have htrue : f v = true := Bool.eq_true_of_not_eq_false hv
        have hpos : 0 < μ := by
          dsimp only [μ]
          rw [Fintype.expect_eq_sum_div_card]
          refine div_pos ?_ (Nat.cast_pos.mpr Fintype.card_pos)
          exact Finset.sum_pos' (fun u _ => by split_ifs <;> norm_num)
            ⟨v, Finset.mem_univ v, by simp [htrue]⟩
        linarith
      have hDv1 (v : V) : Dv v = 1 := by simp [Dv, g, hf0 v, ← hμz]
      have hyx (v : V) : y v = x v := by simp [y, hDv1 v]
      have hcs : c ^ 2 ≤ 𝔼 v, x v ^ 2 := by
        have hc : c = 𝔼 v, x v := expect_congr rfl fun v _ => hyx v
        rw [hc]
        have hvar : 0 ≤ 𝔼 v, (x v - 𝔼 u, x u) ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
        have hexp : 𝔼 v, (x v - 𝔼 u, x u) ^ 2 = 𝔼 v, x v ^ 2 - (𝔼 u, x u) ^ 2 := by
          have hpt (v : V) :
              (x v - 𝔼 u, x u) ^ 2 = x v ^ 2 - 2 * (𝔼 u, x u) * x v + (𝔼 u, x u) ^ 2 := by ring
          simp only [hpt, expect_add_distrib, expect_sub_distrib, ← mul_expect,
            Fintype.expect_const]
          ring
        linarith
      have hy2 : 𝔼 v, y v ^ 2 = 𝔼 v, x v ^ 2 := expect_congr rfl fun v _ => by rw [hyx v]
      rw [hy2]
      have hxnn : 0 ≤ 𝔼 v, x v ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
      nlinarith
    rcases eq_or_lt_of_le hμ1 with hμo | hμ_lt1
    · have hf1 : ∀ v, f v = true := by
        intro v
        by_contra hv
        have hfalse : f v = false := Bool.eq_false_iff.mpr hv
        have hlt1 : μ < 1 := by
          dsimp only [μ]
          rw [Fintype.expect_eq_sum_div_card, div_lt_one (Nat.cast_pos.mpr Fintype.card_pos)]
          have hcard : (Fintype.card V : ℝ) = ∑ _ : V, (1 : ℝ) := by simp
          rw [hcard]
          exact Finset.sum_lt_sum (fun u _ => by split_ifs <;> norm_num)
            ⟨v, Finset.mem_univ v, by simp [hfalse]⟩
        linarith
      have hDv1 (v : V) : Dv v = 1 := by simp [Dv, g, hf1 v, hμo]
      have hyx (v : V) : y v = x v := by simp [y, hDv1 v]
      have hcs : c ^ 2 ≤ 𝔼 v, x v ^ 2 := by
        have hc : c = 𝔼 v, x v := expect_congr rfl fun v _ => hyx v
        rw [hc]
        have hvar : 0 ≤ 𝔼 v, (x v - 𝔼 u, x u) ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
        have hexp : 𝔼 v, (x v - 𝔼 u, x u) ^ 2 = 𝔼 v, x v ^ 2 - (𝔼 u, x u) ^ 2 := by
          have hpt (v : V) :
              (x v - 𝔼 u, x u) ^ 2 = x v ^ 2 - 2 * (𝔼 u, x u) * x v + (𝔼 u, x u) ^ 2 := by ring
          simp only [hpt, expect_add_distrib, expect_sub_distrib, ← mul_expect,
            Fintype.expect_const]
          ring
        linarith
      have hy2 : 𝔼 v, y v ^ 2 = 𝔼 v, x v ^ 2 := expect_congr rfl fun v _ => by rw [hyx v]
      rw [hy2]
      have hxnn : 0 ≤ 𝔼 v, x v ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
      nlinarith
    -- Non-degenerate case `0 < μ < 1`: split `V` into `f = false` and `f = true`.
    set q : ℝ := 1 - μ
    have hq_pos : 0 < q := sub_pos.mpr hμ_lt1
    set N : ℝ := (Fintype.card V : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    set S0 : Finset V := Finset.univ.filter fun v => f v = false
    set S1 : Finset V := Finset.univ.filter fun v => f v = true
    have hS1_card : (#S1 : ℝ) / N = μ := by
      dsimp only [μ, S1, N]
      rw [Fintype.expect_eq_sum_div_card]
      congr 1
      rw [Finset.sum_boole]
    have hS0_card : (#S0 : ℝ) / N = q := by
      have hdisj : Disjoint S0 S1 :=
        Finset.disjoint_filter.mpr fun v _ h0 h1 => by rw [h0] at h1; exact Bool.noConfusion h1
      have hunion : S0 ∪ S1 = Finset.univ := by
        ext v; simp [S0, S1]
      have hadd : (#S0 : ℝ) + (#S1 : ℝ) = N := by
        exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ])
      dsimp only [q]
      rw [← hS1_card]
      field_simp [hN_pos.ne']; linarith
    set u0 : ℝ := (∑ v ∈ S0, x v) / N
    set u1 : ℝ := (∑ v ∈ S1, x v) / N
    set Q0 : ℝ := (∑ v ∈ S0, x v ^ 2) / N
    set Q1 : ℝ := (∑ v ∈ S1, x v ^ 2) / N
    have hcs0 : u0 ^ 2 ≤ q * Q0 := by
      dsimp only [u0, Q0]
      rw [← hS0_card, div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right (sq_sum_le_card_mul_sum_sq S0 x) (sq_nonneg N)
    have hcs1 : u1 ^ 2 ≤ μ * Q1 := by
      dsimp only [u1, Q1]
      rw [← hS1_card, div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right (sq_sum_le_card_mul_sum_sq S1 x) (sq_nonneg N)
    have hc_eq : c = Real.sqrt a * u0 + Real.sqrt b * u1 := by
      have hdisj : Disjoint S0 S1 :=
        Finset.disjoint_filter.mpr fun v _ h0 h1 => by rw [h0] at h1; exact Bool.noConfusion h1
      have hunion : S0 ∪ S1 = Finset.univ := by ext v; simp [S0, S1]
      have hD0 : ∀ v ∈ S0, Dv v = Real.sqrt a := fun v hv => by
        have hfv : f v = false := (Finset.mem_filter.mp hv).2
        symm
        rw [Real.sqrt_eq_iff_eq_sq ha_pos.le (hDv_pos v).le, hDv_sq]
        simp [P, g, hfv, a]
      have hD1 : ∀ v ∈ S1, Dv v = Real.sqrt b := fun v hv => by
        have hfv : f v = true := (Finset.mem_filter.mp hv).2
        symm
        rw [Real.sqrt_eq_iff_eq_sq hb_pos.le (hDv_pos v).le, hDv_sq]
        dsimp only [P, g, b]; rw [hfv]; simp; ring_nf
      dsimp only [c, y, u0, u1, N]
      rw [Fintype.expect_eq_sum_div_card, ← hunion, Finset.sum_union hdisj, add_div]
      rw [Finset.sum_congr (s₁ := S0) rfl fun v hv => by rw [hD0 v hv],
          Finset.sum_congr (s₁ := S1) rfl fun v hv => by rw [hD1 v hv],
          ← Finset.mul_sum, ← Finset.mul_sum, mul_div_assoc, mul_div_assoc]
    have hy2_eq : 𝔼 v, y v ^ 2 = a * Q0 + b * Q1 := by
      have hdisj : Disjoint S0 S1 :=
        Finset.disjoint_filter.mpr fun v _ h0 h1 => by rw [h0] at h1; exact Bool.noConfusion h1
      have hunion : S0 ∪ S1 = Finset.univ := by ext v; simp [S0, S1]
      have hP0 : ∀ v ∈ S0, y v ^ 2 = a * x v ^ 2 := fun v hv => by
        have hfv : f v = false := (Finset.mem_filter.mp hv).2
        dsimp only [y]; rw [mul_pow, hDv_sq]; simp [P, g, hfv, a]
      have hP1 : ∀ v ∈ S1, y v ^ 2 = b * x v ^ 2 := fun v hv => by
        have hfv : f v = true := (Finset.mem_filter.mp hv).2
        dsimp only [y]; rw [mul_pow, hDv_sq]
        dsimp only [P, g, b]; rw [hfv]; simp only [↓reduceIte]; congr 2; ring
      dsimp only [Q0, Q1, N]
      rw [Fintype.expect_eq_sum_div_card, ← hunion, Finset.sum_union hdisj, add_div]
      rw [Finset.sum_congr (s₁ := S0) rfl fun v hv => hP0 v hv,
          Finset.sum_congr (s₁ := S1) rfl fun v hv => hP1 v hv,
          ← Finset.mul_sum, ← Finset.mul_sum, mul_div_assoc, mul_div_assoc]
    have hx2_eq : 𝔼 v, x v ^ 2 = Q0 + Q1 := by
      have hdisj : Disjoint S0 S1 :=
        Finset.disjoint_filter.mpr fun v _ h0 h1 => by rw [h0] at h1; exact Bool.noConfusion h1
      have hunion : S0 ∪ S1 = Finset.univ := by ext v; simp [S0, S1]
      dsimp only [Q0, Q1, N]
      rw [Fintype.expect_eq_sum_div_card, ← hunion, Finset.sum_union hdisj, add_div]
    rw [hc_eq, hy2_eq, hx2_eq]
    have hF := gillman_quadratic_nonneg hs0 hs1 hr0 hrs hμ0 hμ1
    dsimp only at hF
    -- Verify `s (√a u0 + √b u1)^2 ≤ (R - lam a) Q0 + (R - lam b) Q1`.
    have hcoeff_ineq :
        s * (q * a / (R - lam * a) + μ * b / (R - lam * b)) ≤ 1 := by
      have hden : 0 < (R - lam * a) * (R - lam * b) := mul_pos hRa hRb
      rw [← mul_le_mul_iff_left₀ hden]
      have hid :
          s * (q * a / (R - lam * a) + μ * b / (R - lam * b)) *
              ((R - lam * a) * (R - lam * b)) =
            s * (q * a * (R - lam * b) + μ * b * (R - lam * a)) := by
        have hRa' : R - a * lam ≠ 0 := by linarith
        field_simp [hRa.ne', hRb.ne', hRa']
      rw [hid, one_mul]
      have hdiff :
          (R - lam * a) * (R - lam * b) -
            s * (q * a * (R - lam * b) + μ * b * (R - lam * a)) =
          s * R * (R - (q * a + μ * b)) + (1 - s) * (R - a) * (R - b) := by
        dsimp only [s, q]; ring
      linarith
    have hcs2 :
        (Real.sqrt a * u0 + Real.sqrt b * u1) ^ 2 ≤
          (q * a / (R - lam * a) + μ * b / (R - lam * b)) *
            (((R - lam * a) / q) * u0 ^ 2 + ((R - lam * b) / μ) * u1 ^ 2) := by
      have h := cs_two_by_two ha_pos hb_pos (div_pos hRa hq_pos) (div_pos hRb hμ_pos) (u := u0)
        (v := u1)
      have heq1 : a / ((R - lam * a) / q) = q * a / (R - lam * a) := by
        field_simp [hq_pos.ne', hRa.ne']
      have heq2 : b / ((R - lam * b) / μ) = μ * b / (R - lam * b) := by
        field_simp [hμ_pos.ne', hRb.ne']
      rwa [heq1, heq2] at h
    have hQ :
        ((R - lam * a) / q) * u0 ^ 2 + ((R - lam * b) / μ) * u1 ^ 2 ≤
          (R - lam * a) * Q0 + (R - lam * b) * Q1 := by
      have h0 : ((R - lam * a) / q) * u0 ^ 2 ≤ (R - lam * a) * Q0 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hq_pos]
        calc (R - lam * a) * u0 ^ 2
            ≤ (R - lam * a) * (q * Q0) := mul_le_mul_of_nonneg_left hcs0 hRa.le
          _ = (R - lam * a) * Q0 * q := by ring
      have h1 : ((R - lam * b) / μ) * u1 ^ 2 ≤ (R - lam * b) * Q1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hμ_pos]
        calc (R - lam * b) * u1 ^ 2
            ≤ (R - lam * b) * (μ * Q1) := mul_le_mul_of_nonneg_left hcs1 hRb.le
          _ = (R - lam * b) * Q1 * μ := by ring
      linarith
    have hsum_nn : 0 ≤ ((R - lam * a) / q) * u0 ^ 2 + ((R - lam * b) / μ) * u1 ^ 2 := by
      positivity
    have hkey : s * (Real.sqrt a * u0 + Real.sqrt b * u1) ^ 2 ≤
        (R - lam * a) * Q0 + (R - lam * b) * Q1 := by
      calc s * (Real.sqrt a * u0 + Real.sqrt b * u1) ^ 2
          ≤ s * ((q * a / (R - lam * a) + μ * b / (R - lam * b)) *
              (((R - lam * a) / q) * u0 ^ 2 + ((R - lam * b) / μ) * u1 ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs2 hs0.le
        _ = (s * (q * a / (R - lam * a) + μ * b / (R - lam * b))) *
              (((R - lam * a) / q) * u0 ^ 2 + ((R - lam * b) / μ) * u1 ^ 2) := by ring
        _ ≤ 1 * (((R - lam * a) / q) * u0 ^ 2 + ((R - lam * b) / μ) * u1 ^ 2) :=
            mul_le_mul_of_nonneg_right hcoeff_ineq hsum_nn
        _ = ((R - lam * a) / q) * u0 ^ 2 + ((R - lam * b) / μ) * u1 ^ 2 := one_mul _
        _ ≤ (R - lam * a) * Q0 + (R - lam * b) * Q1 := hQ
    linarith
  -- Now iterate `T` on `x_0 = Dv`: `G.weightedWalk k (fun _ => P) v = Dv v * (T^[k] Dv) v`.
  have hiter : ∀ k : ℕ, ∀ v : V, G.weightedWalk k (fun _ => P) v = Dv v * (T^[k] Dv) v := by
    intro k
    induction k with
    | zero =>
      intro v; simp [weightedWalk_zero, ← hDv_sq v, sq]
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply']
      change P v * G.walk (G.weightedWalk k (fun _ => P)) v =
        Dv v * (Dv v * G.walk (fun u => Dv u * (T^[k] Dv) u) v)
      have hfun : G.weightedWalk k (fun _ => P) = fun u => Dv u * (T^[k] Dv) u := funext ih
      rw [hfun, ← hDv_sq v]; ring
  have hnorm_iter : ∀ k : ℕ, 𝔼 v, (T^[k] Dv) v ^ 2 ≤ R ^ (2 * k) * 𝔼 v, P v := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero_apply, mul_zero, pow_zero, one_mul]
      exact le_of_eq (expect_congr rfl fun v _ => hDv_sq v)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc 𝔼 v, T (T^[k] Dv) v ^ 2
          ≤ R ^ 2 * 𝔼 v, (T^[k] Dv) v ^ 2 :=
            expect_sq_apply_le_of_symmetric T hsym hquad _
        _ ≤ R ^ 2 * (R ^ (2 * k) * 𝔼 v, P v) := mul_le_mul_of_nonneg_left ih (sq_nonneg R)
        _ = R ^ (2 * (k + 1)) * 𝔼 v, P v := by ring
  -- Bound `𝔼 P ≤ R`.
  have hEP : 𝔼 v, P v ≤ R := by
    have hP_le (v : V) : P v ≤ 1 + r * g v + r ^ 2 := by
      have hgv : |g v| ≤ 1 := by
        dsimp only [g]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
      have hrg : -1 / 2 ≤ r * g v ∧ r * g v ≤ 1 / 2 := by
        have := (abs_le.mp hgv)
        constructor <;> nlinarith
      have h1 := exp_le_one_add_sq_of_mem_Icc hrg.1 hrg.2
      have hsq : (r * g v) ^ 2 ≤ r ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg r) ((sq_le_one_iff_abs_le_one _).mpr hgv)
      linarith
    have hg0 : 𝔼 v, g v = 0 := by
      dsimp only [g, μ]; rw [expect_sub_distrib, Fintype.expect_const, sub_self]
    have hEP1 : 𝔼 v, P v ≤ 1 + r ^ 2 := by
      calc 𝔼 v, P v ≤ 𝔼 v, (1 + r * g v + r ^ 2) := expect_le_expect fun v _ => hP_le v
        _ = 1 + r * (𝔼 v, g v) + r ^ 2 := by
          simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const]
        _ = 1 + r ^ 2 := by rw [hg0, mul_zero, add_zero]
    have hr2s : r ^ 2 ≤ r ^ 2 / s := le_div_self (sq_nonneg r) hs0 hs1
    linarith [Real.add_one_le_exp (r ^ 2 / s)]
  -- Finish by Cauchy-Schwarz: `𝔼 (Dv * T^[t] Dv) ≤ √(𝔼 P) * √(R^{2t} 𝔼 P) = R^t * 𝔼 P ≤ R^{t+1}`.
  have hEP_nn : 0 ≤ 𝔼 v, P v := expect_nonneg fun v _ => (Real.exp_pos _).le
  have hcs_final : 𝔼 v, G.weightedWalk t (fun _ => P) v ≤ R ^ t * 𝔼 v, P v := by
    have h1 := Real.expect_mul_le_sqrt_mul_sqrt univ Dv (fun v => |(T^[t] Dv) v|)
    have hle : 𝔼 v, G.weightedWalk t (fun _ => P) v ≤ 𝔼 v, Dv v * |(T^[t] Dv) v| := by
      refine expect_le_expect fun v _ => ?_
      rw [hiter t v]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (hDv_pos v).le
    refine hle.trans (h1.trans ?_)
    have hD2 : 𝔼 v, Dv v ^ 2 = 𝔼 v, P v := expect_congr rfl fun v _ => hDv_sq v
    have hT2 : 𝔼 v, |(T^[t] Dv) v| ^ 2 ≤ R ^ (2 * t) * 𝔼 v, P v := by
      simpa only [sq_abs] using hnorm_iter t
    calc √(𝔼 v, Dv v ^ 2) * √(𝔼 v, |(T^[t] Dv) v| ^ 2)
        ≤ √(𝔼 v, P v) * √(R ^ (2 * t) * 𝔼 v, P v) := by
          rw [hD2]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hT2) (Real.sqrt_nonneg _)
      _ = R ^ t * 𝔼 v, P v := by
          rw [Real.sqrt_mul (pow_nonneg hR_pos.le _),
            show R ^ (2 * t) = (R ^ t) ^ 2 by ring,
            Real.sqrt_sq (pow_nonneg hR_pos.le _)]
          ring_nf
          rw [Real.sq_sqrt hEP_nn]
          ring
  calc 𝔼 v, G.weightedWalk t (fun _ => P) v
      ≤ R ^ t * 𝔼 v, P v := hcs_final
    _ ≤ R ^ t * R := mul_le_mul_of_nonneg_left hEP (pow_nonneg hR_pos.le _)
    _ = R ^ (t + 1) := (pow_succ R t).symm
    _ = Real.exp (r ^ 2 * (t + 1) / s) := by
        dsimp only [R]; rw [← Real.exp_nat_mul]; push_cast; ring_nf

/-- Theorem 13 (Expander Chernoff Bound [Gillman 1998]): for an `(m, d, λ)`-expander `G`
(`0 ≤ λ < 1`), any `{0, 1}`-valued function `f : V → Bool`, mean `μ = 𝔼_v f(v)`, walk length
`t ≥ 1` (`t` vertices, `t - 1` steps), and any `α > 0`,
`Pr[(1 / t) ∑_{i=0}^{t-1} f(v_i) < μ - α] ≤ exp (-(1 - λ) α² t / 4)`. -/
theorem theorem_13_expanderChernoff {V D : Type*} [Fintype V] [Fintype D] [Nonempty D]
    (G : RotationMap V D) (f : V → Bool) {lam α : ℝ}
    (hlam : G.spectralExpansion ≤ lam) (hlam1 : lam < 1) (hα : 0 < α)
    (t : ℕ) (ht : 1 ≤ t) :
    let μ : ℝ := 𝔼 v, if f v then (1 : ℝ) else 0
    (dens {p : V × (Fin (t - 1) → D) |
      (1 / (t : ℝ)) * ∑ i ∈ range t, (if f (G.walkAt p i) then (1 : ℝ) else 0) < μ - α} : ℝ) ≤
      Real.exp (-(1 - lam) * α ^ 2 * (t : ℝ) / 4) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  intro μ
  rw [Nat.add_sub_cancel]
  have hs_pos : (0 : ℝ) < (s + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos s)
  rcases le_or_gt α 1 with hα1 | hα1
  · set g : V → ℝ := fun v => μ - if f v then 1 else 0
    set r : ℝ := (1 - lam) * α / 2
    have hr0 : 0 ≤ r := by
      have : 0 < 1 - lam := sub_pos.mpr hlam1
      positivity
    have hrs : r ≤ (1 - lam) / 2 := by
      have : 0 < 1 - lam := sub_pos.mpr hlam1
      dsimp only [r]; nlinarith
    have hmgf := expect_exp_mul_sum_walkAt_gillman G f hlam hlam1 hr0 hrs s
    have hmarkov := Fintype.mul_dens_filter_le_expect (𝕜 := ℝ)
      (f := fun p : V × (Fin s → D) => Real.exp (r * ∑ i ∈ range (s + 1), g (G.walkAt p i)))
      (fun _ => (Real.exp_pos _).le) (Real.exp (r * (α * ((s + 1 : ℕ) : ℝ))))
    have hsub :
        ({p : V × (Fin s → D) |
            (1 / ((s + 1 : ℕ) : ℝ)) *
              ∑ i ∈ range (s + 1), (if f (G.walkAt p i) then (1 : ℝ) else 0) < μ - α} :
          Finset _) ⊆
        ({p : V × (Fin s → D) |
            Real.exp (r * (α * ((s + 1 : ℕ) : ℝ))) ≤
              Real.exp (r * ∑ i ∈ range (s + 1), g (G.walkAt p i))} : Finset _) := by
      refine Finset.monotone_filter_right _ fun p _ hp => ?_
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hr0)
      have hsum_g :
          ∑ i ∈ range (s + 1), g (G.walkAt p i) =
            ((s + 1 : ℕ) : ℝ) * μ -
              ∑ i ∈ range (s + 1), (if f (G.walkAt p i) then (1 : ℝ) else 0) := by
        simp only [g, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      rw [hsum_g]
      have hmul := (div_lt_iff₀ hs_pos).mp (by simpa only [one_div_mul_eq_div] using hp)
      linarith
    have hdens :
        (dens {p : V × (Fin s → D) |
          (1 / ((s + 1 : ℕ) : ℝ)) *
            ∑ i ∈ range (s + 1), (if f (G.walkAt p i) then (1 : ℝ) else 0) < μ - α} : ℝ) ≤
        Real.exp (r ^ 2 * ((s + 1 : ℕ) : ℝ) / (1 - lam)) /
          Real.exp (r * (α * ((s + 1 : ℕ) : ℝ))) := by
      rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
      calc Real.exp (r * (α * ((s + 1 : ℕ) : ℝ))) *
              (dens {p : V × (Fin s → D) |
                (1 / ((s + 1 : ℕ) : ℝ)) *
                  ∑ i ∈ range (s + 1), (if f (G.walkAt p i) then (1 : ℝ) else 0) < μ - α} : ℝ)
          ≤ Real.exp (r * (α * ((s + 1 : ℕ) : ℝ))) *
              (dens {p : V × (Fin s → D) |
                Real.exp (r * (α * ((s + 1 : ℕ) : ℝ))) ≤
                  Real.exp (r * ∑ i ∈ range (s + 1), g (G.walkAt p i))} : ℝ) := by
            gcongr
        _ ≤ 𝔼 p : V × (Fin s → D), Real.exp (r * ∑ i ∈ range (s + 1), g (G.walkAt p i)) :=
            hmarkov
        _ ≤ Real.exp (r ^ 2 * ((s + 1 : ℕ) : ℝ) / (1 - lam)) := by
            simpa only [Nat.cast_add, Nat.cast_one] using hmgf
    refine hdens.trans_eq ?_
    rw [← Real.exp_sub]
    congr 1
    have h1l : 1 - lam ≠ 0 := (sub_pos.mpr hlam1).ne'
    dsimp only [r]
    field_simp [h1l]; ring
  · -- For `α > 1`, `μ - α < 0`, so the event is empty.
    have hμ1 : μ ≤ 1 := by
      rcases isEmpty_or_nonempty V with hV | hV
      · simp [μ, univ_eq_empty]
      · exact expect_le univ_nonempty fun v _ => by split_ifs <;> norm_num
    refine le_of_eq_of_le ?_ (Real.exp_pos _).le
    rw [NNRat.cast_eq_zero, dens_eq_zero, filter_eq_empty_iff]
    intro p _
    push Not
    have hnn : 0 ≤ (1 / ((s + 1 : ℕ) : ℝ)) *
        ∑ i ∈ range (s + 1), (if f (G.walkAt p i) then (1 : ℝ) else 0) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    linarith

end Theorem13

/-! ### Theorem 12: Strongly Explicit Constant-Degree Expanders in `poly(log m)` Time -/

section Theorem12

/-- Edge label type for the strongly explicit expander family: degree `64 = 2 ^ 6`. -/
abbrev ExplicitExpanderLabel : Type :=
  (Fin 4 × Fin 8) ⊕ (Fin 4 × Fin 8)

/-- The degree `64` of `stronglyExplicitExpander`. -/
@[expose] def explicitExpanderDegree : ℕ := 64

/-- Spectral expansion bound `λ = 1 - (1 / 200)^2 / (16 * 4^2)` strictly inside `(0, 1)`. -/
@[expose] noncomputable def explicitExpanderLambda : ℝ :=
  1 - (1 / 200 : ℝ) ^ 2 / (16 * (4 : ℝ) ^ 2)

theorem explicitExpanderLambda_pos : 0 < explicitExpanderLambda := by
  unfold explicitExpanderLambda; norm_num

theorem explicitExpanderLambda_lt_one : explicitExpanderLambda < 1 := by
  unfold explicitExpanderLambda; norm_num

/-- Spectral gap `1 - λ` of `stronglyExplicitExpander`. -/
theorem one_sub_explicitExpanderLambda :
    1 - explicitExpanderLambda = (1 / 200 : ℝ) ^ 2 / (16 * (4 : ℝ) ^ 2) := by
  unfold explicitExpanderLambda; ring

theorem card_explicitExpanderLabel : Fintype.card ExplicitExpanderLabel = explicitExpanderDegree :=
  by decide

/-- The `8`-regular Margulis–Gabber–Galil graph on `ZMod k × ZMod k` as a `Cslib.RotationMap`. -/
private def ggRotationMap (k : ℕ) : RotationMap (ZMod k × ZMod k) (Fin 8) where
  rot p := (SimpleGraph.ggPerm k p.2 p.1, SimpleGraph.ggInv p.2)
  rot_involutive p := Prod.ext (by simp) (by simp)

private theorem spectralExpansion_ggRotationMap_le (k : ℕ) [NeZero k] :
    (ggRotationMap k).spectralExpansion ≤ 199 / 200 := by
  refine RotationMap.spectralExpansion_le (by norm_num) fun f hf => ?_
  let fC : ZMod k × ZMod k → ℂ := fun p => (f p : ℂ)
  have hsum_real : ∑ p : ZMod k × ZMod k, f p = 0 := by
    have hcard : (Fintype.card (ZMod k × ZMod k) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hf
    exact hf.resolve_right hcard
  have hsumC : ∑ p : ZMod k × ZMod k, fC p = 0 := by
    dsimp only [fC]; rw [← Complex.ofReal_sum, hsum_real, Complex.ofReal_zero]
  have hgg := SimpleGraph.ggOp_norm_sq_le (m := k) hsumC
  have hwalk (p : ZMod k × ZMod k) :
      ‖SimpleGraph.ggOp k fC p‖ ^ 2 = 64 * (ggRotationMap k).walk f p ^ 2 := by
    have hval : SimpleGraph.ggOp k fC p = ((8 * (ggRotationMap k).walk f p : ℝ) : ℂ) := by
      simp only [SimpleGraph.ggOp_def, fC, RotationMap.walk, LinearMap.coe_mk, AddHom.coe_mk,
        RotationMap.neighbor, ggRotationMap, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
        Nat.cast_ofNat]
      rw [← Complex.ofReal_sum]
      congr 1
      ring
    rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hfC_norm (p : ZMod k × ZMod k) : ‖fC p‖ ^ 2 = f p ^ 2 := by
    dsimp only [fC]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hwalk, hfC_norm, ← Finset.mul_sum] at hgg
  have hcard_pos : (0 : ℝ) < Fintype.card (ZMod k × ZMod k) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  have hsum_le : ∑ p : ZMod k × ZMod k, (ggRotationMap k).walk f p ^ 2 ≤
      (199 / 200 : ℝ) ^ 2 * ∑ p : ZMod k × ZMod k, f p ^ 2 := by
    nlinarith
  calc (∑ p : ZMod k × ZMod k, (ggRotationMap k).walk f p ^ 2) /
          (Fintype.card (ZMod k × ZMod k) : ℝ)
      ≤ ((199 / 200 : ℝ) ^ 2 * ∑ p : ZMod k × ZMod k, f p ^ 2) /
          (Fintype.card (ZMod k × ZMod k) : ℝ) :=
        div_le_div_of_nonneg_right hsum_le hcard_pos.le
    _ = (199 / 200 : ℝ) ^ 2 *
          ((∑ p : ZMod k × ZMod k, f p ^ 2) / (Fintype.card (ZMod k × ZMod k) : ℝ)) :=
        mul_div_assoc _ _ _

/-- Grid side `k(m) = ⌈√m⌉` (`Nat.sqrt (m - 1) + 1` for `m ≥ 1`). -/
def gridSide (m : ℕ) : ℕ :=
  if m = 0 then 0 else (m - 1).sqrt + 1

private theorem le_gridSide_sq {m : ℕ} (hm : 1 ≤ m) : m ≤ gridSide m * gridSide m := by
  have hm0 : m ≠ 0 := by omega
  simp only [gridSide, hm0, ite_false]
  have hlt := Nat.lt_succ_sqrt (m - 1)
  rw [Nat.succ_eq_add_one] at hlt
  omega

private theorem gridSide_sq_le_four_mul {m : ℕ} (hm : 2 ≤ m) :
    gridSide m * gridSide m ≤ 4 * m := by
  have hm0 : m ≠ 0 := by omega
  simp only [gridSide, hm0, ite_false]
  set s := (m - 1).sqrt
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hsq : s * s ≤ m - 1 := Nat.sqrt_le (m - 1)
  have hsle : s ≤ s * s := Nat.le_mul_self s
  have hexp : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
  omega

/-- Equivalence `ZMod k × ZMod k ≃ Fin (k * k)` for `k ≥ 1`, using quotient/remainder indexing. -/
private def zmodProdEquivFin (k : ℕ) [NeZero k] : ZMod k × ZMod k ≃ Fin (k * k) where
  toFun p := ⟨p.1.val * k + p.2.val, by
    have h1 := p.1.val_lt
    have h2 := p.2.val_lt
    nlinarith⟩
  invFun u := (((u.val / k : ℕ) : ZMod k), ((u.val % k : ℕ) : ZMod k))
  left_inv p := by
    have hk : 0 < k := NeZero.pos k
    have h1 := p.1.val_lt
    have h2 := p.2.val_lt
    refine Prod.ext (ZMod.val_injective k ?_) (ZMod.val_injective k ?_)
    · change (((p.1.val * k + p.2.val) / k : ℕ) : ZMod k).val = p.1.val
      rw [mul_comm p.1.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt h2, add_zero,
        ZMod.val_natCast_of_lt h1]
    · change (((p.1.val * k + p.2.val) % k : ℕ) : ZMod k).val = p.2.val
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2, ZMod.val_natCast_of_lt h2]
  right_inv u := by
    have hq : u.val / k < k := Nat.div_lt_of_lt_mul u.isLt
    have hr : u.val % k < k := Nat.mod_lt _ (NeZero.pos k)
    ext
    change (((u.val / k : ℕ) : ZMod k).val) * k + (((u.val % k : ℕ) : ZMod k).val) = u.val
    rw [ZMod.val_natCast_of_lt hq, ZMod.val_natCast_of_lt hr, mul_comm, Nat.div_add_mod]

private theorem gridSide_ne_zero {m : ℕ} (hm : 2 ≤ m) : gridSide m ≠ 0 := by
  have hm0 : m ≠ 0 := by omega
  simp [gridSide, hm0]

/-- Strongly explicit `64`-regular expander family `{G_m}` on `Fin m`. -/
def stronglyExplicitExpander (m : ℕ) : RotationMap (Fin m) ExplicitExpanderLabel :=
  if hm : 2 ≤ m then
    let k := gridSide m
    have : NeZero k := ⟨gridSide_ne_zero hm⟩
    let base : RotationMap (Fin (k * k)) (Fin 8) :=
      (ggRotationMap k).reindex (zmodProdEquivFin k)
    (base.contractFin (k := 4) (gridSide_sq_le_four_mul hm)).lazy
  else
    RotationMap.loops (Fin m) ExplicitExpanderLabel

/-- Every `G_m` in `stronglyExplicitExpander` is an `(m, 64, λ)`-expander. -/
theorem isExpander_stronglyExplicitExpander (m : ℕ) :
    IsExpander (stronglyExplicitExpander m) m explicitExpanderDegree explicitExpanderLambda := by
  refine ⟨Fintype.card_fin m, card_explicitExpanderLabel, ?_⟩
  unfold stronglyExplicitExpander
  split_ifs with hm
  · set k := gridSide m
    have : NeZero k := ⟨gridSide_ne_zero hm⟩
    let base : RotationMap (Fin (k * k)) (Fin 8) :=
      (ggRotationMap k).reindex (zmodProdEquivFin k)
    have hbase : base.spectralExpansion ≤ 199 / 200 := by
      dsimp only [base]
      rw [RotationMap.spectralExpansion_reindex]
      exact spectralExpansion_ggRotationMap_le k
    have hcon := RotationMap.spectralExpansion_contractFin_lazy_le base
      (k := 4) (gridSide_sq_le_four_mul hm) (le_gridSide_sq (by omega)) hm
    refine hcon.trans ?_
    unfold explicitExpanderLambda
    have hgap : (1 / 200 : ℝ) ≤ 1 - base.spectralExpansion := by linarith
    have hsq : (1 / 200 : ℝ) ^ 2 ≤ (1 - base.spectralExpansion) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hgap 2
    have hdiv : (1 / 200 : ℝ) ^ 2 / (16 * (4 : ℝ) ^ 2) ≤
        (1 - base.spectralExpansion) ^ 2 / (16 * (4 : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hsq (by norm_num)
    simpa only [Nat.cast_ofNat] using sub_le_sub_left hdiv 1
  · have : Subsingleton (Fin m) :=
      ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
    rw [RotationMap.spectralExpansion_eq_zero_of_subsingleton]
    exact explicitExpanderLambda_pos.le

/-- Executable binary-arithmetic Gabber–Galil step on `[0, k) × [0, k)`. -/
def ggStepNat (k x y : ℕ) (i : Fin 8) : ℕ × ℕ :=
  match i.val with
  | 0 => ((x + 2 * y) % k, y)
  | 1 => ((x + (k - (2 * y) % k)) % k, y)
  | 2 => ((x + 2 * y + 1) % k, y)
  | 3 => ((x + (k - (2 * y + 1) % k)) % k, y)
  | 4 => (x, (y + 2 * x) % k)
  | 5 => (x, (y + (k - (2 * x) % k)) % k)
  | 6 => (x, (y + 2 * x + 1) % k)
  | _ => (x, (y + (k - (2 * x + 1) % k)) % k)

/-- Neighbor vertex index in `stronglyExplicitExpander m` for `(m, v, label)`. -/
def stronglyExplicitNeighbor (p : ℕ × (ℕ × ExplicitExpanderLabel)) : ℕ :=
  let m := p.1
  let v := p.2.1
  let label := p.2.2
  if m < 2 then v
  else
    match label with
    | .inr _ => v
    | .inl (slot, i) =>
      let k := gridSide m
      let u := slot.val * m + v
      if u < k * k then
        let x := u / k
        let y := u % k
        let (x', y') := ggStepNat k x y i
        (x' * k + y') % m
      else v

private theorem zmod_val_sub_eq (k : ℕ) [NeZero k] (a : ZMod k) (b : ℕ) :
    (a - (b : ZMod k)).val = (a.val + (k - b % k)) % k := by
  have hle : b % k ≤ k := (Nat.mod_lt b (NeZero.pos k)).le
  have hcast : ((a.val + (k - b % k) : ℕ) : ZMod k) = a - (b : ZMod k) := by
    rw [Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_self, zero_sub,
      ZMod.natCast_mod, sub_eq_add_neg]
  rw [← hcast, ZMod.val_natCast]

private theorem ggStepNat_eq (k : ℕ) [NeZero k] (x y : ZMod k) (i : Fin 8) :
    let q := (ggRotationMap k).neighbor (x, y) i
    ggStepNat k x.val y.val i = (q.1.val, q.2.val) := by
  fin_cases i
  · change ((x.val + 2 * y.val) % k, y.val) = ((x + 2 * y).val, y.val)
    have h : ((x.val + 2 * y.val : ℕ) : ZMod k) = x + 2 * y := by push_cast; simp
    exact Prod.ext (by rw [← h, ZMod.val_natCast]) rfl
  · change ((x.val + (k - (2 * y.val) % k)) % k, y.val) = ((x - 2 * y).val, y.val)
    have h := zmod_val_sub_eq k x (2 * y.val)
    rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] at h
    exact Prod.ext h.symm rfl
  · change ((x.val + 2 * y.val + 1) % k, y.val) = ((x + 2 * y + 1).val, y.val)
    have h : ((x.val + 2 * y.val + 1 : ℕ) : ZMod k) = x + 2 * y + 1 := by
      push_cast; simp
    exact Prod.ext (by rw [← h, ZMod.val_natCast]) rfl
  · change ((x.val + (k - (2 * y.val + 1) % k)) % k, y.val) = ((x - 2 * y - 1).val, y.val)
    have h := zmod_val_sub_eq k x (2 * y.val + 1)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_zmod_val,
      sub_add_eq_sub_sub] at h
    exact Prod.ext h.symm rfl
  · change (x.val, (y.val + 2 * x.val) % k) = (x.val, (y + 2 * x).val)
    have h : ((y.val + 2 * x.val : ℕ) : ZMod k) = y + 2 * x := by push_cast; simp
    exact Prod.ext rfl (by rw [← h, ZMod.val_natCast])
  · change (x.val, (y.val + (k - (2 * x.val) % k)) % k) = (x.val, (y - 2 * x).val)
    have h := zmod_val_sub_eq k y (2 * x.val)
    rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] at h
    exact Prod.ext rfl h.symm
  · change (x.val, (y.val + 2 * x.val + 1) % k) = (x.val, (y + 2 * x + 1).val)
    have h : ((y.val + 2 * x.val + 1 : ℕ) : ZMod k) = y + 2 * x + 1 := by
      push_cast; simp
    exact Prod.ext rfl (by rw [← h, ZMod.val_natCast])
  · change (x.val, (y.val + (k - (2 * x.val + 1) % k)) % k) = (x.val, (y - 2 * x - 1).val)
    have h := zmod_val_sub_eq k y (2 * x.val + 1)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_zmod_val,
      sub_add_eq_sub_sub] at h
    exact Prod.ext rfl h.symm

/-- Exact agreement of `stronglyExplicitNeighbor` with `stronglyExplicitExpander`. -/
theorem stronglyExplicitNeighbor_eq (m : ℕ) (v : Fin m) (label : ExplicitExpanderLabel) :
    stronglyExplicitNeighbor (m, v.val, label) =
      ((stronglyExplicitExpander m).neighbor v label).val := by
  unfold stronglyExplicitNeighbor stronglyExplicitExpander
  by_cases hm : 2 ≤ m
  · have hlt : ¬ m < 2 := by omega
    simp only [hm, hlt, ite_false, dite_true]
    cases label with
    | inr l =>
      simp [RotationMap.neighbor_lazy_inr]
    | inl sl =>
      rcases sl with ⟨slot, i⟩
      rw [RotationMap.neighbor_lazy_inl]
      set k := gridSide m
      have : NeZero k := ⟨gridSide_ne_zero hm⟩
      dsimp only [RotationMap.neighbor, RotationMap.contractFin, RotationMap.contract,
        RotationMap.contractRot, RotationMap.finSlotDecode]
      have hu : (finProdFinEquiv (slot, v)).val = slot.val * m + v.val := by
        simp [finProdFinEquiv]; ring
      simp only [hu]
      by_cases hlt2 : slot.val * m + v.val < gridSide m * gridSide m
      · simp only [hlt2, ite_true, dite_true]
        dsimp only [Option.elim, RotationMap.contractDart, RotationMap.finSlotEncode,
          RotationMap.rot_reindex]
        set u : Fin (k * k) := ⟨slot.val * m + v.val, hlt2⟩
        set xy : ZMod k × ZMod k := (zmodProdEquivFin k).symm u
        have hxy1 : xy.1.val = (slot.val * m + v.val) / k :=
          ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul hlt2)
        have hxy2 : xy.2.val = (slot.val * m + v.val) % k :=
          ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos k))
        have hstep := ggStepNat_eq k xy.1 xy.2 i
        dsimp only at hstep
        rw [← hxy1, ← hxy2, hstep]
        have hxy_eq : xy = (((u.val / gridSide m : ℕ) : ZMod (gridSide m)),
            ((u.val : ℕ) : ZMod (gridSide m))) :=
          Prod.ext rfl (ZMod.natCast_mod _ _)
        simp only [zmodProdEquivFin, Fin.modNat, RotationMap.neighbor, RotationMap.reindexRot,
          Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fin.val_mk, Fin.val_castLE, ZMod.natCast_mod]
        rw [← hxy_eq]
      · simp only [hlt2, ite_false, dite_false]
        rfl
  · have hlt : m < 2 := by omega
    simp [hm, hlt, RotationMap.neighbor, RotationMap.loops]

/-- One bit-by-bit integer square-root step: halve `bit` and add it to `ans`
if `(ans + bit)² ≤ n`. -/
private def sqrtStep (n : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let bit := st.2 / 2
  let cand := st.1 + bit
  if cand * cand ≤ n then (cand, bit) else (st.1, bit)

private theorem sqrtStep_invariant (n : ℕ) :
    ∀ k ≤ n.size,
      let st := (sqrtStep n)^[k] (0, 2 ^ n.size)
      st.2 = 2 ^ (n.size - k) ∧ st.1 * st.1 ≤ n ∧ n < (st.1 + st.2) * (st.1 + st.2) ∧
        st.1 ≤ 2 ^ n.size := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨by simp, by simp, ?_, by simp⟩
    simp only [Function.iterate_zero_apply, zero_add]
    have hlt : n < 2 ^ n.size := Nat.lt_size_self n
    have hpos : 1 ≤ 2 ^ n.size := Nat.one_le_two_pow
    nlinarith
  | succ k ih =>
    obtain ⟨hbit, hle, hgt, hans⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    set st := (sqrtStep n)^[k] (0, 2 ^ n.size)
    have hsub : n.size - k = (n.size - (k + 1)) + 1 := by omega
    have hbit' : st.2 / 2 = 2 ^ (n.size - (k + 1)) := by
      rw [hbit, hsub, Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
    have hbit_eq : st.2 = 2 * (st.2 / 2) := by
      rw [hbit', hbit, hsub, Nat.pow_succ, mul_comm]
    dsimp only [sqrtStep]
    split_ifs with hcand
    · refine ⟨hbit', hcand, ?_, ?_⟩
      · dsimp only
        have : st.1 + st.2 / 2 + st.2 / 2 = st.1 + st.2 := by omega
        rw [this]; exact hgt
      · dsimp only
        have : st.1 + st.2 / 2 < 2 ^ n.size + 1 := by
          have hsq : (st.1 + st.2 / 2) * (st.1 + st.2 / 2) < 2 ^ n.size * 2 ^ n.size := by
            have hlt : n < 2 ^ n.size := Nat.lt_size_self n
            have hpos : 1 ≤ 2 ^ n.size := Nat.one_le_two_pow
            nlinarith
          nlinarith
        omega
    · refine ⟨hbit', hle, ?_, hans⟩
      dsimp only
      omega

private theorem sqrtStep_iter_eq_sqrt (n : ℕ) :
    ((sqrtStep n)^[n.size] (0, 2 ^ n.size)).1 = n.sqrt := by
  obtain ⟨hbit, hle, hgt, _⟩ := sqrtStep_invariant n n.size le_rfl
  rw [Nat.sub_self, pow_zero] at hbit
  rw [hbit] at hgt
  exact Nat.eq_sqrt.mpr ⟨hle, hgt⟩

/-- Binary integer square root is computable in polynomial time on `encNat`. -/
private theorem computableInPolyTime_natSqrt :
    ComputableInPolyTime Nat.sqrt encNat encNat := by
  have hstep : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => sqrtStep p.1 p.2)
      (encPair encNat (encPair encNat encNat)) (encPair encNat encNat) := by
    let encIn := encPair encNat (encPair encNat encNat)
    have hn : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.1) encIn encNat :=
      ComputableInPolyTime.fst _ _
    have hans : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.1) encIn encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _)
    have hbit0 : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.2) encIn encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _)
    have hbit : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.2 / 2) encIn encNat :=
      ComputableInPolyTime.binary_div' hbit0 (ComputableInPolyTime.const 2)
    have hcand : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.1 + p.2.2 / 2) encIn encNat :=
      ComputableInPolyTime.binary_add' hans hbit
    have hcond : ComputableInPolyTime
        (fun p : ℕ × (ℕ × ℕ) => decide ((p.2.1 + p.2.2 / 2) * (p.2.1 + p.2.2 / 2) ≤ p.1))
        encIn encBool :=
      ComputableInPolyTime.binary_le'
        (ComputableInPolyTime.binary_mul.comp (hcand.prod hcand)) hn
    exact (hcond.ite' (hcand.prod hbit) (hans.prod hbit)).of_enc_eq fun p => by
      simp only [sqrtStep, decide_eq_true_eq]
  have hiter := ComputableInPolyTime.iterateWith
    (encIn := encNat) (encPar := encNat) (encState := encPair encNat encNat)
    (par := id) (count := Nat.size) (init := fun n => (0, 2 ^ n.size)) (step := sqrtStep)
    ComputableInPolyTime.id'
    ComputableInPolyTime.binary_size
    ((ComputableInPolyTime.const 0).prod
      (ComputableInPolyTime.binary_two_pow.comp ComputableInPolyTime.binary_size))
    hstep
    (bound := fun n => 3 * ((encNat n).length + 1) + 4)
    (PolyBounded.of_forall_le 7 1 fun n => by rw [pow_one]; omega)
    (fun n i hi => by
      obtain ⟨hbit, _, _, hans⟩ := sqrtStep_invariant n i hi
      dsimp only [id_eq]
      set st := (sqrtStep n)^[i] (0, 2 ^ n.size)
      have h1 : (encNat st.1).length ≤ n.size + 1 := by
        simp only [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le.mpr (hans.trans_lt (by
          rw [Nat.pow_succ]; have : 1 ≤ 2 ^ n.size := Nat.one_le_two_pow; omega))
      have h2 : (encNat st.2).length ≤ n.size + 1 := by
        simp only [encNat_apply, Nat.size_eq_bits_len]
        rw [hbit]
        exact Nat.size_le.mpr ((Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)).trans_lt (by
          rw [Nat.pow_succ]; have : 1 ≤ 2 ^ n.size := Nat.one_le_two_pow; omega))
      simp only [length_encPair]
      have hlen : (encNat n).length = n.size := by simp [encNat_apply, Nat.size_eq_bits_len]
      omega)
  exact hiter.fst'.of_enc_eq fun n => congrArg encNat (sqrtStep_iter_eq_sqrt n).symm

/-- The neighbor map of `stronglyExplicitExpander` is computable in time polynomial in `log m`
(with `m` and `v` encoded in binary `encNat`). -/
theorem computableInPolyTime_stronglyExplicitNeighbor :
    ComputableInPolyTime stronglyExplicitNeighbor
      (encPair encNat (encPair encNat (encFinite ExplicitExpanderLabel))) encNat := by
  let encL := encFinite ExplicitExpanderLabel
  let encIn := encPair encNat (encPair encNat encL)
  have hm : ComputableInPolyTime (fun p : ℕ × (ℕ × ExplicitExpanderLabel) => p.1) encIn encNat :=
    ComputableInPolyTime.fst _ _
  have hv : ComputableInPolyTime (fun p : ℕ × (ℕ × ExplicitExpanderLabel) => p.2.1) encIn encNat :=
    (ComputableInPolyTime.fst encNat encL).comp (ComputableInPolyTime.snd _ _)
  have hl : ComputableInPolyTime
      (fun p : ℕ × (ℕ × ExplicitExpanderLabel) => p.2.2) encIn encL :=
    (ComputableInPolyTime.snd encNat encL).comp (ComputableInPolyTime.snd _ _)
  have hgrid : ComputableInPolyTime gridSide encNat encNat := by
    have hz : ComputableInPolyTime (fun m : ℕ => decide (m = 0)) encNat encBool :=
      (ComputableInPolyTime.binary_le' ComputableInPolyTime.id'
        (ComputableInPolyTime.const 0)).of_enc_eq fun m => by simp
    have hsucc : ComputableInPolyTime (fun m : ℕ => (m - 1).sqrt + 1) encNat encNat :=
      ComputableInPolyTime.binary_add'
        (computableInPolyTime_natSqrt.comp
          (ComputableInPolyTime.binary_sub' ComputableInPolyTime.id'
            (ComputableInPolyTime.const 1)))
        (ComputableInPolyTime.const 1)
    exact (hz.ite' (ComputableInPolyTime.const 0) hsucc).of_enc_eq fun m => by
      simp only [gridSide, decide_eq_true_eq]
  have hbranch (label : ExplicitExpanderLabel) :
      ComputableInPolyTime (fun p : ℕ × (ℕ × ExplicitExpanderLabel) =>
        stronglyExplicitNeighbor (p.1, p.2.1, label)) encIn encNat := by
    have hk : ComputableInPolyTime (fun p : ℕ × (ℕ × ExplicitExpanderLabel) => gridSide p.1)
        encIn encNat :=
      hgrid.comp hm
    have hlt2 : ComputableInPolyTime
        (fun p : ℕ × (ℕ × ExplicitExpanderLabel) => decide (p.1 < 2)) encIn encBool :=
      ComputableInPolyTime.binary_lt' hm (ComputableInPolyTime.const 2)
    cases label with
    | inr l =>
      exact (hlt2.ite' hv hv).of_enc_eq fun p => by
        simp [stronglyExplicitNeighbor]
    | inl sl =>
      rcases sl with ⟨slot, i⟩
      have hu : ComputableInPolyTime
          (fun p : ℕ × (ℕ × ExplicitExpanderLabel) => slot.val * p.1 + p.2.1) encIn encNat :=
        ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const slot.val).prod hm))
          hv
      have hk2 : ComputableInPolyTime
          (fun p : ℕ × (ℕ × ExplicitExpanderLabel) => gridSide p.1 * gridSide p.1)
          encIn encNat :=
        ComputableInPolyTime.binary_mul.comp (hk.prod hk)
      have hcond : ComputableInPolyTime
          (fun p : ℕ × (ℕ × ExplicitExpanderLabel) =>
            decide (slot.val * p.1 + p.2.1 < gridSide p.1 * gridSide p.1))
          encIn encBool :=
        ComputableInPolyTime.binary_lt' hu hk2
      have hx : ComputableInPolyTime
          (fun p : ℕ × (ℕ × ExplicitExpanderLabel) => (slot.val * p.1 + p.2.1) / gridSide p.1)
          encIn encNat :=
        ComputableInPolyTime.binary_div' hu hk
      have hy : ComputableInPolyTime
          (fun p : ℕ × (ℕ × ExplicitExpanderLabel) => (slot.val * p.1 + p.2.1) % gridSide p.1)
          encIn encNat :=
        ComputableInPolyTime.binary_mod' hu hk
      have h2x : ComputableInPolyTime
          (fun p : ℕ × (ℕ × ExplicitExpanderLabel) =>
            2 * ((slot.val * p.1 + p.2.1) / gridSide p.1)) encIn encNat :=
        ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hx)
      have h2y : ComputableInPolyTime
          (fun p : ℕ × (ℕ × ExplicitExpanderLabel) =>
            2 * ((slot.val * p.1 + p.2.1) % gridSide p.1)) encIn encNat :=
        ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hy)
      have hstep : ComputableInPolyTime
          (fun p : ℕ × (ℕ × ExplicitExpanderLabel) =>
            ggStepNat (gridSide p.1) ((slot.val * p.1 + p.2.1) / gridSide p.1)
              ((slot.val * p.1 + p.2.1) % gridSide p.1) i)
          encIn (encPair encNat encNat) := by
        fin_cases i
        · exact (ComputableInPolyTime.binary_mod'
            (ComputableInPolyTime.binary_add' hx h2y) hk).prod hy
        · exact (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hx
            (ComputableInPolyTime.binary_sub' hk
              (ComputableInPolyTime.binary_mod' h2y hk))) hk).prod hy
        · exact (ComputableInPolyTime.binary_mod'
            (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hx h2y)
              (ComputableInPolyTime.const 1)) hk).prod hy
        · exact (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hx
            (ComputableInPolyTime.binary_sub' hk
              (ComputableInPolyTime.binary_mod'
                (ComputableInPolyTime.binary_add' h2y (ComputableInPolyTime.const 1)) hk))) hk).prod
            hy
        · exact hx.prod (ComputableInPolyTime.binary_mod'
            (ComputableInPolyTime.binary_add' hy h2x) hk)
        · exact hx.prod (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hy
            (ComputableInPolyTime.binary_sub' hk
              (ComputableInPolyTime.binary_mod' h2x hk))) hk)
        · exact hx.prod (ComputableInPolyTime.binary_mod'
            (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hy h2x)
              (ComputableInPolyTime.const 1)) hk)
        · exact hx.prod (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hy
            (ComputableInPolyTime.binary_sub' hk
              (ComputableInPolyTime.binary_mod'
                (ComputableInPolyTime.binary_add' h2x (ComputableInPolyTime.const 1)) hk))) hk)
      have hres : ComputableInPolyTime
          (fun p : ℕ × (ℕ × ExplicitExpanderLabel) =>
            ((ggStepNat (gridSide p.1) ((slot.val * p.1 + p.2.1) / gridSide p.1)
              ((slot.val * p.1 + p.2.1) % gridSide p.1) i).1 * gridSide p.1 +
            (ggStepNat (gridSide p.1) ((slot.val * p.1 + p.2.1) / gridSide p.1)
              ((slot.val * p.1 + p.2.1) % gridSide p.1) i).2) % p.1)
          encIn encNat :=
        ComputableInPolyTime.binary_mod'
          (ComputableInPolyTime.binary_add'
            (ComputableInPolyTime.binary_mul.comp (hstep.fst'.prod hk))
            hstep.snd') hm
      exact (hlt2.ite' hv (hcond.ite' hres hv)).of_enc_eq fun p => by
        simp only [stronglyExplicitNeighbor, decide_eq_true_eq]
  exact hl.finite_cases hbranch

/-- Theorem 12 ((Strongly) Explicit Expander Graphs): there exist constants `d ∈ ℕ` and
`0 < λ < 1`, an `(m, d, λ)`-expander family `{G_m}`, and a deterministic neighbor oracle
computable in time polynomial in `log m`. -/
theorem theorem_12_stronglyExplicitExpander :
    ∃ (d : ℕ) (lam : ℝ) (L : Type) (_ : Fintype L) (_ : DecidableEq L)
      (G : ∀ m : ℕ, RotationMap (Fin m) L)
      (A : ℕ × (ℕ × L) → ℕ),
      0 < lam ∧ lam < 1 ∧
      (∀ m, IsExpander (G m) m d lam) ∧
      (∀ m (v : Fin m) (l : L), A (m, v.val, l) = ((G m).neighbor v l).val) ∧
      ComputableInPolyTime A (encPair encNat (encPair encNat (encFinite L))) encNat :=
  ⟨explicitExpanderDegree, explicitExpanderLambda, ExplicitExpanderLabel, inferInstance,
    inferInstance, stronglyExplicitExpander, stronglyExplicitNeighbor,
    explicitExpanderLambda_pos, explicitExpanderLambda_lt_one,
    isExpander_stronglyExplicitExpander, stronglyExplicitNeighbor_eq,
    computableInPolyTime_stronglyExplicitNeighbor⟩

end Theorem12

end Papers.lipics_icalp_2021_94
