module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cizma, Nati Linial, "Irreducible
   nonmetrizable path systems in graphs", arXiv:2104.08770, https://arxiv.org/abs/2104.08770,
   DOI: https://doi.org/10.1002/jgt.22854. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Papers.arxiv_2104_08770.PaleyLP3

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Main Theorems, Infinite Paley Family, Errata Counterexamples, and Open Problems

This module completes the formalization of Cizma and Linial, *"Irreducible nonmetrizable path
systems in graphs"* (`arXiv:2104.08770`), under standard Lean axioms:

1. **Non-metrizability and Main Theorem (``, ``)**:
   - `paleyPathSystem_not_isMetrizable`: for every prime `p > 5` with `-1 ∈ R` and `2, 3 ∈ N`,
     `paleyPathSystem` is not metrizable.
   - `paleyPathSystem_isIrreducible_and_not_isMetrizable`: `paleyPathSystem` is consistent,
     irreducible, and non-metrizable for every such prime `p`.
   - `paleyPathSystem_29_consistent_irreducible_nonMetrizable`: explicit joint non-vacuity check on
     `ZMod 29`.
   - `exists_infinite_paleyPathSystem`: Dirichlet's theorem yields arbitrarily large primes
     `p > N` whose Paley graph admits a consistent, irreducible, non-metrizable path system.
2. **Source Discrepancy Witnesses**:
   - `neg_three_div_two_mem_paleyR` and `lp1_ineq_false_on_zmod_29`: in `\eqref{eq:LP1}`
     (`PaleySystems.tex`, line 202), the element `a = (-3) / 2 ∈ R` satisfies `2a = -3 ≠ 3`,
     yet `P_{0,-3}` has length 3 and weight `3x_1`; on `ZMod 29` an explicit cyclic-invariant
     positive edge weight minimizes `P_{0,26}` among all `0`-to-`26` paths while violating
     `2 x_13 ≤ x_4 + x_22`.
   - `not_two_step_path_four_mul`, `exists_paleyPrime_ge_1711_not_two_step_path_four_mul`, and
     `not_two_step_path_four_mul_zmod_53`: in `` (`PaleySystems.tex`,
     line 271), for **every** Paley prime `p > 5` with `-1 ∈ R` and `2, 3 ∈ N` (and in particular
     for infinitely many primes `p ≥ 1711`), the pair `(a, b) = (-1, -4)` (`4a = b`) in
     `paleyLP3Digraph` admits no 2-step directed path at all.
3. **Section 3 Conjecture and Open Problem 1**:
   - `erdosRenyiIrreducibleNonMetrizableConjecture`: the conjecture that `G(n, 1/2)` admits a
     consistent, irreducible, non-metrizable path system with probability tending to `1`.
   - `almostAllPathSystemsIrreducibleNonMetrizableQuestion`: Open Problem 1 asking whether the
     fraction of metrizable or reducible consistent path systems vanishes a.a.s. in `G(n, 1/2)`.
     (Open Problems 2 and 3 in Section 3 ask for an efficient recognition algorithm and a general
     extension criterion, which are informal complexity/classification prompts documented in
     `Papers/arxiv_2104_08770/README.md`.)

## Main declarations

- `Papers.arxiv_2104_08770.paleyPathSystem_not_isMetrizable`
- `Papers.arxiv_2104_08770.paleyPathSystem_isIrreducible_and_not_isMetrizable`
- `Papers.arxiv_2104_08770.paleyPathSystem_29_consistent_irreducible_nonMetrizable`
- `Papers.arxiv_2104_08770.exists_infinite_paleyPathSystem`
- `Papers.arxiv_2104_08770.neg_three_div_two_mem_paleyR`
- `Papers.arxiv_2104_08770.lp1_ineq_false_on_zmod_29`
- `Papers.arxiv_2104_08770.not_two_step_path_four_mul`
- `Papers.arxiv_2104_08770.exists_paleyPrime_ge_1711_not_two_step_path_four_mul`
- `Papers.arxiv_2104_08770.not_two_step_path_four_mul_zmod_53`
- `Papers.arxiv_2104_08770.erdosRenyiIrreducibleNonMetrizableConjecture`
- `Papers.arxiv_2104_08770.almostAllPathSystemsIrreducibleNonMetrizableQuestion`

## Source correspondence

- `PaleySystems.tex`:
  - Section 1 (line 137) & Section 2 (``, ``):
    `paleyPathSystem_not_isMetrizable`, `paleyPathSystem_isIrreducible_and_not_isMetrizable`,
    `exists_infinite_paleyPathSystem`.
  - Section 2 (`\eqref{eq:LP1}` line 202, `` line 271):
    `neg_three_div_two_mem_paleyR`, `lp1_ineq_false_on_zmod_29`,
    `not_two_step_path_four_mul`, `exists_paleyPrime_ge_1711_not_two_step_path_four_mul`,
    `not_two_step_path_four_mul_zmod_53`.
  - Section 3 (Conjecture, lines 276–278; Open Problem 1, lines 280–283):
    `erdosRenyiIrreducibleNonMetrizableConjecture`,
    `almostAllPathSystemsIrreducibleNonMetrizableQuestion`.

## Formalization Notes

See `README.md#formalization-notes` and the formal counterexamples
`neg_three_div_two_mem_paleyR`, `lp1_ineq_false_on_zmod_29`,
`not_two_step_path_four_mul`, `exists_paleyPrime_ge_1711_not_two_step_path_four_mul`, and
`not_two_step_path_four_mul_zmod_53` below.
-/

public section

open Filter MeasureTheory SimpleGraph unitInterval
open scoped ENNReal Topology

namespace Papers.arxiv_2104_08770

section MainResults

/-- **Non-metrizability of the Paley path system (``)**: for every prime
`p > 5` with `-1 ∈ R` and `2, 3 ∈ N`, `paleyPathSystem` is not metrizable. -/
theorem paleyPathSystem_not_isMetrizable {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) :
    ¬ (paleyPathSystem hp5 hneg1 h2 h3).IsMetrizable := by
  intro hmet
  obtain ⟨x, hx⟩ := metrizable_imp_paleyLP3_feasible hp5 hneg1 h2 h3 hmet
  have hp29 : 29 ≤ p := paleyPrime_ge_29 hp5 hneg1 h2 h3
  have : Nonempty {u : ZMod p // PaleyRPrime p u} := nonempty_rPrime hp29
  have hconn := paleyLP3_isStronglyConnected hp5 hneg1 h2 h3
  rw [paleyLP3Digraph_def] at hconn
  have htwo : ∀ m : PaleyLP3Idx p, paleyLP3Coeff m = 2 :=
    (isIneqFeasible_iff_forall_eq_two_of_isStronglyConnected two_le_paleyLP3Coeff hconn).mp
      ⟨x, hx⟩
  obtain ⟨m, hm⟩ := exists_paleyLP3Coeff_eq_three hp29 hneg1
  have := (htwo m).symm.trans hm
  norm_num at this

/-- **Main Theorem (``)**: for every prime `p > 5` with `-1 ∈ R` and `2, 3 ∈ N`,
`paleyPathSystem` is consistent, irreducible, and non-metrizable on
`FiniteField.paleyGraph (ZMod p)`. -/
theorem paleyPathSystem_isIrreducible_and_not_isMetrizable {p : ℕ} [Fact p.Prime]
    (hp5 : 5 < p) (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) :
    (paleyPathSystem hp5 hneg1 h2 h3).IsConsistent ∧
      (paleyPathSystem hp5 hneg1 h2 h3).IsIrreducible ∧
      ¬ (paleyPathSystem hp5 hneg1 h2 h3).IsMetrizable :=
  ⟨paleyPathSystem_isConsistent hp5 hneg1 h2 h3,
    paleyPathSystem_isIrreducible hp5 hneg1 h2 h3,
    paleyPathSystem_not_isMetrizable hp5 hneg1 h2 h3⟩

/-- Concrete intended-domain non-vacuity witness on `p = 29` (`29 ≡ 5 (mod 24)`): the hypotheses
of `paleyPathSystem_isIrreducible_and_not_isMetrizable` are jointly inhabited and yield a
consistent, irreducible, non-metrizable path system on `FiniteField.paleyGraph (ZMod 29)`. -/
theorem paleyPathSystem_29_consistent_irreducible_nonMetrizable :
    ∃ (_ : Fact (Nat.Prime 29)) (hp5 : 5 < 29) (hneg1 : IsSquare (-1 : ZMod 29))
      (h2 : ¬ IsSquare (2 : ZMod 29)) (h3 : ¬ IsSquare (3 : ZMod 29)),
      let P := paleyPathSystem (p := 29) hp5 hneg1 h2 h3
      P.IsConsistent ∧ P.IsIrreducible ∧ ¬ P.IsMetrizable := by
  have hsq12 : (-1 : ZMod 29) = 12 * 12 := by decide
  have hp : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hp5 : 5 < 29 := by decide
  have hneg1 : IsSquare (-1 : ZMod 29) := ⟨12, hsq12⟩
  have h2 : ¬ IsSquare (2 : ZMod 29) := by rintro ⟨r, hr⟩; fin_cases r <;> cases hr
  have h3 : ¬ IsSquare (3 : ZMod 29) := by rintro ⟨r, hr⟩; fin_cases r <;> cases hr
  exact ⟨hp, hp5, hneg1, h2, h3,
    paleyPathSystem_isIrreducible_and_not_isMetrizable hp5 hneg1 h2 h3⟩

/-- **Infinite family corollary**: for every bound `N : ℕ`, there exists a prime `p > N` whose
Paley graph `FiniteField.paleyGraph (ZMod p)` admits a consistent, irreducible, non-metrizable
path system. -/
theorem exists_infinite_paleyPathSystem (N : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), N < p ∧
      ∃ (hp4 : Fintype.card (ZMod p) % 4 = 1)
        (P : PathSystem (FiniteField.paleyGraph (ZMod p) hp4)),
        P.IsConsistent ∧ P.IsIrreducible ∧ ¬ P.IsMetrizable := by
  obtain ⟨p, hgt, hp_prime, hp5, hneg1, h2, h3⟩ := exists_paleyPrime_gt N
  have : Fact p.Prime := ⟨hp_prime⟩
  exact ⟨p, this, hgt, paleyCardModFour hp5 hneg1, paleyPathSystem hp5 hneg1 h2 h3,
    paleyPathSystem_isIrreducible_and_not_isMetrizable hp5 hneg1 h2 h3⟩

end MainResults

section ErrataWitnesses

private lemma nat_cast_ne_zero_of_lt {p : ℕ} [Fact p.Prime] (n : ℕ) (hn0 : 0 < n) (hnp : n < p) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hn0 hnp

/-- In `\eqref{eq:LP1}` (`PaleySystems.tex`, line 202), for every Paley prime `p > 5` with
`-1 ∈ R` and `2, 3 ∈ N`, the element `a = (-3) / 2` lies in `R`, satisfies `2 * a = -3 ≠ 3`,
and yet the cyclic-averaged weight of `P_{0, 2a}` equals `3 * x_1` rather than `2 * x_a`. -/
theorem neg_three_div_two_mem_paleyR {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) (w : Sym2 (ZMod p) → ℝ) :
    let a : ZMod p := (-3 : ZMod p) / 2
    a ≠ 0 ∧ IsSquare a ∧ 2 * a = -3 ∧ 2 * a ≠ 3 ∧
      walkWeight (cyclicAvgWeight w) ((paleyPathSystem hp5 hneg1 h2 h3).path 0 (2 * a)).1 =
        3 * cyclicAvgWeight w s(0, 1) := by
  have hp29 : 29 ≤ p := paleyPrime_ge_29 hp5 hneg1 h2 h3
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using nat_cast_ne_zero_of_lt (p := p) 2 (by omega) (by omega)
  have h3ne : (3 : ZMod p) ≠ 0 := by
    simpa using nat_cast_ne_zero_of_lt (p := p) 3 (by omega) (by omega)
  have h6ne : (6 : ZMod p) ≠ 0 := by
    simpa using nat_cast_ne_zero_of_lt (p := p) 6 (by omega) (by omega)
  have hm3ne : (-3 : ZMod p) ≠ 0 := neg_ne_zero.mpr h3ne
  have ha0 : (-3 : ZMod p) / 2 ≠ 0 := div_ne_zero hm3ne h2ne
  have h2a : 2 * ((-3 : ZMod p) / 2) = -3 := mul_div_cancel₀ _ h2ne
  have h2a_ne3 : 2 * ((-3 : ZMod p) / 2) ≠ 3 := by
    rw [h2a]
    intro h
    exact h6ne (by linear_combination -h)
  have hm3_nsq : ¬ IsSquare (-3 : ZMod p) := by
    intro hsq
    have hmul : IsSquare ((-1 : ZMod p) * (-3 : ZMod p)) := hneg1.mul hsq
    have heq : (-1 : ZMod p) * (-3 : ZMod p) = 3 := by ring
    exact h3 (heq ▸ hmul)
  have hasq : IsSquare ((-3 : ZMod p) / 2) := by
    have h2inv : quadraticChar (ZMod p) (2 : ZMod p)⁻¹ = -1 := by
      have hmul : quadraticChar (ZMod p) (2 : ZMod p) *
          quadraticChar (ZMod p) (2 : ZMod p)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ h2ne, map_one]
      rw [quadraticChar_neg_one_iff_not_isSquare.mpr h2] at hmul
      linarith
    rw [← quadraticChar_one_iff_isSquare ha0, div_eq_mul_inv, map_mul,
      quadraticChar_neg_one_iff_not_isSquare.mpr hm3_nsq, h2inv]
    norm_num
  have hwt : walkWeight (cyclicAvgWeight w)
      ((paleyPathSystem hp5 hneg1 h2 h3).path 0 (2 * ((-3 : ZMod p) / 2))).1 =
      3 * cyclicAvgWeight w s(0, 1) := by
    rw [h2a, paleyPathSystem_walkWeight_of_sub_eq_neg_three hp5 hneg1 h2 h3 _ (by ring)]
    simp only [zero_sub]
    rw [cyclicAvgWeight_sub w 0 (-1), cyclicAvgWeight_sub w (-1) (-2),
      cyclicAvgWeight_sub w (-2) (-3), sub_zero,
      show (-2 : ZMod p) - (-1) = -1 by ring, show (-3 : ZMod p) - (-2) = -1 by ring]
    have hm1 : cyclicAvgWeight w s(0, (-1 : ZMod p)) = cyclicAvgWeight w s(0, 1) := by
      calc cyclicAvgWeight w s(0, -1) = cyclicAvgWeight w s(-1, 0) := by rw [Sym2.eq_swap]
        _ = cyclicAvgWeight w s(0, 0 - (-1)) := cyclicAvgWeight_sub w (-1) 0
        _ = cyclicAvgWeight w s(0, 1) := by rw [zero_sub, neg_neg]
    rw [hm1]
    ring
  exact ⟨ha0, hasq, h2a, h2a_ne3, hwt⟩

private def lp1CounterWeightFn (u v : ZMod 29) : ℝ :=
  if u - v = 1 ∨ v - u = 1 then 1
  else if u - v = 13 ∨ v - u = 13 then 10
  else 2

private lemma lp1CounterWeightFn_symm (u v : ZMod 29) :
    lp1CounterWeightFn u v = lp1CounterWeightFn v u := by
  simp only [lp1CounterWeightFn, or_comm]

private lemma lp1CounterWeightFn_ge_one (u v : ZMod 29) : 1 ≤ lp1CounterWeightFn u v := by
  dsimp only [lp1CounterWeightFn]
  split_ifs <;> norm_num

private noncomputable def lp1CounterWeight : Sym2 (ZMod 29) → ℝ :=
  Sym2.lift ⟨lp1CounterWeightFn, lp1CounterWeightFn_symm⟩

private lemma lp1CounterWeight_mk (u v : ZMod 29) :
    lp1CounterWeight s(u, v) = lp1CounterWeightFn u v := rfl

private lemma lp1CounterWeight_ge_one (e : Sym2 (ZMod 29)) : 1 ≤ lp1CounterWeight e := by
  induction e using Sym2.ind with | _ u v =>
  rw [lp1CounterWeight_mk]
  exact lp1CounterWeightFn_ge_one u v

private lemma walkWeight_lp1Counter_nonneg (hp : Fact (Nat.Prime 29))
    {hp4 : Fintype.card (ZMod 29) % 4 = 1}
    {u v : ZMod 29} (q : (FiniteField.paleyGraph (ZMod 29) hp4).Walk u v) :
    0 ≤ walkWeight lp1CounterWeight q :=
  walkWeight_nonneg (fun e _ ↦ le_trans zero_le_one (lp1CounterWeight_ge_one e)) q

private lemma walkWeight_lp1Counter_ge_three_of_len (hp : Fact (Nat.Prime 29))
    {hp4 : Fintype.card (ZMod 29) % 4 = 1}
    {u v : ZMod 29} (q : (FiniteField.paleyGraph (ZMod 29) hp4).Walk u v)
    (hlen : 3 ≤ q.length) : 3 ≤ walkWeight lp1CounterWeight q := by
  cases q with
  | nil => simp at hlen
  | @cons _ v₁ _ _ q₁ =>
    cases q₁ with
    | nil => simp at hlen
    | @cons _ v₂ _ _ q₂ =>
      cases q₂ with
      | nil => simp at hlen
      | @cons _ v₃ _ _ q₃ =>
        simp only [walkWeight_cons]
        have h1 := lp1CounterWeight_ge_one s(u, v₁)
        have h2 := lp1CounterWeight_ge_one s(v₁, v₂)
        have h3 := lp1CounterWeight_ge_one s(v₂, v₃)
        have h4 := walkWeight_lp1Counter_nonneg hp q₃
        linarith

private lemma lp1Counter_two_step_ge_three (m : ZMod 29) :
    3 ≤ lp1CounterWeightFn 0 m + lp1CounterWeightFn m 26 := by
  by_cases h1 : (0 : ZMod 29) - m = 1 ∨ m - 0 = 1
  · have h2 : ¬ (m - 26 = 1 ∨ (26 : ZMod 29) - m = 1) := by
      rcases h1 with h | h
      · have hm : m = 28 := calc
          m = 0 - (0 - m) := by ring
          _ = 0 - 1 := by rw [h]
          _ = 28 := rfl
        subst hm; decide
      · have hm : m = 1 := by simpa using h
        subst hm; decide
    have hge2 : 2 ≤ lp1CounterWeightFn m 26 := by
      dsimp only [lp1CounterWeightFn]
      simp only [h2, ↓reduceIte]
      split_ifs <;> norm_num
    have hge1 := lp1CounterWeightFn_ge_one 0 m
    linarith
  · have hge2 : 2 ≤ lp1CounterWeightFn 0 m := by
      dsimp only [lp1CounterWeightFn]
      simp only [h1, ↓reduceIte]
      split_ifs <;> norm_num
    have hge1 := lp1CounterWeightFn_ge_one m 26
    linarith

/-- Explicit `ZMod 29` counterexample to the `\eqref{eq:LP1}` inequality `2x_a ≤ x_b + x_c` when
`2a = b + c = -3`: there is a strictly positive, cyclic-invariant edge weight `w` minimizing
`P_{0, 26}` among all `0`-to-`26` walks in `paleyGraph (ZMod 29)`, yet
`2 * w s(0, 13) > w s(0, 4) + w s(0, 22)` even though `13, 4, 22 ∈ R` and `2 * 13 = 4 + 22 ≠ 3`.
-/
theorem lp1_ineq_false_on_zmod_29 :
    have : Fact (Nat.Prime 29) := ⟨by decide⟩
    ∃ (hp5 : 5 < 29) (hneg1 : IsSquare (-1 : ZMod 29)) (h2 : ¬ IsSquare (2 : ZMod 29))
      (h3 : ¬ IsSquare (3 : ZMod 29)) (w : Sym2 (ZMod 29) → ℝ),
      (∀ e, 0 < w e) ∧
      (∀ u v t : ZMod 29, w s(u + t, v + t) = w s(u, v)) ∧
      (∀ q : (FiniteField.paleyGraph (ZMod 29) (paleyCardModFour hp5 hneg1)).Path 0 26,
        walkWeight w ((paleyPathSystem hp5 hneg1 h2 h3).path 0 26).1 ≤ walkWeight w q.1) ∧
      ((13 : ZMod 29) ≠ 0 ∧ IsSquare (13 : ZMod 29) ∧
       (4 : ZMod 29) ≠ 0 ∧ IsSquare (4 : ZMod 29) ∧
       (22 : ZMod 29) ≠ 0 ∧ IsSquare (22 : ZMod 29) ∧
       2 * (13 : ZMod 29) = 4 + 22 ∧ 2 * (13 : ZMod 29) ≠ 3 ∧
       w s(0, 4) + w s(0, 22) < 2 * w s(0, 13)) := by
  intro hp
  have hp5 : 5 < 29 := by decide
  have hneg1 : IsSquare (-1 : ZMod 29) := ⟨12, by decide⟩
  have h2 : ¬ IsSquare (2 : ZMod 29) := by rintro ⟨r, hr⟩; fin_cases r <;> cases hr
  have h3 : ¬ IsSquare (3 : ZMod 29) := by rintro ⟨r, hr⟩; fin_cases r <;> cases hr
  refine ⟨hp5, hneg1, h2, h3, lp1CounterWeight, ?_, ?_, ?_, ?_⟩
  · intro e
    exact lt_of_lt_of_le zero_lt_one (lp1CounterWeight_ge_one e)
  · intro u v t
    simp only [lp1CounterWeight_mk, lp1CounterWeightFn, add_sub_add_right_eq_sub]
  · intro q
    have hP : walkWeight lp1CounterWeight
        ((paleyPathSystem hp5 hneg1 h2 h3).path 0 26).1 = 3 := by
      rw [paleyPathSystem_walkWeight_of_sub_eq_neg_three hp5 hneg1 h2 h3 _ (by decide)]
      have he1 : lp1CounterWeight s(0, (0 : ZMod 29) - 1) = 1 := by
        have h1 : (0 : ZMod 29) - (0 - 1) = 1 := rfl
        simp only [lp1CounterWeight_mk, lp1CounterWeightFn, h1, true_or, ↓reduceIte]
      have he2 : lp1CounterWeight s((0 : ZMod 29) - 1, (0 : ZMod 29) - 2) = 1 := by
        have h1 : ((0 : ZMod 29) - 1) - (0 - 2) = 1 := rfl
        simp only [lp1CounterWeight_mk, lp1CounterWeightFn, h1, true_or, ↓reduceIte]
      have he3 : lp1CounterWeight s((0 : ZMod 29) - 2, 26) = 1 := by
        have h1 : ((0 : ZMod 29) - 2) - 26 = (1 : ZMod 29) := rfl
        simp only [lp1CounterWeight_mk, lp1CounterWeightFn, h1, true_or, ↓reduceIte]
      rw [he1, he2, he3]
      norm_num
    rw [hP]
    cases hq : q.1 with
    | @cons _ m _ hadj₁ q₁ =>
      cases q₁ with
      | nil =>
        exfalso
        rw [FiniteField.paleyGraph_adj_iff] at hadj₁
        exact h3 (by simpa [show (0 : ZMod 29) - 26 = 3 by decide] using hadj₁.2)
      | @cons _ v₂ _ hadj₂ q₂ =>
        cases q₂ with
        | nil =>
          simp only [walkWeight_cons, walkWeight_nil, add_zero, lp1CounterWeight_mk]
          exact lp1Counter_two_step_ge_three m
        | cons hadj₃ q₃ =>
          have hlen : 3 ≤ (Walk.cons hadj₁ (Walk.cons hadj₂ (Walk.cons hadj₃ q₃))).length := by
            simp
          exact walkWeight_lp1Counter_ge_three_of_len hp _ hlen
  · refine ⟨by decide, ⟨10, rfl⟩, by decide, ⟨2, rfl⟩, by decide, ⟨14, rfl⟩,
      by decide, by decide, ?_⟩
    have hw4 : lp1CounterWeight s(0, 4) = 2 := by
      have ha : ¬ ((0 : ZMod 29) - 4 = 1 ∨ (4 : ZMod 29) - 0 = 1) := by decide
      have hb : ¬ ((0 : ZMod 29) - 4 = 13 ∨ (4 : ZMod 29) - 0 = 13) := by decide
      simp only [lp1CounterWeight_mk, lp1CounterWeightFn, ha, hb, ↓reduceIte]
    have hw22 : lp1CounterWeight s(0, 22) = 2 := by
      have ha : ¬ ((0 : ZMod 29) - 22 = 1 ∨ (22 : ZMod 29) - 0 = 1) := by decide
      have hb : ¬ ((0 : ZMod 29) - 22 = 13 ∨ (22 : ZMod 29) - 0 = 13) := by decide
      simp only [lp1CounterWeight_mk, lp1CounterWeightFn, ha, hb, ↓reduceIte]
    have hw13 : lp1CounterWeight s(0, 13) = 10 := by
      have ha : ¬ ((0 : ZMod 29) - 13 = 1 ∨ (13 : ZMod 29) - 0 = 1) := by decide
      have hb : (0 : ZMod 29) - 13 = 13 ∨ (13 : ZMod 29) - 0 = 13 := by decide
      simp only [lp1CounterWeight_mk, lp1CounterWeightFn, ha, hb, ↓reduceIte]
    rw [hw4, hw22, hw13]
    norm_num

private def isRPrime53 (x : ZMod 53) : Bool :=
  (x != 0) && (2 * x != 3) && (2 * x != -3) &&
    (List.finRange 53).any (fun r : Fin 53 ↦ ((r.1 : ZMod 53) * (r.1 : ZMod 53) == x))

private lemma isRPrime53_of_paleyRPrime {x : ZMod 53} (hx : PaleyRPrime 53 x) :
    isRPrime53 x = true := by
  rcases hx with ⟨hx0, ⟨r, rfl⟩, hx3, hxm3⟩
  simp only [isRPrime53, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
    List.mem_finRange, beq_iff_eq]
  refine ⟨⟨⟨hx0, hx3⟩, hxm3⟩, ⟨r.val, r.isLt⟩, trivial, ?_⟩
  simp [ZMod.natCast_val]

private def adj53Bool (u v : ZMod 53) : Bool :=
  isRPrime53 (2 * u - v) || ((u == 1) && isRPrime53 (3 - v))

private lemma adj53Bool_of_adj {hp29 : 29 ≤ 53} (hp : Fact (Nat.Prime 53))
    {u v : {x : ZMod 53 // PaleyRPrime 53 x}}
    (h : (paleyLP3Digraph (p := 53) hp29).Adj u v) :
    adj53Bool u.1 v.1 = true := by
  rcases (paleyLP3Digraph_adj_iff hp29 u v).mp h with h1 | ⟨hu1, h2⟩
  · simp [adj53Bool, isRPrime53_of_paleyRPrime h1]
  · simp [adj53Bool, hu1, isRPrime53_of_paleyRPrime h2]

/-- Explicit `ZMod 53` counterexample to the `4a = b` 2-step path claim in
`` (`PaleySystems.tex`, line 271): taking `a = 6 ∈ R'` and
`b = 24 = 4 * a ∈ R'` over `ZMod 53`, there is no vertex `β ∈ R'` with a 2-step directed path
`a → β → b` in `paleyLP3Digraph`. -/
theorem not_two_step_path_four_mul_zmod_53 :
    have : Fact (Nat.Prime 53) := ⟨by decide⟩
    ∃ (a b : {x : ZMod 53 // PaleyRPrime 53 x}),
      4 * a.1 = b.1 ∧
      ¬ ∃ β : {x : ZMod 53 // PaleyRPrime 53 x},
        (paleyLP3Digraph (p := 53) (by decide : 29 ≤ 53)).Adj a β ∧
        (paleyLP3Digraph (p := 53) (by decide : 29 ≤ 53)).Adj β b := by
  intro hp
  have ha : PaleyRPrime 53 6 :=
    ⟨by decide, ⟨18, rfl⟩, by decide, by decide⟩
  have hb : PaleyRPrime 53 24 :=
    ⟨by decide, ⟨17, rfl⟩, by decide, by decide⟩
  refine ⟨⟨6, ha⟩, ⟨24, hb⟩, rfl, ?_⟩
  rintro ⟨β, h1, h2⟩
  have h1b := adj53Bool_of_adj hp h1
  have h2b := adj53Bool_of_adj hp h2
  have hβb := isRPrime53_of_paleyRPrime β.2
  have hnone : ∀ x : ZMod 53,
      !(isRPrime53 x && adj53Bool 6 x && adj53Bool x 24) = true := by
    decide
  have hbad := hnone β.1
  simp [h1b, h2b, hβb] at hbad

private lemma paleyRPrime_neg_four {p : ℕ} [Fact p.Prime] (hp29 : 29 ≤ p)
    (hneg1 : IsSquare (-1 : ZMod p)) : PaleyRPrime p (-4) := by
  have h4ne : (4 : ZMod p) ≠ 0 := by
    simpa using nat_cast_ne_zero_of_lt (p := p) 4 (by omega) (by omega)
  have hm4_sq : IsSquare (-4 : ZMod p) := by
    have h4sq : IsSquare (4 : ZMod p) := ⟨2, by norm_num⟩
    simpa only [show (-1 : ZMod p) * 4 = -4 by ring] using hneg1.mul h4sq
  refine ⟨neg_ne_zero.mpr h4ne, hm4_sq, ?_, ?_⟩
  · intro h
    have h11 : (11 : ZMod p) = 0 := by linear_combination -h
    exact nat_cast_ne_zero_of_lt 11 (by omega) (by omega) h11
  · intro h
    have h5 : (5 : ZMod p) = 0 := by linear_combination -h
    exact nat_cast_ne_zero_of_lt 5 (by omega) (by omega) h5

/-- **Universal counterexample to the `4a = b` 2-step path claim in ``**
(`PaleySystems.tex`, line 271): for **every** prime `p > 5` with `-1 ∈ R` and `2, 3 ∈ N`
(including every prime in the paper's `p ≥ 1711` regime), taking `a = -1 ∈ R'` and
`b = -4 = 4 * a ∈ R'` yields a pair with **no** 2-step directed path `a → β → b` in
`paleyLP3Digraph`. -/
theorem not_two_step_path_four_mul {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) :
    let hp29 := paleyPrime_ge_29 hp5 hneg1 h2 h3
    ∃ (a b : {x : ZMod p // PaleyRPrime p x}),
      4 * a.1 = b.1 ∧
      ¬ ∃ β : {x : ZMod p // PaleyRPrime p x},
        (paleyLP3Digraph hp29).Adj a β ∧ (paleyLP3Digraph hp29).Adj β b := by
  have hp29 : 29 ≤ p := paleyPrime_ge_29 hp5 hneg1 h2 h3
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa using nat_cast_ne_zero_of_lt (p := p) 2 (by omega) (by omega)
  let a : {x : ZMod p // PaleyRPrime p x} := ⟨-1, paleyRPrime_neg_one hp29 hneg1⟩
  let b : {x : ZMod p // PaleyRPrime p x} := ⟨-4, paleyRPrime_neg_four hp29 hneg1⟩
  refine ⟨a, b, by dsimp [a, b]; ring, ?_⟩
  rintro ⟨β, hadj1, hadj2⟩
  have ha_ne1 : a.1 ≠ 1 := by
    dsimp [a]
    intro h
    exact h2ne (by linear_combination -h)
  have hc1 : PaleyRPrime p (2 * a.1 - β.1) :=
    ((paleyLP3Digraph_adj_iff hp29 a β).mp hadj1).resolve_right (fun h ↦ ha_ne1 h.1)
  have hu_ne : -2 - β.1 ≠ 0 := by simpa [a, show 2 * (-1 : ZMod p) = -2 by ring] using hc1.1
  have hu_sq : IsSquare (-2 - β.1) := by
    simpa [a, show 2 * (-1 : ZMod p) = -2 by ring] using hc1.2.1
  rcases (paleyLP3Digraph_adj_iff hp29 β b).mp hadj2 with hc2 | ⟨hβ1, _⟩
  · have hv_sq : IsSquare (2 * β.1 + 4) := by
      simpa [b, show 2 * β.1 - (-4 : ZMod p) = 2 * β.1 + 4 by ring] using hc2.2.1
    have hm2_ne : (-2 : ZMod p) ≠ 0 := neg_ne_zero.mpr h2ne
    have hv_ne : 2 * β.1 + 4 ≠ 0 := by
      rw [show 2 * β.1 + 4 = (-2) * (-2 - β.1) by ring]
      exact mul_ne_zero hm2_ne hu_ne
    have hq_v : quadraticChar (ZMod p) (2 * β.1 + 4) = 1 :=
      (quadraticChar_one_iff_isSquare hv_ne).mpr hv_sq
    rw [show 2 * β.1 + 4 = (-1) * 2 * (-2 - β.1) by ring, map_mul, map_mul,
      (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hneg1,
      quadraticChar_neg_one_iff_not_isSquare.mpr h2,
      (quadraticChar_one_iff_isSquare hu_ne).mpr hu_sq] at hq_v
    norm_num at hq_v
  · rw [hβ1, show (-2 : ZMod p) - 1 = -3 by ring] at hu_sq
    have h3sq : IsSquare (3 : ZMod p) := by
      simpa only [show (-1 : ZMod p) * (-3) = 3 by ring] using hneg1.mul hu_sq
    exact h3 h3sq

/-- Explicit `p ≥ 1711` witness refuting the `4a = b` 2-step path claim in ``
(`PaleySystems.tex`, lines 270–271) under all standing and local hypotheses (`p ≥ 1711`,
`-1 ∈ R`, `2, 3 ∈ N`). -/
theorem exists_paleyPrime_ge_1711_not_two_step_path_four_mul :
    ∃ (p : ℕ) (_ : Fact p.Prime) (hp5 : 5 < p) (hneg1 : IsSquare (-1 : ZMod p))
      (h2 : ¬ IsSquare (2 : ZMod p)) (h3 : ¬ IsSquare (3 : ZMod p)),
      1711 ≤ p ∧
      ∃ (a b : {x : ZMod p // PaleyRPrime p x}),
        4 * a.1 = b.1 ∧
        ¬ ∃ β : {x : ZMod p // PaleyRPrime p x},
          (paleyLP3Digraph (paleyPrime_ge_29 hp5 hneg1 h2 h3)).Adj a β ∧
          (paleyLP3Digraph (paleyPrime_ge_29 hp5 hneg1 h2 h3)).Adj β b := by
  obtain ⟨p, hgt, hp_prime, hp5, hneg1, h2, h3⟩ := exists_paleyPrime_gt 1711
  have hp : Fact p.Prime := ⟨hp_prime⟩
  exact ⟨p, hp, hp5, hneg1, h2, h3, le_of_lt hgt, not_two_step_path_four_mul hp5 hneg1 h2 h3⟩

end ErrataWitnesses

section OpenQuestions

/-- **Section 3 Conjecture** (`PaleySystems.tex`, lines 276–278):
Asymptotically almost every graph has a consistent, irreducible, non-metrizable path system;
specifically, in the binomial random graph `G(Fin n, 1/2)`, the probability that `G` admits a
consistent, irreducible, non-metrizable path system tends to `1` as `n → ∞`. -/
@[expose]
def erdosRenyiIrreducibleNonMetrizableConjecture : Prop :=
  Tendsto
    (fun n : ℕ ↦
      SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num, by norm_num⟩
        {G : SimpleGraph (Fin n) |
          ∃ P : PathSystem G, P.IsConsistent ∧ P.IsIrreducible ∧ ¬ P.IsMetrizable})
    atTop (nhds (1 : ℝ≥0∞))

/-- Definitional unfolding of `erdosRenyiIrreducibleNonMetrizableConjecture`. -/
lemma erdosRenyiIrreducibleNonMetrizableConjecture_def :
    erdosRenyiIrreducibleNonMetrizableConjecture =
      Tendsto
        (fun n : ℕ ↦
          SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num, by norm_num⟩
            {G : SimpleGraph (Fin n) |
              ∃ P : PathSystem G, P.IsConsistent ∧ P.IsIrreducible ∧ ¬ P.IsMetrizable})
        atTop (nhds (1 : ℝ≥0∞)) := rfl

/-- **Section 3 Open Problem 1** (`PaleySystems.tex`, lines 280–283):
For every `ε > 0`, as `n → ∞`, with probability tending to `1` in `G(Fin n, 1/2)`, `G` admits a
consistent path system and the number of metrizable or reducible consistent path systems on `G` is
at most `ε` times the total number of consistent path systems on `G` (`|R_G| = o_n(|Π_G|)` a.a.s.).
-/
@[expose]
def almostAllPathSystemsIrreducibleNonMetrizableQuestion : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto
      (fun n : ℕ ↦
        SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num, by norm_num⟩
          {G : SimpleGraph (Fin n) |
            (∃ P : PathSystem G, P.IsConsistent) ∧
            (Nat.card {P : PathSystem G //
              P.IsConsistent ∧ (P.IsMetrizable ∨ ¬ P.IsIrreducible)} : ℝ) ≤
              ε * (Nat.card {P : PathSystem G // P.IsConsistent} : ℝ)})
      atTop (nhds (1 : ℝ≥0∞))

/-- Definitional unfolding of `almostAllPathSystemsIrreducibleNonMetrizableQuestion`. -/
lemma almostAllPathSystemsIrreducibleNonMetrizableQuestion_def :
    almostAllPathSystemsIrreducibleNonMetrizableQuestion =
      (∀ ε : ℝ, 0 < ε →
        Tendsto
          (fun n : ℕ ↦
            SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num, by norm_num⟩
              {G : SimpleGraph (Fin n) |
                (∃ P : PathSystem G, P.IsConsistent) ∧
                (Nat.card {P : PathSystem G //
                  P.IsConsistent ∧ (P.IsMetrizable ∨ ¬ P.IsIrreducible)} : ℝ) ≤
                  ε * (Nat.card {P : PathSystem G // P.IsConsistent} : ℝ)})
          atTop (nhds (1 : ℝ≥0∞))) := rfl

end OpenQuestions

end Papers.arxiv_2104_08770
