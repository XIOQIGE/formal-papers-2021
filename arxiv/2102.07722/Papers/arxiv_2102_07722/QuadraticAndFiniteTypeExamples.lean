module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino,
   "Expansions in Cantor real bases", arXiv:2102.07722, https://arxiv.org/abs/2102.07722, DOI:
   https://doi.org/10.1007/s00605-021-01598-6. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_07722.PeriodicExamples
public import Papers.arxiv_2102_07722.AlternateExistence
public import TauCeti.NumberTheory.Pisot.Basic
public import PaperLib.NumberTheory.Real.Irrational

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Quadratic, Non-Pisot, and Non-Finite-Type Examples in Cantor Real Bases

Formalization of the remaining worked counterexamples, non-finite-type `β`-shifts, quadratic
non-Pisot base results (including Bassino's theorem for `β = √6(2 + √6)`), and Section 4/7.1–7.2
remarks in Émilie Charlier and Célia Cisternino, *Expansions in Cantor real bases*
(`arXiv:2102.07722`).

## Main declarations

* `Papers.arxiv_2102_07722.CantorRealBase.baseSqrt3Two`, `baseSqrt2Five`,
  `counterexample_greedy_one_lex_bases`: full Section 3 counterexample (`α = (2 + √3, 2)^ω`,
  `β = (2 + √2, 5)^ω`).
* `CantorRealBase.base1Sqrt13`, `base1Sqrt13_greedy_and_quasiGreedy`,
  `word_two_zeros_two_notMem_factors_base1Sqrt13`, `not_isOfFiniteType_betaShiftNat_base1Sqrt13`,
  `not_isOfFiniteType_betaSubshift_base1Sqrt13`: Example `ex:1+sqrt{13}` and Section 7.3 example
  showing `((1 + √13)/2, (5 + √13)/6)^ω` avoids `2(00)^*2` and is not of finite type.
* `CantorRealBase.isEventuallyPeriodic_quasiGreedyOne_iff_of_allFiniteWithin`,
  `CantorRealBase.isEventuallyPeriodic_quasiGreedyOne_iff_greedy_of_allFiniteWithin`,
  `bassinoQuadraticBaseVal`, `not_isPisot_bassinoQuadraticBaseVal`,
  `not_isEventuallyPeriodic_of_isRep_bassinoQuadraticBaseVal`, `baseThreeBassino`,
  `baseThreeBassino_greedy_and_quasiGreedy`, `IsAlternate.greedy_one_eq_of_digit_lt`:
  Remark (L523), Example `ex:PisotQuadratic` (with Bassino's non-Pisot quadratic theorem proved
  under standard Lean axioms), and Remark (L987).
* `CantorRealBase.baseSqrt6Three`, `baseSqrt6Three_greedy_shifts`,
  `baseSqrt6Three_quasiGreedyOne_shifts`, `baseSqrt6Three_sofic_vs_prod_not_eventuallyPeriodic`:
  Section 7.1 example `(√6, 3, (2 + √6)/3)^ω` whose shift `β`-expansions are all ultimately
  periodic (period `2` coprime to `3`) while its product `√6(2 + √6)` is not.

## Source correspondence

Corresponds to `CharlierCisternino2020.tex` (`arXiv:2102.07722`):
* Section 3 (L477–481): `baseSqrt3Two`, `baseSqrt2Five`, `counterexample_greedy_one_lex_bases`.
* Section 4 (`ex:1+sqrt{13}` L518–521) & Section 7.3 (L1318–1320): `base1Sqrt13`,
  `base1Sqrt13_greedy_and_quasiGreedy`, `word_two_zeros_two_notMem_factors_base1Sqrt13`,
  `not_isOfFiniteType_betaShiftNat_base1Sqrt13`, `not_isOfFiniteType_betaSubshift_base1Sqrt13`.
* Section 4 (Remark L523, `ex:PisotQuadratic` L525–528):
  `isEventuallyPeriodic_quasiGreedyOne_iff_of_allFiniteWithin`,
  `isEventuallyPeriodic_quasiGreedyOne_iff_greedy_of_allFiniteWithin`, `bassinoQuadraticBaseVal`,
  `not_isPisot_bassinoQuadraticBaseVal`,
  `not_isEventuallyPeriodic_of_isRep_bassinoQuadraticBaseVal`, `baseThreeBassino`,
  `baseThreeBassino_greedy_and_quasiGreedy`.
* Section 7.1 (L918–920) & Section 7.2 (Remark L987): `baseSqrt6Three`,
  `baseSqrt6Three_greedy_shifts`, `baseSqrt6Three_quasiGreedyOne_shifts`,
  `baseSqrt6Three_sofic_vs_prod_not_eventuallyPeriodic`, `IsAlternate.greedy_one_eq_of_digit_lt`.

## Formalization Notes

None.
-/

public section

open Filter Finset Polynomial
open scoped Topology

namespace Papers.arxiv_2102_07722

namespace CantorRealBase

/-! ### Local greedy calculation helpers -/

private lemma sqrt2_bounds : (7 / 5 : ℝ) < √2 ∧ √2 < (3 / 2 : ℝ) ∧ √2 ^ 2 = 2 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num,
    Real.sq_sqrt (by norm_num)⟩

private lemma sqrt3_bounds : (3 / 2 : ℝ) < √3 ∧ √3 < (2 : ℝ) ∧ √3 ^ 2 = 3 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num,
    Real.sq_sqrt (by norm_num)⟩

private lemma sqrt6_bounds : (12 / 5 : ℝ) < √6 ∧ √6 < (5 / 2 : ℝ) ∧ √6 ^ 2 = 6 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num,
    Real.sq_sqrt (by norm_num)⟩

private lemma sqrt13_bounds : (3 : ℝ) < √13 ∧ √13 < (4 : ℝ) ∧ √13 ^ 2 = 13 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num,
    Real.sq_sqrt (by norm_num)⟩

private lemma greedy_step' {β : CantorRealBase} {x r : ℝ} {n : ℕ}
    (hr : β.iterBetaMap n x = r) (d : ℕ) (r' : ℝ) (heq : β n * r = (d : ℝ) + r')
    (hnn : 0 ≤ r') (hlt : r' < 1) : β.greedy x n = d ∧ β.iterBetaMap (n + 1) x = r' := by
  have hfl : Nat.floor (β n * r) = d :=
    (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) d])).2 ⟨by linarith, by linarith⟩
  refine ⟨by rw [greedy_apply, hr, hfl], ?_⟩
  rw [iterBetaMap_succ, Dynamics.betaMap_apply, hr, heq]
  exact Int.fract_eq_iff.2 ⟨hnn, hlt, (d : ℤ), by push_cast; ring⟩

private lemma greedy_eq_padZero_of_iterBetaMap_zero' {β : CantorRealBase} {x : ℝ}
    {w : List ℕ} (hu : ∀ i : Fin w.length, β.greedy x i = w[i])
    (hz : β.iterBetaMap w.length x = 0) : β.greedy x = padZero w := by
  ext n; rcases lt_or_ge n w.length with hn | hn
  · rw [padZero_apply_of_lt hn]; exact hu ⟨n, hn⟩
  · rw [padZero_apply_of_le hn, greedy_apply, show n = w.length + (n - w.length) by omega,
      iterBetaMap_add, hz, iterBetaMap_zero_right, mul_zero, Nat.floor_zero]

private lemma greedy_eq_ultPeriodicWord_of_iterBetaMap_eq' {β : CantorRealBase} {x : ℝ}
    {u w : List ℕ} (hw : w ≠ []) (hper : ∀ n ≥ u.length, β (n + w.length) = β n)
    (heq : β.iterBetaMap (u.length + w.length) x = β.iterBetaMap u.length x)
    (hu : ∀ i : Fin u.length, β.greedy x i = u[i])
    (hw_d : ∀ j : Fin w.length, β.greedy x (u.length + j) = w[j]) :
    β.greedy x = ultPeriodicWord u w hw := by
  have hrem : ∀ k, β.iterBetaMap (u.length + w.length + k) x = β.iterBetaMap (u.length + k) x := by
    intro k; induction k with
    | zero => exact heq
    | succ k ih =>
      have ha : u.length + w.length + k = u.length + k + w.length := by omega
      rw [show u.length + w.length + (k + 1) = (u.length + w.length + k) + 1 by omega,
        show u.length + (k + 1) = (u.length + k) + 1 by omega, iterBetaMap_succ, iterBetaMap_succ,
        ha, hper (u.length + k) (by omega), ← ha, ih]
  have hdg : ∀ k, β.greedy x (u.length + w.length + k) = β.greedy x (u.length + k) := fun k ↦ by
    have ha : u.length + w.length + k = u.length + k + w.length := by omega
    rw [greedy_apply, greedy_apply, ha, hper (u.length + k) (by omega), ← ha, hrem k]
  have hmod : ∀ q r, β.greedy x (u.length + (w.length * q + r)) = β.greedy x (u.length + r) := by
    intro q r; induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, show u.length + (w.length * q + w.length + r) =
        u.length + w.length + (w.length * q + r) by omega, hdg, ih]
  ext n; rcases lt_or_ge n u.length with hn | hn
  · rw [ultPeriodicWord_apply_of_lt hw hn]; exact hu ⟨n, hn⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = u.length + k := ⟨n - u.length, by omega⟩
    rw [ultPeriodicWord_apply_add, List.periodicWord_def]
    conv_lhs => rw [← Nat.div_add_mod k w.length, hmod]
    exact hw_d ⟨k % w.length, Nat.mod_lt k (List.length_pos_iff.2 hw)⟩

private lemma finiteLen_padZero_of_last_pos' {w : List ℕ} (hw : w ≠ [])
    (hlast : 0 < w[w.length - 1]'(Nat.sub_lt (List.length_pos_iff.2 hw) Nat.zero_lt_one)) :
    finiteLen (padZero w) = w.length := by
  refine (finiteLen_eq_iff (isFiniteWord_padZero w)).2
    ⟨fun _ hn ↦ padZero_apply_of_le hn, fun hpos ↦ ?_⟩
  rw [padZero_apply_of_lt (Nat.sub_lt hpos zero_lt_one)]; exact hlast

/-! ### Full Section 3 counterexample (`(2 + √3, 2)^ω` vs. `(2 + √2, 5)^ω`) -/

/-- The `2`-alternate base `α = (2 + √3, 2)^ω`. -/
noncomputable def baseSqrt3Two : CantorRealBase :=
  ofPeriodic2 (2 + √3) 2 (by linarith [sqrt3_bounds.1]) (by norm_num)

/-- The `2`-alternate base `β = (2 + √2, 5)^ω`. -/
noncomputable def baseSqrt2Five : CantorRealBase :=
  ofPeriodic2 (2 + √2) 5 (by linarith [sqrt2_bounds.1]) (by norm_num)

/-- Explicit Section 3 counterexample (L477–481): `d_α(1) = 31^ω <_{lex} d_β(1)` (starting with
`32`), yet `β.partialProd 1 < α.partialProd 1` and `β <_{lex} α` pointwise as sequences. -/
theorem counterexample_greedy_one_lex_bases :
    baseSqrt3Two.greedy 1 = ultPeriodicWord [3] [1] (by simp) ∧
      baseSqrt2Five.greedy 1 0 = 3 ∧ baseSqrt2Five.greedy 1 1 = 2 ∧
      toLex (baseSqrt3Two.greedy 1) < toLex (baseSqrt2Five.greedy 1) ∧
      baseSqrt2Five.partialProd 1 < baseSqrt3Two.partialProd 1 ∧
      toLex (baseSqrt2Five : ℕ → ℝ) < toLex (baseSqrt3Two : ℕ → ℝ) := by
  obtain ⟨h3_gt, h3_lt, h3_sq⟩ := sqrt3_bounds
  obtain ⟨h2_gt, h2_lt, _⟩ := sqrt2_bounds
  have ⟨g0, r1⟩ := greedy_step' (baseSqrt3Two.iterBetaMap_zero 1) 3 (√3 - 1)
    (by simp [baseSqrt3Two]; ring) (by linarith) (by linarith)
  have ⟨g1, r2⟩ := greedy_step' r1 1 (2 * √3 - 3)
    (by simp only [baseSqrt3Two, ofPeriodic2_apply_odd _ _ _ _ (by decide : 1 % 2 = 1)]; ring)
    (by linarith) (by linarith)
  have ⟨g2, r3⟩ := greedy_step' r2 1 (√3 - 1)
    (by simp only [baseSqrt3Two, ofPeriodic2_apply_even _ _ _ _ (by decide : 2 % 2 = 0)]
        ring_nf; rw [h3_sq]; ring) (by linarith) (by linarith)
  have hα_11 : baseSqrt3Two.greedy 1 = ultPeriodicWord [3] [1, 1] (by simp) :=
    greedy_eq_ultPeriodicWord_of_iterBetaMap_eq' (by simp)
      (fun n _ ↦ (isAlternate_ofPeriodic2 _ _ _ _).apply_add_period n) (r3.trans r1.symm)
      (fun ⟨i, hi⟩ ↦ match i, hi with | 0, _ => g0 | _ + 1, hi => absurd hi (by simp))
      (fun ⟨j, hj⟩ ↦ match j, hj with
        | 0, _ => g1 | 1, _ => g2 | _ + 2, hj => absurd hj (by simp))
  have hα : baseSqrt3Two.greedy 1 = ultPeriodicWord [3] [1] (by simp) := by
    rw [hα_11]; ext n; cases n with
    | zero => simp
    | succ k =>
      rw [ultPeriodicWord_def, PiNat.prependWord_apply_of_le (by simp),
        ultPeriodicWord_def, PiNat.prependWord_apply_of_le (by simp),
        List.periodicWord_def, List.periodicWord_def]
      have hl : ([1, 1] : List ℕ).length = 2 := rfl
      have hsub : k + 1 - ([3] : List ℕ).length = k := by simp
      rw [hsub]
      rcases Nat.mod_two_eq_zero_or_one k with hm | hm <;> simp [hl, hm]
  have ⟨b0, br1⟩ := greedy_step' (baseSqrt2Five.iterBetaMap_zero 1) 3 (√2 - 1)
    (by simp [baseSqrt2Five]; ring) (by linarith) (by linarith)
  have h5_lt : 5 * √2 < 8 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have ⟨b1, _⟩ := greedy_step' br1 2 (5 * √2 - 7)
    (by simp only [baseSqrt2Five, ofPeriodic2_apply_odd _ _ _ _ (by decide : 1 % 2 = 1)]; ring)
    (by linarith) (by linarith)
  have hα1 : baseSqrt3Two.greedy 1 1 = 1 := by
    rw [hα, show (1 : ℕ) = [3].length + 0 by simp, ultPeriodicWord_apply_add]; simp
  have hlt_lex : toLex (baseSqrt3Two.greedy 1) < toLex (baseSqrt2Five.greedy 1) := by
    refine toLex_lt_iff.2 ⟨1, fun j hj ↦ ?_, by rw [hα1, b1]; omega⟩
    obtain rfl : j = 0 := by omega
    rw [hα]; simp [b0]
  have hlt_pp : baseSqrt2Five.partialProd 1 < baseSqrt3Two.partialProd 1 := by
    simp only [partialProd_one, baseSqrt2Five, baseSqrt3Two,
      ofPeriodic2_apply_even _ _ _ _ (Nat.zero_mod 2)]
    linarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 3)]
  have hlt_seq : toLex (baseSqrt2Five : ℕ → ℝ) < toLex (baseSqrt3Two : ℕ → ℝ) := by
    refine ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), ?_⟩
    simpa [partialProd_one] using hlt_pp
  exact ⟨hα, b0, b1, hlt_lex, hlt_pp, hlt_seq⟩

/-! ### Example `ex:1+sqrt{13}` and non-finite-type `β`-shift (L518–521, L1318–1320) -/

/-- The `2`-alternate base `B = ((1 + √13)/2, (5 + √13)/6)^ω` (`ex:1+sqrt{13}`). -/
noncomputable def base1Sqrt13 : CantorRealBase :=
  ofPeriodic2 ((1 + √13) / 2) ((5 + √13) / 6) (by linarith [sqrt13_bounds.1])
    (by linarith [sqrt13_bounds.1])

theorem isAlternate_base1Sqrt13 : base1Sqrt13.IsAlternate 2 :=
  isAlternate_ofPeriodic2 _ _ _ _

/-- Example `ex:1+sqrt{13}`: `d_B(1) = 201`, `d_{B^(1)}(1) = 11`, `d_{B^(1)}^*(1) = (10)^ω`,
and `d_B^*(1) = 200(10)^ω`. -/
theorem base1Sqrt13_greedy_and_quasiGreedy :
    base1Sqrt13.greedy 1 = padZero [2, 0, 1] ∧
      (base1Sqrt13.shift 1).greedy 1 = padZero [1, 1] ∧
      (base1Sqrt13.shift 1).quasiGreedyOne = List.periodicWord [1, 0] (by simp) ∧
      base1Sqrt13.quasiGreedyOne = ultPeriodicWord [2, 0, 0] [1, 0] (by simp) := by
  obtain ⟨hs, hs', hsq⟩ := sqrt13_bounds
  have ⟨g0, r1⟩ := greedy_step' (base1Sqrt13.iterBetaMap_zero 1) 2 ((√13 - 3) / 2)
    (by simp [base1Sqrt13]; ring) (by linarith) (by linarith)
  have ⟨g1, r2⟩ := greedy_step' r1 0 ((√13 - 1) / 6)
    (by simp only [base1Sqrt13, ofPeriodic2_apply_odd _ _ _ _ (by decide : 1 % 2 = 1)]
        ring_nf; rw [hsq]; ring) (by linarith) (by linarith)
  have ⟨g2, r3⟩ := greedy_step' r2 1 0
    (by simp only [base1Sqrt13, ofPeriodic2_apply_even _ _ _ _ (by decide : 2 % 2 = 0)]
        ring_nf; rw [hsq]; ring) le_rfl zero_lt_one
  have hg0 : base1Sqrt13.greedy 1 = padZero [2, 0, 1] :=
    greedy_eq_padZero_of_iterBetaMap_zero' (fun ⟨i, hi⟩ ↦ match i, hi with
      | 0, _ => g0 | 1, _ => g1 | 2, _ => g2 | _ + 3, hi => absurd hi (by simp)) r3
  have ⟨s0, sr1⟩ := greedy_step' ((base1Sqrt13.shift 1).iterBetaMap_zero 1) 1 ((√13 - 1) / 6)
    (by simp [base1Sqrt13]; ring) (by linarith) (by linarith)
  have ⟨s1, sr2⟩ := greedy_step' sr1 1 0
    (by simp only [base1Sqrt13, shift_apply,
          ofPeriodic2_apply_even _ _ _ _ (by decide : (1 + 1) % 2 = 0)]
        ring_nf; rw [hsq]; ring) le_rfl zero_lt_one
  have hg1 : (base1Sqrt13.shift 1).greedy 1 = padZero [1, 1] :=
    greedy_eq_padZero_of_iterBetaMap_zero' (fun ⟨i, hi⟩ ↦ match i, hi with
      | 0, _ => s0 | 1, _ => s1 | _ + 2, hi => absurd hi (by simp)) sr2
  have hfin1 : IsFiniteWord ((base1Sqrt13.shift 1).greedy 1) := hg1 ▸ isFiniteWord_padZero [1, 1]
  have hlen1 : finiteLen ((base1Sqrt13.shift 1).greedy 1) = 2 := by
    rw [hg1]; exact finiteLen_padZero_of_last_pos' (by simp) (by norm_num)
  have hsh2 : (base1Sqrt13.shift 1).shift 2 = base1Sqrt13.shift 1 := by
    rw [shift_shift]
    exact isAlternate_base1Sqrt13.shift_eq_of_mod_eq (by decide : (1 + 2) % 2 = 1 % 2)
  have hqg1 : (base1Sqrt13.shift 1).quasiGreedyOne = List.periodicWord [1, 0] (by simp) := by
    ext n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [List.periodicWord_def]
      rcases lt_or_ge n 2 with hn | hn
      · interval_cases n
        · have h := quasiGreedyOne_apply_lt_sub_one hfin1 (k := 0) (by omega)
          rw [hg1, padZero_apply_of_lt (by simp)] at h; exact h
        · have h := quasiGreedyOne_apply_sub_one hfin1; rw [hlen1] at h
          simpa [hg1] using h
      · have h := quasiGreedyOne_apply_of_le hfin1 (k := n) (by omega)
        rw [hlen1, hsh2, ih (n - 2) (by omega), List.periodicWord_def] at h
        rw [h]; congr 1; simp only [List.length_cons, List.length_nil]; omega
  have hfin0 : IsFiniteWord (base1Sqrt13.greedy 1) := hg0 ▸ isFiniteWord_padZero [2, 0, 1]
  have hlen0 : finiteLen (base1Sqrt13.greedy 1) = 3 := by
    rw [hg0]; exact finiteLen_padZero_of_last_pos' (by simp) (by norm_num)
  have hsh3 : base1Sqrt13.shift 3 = base1Sqrt13.shift 1 :=
    isAlternate_base1Sqrt13.shift_eq_of_mod_eq (by decide : 3 % 2 = 1 % 2)
  have hqg0 : base1Sqrt13.quasiGreedyOne = ultPeriodicWord [2, 0, 0] [1, 0] (by simp) := by
    ext n; rcases lt_or_ge n 3 with hn | hn
    · rw [ultPeriodicWord_apply_of_lt (by simp) (by simp; omega)]
      rcases (by omega : n < 2 ∨ n = 2) with hn2 | rfl
      · have h := quasiGreedyOne_apply_lt_sub_one hfin0 (k := n) (by omega)
        rw [hg0, padZero_apply_of_lt (by simp; omega)] at h
        interval_cases n <;> simpa using h
      · have h := quasiGreedyOne_apply_sub_one hfin0; rw [hlen0] at h
        simpa [hg0] using h
    · have h := quasiGreedyOne_apply_of_le hfin0 (k := n) (by omega)
      rw [hlen0, hsh3, hqg1] at h
      rw [h, ultPeriodicWord_def, PiNat.prependWord_apply_of_le (by simp; omega)]
      simp
  exact ⟨hg0, hg1, hqg1, hqg0⟩

/-- Section 7.3 example (L1318–1320): for `B = ((1 + √13)/2, (5 + √13)/6)^ω`, every word
`2 0^{2k} 2` is avoided by the `B`-shift `Σ_B`. -/
theorem word_two_zeros_two_notMem_factors_base1Sqrt13 (k : ℕ) :
    [2] ++ List.replicate (2 * k) 0 ++ [2] ∉
      ⋃ a ∈ base1Sqrt13.betaShiftSet, InfiniteWord.oneSidedWordFactors a := by
  let w : List ℕ := [2] ++ List.replicate (2 * k) 0 ++ [2]
  have hwlen : w.length = 2 * k + 2 := by simp [w]
  have hw0 : w[0]'(by rw [hwlen]; omega) = 2 := by simp [w]
  have hwlast : w[2 * k + 1]'(by rw [hwlen]; omega) = 2 := by
    dsimp only [w]
    rw [List.getElem_append_right (by simp)]
    simp
  have hfac : (⋃ a ∈ base1Sqrt13.betaShiftSet, InfiniteWord.oneSidedWordFactors a) =
      ⋃ i < 2, SymbolicDynamics.FullShift.prefixLanguage
        ((base1Sqrt13.shift i).greedyExpansions) := by
    rw [base1Sqrt13.factors_betaShiftSet_eq_prefixLanguage_unionShiftGreedy,
      isAlternate_base1Sqrt13.prefixLanguage_unionShiftGreedy_eq]
  have hq := base1Sqrt13_greedy_and_quasiGreedy
  intro hmem
  rw [hfac] at hmem
  simp only [Set.mem_iUnion, exists_prop,
    SymbolicDynamics.FullShift.mem_prefixLanguage_iff] at hmem
  obtain ⟨i, hi2, a, ha, haw⟩ := hmem
  rw [SymbolicDynamics.FullShift.prefixWord_eq_iff] at haw
  have ha0 : a 0 = 2 := by
    have h := haw.2 0 (by rw [hwlen]; omega)
    simpa [hw0] using h
  have ha_last : a (2 * k + 1) = 2 := by
    have h := haw.2 (2 * k + 1) (by rw [hwlen]; omega)
    simpa [hwlast] using h
  have hlt := ((base1Sqrt13.shift i).mem_greedyExpansions_iff_forall_shift_lt_quasiGreedyOne.1 ha)
  have hit_le : ∀ n, a n ≤ (base1Sqrt13.shift (i + n)).quasiGreedyOne 0 := fun n ↦ by
    have hlt_n := hlt n
    rw [shift_shift] at hlt_n
    obtain ⟨j, hj, hltj⟩ := toLex_lt_iff.1 hlt_n
    cases j with
    | zero => simpa [SymbolicDynamics.FullShift.shift_apply] using hltj.le
    | succ _ =>
      simpa [SymbolicDynamics.FullShift.shift_apply] using (hj 0 (Nat.zero_lt_succ _)).le
  interval_cases i
  · have hodd : base1Sqrt13.shift (0 + (2 * k + 1)) = base1Sqrt13.shift 1 :=
      isAlternate_base1Sqrt13.shift_eq_of_mod_eq (by omega)
    have hle1 := hit_le (2 * k + 1)
    rw [hodd, hq.2.2.1] at hle1
    simp only [List.periodicWord_def, Nat.zero_mod, List.length_cons,
      List.length_nil, zero_add] at hle1
    have hget : [1, 0][0] = 1 := rfl
    rw [hget] at hle1; omega
  · have hle0 := hit_le 0
    rw [Nat.add_zero, hq.2.2.1] at hle0
    simp only [List.periodicWord_def, Nat.zero_mod, List.length_cons,
      List.length_nil, zero_add] at hle0
    have hget : [1, 0][0] = 1 := rfl
    rw [hget] at hle0; omega

private lemma zero_two_mem_alphabet_base1Sqrt13 :
    0 ∈ base1Sqrt13.alphabet ∧ 2 ∈ base1Sqrt13.alphabet := by
  refine ⟨base1Sqrt13.zero_mem_alphabet, base1Sqrt13.le_floor_mem_alphabet 0 ?_⟩
  obtain ⟨hs, _⟩ := sqrt13_bounds
  have h2 : (2 : ℝ) ≤ (1 + √13) / 2 := by linarith
  exact Nat.le_floor (by simpa [base1Sqrt13] using h2)

private lemma padZero_two_mem_greedyExpansions_base1Sqrt13 :
    padZero [2] ∈ base1Sqrt13.greedyExpansions := by
  have hq := base1Sqrt13_greedy_and_quasiGreedy
  refine base1Sqrt13.mem_greedyExpansions_iff_forall_shift_lt_quasiGreedyOne.2 fun n ↦ ?_
  cases n with
  | zero =>
    rw [SymbolicDynamics.FullShift.shift_zero, shift_zero, hq.2.2.2]
    refine toLex_lt_iff.2 ⟨3, fun j hj ↦ ?_, ?_⟩
    · interval_cases j
      · simp
      · simp [padZero_apply_of_le]
      · simp [padZero_apply_of_le]
    · rw [padZero_apply_of_le (by simp), ultPeriodicWord_def,
        PiNat.prependWord_apply_of_le (by simp)]; simp
  | succ m =>
    refine toLex_lt_iff.2 ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), ?_⟩
    rw [SymbolicDynamics.FullShift.shift_apply, padZero_apply_of_le (by simp)]
    exact (base1Sqrt13.shift (m + 1)).quasiGreedyOne_zero_pos

private lemma prepend_zeros_padZero_two_mem_shift1_base1Sqrt13 (k : ℕ) :
    (fun n ↦ if n = 2 * k + 1 then 2 else 0) ∈ (base1Sqrt13.shift 1).greedyExpansions := by
  have hq := base1Sqrt13_greedy_and_quasiGreedy
  refine (base1Sqrt13.shift 1).mem_greedyExpansions_iff_forall_shift_lt_quasiGreedyOne.2 fun n ↦ ?_
  rw [shift_shift]
  rcases lt_trichotomy n (2 * k + 1) with hlt | rfl | hgt
  · refine toLex_lt_iff.2 ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), ?_⟩
    simp only [SymbolicDynamics.FullShift.shift_apply, Nat.add_zero, hlt.ne, ↓reduceIte]
    exact (base1Sqrt13.shift (1 + n)).quasiGreedyOne_zero_pos
  · have heven : base1Sqrt13.shift (1 + (2 * k + 1)) = base1Sqrt13 :=
      isAlternate_base1Sqrt13.shift_eq_self_of_dvd ⟨k + 1, by omega⟩
    rw [heven, hq.2.2.2]
    refine toLex_lt_iff.2 ⟨3, fun j hj ↦ ?_, ?_⟩
    · interval_cases j <;> simp [SymbolicDynamics.FullShift.shift_apply]
    · simp only [SymbolicDynamics.FullShift.shift_apply, show 2 * k + 1 + 3 ≠ 2 * k + 1 by omega,
        ↓reduceIte]
      rw [ultPeriodicWord_def, PiNat.prependWord_apply_of_le (by simp)]; simp
  · refine toLex_lt_iff.2 ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), ?_⟩
    simp only [SymbolicDynamics.FullShift.shift_apply, Nat.add_zero, hgt.ne', ↓reduceIte]
    exact (base1Sqrt13.shift (1 + n)).quasiGreedyOne_zero_pos

private lemma x_two_zeros_two_notMem_betaShiftSet (k : ℕ) :
    (fun n ↦ if n = 0 ∨ n = 2 * k + 1 then 2 else 0) ∉ base1Sqrt13.betaShiftSet := by
  let x : ℕ → ℕ := fun n ↦ if n = 0 ∨ n = 2 * k + 1 then 2 else 0
  intro hx
  apply word_two_zeros_two_notMem_factors_base1Sqrt13 k
  refine Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨hx, InfiniteWord.mem_oneSidedWordFactors_iff.2
    ⟨0, List.ext_getElem (by simp) fun i hi _ ↦ ?_⟩⟩⟩
  have hi' : i < 2 * k + 2 := by simp at hi; omega
  rw [InfiniteWord.getElem_infSlice, Nat.zero_add]
  have hlen1 : ([2] ++ List.replicate (2 * k) 0).length = 2 * k + 1 := by
    simp only [List.length_append, List.length_singleton, List.length_replicate]; omega
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
  · simp [x]
  · rcases lt_or_eq_of_le (by omega : i ≤ 2 * k + 1) with himid | rfl
    · rw [List.getElem_append_left (hlen1 ▸ himid),
        List.getElem_append_right (by simp only [List.length_singleton]; omega)]
      simp [x, hipos.ne', himid.ne]
    · rw [List.getElem_append_right (hlen1 ▸ le_rfl)]
      simp [x]

/-- Section 7.3 example (L1318–1320): the `B`-shift `base1Sqrt13.betaShiftNat` over `ℕ` is not of
finite type. -/
theorem not_isOfFiniteType_betaShiftNat_base1Sqrt13 :
    ¬ base1Sqrt13.betaShiftNat.IsOfFiniteType := by
  rw [SymbolicDynamics.FullShift.Subshift.isOfFiniteType_iff]
  rintro ⟨F, hF⟩
  classical
  let W : Finset ℕ := F.biUnion SymbolicDynamics.FullShift.Pattern.support
  let k : ℕ := W.sup id + 1
  have hlt_M : ∀ p ∈ F, ∀ h ∈ p.support, h < 2 * k + 1 := fun p hp h hh ↦ by
    have hsup : h ≤ W.sup id := Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨p, hp, hh⟩)
    dsimp only [k]; omega
  let x : ℕ → ℕ := fun n ↦ if n = 0 ∨ n = 2 * k + 1 then 2 else 0
  have hx_mem : x ∈ SymbolicDynamics.FullShift.Subshift.ofForbidden
      (↑F : Set (SymbolicDynamics.FullShift.Pattern ℕ ℕ)) := by
    rw [SymbolicDynamics.FullShift.Subshift.mem_ofForbidden_iff]
    intro p hp g hoc
    have hpF : p ∈ F := Finset.mem_coe.mp hp
    by_cases hg : g = 0
    · subst hg
      have hy : padZero [2] ∈ base1Sqrt13.betaShiftNat :=
        mem_betaShiftNat_iff.2 (base1Sqrt13.unionShiftGreedy_subset_betaShiftSet
          (base1Sqrt13.greedyExpansions_subset_unionShiftGreedy
            padZero_two_mem_greedyExpansions_base1Sqrt13))
      rw [hF, SymbolicDynamics.FullShift.Subshift.mem_ofForbidden_iff] at hy
      refine hy p hp 0 (SymbolicDynamics.FullShift.Pattern.occursInAt_iff.mpr fun h hh ↦ ?_)
      have hhM : h ≠ 2 * k + 1 := Nat.ne_of_lt (hlt_M p hpF h hh)
      have hxy : padZero [2] (0 + h) = x (0 + h) := by
        cases h with
        | zero => simp [x]
        | succ h' =>
          have hne : h' ≠ 2 * k := by omega
          rw [padZero_apply_of_le (by simp)]
          simp [x, hne]
      rw [hxy, SymbolicDynamics.FullShift.Pattern.occursInAt_iff.mp hoc h hh]
    · let z : ℕ → ℕ := fun n ↦ if n = 2 * k + 1 then 2 else 0
      have hz : z ∈ base1Sqrt13.betaShiftNat :=
        mem_betaShiftNat_iff.2 (base1Sqrt13.unionShiftGreedy_subset_betaShiftSet
          (mem_unionShiftGreedy_iff.2 ⟨1, prepend_zeros_padZero_two_mem_shift1_base1Sqrt13 k⟩))
      rw [hF, SymbolicDynamics.FullShift.Subshift.mem_ofForbidden_iff] at hz
      refine hz p hp g (SymbolicDynamics.FullShift.Pattern.occursInAt_iff.mpr fun h hh ↦ ?_)
      have hxz : z (g + h) = x (g + h) := by simp [x, z, hg]
      rw [hxz, SymbolicDynamics.FullShift.Pattern.occursInAt_iff.mp hoc h hh]
  exact x_two_zeros_two_notMem_betaShiftSet k (mem_betaShiftNat_iff.1 (hF ▸ hx_mem))

/-- Section 7.3 example (L1318–1320): the `B`-shift `base1Sqrt13.betaSubshift` over the finite
alphabet `base1Sqrt13.Alphabet` is not of finite type. -/
theorem not_isOfFiniteType_betaSubshift_base1Sqrt13 :
    ¬ base1Sqrt13.betaSubshift.IsOfFiniteType := by
  rw [SymbolicDynamics.FullShift.Subshift.isOfFiniteType_iff]
  rintro ⟨F, hF⟩
  classical
  let W : Finset ℕ := F.biUnion SymbolicDynamics.FullShift.Pattern.support
  let k : ℕ := W.sup id + 1
  have hlt_M : ∀ p ∈ F, ∀ h ∈ p.support, h < 2 * k + 1 := fun p hp h hh ↦ by
    have hsup : h ≤ W.sup id := Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨p, hp, hh⟩)
    dsimp only [k]; omega
  obtain ⟨h0A, h2A⟩ := zero_two_mem_alphabet_base1Sqrt13
  let c0 : base1Sqrt13.Alphabet := ⟨0, h0A⟩
  let c2 : base1Sqrt13.Alphabet := ⟨2, h2A⟩
  let x : ℕ → base1Sqrt13.Alphabet := fun n ↦ if n = 0 ∨ n = 2 * k + 1 then c2 else c0
  have hx_val : (fun n ↦ (x n).1) = fun n ↦ if n = 0 ∨ n = 2 * k + 1 then 2 else 0 :=
    funext fun n ↦ by dsimp only [x]; split_ifs <;> rfl
  have hx_notMem : x ∉ base1Sqrt13.betaSubshift := by
    rw [mem_betaSubshift_iff, hx_val]
    exact x_two_zeros_two_notMem_betaShiftSet k
  have hx_mem : x ∈ SymbolicDynamics.FullShift.Subshift.ofForbidden
      (↑F : Set (SymbolicDynamics.FullShift.Pattern base1Sqrt13.Alphabet ℕ)) := by
    rw [SymbolicDynamics.FullShift.Subshift.mem_ofForbidden_iff]
    intro p hp g hoc
    have hpF : p ∈ F := Finset.mem_coe.mp hp
    by_cases hg : g = 0
    · subst hg
      let y : ℕ → base1Sqrt13.Alphabet := fun n ↦ if n = 0 then c2 else c0
      have hy_val : (fun n ↦ (y n).1) = padZero [2] := funext fun n ↦ by
        cases n with
        | zero => simp [y, c2]
        | succ _ => simp [y, c0, padZero_apply_of_le]
      have hy : y ∈ base1Sqrt13.betaSubshift := by
        rw [mem_betaSubshift_iff, hy_val]
        exact base1Sqrt13.unionShiftGreedy_subset_betaShiftSet
          (base1Sqrt13.greedyExpansions_subset_unionShiftGreedy
            padZero_two_mem_greedyExpansions_base1Sqrt13)
      rw [hF, SymbolicDynamics.FullShift.Subshift.mem_ofForbidden_iff] at hy
      refine hy p hp 0 (SymbolicDynamics.FullShift.Pattern.occursInAt_iff.mpr fun h hh ↦ ?_)
      have hhM : h ≠ 2 * k + 1 := Nat.ne_of_lt (hlt_M p hpF h hh)
      have hxy : y (0 + h) = x (0 + h) := by cases h with
        | zero => simp [x, y]
        | succ h' =>
          have hne : h' ≠ 2 * k := by omega
          simp [x, y, hne]
      rw [hxy, SymbolicDynamics.FullShift.Pattern.occursInAt_iff.mp hoc h hh]
    · let z : ℕ → base1Sqrt13.Alphabet := fun n ↦ if n = 2 * k + 1 then c2 else c0
      have hz_val : (fun n ↦ (z n).1) = fun n ↦ if n = 2 * k + 1 then 2 else 0 :=
        funext fun n ↦ by dsimp only [z]; split_ifs <;> rfl
      have hz : z ∈ base1Sqrt13.betaSubshift := by
        rw [mem_betaSubshift_iff, hz_val]
        exact base1Sqrt13.unionShiftGreedy_subset_betaShiftSet
          (mem_unionShiftGreedy_iff.2 ⟨1, prepend_zeros_padZero_two_mem_shift1_base1Sqrt13 k⟩)
      rw [hF, SymbolicDynamics.FullShift.Subshift.mem_ofForbidden_iff] at hz
      refine hz p hp g (SymbolicDynamics.FullShift.Pattern.occursInAt_iff.mpr fun h hh ↦ ?_)
      have hxz : z (g + h) = x (g + h) := by simp [x, z, hg]
      rw [hxz, SymbolicDynamics.FullShift.Pattern.occursInAt_iff.mp hoc h hh]
  exact hx_notMem (hF ▸ hx_mem)

/-! ### Remark (L523), Example `ex:PisotQuadratic` (L525–528), and Remark (L987) -/

/-- Remark (L523): if `d_β(1)` is finite and `k` finite steps reach `n = finiteStepShift β k`,
then `d_β^*(1)` is ultimately periodic iff `d_{β^{(n)}}^*(1)` is ultimately periodic. -/
theorem isEventuallyPeriodic_quasiGreedyOne_iff_of_allFiniteWithin {β : CantorRealBase} {k : ℕ}
    (hk : allFiniteWithin β k) :
    SymbolicDynamics.FullShift.IsEventuallyPeriodic β.quasiGreedyOne ↔
      SymbolicDynamics.FullShift.IsEventuallyPeriodic
        ((β.shift (finiteStepShift β k)).quasiGreedyOne) := by
  rw [← shift_finiteStepShift_quasiGreedyOne hk]
  exact (SymbolicDynamics.FullShift.isEventuallyPeriodic_shift_iff _ _).symm

/-- Remark (L523), infinite tail version: if `d_β(1)` is finite and `k` finite steps reach an
infinite expansion `d_{β^{(n)}}(1)` (`n = finiteStepShift β k`), then `d_β^*(1)` is ultimately
periodic iff `d_{β^{(n)}}(1)` is ultimately periodic. -/
theorem isEventuallyPeriodic_quasiGreedyOne_iff_greedy_of_allFiniteWithin {β : CantorRealBase}
    {k : ℕ} (hk : allFiniteWithin β k)
    (hinf : IsInfiniteWord ((β.shift (finiteStepShift β k)).greedy 1)) :
    SymbolicDynamics.FullShift.IsEventuallyPeriodic β.quasiGreedyOne ↔
      SymbolicDynamics.FullShift.IsEventuallyPeriodic
        ((β.shift (finiteStepShift β k)).greedy 1) := by
  rw [isEventuallyPeriodic_quasiGreedyOne_iff_of_allFiniteWithin hk,
    quasiGreedyOne_eq_greedy_of_isInfiniteWord _ hinf]

/-- The quadratic number `β = √6 * (2 + √6) = 6 + 2 * √6` of `ex:PisotQuadratic`. -/
noncomputable def bassinoQuadraticBaseVal : ℝ := √6 * (2 + √6)

theorem bassinoQuadraticBaseVal_eq : bassinoQuadraticBaseVal = 6 + 2 * √6 := by
  rw [bassinoQuadraticBaseVal, mul_add, mul_comm √6 2, ← sq, sqrt6_bounds.2.2]; ring

theorem one_lt_bassinoQuadraticBaseVal : 1 < bassinoQuadraticBaseVal := by
  rw [bassinoQuadraticBaseVal_eq]; linarith [sqrt6_bounds.1]

theorem irrational_bassinoQuadraticBaseVal : Irrational bassinoQuadraticBaseVal := by
  rw [bassinoQuadraticBaseVal_eq]
  simpa using (Real.irrational_sqrt_six.irrational_ratCast_add_ratCast_mul_iff (a := 6) (b := 2)).2
    (by norm_num)

private lemma bassino_poly_dvd_of_aeval_eq_zero {Q : ℚ[X]}
    (hQ : aeval bassinoQuadraticBaseVal Q = 0) :
    (X ^ 2 - C 12 * X + C 12 : ℚ[X]) ∣ Q ∧ aeval (6 - 2 * √6) Q = 0 := by
  let P : ℚ[X] := X ^ 2 - C 12 * X + C 12
  have hP_coeff : ∀ k : ℕ, P.coeff k =
      if k = 2 then 1 else if k = 1 then -12 else if k = 0 then 12 else 0 := fun k ↦ by
    dsimp only [P]
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    rcases k with _ | _ | _ | k <;> norm_num
  have hP_deg_le : P.natDegree ≤ 2 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ by
      rw [hP_coeff k]; split_ifs <;> first | omega | norm_num
  have hP_deg : P.natDegree = 2 :=
    le_antisymm hP_deg_le (le_natDegree_of_ne_zero (by rw [hP_coeff 2]; norm_num))
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg, hP_coeff 2]; norm_num
  have hP_ne_one : P ≠ 1 := fun h ↦ by
    have := congrArg Polynomial.natDegree h; simp [hP_deg] at this
  have hPb : aeval bassinoQuadraticBaseVal P = 0 := by
    simp only [P, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, eq_ratCast, Rat.cast_ofNat]
    rw [bassinoQuadraticBaseVal_eq]; ring_nf; rw [sqrt6_bounds.2.2]; ring
  have hPb' : aeval (6 - 2 * √6) P = 0 := by
    simp only [P, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, eq_ratCast, Rat.cast_ofNat]
    ring_nf; rw [sqrt6_bounds.2.2]; ring
  let R := Q %ₘ P
  have hR_deg : R.natDegree < 2 := hP_deg ▸ natDegree_modByMonic_lt Q hP_monic hP_ne_one
  have hR_sum : R = C (R.coeff 0) + C (R.coeff 1) * X := by
    rw [R.as_sum_range_C_mul_X_pow' hR_deg, Finset.sum_range_succ, Finset.sum_range_one]
    simp [add_comm]
  have hdiv := modByMonic_add_div Q P
  have hRb : aeval bassinoQuadraticBaseVal R = 0 := by
    have := congrArg (aeval bassinoQuadraticBaseVal) hdiv
    simp only [map_add, map_mul, hPb, zero_mul, add_zero, hQ] at this
    exact this
  rw [hR_sum] at hRb
  simp only [map_add, map_mul, aeval_C, aeval_X, eq_ratCast] at hRb
  rw [bassinoQuadraticBaseVal_eq] at hRb
  have hlin : ((R.coeff 0 + 6 * R.coeff 1 : ℚ) : ℝ) + ((2 * R.coeff 1 : ℚ) : ℝ) * √6 = 0 := by
    push_cast; linarith
  obtain ⟨h0, h1⟩ := Real.irrational_sqrt_six.ratCast_add_ratCast_mul_eq_zero_iff.1 hlin
  have hR1 : R.coeff 1 = 0 := by linarith
  have hR0 : R.coeff 0 = 0 := by linarith
  have hR_zero : R = 0 := by rw [hR_sum, hR0, hR1, map_zero, zero_mul, add_zero]
  change R + P * (Q /ₘ P) = Q at hdiv
  rw [hR_zero, zero_add] at hdiv
  refine ⟨⟨Q /ₘ P, hdiv.symm⟩, ?_⟩
  rw [← hdiv, map_mul, hPb', zero_mul]

/-- The quadratic number `β = √6(2 + √6)` is not a Pisot number. -/
theorem not_isPisot_bassinoQuadraticBaseVal : ¬ TauCeti.IsPisot bassinoQuadraticBaseVal := by
  intro hp
  obtain ⟨hint, _, hroots⟩ := TauCeti.isPisot_iff_minpoly_rat.1 hp
  have hmin_ne : minpoly ℚ bassinoQuadraticBaseVal ≠ 0 :=
    minpoly.ne_zero (hint.tower_top (A := ℚ))
  have hconj := (bassino_poly_dvd_of_aeval_eq_zero (minpoly.aeval ℚ bassinoQuadraticBaseVal)).2
  have hmem : ((6 - 2 * √6 : ℝ) : ℂ) ∈ (minpoly ℚ bassinoQuadraticBaseVal).aroots ℂ := by
    rw [Polynomial.mem_aroots]
    refine ⟨hmin_ne, ?_⟩
    rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply ℂ,
      Complex.coe_algebraMap, Complex.ofReal_eq_zero, hconj]
  obtain ⟨hs6, hs6', _⟩ := sqrt6_bounds
  have hne : ((6 - 2 * √6 : ℝ) : ℂ) ≠ (bassinoQuadraticBaseVal : ℂ) := by
    intro heq
    have hre := congrArg Complex.re heq
    simp only [Complex.ofReal_re] at hre
    rw [bassinoQuadraticBaseVal_eq] at hre
    linarith
  have hnorm : ‖((6 - 2 * √6 : ℝ) : ℂ)‖ < 1 := hroots _ hmem hne
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hnorm
  linarith

/-- Bassino's (2002) theorem for `β = √6(2 + √6)` proved unconditionally under standard Lean axioms:
no `β`-representation of `1` is eventually periodic. -/
theorem not_isEventuallyPeriodic_of_isRep_bassinoQuadraticBaseVal {a : ℕ → ℕ}
    (ha : (const bassinoQuadraticBaseVal one_lt_bassinoQuadraticBaseVal).IsRep a 1) :
    ¬ SymbolicDynamics.FullShift.IsEventuallyPeriodic a := by
  intro hper
  obtain ⟨u, w, hw, rfl⟩ := exists_ultPeriodicWord_of_isEventuallyPeriodic hper
  let b := bassinoQuadraticBaseVal
  let b' : ℝ := 6 - 2 * √6
  have hb : 1 < b := one_lt_bassinoQuadraticBaseVal
  have hb' : 1 < b' := by dsimp only [b']; linarith [sqrt6_bounds.2.1]
  let m := u.length
  let q := w.length
  have hq : 0 < q := List.length_pos_iff.2 hw
  have hrep_c : ∀ (c : ℝ) (hc : 1 < c),
      (const c hc).IsRep (ultPeriodicWord u w hw)
        ((const c hc).finVal u + ((const c hc).finVal w * c ^ q / (c ^ q - 1)) / c ^ m) := by
    intro c hc
    have hsh := shift_const c hc m
    have halt : (const c hc).IsAlternate 1 := isAlternate_const c hc
    have hper_w := halt.isRep_periodicWord hw (one_dvd q)
    rw [partialProd_const] at hper_w
    have hpre := ((const c hc).isRep_prependWord u (List.periodicWord w hw) _).2 (hsh ▸ hper_w)
    rwa [hsh, partialProd_const, ← ultPeriodicWord_def] at hpre
  let Q : ℚ[X] :=
    X ^ m * (X ^ q - 1) -
      (X ^ q - 1) * (∑ i : Fin m, C (u[i] : ℚ) * X ^ (m - 1 - i.1)) -
      (∑ j : Fin q, C (w[j] : ℚ) * X ^ (q - 1 - j.1))
  have haeval_iff : ∀ (c : ℝ) (hc : 1 < c),
      aeval c Q = 0 ↔
        (const c hc).finVal u + ((const c hc).finVal w * c ^ q / (c ^ q - 1)) / c ^ m = 1 := by
    intro c hc
    have hcpos : 0 < c := zero_lt_one.trans hc
    have hcm : c ^ m ≠ 0 := pow_ne_zero m hcpos.ne'
    have hcq : 1 < c ^ q := one_lt_pow₀ hc hq.ne'
    have hcq1 : c ^ q - 1 ≠ 0 := sub_ne_zero.2 hcq.ne'
    have hfu : (const c hc).finVal u * c ^ m =
        ∑ i : Fin m, (u[i] : ℝ) * c ^ (m - 1 - i.1) := by
      rw [finVal_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [partialProd_const]
      have hexp : m - 1 - i.1 + (i.1 + 1) = m := by have := i.2; omega
      have hc_ne : c ^ (i.1 + 1) ≠ 0 := pow_ne_zero _ hcpos.ne'
      rw [div_mul_eq_mul_div, div_eq_iff hc_ne, mul_assoc, ← pow_add, hexp]
    have hfw : (const c hc).finVal w * c ^ q =
        ∑ j : Fin q, (w[j] : ℝ) * c ^ (q - 1 - j.1) := by
      rw [finVal_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [partialProd_const]
      have hexp : q - 1 - j.1 + (j.1 + 1) = q := by have := j.2; omega
      have hc_ne : c ^ (j.1 + 1) ≠ 0 := pow_ne_zero _ hcpos.ne'
      rw [div_mul_eq_mul_div, div_eq_iff hc_ne, mul_assoc, ← pow_add, hexp]
    have hQ_c : aeval c Q =
        c ^ m * (c ^ q - 1) *
          (1 - ((const c hc).finVal u +
            ((const c hc).finVal w * c ^ q / (c ^ q - 1)) / c ^ m)) := by
      simp only [Q, map_sub, map_mul, map_pow, map_one, map_sum, aeval_X, aeval_C, eq_ratCast,
        Rat.cast_natCast]
      rw [← hfu, ← hfw]
      field_simp [hcm, hcq1]
      ring
    rw [hQ_c, mul_eq_zero, mul_eq_zero, or_iff_right hcm, or_iff_right hcq1, sub_eq_zero, eq_comm]
  have h1_b : (const b hb).finVal u + ((const b hb).finVal w * b ^ q / (b ^ q - 1)) / b ^ m = 1 :=
    (hrep_c b hb).val_eq.symm.trans ha.val_eq
  have hb_Q : aeval b Q = 0 := (haeval_iff b hb).2 h1_b
  have hb'_Q : aeval b' Q = 0 := (bassino_poly_dvd_of_aeval_eq_zero hb_Q).2
  have hrep_b' : (const b' hb').IsRep (ultPeriodicWord u w hw) 1 := by
    have h1 := (haeval_iff b' hb').1 hb'_Q
    simpa only [h1] using hrep_c b' hb'
  have hbeq : b = b' := realBase_hasRealVal_one_unique (fun _ ↦ Nat.cast_nonneg _) hb hb'
    ((hasRealVal_iff _ _ _).2 ((isRep_iff _ _ _).1 ha))
    ((hasRealVal_iff _ _ _).2 ((isRep_iff _ _ _).1 hrep_b'))
  dsimp only [b, b'] at hbeq
  rw [bassinoQuadraticBaseVal_eq] at hbeq
  linarith [sqrt6_bounds.1]

/-- For `β = √6(2 + √6)`, `d_β(1)` is infinite and neither `d_β(1)` nor `d_β^*(1)` is
ultimately periodic. -/
theorem bassinoQuadraticBaseVal_greedy_one_infinite_and_not_eventuallyPeriodic :
    let β := const bassinoQuadraticBaseVal one_lt_bassinoQuadraticBaseVal
    IsInfiniteWord (β.greedy 1) ∧
      ¬ SymbolicDynamics.FullShift.IsEventuallyPeriodic (β.greedy 1) ∧
      ¬ SymbolicDynamics.FullShift.IsEventuallyPeriodic β.quasiGreedyOne := by
  intro β
  have hg_np : ¬ SymbolicDynamics.FullShift.IsEventuallyPeriodic (β.greedy 1) :=
    not_isEventuallyPeriodic_of_isRep_bassinoQuadraticBaseVal (β.isRep_greedy zero_le_one)
  have hq_np : ¬ SymbolicDynamics.FullShift.IsEventuallyPeriodic β.quasiGreedyOne :=
    not_isEventuallyPeriodic_of_isRep_bassinoQuadraticBaseVal β.isRep_quasiGreedyOne
  have hinf : IsInfiniteWord (β.greedy 1) := by
    rw [isInfiniteWord_iff, isFiniteWord_iff]
    rintro ⟨N, hN⟩
    exact hg_np (SymbolicDynamics.FullShift.isEventuallyPeriodic_iff.2
      ⟨1, Nat.zero_lt_one, N, fun n hn ↦ by rw [hN n hn, hN (n + 1) (by omega)]⟩)
  exact ⟨hinf, hg_np, hq_np⟩

/-- The Cantor base `B = (3, β, β, β, ...)` of `ex:PisotQuadratic` with `β = √6(2 + √6)`. -/
noncomputable def baseThreeBassino : CantorRealBase :=
  let seq : ℕ → ℝ := fun n ↦ if n = 0 then 3 else bassinoQuadraticBaseVal
  ofFiniteRange seq (fun n ↦ by
    dsimp only [seq]; split_ifs
    · norm_num
    · exact one_lt_bassinoQuadraticBaseVal)
    ((Set.Finite.insert 3 (Set.finite_singleton bassinoQuadraticBaseVal)).subset <| by
      rintro _ ⟨n, rfl⟩; dsimp only [seq]; split_ifs <;> simp)

theorem baseThreeBassino_apply_zero : baseThreeBassino 0 = 3 := by
  simp [baseThreeBassino]

theorem baseThreeBassino_shift_one :
    baseThreeBassino.shift 1 =
      const bassinoQuadraticBaseVal one_lt_bassinoQuadraticBaseVal := by
  ext n; simp [baseThreeBassino, shift_apply]

/-- Example `ex:PisotQuadratic` (L525–528): for `B = (3, β, β, β, ...)` with `β = √6(2 + √6)`,
`d_B(1) = 3`, `d_{B^(1)}(1) = d_β(1)` is infinite not ultimately periodic, and
`d_B^*(1) = 2 d_{B^(1)}^*(1)` is not ultimately periodic. -/
theorem baseThreeBassino_greedy_and_quasiGreedy :
    baseThreeBassino.greedy 1 = padZero [3] ∧
      (baseThreeBassino.shift 1).greedy 1 =
        (const bassinoQuadraticBaseVal one_lt_bassinoQuadraticBaseVal).greedy 1 ∧
      baseThreeBassino.quasiGreedyOne =
        PiNat.prependWord [2]
          ((const bassinoQuadraticBaseVal one_lt_bassinoQuadraticBaseVal).quasiGreedyOne) ∧
      IsInfiniteWord ((baseThreeBassino.shift 1).greedy 1) ∧
      ¬ SymbolicDynamics.FullShift.IsEventuallyPeriodic ((baseThreeBassino.shift 1).greedy 1) ∧
      ¬ SymbolicDynamics.FullShift.IsEventuallyPeriodic baseThreeBassino.quasiGreedyOne := by
  have hg0 : baseThreeBassino.greedy 1 = padZero [3] := by
    simpa using shift_greedy_one_of_eq_natCast (β := baseThreeBassino) (n := 0) (k := 3)
      baseThreeBassino_apply_zero
  have hfin : IsFiniteWord (baseThreeBassino.greedy 1) := hg0 ▸ isFiniteWord_padZero [3]
  have hlen : finiteLen (baseThreeBassino.greedy 1) = 1 := by
    rw [hg0]; exact finiteLen_padZero_of_last_pos' (by simp) (by norm_num)
  have hqg : baseThreeBassino.quasiGreedyOne =
      PiNat.prependWord [2]
        ((const bassinoQuadraticBaseVal one_lt_bassinoQuadraticBaseVal).quasiGreedyOne) := by
    have hq := quasiGreedyOne_eq_prependWord_of_isFiniteWord hfin
    rw [hlen] at hq
    dsimp only at hq
    have hpad0 : padZero [3] 0 - 1 = 2 := by rw [padZero_apply_of_lt (by simp)]; norm_num
    rw [Nat.sub_self, List.ofFn_zero, List.nil_append, hg0, hpad0,
      baseThreeBassino_shift_one] at hq
    exact hq
  have hbas := bassinoQuadraticBaseVal_greedy_one_infinite_and_not_eventuallyPeriodic
  have hsh_np : ¬ SymbolicDynamics.FullShift.IsEventuallyPeriodic
      ((baseThreeBassino.shift 1).greedy 1) := by
    rw [baseThreeBassino_shift_one]; exact hbas.2.1
  have hsh_inf : IsInfiniteWord ((baseThreeBassino.shift 1).greedy 1) := by
    rw [baseThreeBassino_shift_one]; exact hbas.1
  have hqg_np :
      ¬ SymbolicDynamics.FullShift.IsEventuallyPeriodic baseThreeBassino.quasiGreedyOne := by
    intro hper
    rw [← SymbolicDynamics.FullShift.isEventuallyPeriodic_shift_iff _ 1] at hper
    have hsh_q : SymbolicDynamics.FullShift.shift 1 baseThreeBassino.quasiGreedyOne =
        (const bassinoQuadraticBaseVal one_lt_bassinoQuadraticBaseVal).quasiGreedyOne := by
      rw [hqg]; ext n; rw [SymbolicDynamics.FullShift.shift_apply]
      simpa using PiNat.prependWord_apply_length_add [2]
        ((const bassinoQuadraticBaseVal one_lt_bassinoQuadraticBaseVal).quasiGreedyOne) n
    rw [hsh_q] at hper
    exact hbas.2.2 hper
  exact ⟨hg0, by rw [baseThreeBassino_shift_one], hqg, hsh_inf, hsh_np, hqg_np⟩

/-- Remark (L987): for an alternate base `β` of length `p`, a `β`-representation `a` of `1`
satisfying `σ^{p m}(a) <_{lex} a` for all `m ≥ 1` and `a_{p m + i} < ⌊β_i⌋ - 1` for all
`m` and `1 ≤ i < p` is equal to `d_β(1)`. -/
theorem IsAlternate.greedy_one_eq_of_digit_lt {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) {a : ℕ → ℕ} (ha : β.IsRep a 1)
    (h0 : ∀ m ≥ 1, toLex (SymbolicDynamics.FullShift.shift (p * m) a) < toLex a)
    (hdigit : ∀ m i : ℕ, 1 ≤ i → i < p → a (p * m + i) < Nat.floor (β i) - 1) :
    a = β.greedy 1 := by
  refine (hβ.greedy_one_eq_iff ha).2 ⟨h0, fun m i hi1 hip ↦ ?_⟩
  have hfl_le : Nat.floor (β i) - 1 ≤ (β.shift i).quasiGreedyOne 0 := by
    by_cases hfin : IsFiniteWord ((β.shift i).greedy 1)
    · have hℓ : 0 < finiteLen ((β.shift i).greedy 1) := finiteLen_greedy_one_pos _ hfin
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hℓ) with h1 | h2
      · rw [show (0 : ℕ) = finiteLen ((β.shift i).greedy 1) - 1 by omega,
          quasiGreedyOne_apply_sub_one hfin, ← h1, Nat.sub_self, greedy_zero, shift_apply,
          add_zero, mul_one]
      · rw [quasiGreedyOne_apply_lt_sub_one hfin (by omega), greedy_zero, shift_apply, add_zero,
          mul_one]
        exact Nat.sub_le _ 1
    · rw [quasiGreedyOne_eq_greedy_of_isInfiniteWord _ (isInfiniteWord_iff.2 hfin), greedy_zero,
        shift_apply, add_zero, mul_one]
      exact Nat.sub_le _ 1
  exact toLex_lt_iff.2 ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
    (hdigit m i hi1 hip).trans_le hfl_le⟩

/-! ### Section 7.1 example: `(√6, 3, (2 + √6)/3)^ω` (L918–920) -/

/-- The `3`-alternate base `B' = (√6, 3, (2 + √6)/3)^ω` of Section 7.1 (L918–920). -/
noncomputable def baseSqrt6Three : CantorRealBase :=
  ofPeriodic3 √6 3 ((2 + √6) / 3) (by linarith [sqrt6_bounds.1]) (by norm_num)
    (by linarith [sqrt6_bounds.1])

theorem isAlternate_baseSqrt6Three : baseSqrt6Three.IsAlternate 3 :=
  isAlternate_ofPeriodic3 _ _ _ _ _ _

/-- Section 7.1 example (L918–920): `d_{B'}(1) = 2(10)^ω` (period `2` coprime to `3`),
`d_{B'^(1)}(1) = 3`, and `d_{B'^(2)}(1) = 11002`. -/
theorem baseSqrt6Three_greedy_shifts :
    baseSqrt6Three.greedy 1 = ultPeriodicWord [2] [1, 0] (by simp) ∧
      (baseSqrt6Three.shift 1).greedy 1 = padZero [3] ∧
      (baseSqrt6Three.shift 2).greedy 1 = padZero [1, 1, 0, 0, 2] ∧
      Nat.Coprime ([1, 0] : List ℕ).length 3 := by
  obtain ⟨hgt, hlt, hsq⟩ := sqrt6_bounds
  have ⟨g0, r1⟩ := greedy_step' (baseSqrt6Three.iterBetaMap_zero 1) 2 (√6 - 2)
    (by simp [baseSqrt6Three]) (by linarith) (by linarith)
  have ⟨g1, r2⟩ := greedy_step' r1 1 (3 * √6 - 7)
    (by simp only [baseSqrt6Three, ofPeriodic3_apply_one _ _ _ _ _ _ (by decide : 1 % 3 = 1)]; ring)
    (by linarith) (by linarith)
  have ⟨g2, r3⟩ := greedy_step' r2 0 ((4 - √6) / 3)
    (by simp only [baseSqrt6Three, ofPeriodic3_apply_two _ _ _ _ _ _ (by decide : 2 % 3 = 2)]
        ring_nf; rw [hsq]; ring) (by linarith) (by linarith)
  have ⟨g3, r4⟩ := greedy_step' r3 1 ((4 * √6 - 9) / 3)
    (by simp only [baseSqrt6Three, ofPeriodic3_apply_zero _ _ _ _ _ _ (by decide : 3 % 3 = 0)]
        ring_nf; rw [hsq]; ring) (by linarith) (by linarith)
  have ⟨g4, r5⟩ := greedy_step' r4 0 (4 * √6 - 9)
    (by simp only [baseSqrt6Three, ofPeriodic3_apply_one _ _ _ _ _ _ (by decide : 4 % 3 = 1)]; ring)
    (by linarith) (by linarith)
  have ⟨g5, r6⟩ := greedy_step' r5 1 ((3 - √6) / 3)
    (by simp only [baseSqrt6Three, ofPeriodic3_apply_two _ _ _ _ _ _ (by decide : 5 % 3 = 2)]
        ring_nf; rw [hsq]; ring) (by linarith) (by linarith)
  have ⟨g6, r7⟩ := greedy_step' r6 0 (√6 - 2)
    (by simp only [baseSqrt6Three, ofPeriodic3_apply_zero _ _ _ _ _ _ (by decide : 6 % 3 = 0)]
        ring_nf; rw [hsq]; ring) (by linarith) (by linarith)
  have hper6 : ∀ n ≥ 1, baseSqrt6Three (n + 6) = baseSqrt6Three n := fun n _ ↦ by
    rw [show n + 6 = n + 3 + 3 by omega, isAlternate_baseSqrt6Three.apply_add_period,
      isAlternate_baseSqrt6Three.apply_add_period]
  have hg0_6 : baseSqrt6Three.greedy 1 = ultPeriodicWord [2] [1, 0, 1, 0, 1, 0] (by simp) :=
    greedy_eq_ultPeriodicWord_of_iterBetaMap_eq' (by simp) hper6 (r7.trans r1.symm)
      (fun ⟨i, hi⟩ ↦ match i, hi with | 0, _ => g0 | _ + 1, hi => absurd hi (by simp))
      (fun ⟨j, hj⟩ ↦ match j, hj with
        | 0, _ => g1 | 1, _ => g2 | 2, _ => g3 | 3, _ => g4 | 4, _ => g5 | 5, _ => g6
        | _ + 6, hj => absurd hj (by simp))
  have hg0 : baseSqrt6Three.greedy 1 = ultPeriodicWord [2] [1, 0] (by simp) := by
    rw [hg0_6]; ext n; cases n with
    | zero => simp
    | succ k =>
      rw [ultPeriodicWord_def, PiNat.prependWord_apply_of_le (by simp),
        ultPeriodicWord_def, PiNat.prependWord_apply_of_le (by simp),
        List.periodicWord_def, List.periodicWord_def]
      have hl6 : ([1, 0, 1, 0, 1, 0] : List ℕ).length = 6 := rfl
      have hl2 : ([1, 0] : List ℕ).length = 2 := rfl
      simp only [hl6, hl2, List.length_singleton, Nat.add_sub_cancel]
      rcases (by omega : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨
          k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5) with h | h | h | h | h | h
      · have h2 : k % 2 = 0 := by omega
        simp [h, h2]
      · have h2 : k % 2 = 1 := by omega
        simp [h, h2]
      · have h2 : k % 2 = 0 := by omega
        simp [h, h2]
      · have h2 : k % 2 = 1 := by omega
        simp [h, h2]
      · have h2 : k % 2 = 0 := by omega
        simp [h, h2]
      · have h2 : k % 2 = 1 := by omega
        simp [h, h2]
  have hg1 : (baseSqrt6Three.shift 1).greedy 1 = padZero [3] := by
    simpa using shift_greedy_one_of_eq_natCast (β := baseSqrt6Three) (n := 1) (k := 3)
      (by simp [baseSqrt6Three, ofPeriodic3_apply_one])
  have ⟨s0, sr1⟩ := greedy_step' ((baseSqrt6Three.shift 2).iterBetaMap_zero 1) 1 ((√6 - 1) / 3)
    (by simp [baseSqrt6Three, ofPeriodic3_apply_two]; ring) (by linarith) (by linarith)
  have ⟨s1, sr2⟩ := greedy_step' sr1 1 ((3 - √6) / 3)
    (by simp only [baseSqrt6Three, shift_apply,
          ofPeriodic3_apply_zero _ _ _ _ _ _ (by decide : (2 + 1) % 3 = 0)]
        ring_nf; rw [hsq]; ring) (by linarith) (by linarith)
  have ⟨s2, sr3⟩ := greedy_step' sr2 0 (3 - √6)
    (by simp only [baseSqrt6Three, shift_apply,
          ofPeriodic3_apply_one _ _ _ _ _ _ (by decide : (2 + 2) % 3 = 1)]; ring)
    (by linarith) (by linarith)
  have ⟨s3, sr4⟩ := greedy_step' sr3 0 (√6 / 3)
    (by simp only [baseSqrt6Three, shift_apply,
          ofPeriodic3_apply_two _ _ _ _ _ _ (by decide : (2 + 3) % 3 = 2)]
        ring_nf; rw [hsq]; ring) (by linarith) (by linarith)
  have ⟨s4, sr5⟩ := greedy_step' sr4 2 0
    (by simp only [baseSqrt6Three, shift_apply,
          ofPeriodic3_apply_zero _ _ _ _ _ _ (by decide : (2 + 4) % 3 = 0)]
        ring_nf; rw [hsq]; ring) le_rfl zero_lt_one
  have hg2 : (baseSqrt6Three.shift 2).greedy 1 = padZero [1, 1, 0, 0, 2] :=
    greedy_eq_padZero_of_iterBetaMap_zero' (fun ⟨i, hi⟩ ↦ match i, hi with
      | 0, _ => s0 | 1, _ => s1 | 2, _ => s2 | 3, _ => s3 | 4, _ => s4
      | _ + 5, hi => absurd hi (by simp)) sr5
  exact ⟨hg0, hg1, hg2, by decide⟩

theorem baseSqrt6Three_quasiGreedyOne_shifts :
    baseSqrt6Three.quasiGreedyOne = ultPeriodicWord [2] [1, 0] (by simp) ∧
      (baseSqrt6Three.shift 1).quasiGreedyOne = List.periodicWord [2, 1, 1, 0, 0, 1] (by simp) ∧
      (baseSqrt6Three.shift 2).quasiGreedyOne = List.periodicWord [1, 1, 0, 0, 1, 2] (by simp) := by
  have hg := baseSqrt6Three_greedy_shifts
  have hqg0 : baseSqrt6Three.quasiGreedyOne = ultPeriodicWord [2] [1, 0] (by simp) := by
    rw [quasiGreedyOne_eq_greedy_of_isInfiniteWord _
      (hg.1 ▸ (isInfiniteWord_ultPeriodicWord_iff (by simp)).2 ⟨1, by simp, Nat.zero_lt_one⟩),
      hg.1]
  have hfin1 : IsFiniteWord ((baseSqrt6Three.shift 1).greedy 1) := hg.2.1 ▸ isFiniteWord_padZero [3]
  have hlen1 : finiteLen ((baseSqrt6Three.shift 1).greedy 1) = 1 := by
    rw [hg.2.1]; exact finiteLen_padZero_of_last_pos' (by simp) (by norm_num)
  have hfin2 : IsFiniteWord ((baseSqrt6Three.shift 2).greedy 1) :=
    hg.2.2.1 ▸ isFiniteWord_padZero [1, 1, 0, 0, 2]
  have hlen2 : finiteLen ((baseSqrt6Three.shift 2).greedy 1) = 5 := by
    rw [hg.2.2.1]; exact finiteLen_padZero_of_last_pos' (by simp) (by norm_num)
  have h12 : (baseSqrt6Three.shift 1).quasiGreedyOne 0 = 2 ∧
      ∀ r, (baseSqrt6Three.shift 1).quasiGreedyOne (r + 1) =
        (baseSqrt6Three.shift 2).quasiGreedyOne r := by
    refine ⟨?_, fun r ↦ ?_⟩
    · have h := quasiGreedyOne_apply_sub_one hfin1
      rw [hlen1, Nat.sub_self, hg.2.1, padZero_apply_of_lt (by simp)] at h
      exact h
    · have h := quasiGreedyOne_apply_of_le hfin1 (k := r + 1) (by omega)
      rwa [hlen1, Nat.add_sub_cancel, shift_shift] at h
  have h21 : ∀ i < 4, (baseSqrt6Three.shift 2).quasiGreedyOne i = [1, 1, 0, 0, 2][i]! := by
    intro i hi
    have h := quasiGreedyOne_apply_lt_sub_one hfin2 (k := i) (by omega)
    rw [hg.2.2.1, padZero_apply_of_lt (by
      simp only [List.length_cons, List.length_nil]; omega)] at h
    interval_cases i <;> exact h
  have h24 : (baseSqrt6Three.shift 2).quasiGreedyOne 4 = 1 := by
    have h := quasiGreedyOne_apply_sub_one hfin2
    rw [hlen2, show (5 - 1 : ℕ) = 4 by rfl, hg.2.2.1, padZero_apply_of_lt (by simp)] at h
    norm_num at h
    exact h
  have h2_tail : ∀ r, (baseSqrt6Three.shift 2).quasiGreedyOne (r + 5) =
      (baseSqrt6Three.shift 1).quasiGreedyOne r := fun r ↦ by
    have h := quasiGreedyOne_apply_of_le hfin2 (k := r + 5) (by omega)
    have hsh : (baseSqrt6Three.shift 2).shift 5 = baseSqrt6Three.shift 1 := by
      rw [shift_shift]; exact isAlternate_baseSqrt6Three.shift_eq_of_mod_eq (by decide)
    rwa [hlen2, Nat.add_sub_cancel, hsh] at h
  have hqg1 : (baseSqrt6Three.shift 1).quasiGreedyOne =
      List.periodicWord [2, 1, 1, 0, 0, 1] (by simp) := by
    ext n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [List.periodicWord_def]
      rcases lt_or_ge n 6 with hn | hn
      · interval_cases n
        · exact h12.1
        · rw [h12.2 0, h21 0 (by omega)]; rfl
        · rw [h12.2 1, h21 1 (by omega)]; rfl
        · rw [h12.2 2, h21 2 (by omega)]; rfl
        · rw [h12.2 3, h21 3 (by omega)]; rfl
        · rw [h12.2 4, h24]; rfl
      · obtain ⟨r, rfl⟩ : ∃ r, n = r + 6 := ⟨n - 6, by omega⟩
        rw [show r + 6 = (r + 5) + 1 by omega, h12.2, h2_tail, ih r (by omega),
          List.periodicWord_def]
        congr 1; simp only [List.length_cons, List.length_nil]; omega
  have hqg2 : (baseSqrt6Three.shift 2).quasiGreedyOne =
      List.periodicWord [1, 1, 0, 0, 1, 2] (by simp) := by
    ext n; rw [← h12.2 n, hqg1, List.periodicWord_def, List.periodicWord_def]
    simp only [List.length_cons, List.length_nil]
    rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨
        n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with h | h | h | h | h | h
    · have h1 : (n + 1) % 6 = 1 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 6 = 2 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 6 = 3 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 6 = 4 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 6 = 5 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 6 = 0 := by omega
      simp [h, h1]
  exact ⟨hqg0, hqg1, hqg2⟩

/-- Section 7.1 example (L918–920): all `d_{B'^{(i)}}^*(1)` (`i < 3`) are ultimately periodic (so
`B'.betaSubshift` and `B'.betaShiftNat` are sofic), while for the product base
`β = ∏_{i=0}^{2} B'_i = √6(2 + √6)`, `d_β^*(1)` is not ultimately periodic. -/
theorem baseSqrt6Three_sofic_vs_prod_not_eventuallyPeriodic :
    (∀ i < 3, SymbolicDynamics.FullShift.IsEventuallyPeriodic
        ((baseSqrt6Three.shift i).quasiGreedyOne)) ∧
      baseSqrt6Three.betaSubshift.IsSofic ∧
      baseSqrt6Three.betaShiftNat.IsSofic ∧
      1 < baseSqrt6Three.partialProd 3 ∧
      baseSqrt6Three.partialProd 3 = bassinoQuadraticBaseVal ∧
      ∀ h : 1 < baseSqrt6Three.partialProd 3,
        ¬ SymbolicDynamics.FullShift.IsEventuallyPeriodic
          (const (baseSqrt6Three.partialProd 3) h).quasiGreedyOne := by
  have hq := baseSqrt6Three_quasiGreedyOne_shifts
  have hper : ∀ i < 3, SymbolicDynamics.FullShift.IsEventuallyPeriodic
      ((baseSqrt6Three.shift i).quasiGreedyOne) := fun i hi ↦ by
    interval_cases i
    · rw [shift_zero, hq.1]; exact isEventuallyPeriodic_ultPeriodicWord _ _ _
    · rw [hq.2.1]; exact isEventuallyPeriodic_periodicWord _ _
    · rw [hq.2.2]; exact isEventuallyPeriodic_periodicWord _ _
  have hprod : baseSqrt6Three.partialProd 3 = bassinoQuadraticBaseVal := by
    simp [partialProd_succ, baseSqrt6Three, bassinoQuadraticBaseVal]
    ring
  have h1 : 1 < baseSqrt6Three.partialProd 3 := hprod ▸ one_lt_bassinoQuadraticBaseVal
  refine ⟨hper, isAlternate_baseSqrt6Three.isSofic_of_forall_isEventuallyPeriodic hper,
    isAlternate_baseSqrt6Three.isSofic_betaShiftNat_of_forall_isEventuallyPeriodic hper,
    h1, hprod, fun h ↦ ?_⟩
  have hconst : const (baseSqrt6Three.partialProd 3) h =
      const bassinoQuadraticBaseVal one_lt_bassinoQuadraticBaseVal := by
    ext n; simp only [const_apply, hprod]
  rw [hconst]
  exact bassinoQuadraticBaseVal_greedy_one_infinite_and_not_eventuallyPeriodic.2.2

end CantorRealBase

end Papers.arxiv_2102_07722
