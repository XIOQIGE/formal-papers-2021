module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay V. Proskurin, "On Separation
   between the Degree of a Boolean Function and the Block Sensitivity", arXiv:2101.08600,
   https://arxiv.org/abs/2101.08600. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08600.GridBounds
public import CslibFrontier.Computability.QueryComplexity.Midrijanis
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import CslibFrontier.Computability.QueryComplexity.Huang
import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import CslibFrontier.Computability.QueryComplexity.Relations
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Exact polynomial degree vs. block sensitivity, sensitivity, and decision tree complexity

This module formalizes Section 2 (Lemmas `\ref{symmetrization}` and Theorem `\ref{reduction}`)
and Section 3 (Theorems `\ref{warm-up}` and `\ref{main}`, Lemmas `\ref{c3_bound}` and
`\ref{sum_bound}`, and Corollaries 1 and 2) of Nikolay V. Proskurin, *On Separation between the
Degree of a Boolean Function and the Block Sensitivity* (`arXiv:2101.08600`).

## Boundary condition `bs(f) ≠ 1`

For the 1-bit dictatorship `f(x) = x₀` on `n ≥ 1` variables, `deg(f) = bs(f) = s(f) = D(f) = 1`,
whereas `√(6/5) > 1` and `√10 - 2 > 1`. Consequently, the literal unguarded inequalities of
Theorems `\ref{warm-up}`, `\ref{main}`, and Corollaries 1 and 2 fail when `bs(f) = 1` (equivalently
`D(f) = 1`). We commit explicit counterexample theorems under standard Lean axioms disproving the
unguarded forms and prove the sharp repaired statements under `blockSensitivity f ≠ 1` (and
`complexity f ≠ 1` for Corollary 2).

## Main results

* `Papers.arxiv_2101_08600.symmetrization_lemma` and
  `Papers.arxiv_2101_08600.symmetrization_binomial_repr`: Lemma `\ref{symmetrization}` and
  Equation `\eqref{representation}`.
* `Papers.arxiv_2101_08600.exists_fullySensitiveAtZero_reduction`: Theorem `\ref{reduction}`
  (simultaneously preserving exact degree and `ε`-approximate degree).
* `Papers.arxiv_2101_08600.third_derivative_lower_bound`: Lemma `\ref{c3_bound}`.
* `Papers.arxiv_2101_08600.tsum_inv_mul_two_pow_lt_one_eighth`: Lemma `\ref{sum_bound}`.
* `Papers.arxiv_2101_08600.degree_sq_ge_sqrt_six_fifths_mul_blockSensitivity` and
  `Papers.arxiv_2101_08600.not_warm_up_literal`: Theorem `\ref{warm-up}`
  (repaired + counterexample).
* `Papers.arxiv_2101_08600.degree_sq_ge_sqrt_ten_sub_two_mul_blockSensitivity` and
  `Papers.arxiv_2101_08600.not_main_literal`: Theorem `\ref{main}` (repaired + counterexample).
* `Papers.arxiv_2101_08600.sensitivity_pow_four_ge_sqrt_ten_sub_two_mul_blockSensitivity`,
  `Papers.arxiv_2101_08600.degree_cube_ge_sqrt_ten_sub_two_mul_complexity`, and their literal
  counterexamples: Corollaries 1 and 2.
-/

public section

namespace Papers.arxiv_2101_08600

open Cslib Cslib.BitString Cslib.QueryComplexity Cslib.DecisionTree Finset Polynomial Real
open scoped NNReal

/-! ### Lemma `\ref{symmetrization}` and Equation `\eqref{representation}` -/

/-- **Lemma `\ref{symmetrization}` of `arXiv:2101.08600` (Minsky–Papert symmetrization)**:
for any real function `p` on `{0, 1}ⁿ` of degree at most `D`, there exists a univariate polynomial
`q : ℝ[X]` of degree at most `D` such that `p^{sym}(x) = q(weight x)` for every `x ∈ {0, 1}ⁿ`. -/
theorem symmetrization_lemma {n D : ℕ} {p : BitString n → ℝ} (hp : p ∈ lowDegree ℝ (Fin n) D) :
    ∃ q : ℝ[X], q.natDegree ≤ D ∧
      ∀ x : BitString n, symmetrization p x = q.eval (weight x : ℝ) := by
  obtain ⟨q, hq_deg, hq⟩ := exists_natDegree_le_eval_eq_layerAverage hp
  refine ⟨q, hq_deg, fun x ↦ ?_⟩
  rw [symmetrization_eq_layerAverage]
  have hwx : weight x ≤ Fintype.card (Fin n) := by
    simpa [weight] using (card_le_univ ({i : Fin n | x i = true} : Finset (Fin n)))
  exact (hq (weight x) hwx).symm

/-- **Equation `\eqref{representation}` of `arXiv:2101.08600`**:
the symmetrization polynomial admits an explicit binomial-basis expansion
`q(x) = ∑_{k ≤ d} c_k * binomialBasisPoly k` with `d ≤ D`. -/
theorem symmetrization_binomial_repr {n D : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) D) :
    ∃ (q : ℝ[X]) (c : ℕ → ℝ), q.natDegree ≤ D ∧
      q = ∑ k ∈ range (q.natDegree + 1), C (c k) * binomialBasisPoly k ∧
      ∀ x : BitString n, symmetrization p x = q.eval (weight x : ℝ) := by
  obtain ⟨q, hq_deg, hq⟩ := symmetrization_lemma hp
  obtain ⟨c, hc⟩ := exists_binomialBasis_repr (d := q.natDegree) le_rfl
  exact ⟨q, c, hq_deg, hc, hq⟩

/-! ### Theorem `\ref{reduction}` (Nisan–Szegedy reduction to fully sensitive functions) -/

/-- Flip in `x` the blocks `B j` corresponding to coordinates set to `true` in `y`. -/
private def flipBlocks {n m : ℕ} (B : Fin m → Block n) (x : BitString n) (y : BitString m) :
    BitString n :=
  flipBlock (({j | y j = true} : Finset (Fin m)).biUnion B) x

private theorem bitVal_flipBlocks_mem_lowDegree {n m : ℕ} {B : Fin m → Block n}
    (hB : Pairwise fun j j' ↦ Disjoint (B j) (B j')) (x : BitString n) (i : Fin n) :
    (fun y ↦ bitVal ℝ (flipBlocks B x y i)) ∈ lowDegree ℝ (Fin m) 1 := by
  by_cases hi : ∃ j, i ∈ B j
  · obtain ⟨j, hj⟩ := hi
    have hmem (y : BitString m) :
        i ∈ ({j | y j = true} : Finset (Fin m)).biUnion B ↔ y j = true := by
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨j', hj', hij'⟩ ↦ hB.eq (Finset.not_disjoint_iff.mpr ⟨i, hij', hj⟩) ▸ hj',
        fun h ↦ ⟨j, h, hj⟩⟩
    have h : (fun y ↦ bitVal ℝ (flipBlocks B x y i)) = fun y ↦ bitVal ℝ (x i ^^ y j) := by
      funext y
      unfold flipBlocks
      by_cases hy : y j = true
      · rw [flipBlock_apply_of_mem ((hmem y).mpr hy), hy, Bool.xor_true]
      · rw [flipBlock_apply_of_notMem (mt (hmem y).mp hy), Bool.eq_false_iff.mpr hy,
          Bool.xor_false]
    rw [h]
    cases x i
    · simpa using bitVal_mem_lowDegree (R := ℝ) j
    · have := one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) j)
      convert this using 1
      funext y
      simp [bitVal_not]
  · push Not at hi
    have h : (fun y ↦ bitVal ℝ (flipBlocks B x y i)) = fun _ ↦ bitVal ℝ (x i) := by
      funext y
      rw [flipBlocks, flipBlock_apply_of_notMem (by simp [hi])]
    rw [h]
    exact const_mem_lowDegree 1 _

/-- **Theorem `\ref{reduction}` of `arXiv:2101.08600`** (Nisan–Szegedy reduction, both exact and
`ε`-approximate): for every Boolean function `f : {0, 1}ⁿ → {0, 1}`, there exists a Boolean
function `g : {0, 1}^{bs(f)} → {0, 1}` that is fully sensitive at `0` with `deg(g) ≤ deg(f)` and
`adeg_ε(g) ≤ adeg_ε(f)` for every `ε : ℝ≥0`. -/
theorem exists_fullySensitiveAtZero_reduction {n : ℕ} (f : BooleanFunction n) :
    ∃ g : BooleanFunction (blockSensitivity f),
      IsFullySensitiveAtZero g ∧ degree g ≤ degree f ∧
      ∀ ε : ℝ≥0, approxDegree ε g ≤ approxDegree ε f := by
  classical
  obtain ⟨x, -, hx⟩ := exists_mem_eq_sup univ univ_nonempty (blockSensitivityAt f)
  obtain ⟨F, hF, hFcard⟩ := exists_mem_eq_sup (sensitiveFamilies f x)
    ⟨∅, mem_sensitiveFamilies.mpr ⟨by simp, by simp⟩⟩ card
  rw [mem_sensitiveFamilies] at hF
  have hm_eq : #F = blockSensitivity f := (hx.trans hFcard).symm
  let B : Fin (blockSensitivity f) → Block n :=
    fun j ↦ (F.equivFin.symm (j.cast hm_eq.symm) : Block n)
  have hBF (j : Fin (blockSensitivity f)) : B j ∈ F := (F.equivFin.symm (j.cast hm_eq.symm)).2
  have hBinj : Function.Injective B := fun j j' h ↦ by
    have h1 := F.equivFin.symm.injective (Subtype.ext h)
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  have hB : Pairwise fun j j' ↦ Disjoint (B j) (B j') := fun j j' hjj ↦
    hF.2 (hBF j) (hBF j') (hBinj.ne hjj)
  let g : BooleanFunction (blockSensitivity f) := fun y ↦ f (flipBlocks B x y) ^^ f x
  have hg0 : g (fun _ ↦ false) = false := by
    simp [g, flipBlocks]
  have hg_fs : IsFullySensitiveAtZero g := by
    refine ⟨hg0, le_antisymm (sensitivityAt_le_card _ _) ?_⟩
    have hge := card_le_sensitivityAt (f := g) (x := fun _ ↦ false) (S := univ) fun j _ ↦ by
      change g (Function.update (fun _ : Fin (blockSensitivity f) ↦ false) j (!(false))) ≠
        g (fun _ ↦ false)
      have hset : ({i : Fin (blockSensitivity f) |
          Function.update (fun _ : Fin (blockSensitivity f) ↦ false) j true i = true} :
          Finset (Fin (blockSensitivity f))) = {j} := by
        ext i; by_cases hij : i = j <;> simp [hij]
      have hsens : f (flipBlock (B j) x) ≠ f x := hF.1 (B j) (hBF j)
      rw [hg0]
      simp only [g, flipBlocks, hset, singleton_biUnion, Bool.not_false]
      simpa using hsens
    simpa [card_univ] using hge
  have happrox : ∀ ε : ℝ≥0, approxDegree ε g ≤ approxDegree ε f := by
    intro ε
    obtain ⟨p, hp_deg, hp_err⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
    let h : BitString n → ℝ := fun z ↦ if f x then 1 - p z else p z
    have hh_deg : h ∈ lowDegree ℝ (Fin n) (approxDegree ε f) := by
      cases hfx : f x
      · simpa [h, hfx] using hp_deg
      · convert one_sub_mem_lowDegree hp_deg using 1
        funext z; simp [h, hfx]
    have hq_deg : (fun y ↦ h (flipBlocks B x y)) ∈ lowDegree ℝ (Fin (blockSensitivity f))
        (approxDegree ε f) :=
      comp_mem_lowDegree (bitVal_flipBlocks_mem_lowDegree hB x) hh_deg
    refine approxDegree_le_of_mem_lowDegree hq_deg fun y ↦ ?_
    have h1 := hp_err (flipBlocks B x y)
    cases hfx : f x
    · simpa [h, g, hfx] using h1
    · rw [← abs_neg] at h1
      convert h1 using 2
      simp only [h, g, hfx, ↓reduceIte, Bool.xor_true, bitVal_not]
      ring
  have hdeg : degree g ≤ degree f := by
    simpa [approxDegree_zero] using happrox 0
  exact ⟨g, hg_fs, hdeg, happrox⟩

/-! ### Auxiliary lemmas for Section 3 -/

/-- Layer-average values for the symmetrization of a fully sensitive Boolean function. -/
private theorem symmetrization_values_exact {n : ℕ} (hn : 1 ≤ n) {f : BooleanFunction n}
    (hf : IsFullySensitiveAtZero f) {p : ℝ[X]}
    (hp : ∀ x : BitString n, symmetrization (fun y ↦ bitVal ℝ (f y)) x = p.eval (weight x : ℝ)) :
    p.eval 0 = 0 ∧ p.eval 1 = 1 ∧ ∀ k : ℕ, k ≤ n → p.eval (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hp_layer : ∀ k : ℕ, k ≤ n → p.eval (k : ℝ) = layerAverage (fun y ↦ bitVal ℝ (f y)) k := by
    intro k hk
    obtain ⟨x, hx⟩ := weightLayer_nonempty (n := n) hk
    have hwx : weight x = k := (mem_filter.mp hx).2
    have h1 := hp x
    rw [symmetrization_eq_layerAverage, hwx] at h1
    exact h1.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.cast_zero, hp_layer 0 (Nat.zero_le n), layerAverage]
    have hlayer0 : ({y : BitString n | weight y = 0} : Finset (BitString n)) = {fun _ ↦ false} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hw
        funext i
        by_contra h
        have hi : i ∈ univ.filter (fun j : Fin n ↦ y j = true) := by
          simp [Bool.eq_true_of_not_eq_false h]
        rw [card_eq_zero.mp hw] at hi
        exact notMem_empty i hi
      · rintro rfl; simp [weight]
    rw [hlayer0, Finset.expect_singleton, hf.1, bitVal_false]
    simp
  · rw [← Nat.cast_one, hp_layer 1 hn, layerAverage]
    have hne : ({y : BitString n | weight y = 1} : Finset (BitString n)).Nonempty :=
      weightLayer_nonempty (n := n) hn
    have hconst : ∀ y ∈ ({y : BitString n | weight y = 1} : Finset (BitString n)),
        bitVal ℝ (f y) = 1 := fun y hy ↦ by
      rw [hf.eval_of_weight_eq_one (mem_filter.mp hy).2, bitVal_true]
    rw [Finset.expect_eq_sum_div_card, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      mul_one, div_self (Nat.cast_ne_zero.mpr hne.card_ne_zero)]
    simp
  · intro k hk
    rw [hp_layer k hk, layerAverage]
    have hne : ({y : BitString n | weight y = k} : Finset (BitString n)).Nonempty :=
      weightLayer_nonempty (n := n) hk
    exact ⟨Finset.le_expect hne fun y _ ↦ by cases f y <;> simp,
      Finset.expect_le hne fun y _ ↦ by cases f y <;> simp⟩

/-- If `deg(f) ≤ 1`, then `bs(f) ≤ 1` (used for the `bs(f) ∈ {2, 3}` cases of
Theorem `\ref{main}`). -/
private theorem blockSensitivity_le_one_of_degree_le_one {n : ℕ} {f : BooleanFunction n}
    (hd : degree f ≤ 1) : blockSensitivity f ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨g, hg_fs, hg_deg, -⟩ := exists_fullySensitiveAtZero_reduction f
  have hmem : (fun y ↦ bitVal ℝ (g y)) ∈ lowDegree ℝ (Fin (blockSensitivity f)) 1 :=
    degree_le_iff_mem_lowDegree.mp (hg_deg.trans hd)
  obtain ⟨p, hp_deg, hp⟩ := symmetrization_lemma hmem
  obtain ⟨hp0, hp1, hpI⟩ := symmetrization_values_exact (by omega) hg_fs hp
  have hp2 : p.eval 2 ∈ Set.Icc (0 : ℝ) 1 := by simpa using hpI 2 hgt
  have hev : ∀ x : ℝ, p.eval x = p.coeff 0 + p.coeff 1 * x := by
    intro x
    rw [eval_eq_sum_range' (n := 2) (by omega), Finset.sum_range_succ, Finset.sum_range_one]
    simp [mul_comm]
  have hc0 : p.coeff 0 = 0 := by simpa [hev 0] using hp0
  have hc1 : p.coeff 1 = 1 := by simpa [hev 1, hc0] using hp1
  have hv2 : p.eval 2 = 2 := by rw [hev 2, hc0, hc1]; norm_num
  linarith [hp2.2]

/-- **Lemma `\ref{c3_bound}` of `arXiv:2101.08600`**:
if `f : {0, 1}ⁿ → {0, 1}` is fully sensitive at `0` with `n ≥ 4`, and `p : ℝ[X]` is a univariate
polynomial agreeing with the symmetrization of `f`, then
`1 - p(3) ≤ sup_{x ∈ [0, n]} |p'''(x)|`. -/
theorem third_derivative_lower_bound {n : ℕ} (hn : 4 ≤ n) {f : BooleanFunction n}
    (hf : IsFullySensitiveAtZero f) {p : ℝ[X]}
    (hp : ∀ x : BitString n, symmetrization (fun y ↦ bitVal ℝ (f y)) x = p.eval (weight x : ℝ)) :
    1 - p.eval 3 ≤ intervalSupNorm (derivative^[3] p) 0 n := by
  obtain ⟨hp0, hp1, hpI⟩ := symmetrization_values_exact (by omega) hf hp
  have hp4 : p.eval 4 ∈ Set.Icc (0 : ℝ) 1 := by simpa using hpI 4 hn
  let y3 := p.eval 3
  let y4 := p.eval 4
  let q : ℝ[X] :=
    C (1 / 6 - y3 / 6 + y4 / 12) * X ^ 3 +
    C (-(7 / 6 : ℝ) + 5 * y3 / 6 - 4 * y4 / 12) * X ^ 2 +
    C (2 - 4 * y3 / 6 + 3 * y4 / 12) * X
  have hq_eval : ∀ x : ℝ, q.eval x =
      (1 / 6 : ℝ) * (x * (x - 3) * (x - 4)) -
      (y3 / 6) * (x * (x - 1) * (x - 4)) +
      (y4 / 12) * (x * (x - 1) * (x - 3)) := fun x ↦ by
    simp only [q, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have hq3 : derivative^[3] q = C (1 - y3 + y4 / 2) := by
    ext m
    rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
    cases m with
    | zero =>
      simp only [zero_add, q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C_zero]
      norm_num [Nat.descFactorial]
      ring
    | succ r =>
      rw [coeff_C_succ]
      simp [q]
  let pts : Fin 4 → ℝ := ![0, 1, 3, 4]
  have hmono : StrictMono pts :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [pts]
  have hmem : ∀ i : Fin 4, pts i ∈ Set.Icc (0 : ℝ) 4 := by
    intro i; fin_cases i <;> (dsimp [pts]; norm_num)
  have hroot : ∀ i : Fin 4, (p - q).eval (pts i) = 0 := by
    intro i; fin_cases i
    · simp [pts, hq_eval, hp0]
    · simp [pts, hq_eval, hp1]; norm_num
    · simp [pts, hq_eval, y3]; norm_num
    · simp [pts, hq_eval, y4]; norm_num
  obtain ⟨ξ, hξ_mem, hξ_root⟩ := exists_iterate_derivative_eq_zero (k := 3) (by omega)
    hmono hmem hroot
  have hlin : derivative^[3] (p - q) = derivative^[3] p - derivative^[3] q := by
    have h : ∀ r : ℕ, derivative^[r] (p - q) = derivative^[r] p - derivative^[r] q := by
      intro r; induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', ih, derivative_sub, Function.iterate_succ_apply',
          Function.iterate_succ_apply']
    exact h 3
  rw [hlin, eval_sub, hq3, eval_C, sub_eq_zero] at hξ_root
  have h4n : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hle := abs_eval_le_intervalSupNorm (derivative^[3] p) (a := 0) (b := n)
    ⟨hξ_mem.1.le, hξ_mem.2.le.trans h4n⟩
  rw [hξ_root] at hle
  calc 1 - p.eval 3 ≤ 1 - y3 + y4 / 2 := by linarith [hp4.1]
    _ ≤ |1 - y3 + y4 / 2| := le_abs_self _
    _ ≤ intervalSupNorm (derivative^[3] p) 0 n := hle

/-- **Lemma `\ref{sum_bound}` of `arXiv:2101.08600`**:
`∑_{k = 4}^∞ 1 / (k * 2^{k - 2}) < 1 / 8`. -/
theorem tsum_inv_mul_two_pow_lt_one_eighth :
    (∑' k : ℕ, if 4 ≤ k then (1 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k - 2)) else 0) < 1 / 8 := by
  let f : ℕ → ℝ := fun k ↦ if 4 ≤ k then (1 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k - 2)) else 0
  let g : ℕ → ℝ := fun k ↦ if 4 ≤ k then (1 : ℝ) / (4 * (2 : ℝ) ^ (k - 2)) else 0
  have hg_geom : ∀ m : ℕ, g (m + 4) = (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ m := by
    intro m
    simp only [g, show 4 ≤ m + 4 by omega, ↓reduceIte, show m + 4 - 2 = m + 2 by omega, pow_add,
      one_div, mul_inv, inv_pow]
    ring
  have hgeom_sum : HasSum (fun m : ℕ ↦ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ m) (1 / 8 : ℝ) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 16 : ℝ)
    convert h using 1
    norm_num
  have hg_hasSum : HasSum g (1 / 8 : ℝ) := by
    rw [← hasSum_nat_add_iff' 4]
    have hzero : ∑ i ∈ range 4, g i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have := mem_range.mp hi
      simp [g, show ¬ (4 ≤ i) by omega]
    rw [hzero, sub_zero]
    simpa only [hg_geom] using hgeom_sum
  have hf_le_g : ∀ k : ℕ, f k ≤ g k := fun k ↦ by
    by_cases hk : 4 ≤ k
    · simp only [f, g, hk, ↓reduceIte]
      have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
      gcongr
    · simp [f, g, hk]
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦ by
    by_cases hk : 4 ≤ k
    · simp only [f, hk, ↓reduceIte]; positivity
    · simp [f, hk]
  have hf_summable : Summable f :=
    Summable.of_nonneg_of_le hf_nn hf_le_g hg_hasSum.summable
  have h5_lt : f 5 < g 5 := by
    simp only [f, g, show 4 ≤ 5 by omega, ↓reduceIte]
    norm_num
  calc ∑' k : ℕ, f k < ∑' k : ℕ, g k :=
        hf_summable.tsum_lt_tsum (i := 5) hf_le_g h5_lt hg_hasSum.summable
    _ = 1 / 8 := hg_hasSum.tsum_eq

private theorem finset_sum_inv_mul_two_pow_lt_one_eighth (d : ℕ) :
    ∑ k ∈ Finset.Icc 4 d, (1 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k - 2)) < 1 / 8 := by
  let f : ℕ → ℝ := fun k ↦ if 4 ≤ k then (1 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k - 2)) else 0
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦ by
    by_cases hk : 4 ≤ k
    · simp only [f, hk, ↓reduceIte]; positivity
    · simp [f, hk]
  have hf_summable : Summable f := by
    let g : ℕ → ℝ := fun k ↦ if 4 ≤ k then (1 : ℝ) / (4 * (2 : ℝ) ^ (k - 2)) else 0
    have hg_sum : Summable g := by
      rw [← summable_nat_add_iff 4]
      have h : (fun m : ℕ ↦ g (m + 4)) = fun m ↦ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ m := by
        funext m
        simp only [g, show 4 ≤ m + 4 by omega, ↓reduceIte, show m + 4 - 2 = m + 2 by omega,
          pow_add, one_div, mul_inv, inv_pow]
        ring
      rw [h]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le hf_nn (fun k ↦ ?_) hg_sum
    by_cases hk : 4 ≤ k
    · simp only [f, g, hk, ↓reduceIte]
      have : (4 : ℝ) ≤ k := by exact_mod_cast hk
      gcongr
    · simp [f, g, hk]
  have hsum_eq : ∑ k ∈ Finset.Icc 4 d, (1 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k - 2)) =
      ∑ k ∈ Finset.Icc 4 d, f k :=
    Finset.sum_congr rfl fun k hk ↦ by simp [f, (Finset.mem_Icc.mp hk).1]
  rw [hsum_eq]
  exact (hf_summable.sum_le_tsum (Finset.Icc 4 d) fun k _ ↦ hf_nn k).trans_lt
    tsum_inv_mul_two_pow_lt_one_eighth

/-! ### Theorem `\ref{warm-up}` (repaired + literal counterexample) -/

/-- **Theorem `\ref{warm-up}` of `arXiv:2101.08600` (repaired for `bs(f) ≠ 1`)**:
for every Boolean function `f : {0, 1}ⁿ → {0, 1}` with `bs(f) ≠ 1`,
`deg(f)² ≥ √(6 / 5) * bs(f)`. -/
theorem degree_sq_ge_sqrt_six_fifths_mul_blockSensitivity {n : ℕ} (f : BooleanFunction n)
    (hbs : blockSensitivity f ≠ 1) :
    √(6 / 5 : ℝ) * (blockSensitivity f : ℝ) ≤ (degree f : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos (blockSensitivity f) with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero]; positivity
  have hm2 : 2 ≤ blockSensitivity f := by omega
  obtain ⟨g, hg_fs, hg_deg, -⟩ := exists_fullySensitiveAtZero_reduction f
  obtain ⟨p, hp_deg, hp⟩ :=
    symmetrization_lemma (degree_le_iff_mem_lowDegree.mp (hg_deg.trans le_rfl))
  obtain ⟨hp0, hp1, hpI⟩ := symmetrization_values_exact (by omega) hg_fs hp
  have hp2 : p.eval 2 ∈ Set.Icc (0 : ℝ) 1 := by simpa using hpI 2 hm2
  -- Quadratic interpolant `q(x)` on `{0, 1, 2}` has `q'' = p(2) - 2 ≤ -1`
  let y2 := p.eval 2
  let q : ℝ[X] := C ((y2 - 2) / 2) * X ^ 2 + C ((4 - y2) / 2) * X
  have hq2 : derivative^[2] q = C (y2 - 2) := by
    ext m
    rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
    cases m with
    | zero =>
      simp only [zero_add, q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C_zero]
      norm_num [Nat.descFactorial]
      ring
    | succ r =>
      rw [coeff_C_succ]
      simp [q]
  let pts : Fin 3 → ℝ := ![0, 1, 2]
  have hmono : StrictMono pts :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [pts]
  have hmem : ∀ i : Fin 3, pts i ∈ Set.Icc (0 : ℝ) 2 := by
    intro i; fin_cases i <;> simp [pts]
  have hroot : ∀ i : Fin 3, (p - q).eval (pts i) = 0 := by
    intro i; fin_cases i
    · simp [pts, q, hp0]
    · simp [pts, q, hp1]; ring
    · simp [pts, q, y2]; ring
  obtain ⟨ξ, hξ_mem, hξ_root⟩ := exists_iterate_derivative_eq_zero (k := 2) (by omega)
    hmono hmem hroot
  have hlin : derivative^[2] (p - q) = derivative^[2] p - derivative^[2] q := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      derivative_sub]
  rw [hlin, eval_sub, hq2, eval_C, sub_eq_zero] at hξ_root
  have h2m : (2 : ℝ) ≤ blockSensitivity f := by exact_mod_cast hm2
  have hder : (1 : ℝ) ≤ intervalSupNorm (derivative^[2] p) 0 (blockSensitivity f) := by
    have hle := abs_eval_le_intervalSupNorm (derivative^[2] p) (a := 0) (b := blockSensitivity f)
      ⟨hξ_mem.1.le, hξ_mem.2.le.trans h2m⟩
    rw [hξ_root] at hle
    have hge1 : (1 : ℝ) ≤ |y2 - 2| := by
      rw [abs_of_neg (by linarith [hp2.2])]; linarith [hp2.2]
    exact hge1.trans hle
  -- Apply Theorem `\ref{approach}` with `k = 2`, `c = 1`
  have happ := exact_derivative_ratio_bound hpos (k := 2) (by omega) hp_deg one_pos hpI hder
  have hmR : (0 : ℝ) < blockSensitivity f := by exact_mod_cast hpos
  rcases happ with hlarge | hrat
  · have h65 : √(6 / 5 : ℝ) ≤ √6 := sqrt_le_sqrt (by norm_num)
    exact (mul_le_mul_of_nonneg_right h65 hmR.le).trans hlarge
  · rw [oddDoubleFactorial_two] at hrat
    set x : ℝ := (degree f : ℝ) ^ 2 / (blockSensitivity f : ℝ)
    have hx_nn : 0 ≤ x := by positivity
    have hx_sq : (6 / 5 : ℝ) < x ^ 2 := by
      have h1 : (1 - x ^ 2 / 6) * (3 / 2) < x ^ 2 := by simpa [x] using hrat
      linarith
    have hx_ge : √(6 / 5 : ℝ) ≤ x := by
      rw [← sqrt_sq hx_nn]
      exact sqrt_le_sqrt hx_sq.le
    exact (le_div_iff₀ hmR).mp hx_ge

/-! ### Theorem `\ref{main}` (repaired + literal counterexample) -/

/-- **Theorem `\ref{main}` of `arXiv:2101.08600` (repaired for `bs(f) ≠ 1`)**:
for every Boolean function `f : {0, 1}ⁿ → {0, 1}` with `bs(f) ≠ 1`,
`deg(f)² ≥ (√10 - 2) * bs(f)`. -/
theorem degree_sq_ge_sqrt_ten_sub_two_mul_blockSensitivity {n : ℕ} (f : BooleanFunction n)
    (hbs : blockSensitivity f ≠ 1) :
    (√10 - 2 : ℝ) * (blockSensitivity f : ℝ) ≤ (degree f : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos (blockSensitivity f) with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero]; positivity
  -- Case `bs(f) ∈ {2, 3}`: `deg(f) ≥ 2`, so `deg(f)² ≥ 4 > 3 * (√10 - 2)`
  by_cases hm4 : blockSensitivity f < 4
  · have hd2 : 2 ≤ degree f := by
      by_contra hlt
      have h1 : blockSensitivity f ≤ 1 := blockSensitivity_le_one_of_degree_le_one (by omega)
      omega
    have hd2R : (2 : ℝ) ≤ degree f := by exact_mod_cast hd2
    have hbs3 : (blockSensitivity f : ℝ) ≤ 3 := by
      exact_mod_cast (by omega : blockSensitivity f ≤ 3)
    have hsqrt10 : √(10 : ℝ) < 10 / 3 := by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 / 3)]
      exact sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith [sqrt_nonneg 10]
  push Not at hm4
  -- Case `bs(f) ≥ 4`: reduce to fully sensitive `g` on `m = bs(f)` variables
  set m : ℕ := blockSensitivity f
  have hmR : (0 : ℝ) < m := by exact_mod_cast hpos
  obtain ⟨g, hg_fs, hg_deg, -⟩ := exists_fullySensitiveAtZero_reduction f
  have hmem : (fun y ↦ bitVal ℝ (g y)) ∈ lowDegree ℝ (Fin m) (degree g) :=
    degree_le_iff_mem_lowDegree.mp le_rfl
  obtain ⟨p, c, hp_deg_g, hp_repr, hp⟩ := symmetrization_binomial_repr hmem
  set d : ℕ := p.natDegree
  have hd_le_m : d ≤ m := hp_deg_g.trans (degree_le_card g)
  have hd_le_df : d ≤ degree f := hp_deg_g.trans hg_deg
  have hd_le_df_sq : (d : ℝ) ^ 2 ≤ (degree f : ℝ) ^ 2 := by
    have : (d : ℝ) ≤ degree f := by exact_mod_cast hd_le_df
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  suffices hmain : (√10 - 2 : ℝ) * (m : ℝ) ≤ (d : ℝ) ^ 2 from hmain.trans hd_le_df_sq
  -- WLOG `d² < √6 * m`, since `√10 - 2 < √6`
  have h10_lt_6 : √(10 : ℝ) - 2 < √6 := by
    have h1 : √(10 : ℝ) < 3.17 := by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.17)]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : (2.4 : ℝ) < √6 := by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.4)]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  by_cases hlarge : √6 * (m : ℝ) ≤ (d : ℝ) ^ 2
  · nlinarith
  push Not at hlarge
  set x : ℝ := (d : ℝ) ^ 2 / (m : ℝ)
  have hx_nn : 0 ≤ x := by positivity
  have hx_lt_sq6 : x < √6 := (div_lt_iff₀ hmR).mpr hlarge
  have h10_lt_117 : √(10 : ℝ) - 2 < 1.17 := by
    have h1 : √(10 : ℝ) < 3.17 := by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.17)]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  -- Extract values of `p` at `0, 1, 2, 3, ..., m`
  obtain ⟨hp0, hp1, hpI⟩ := symmetrization_values_exact (by omega) hg_fs hp
  -- Case 1: `p(3) < 3/8` -> Lemma `\ref{c3_bound}` gives `|p'''| ≥ 5/8`, Theorem `\ref{approach}`
  by_cases hp3 : p.eval 3 < 3 / 8
  · have hder3 : (5 / 8 : ℝ) ≤ intervalSupNorm (derivative^[3] p) 0 m :=
      (by linarith : (5 / 8 : ℝ) ≤ 1 - p.eval 3).trans (third_derivative_lower_bound hm4 hg_fs hp)
    have happ := exact_derivative_ratio_bound hpos (k := 3) (by omega) (d := d) le_rfl
      (by norm_num) hpI hder3
    rcases happ with hge | hrat
    · linarith
    · rw [oddDoubleFactorial_three] at hrat
      have hx_ineq : (1 - x ^ 2 / 6) * (75 / 32) < x ^ 3 := by
        convert hrat using 1; simp only [x]; norm_num; ring
      have hx_gt : (1.17 : ℝ) < x := by
        by_contra hle
        push Not at hle
        have h1 : x ^ 2 ≤ (1.17 : ℝ) ^ 2 := sq_le_sq' (by linarith) hle
        have h2 : x ^ 3 ≤ (1.17 : ℝ) ^ 3 := pow_le_pow_left₀ hx_nn hle 3
        nlinarith
      exact (le_div_iff₀ hmR).mp (h10_lt_117.trans hx_gt).le
  push Not at hp3
  -- Case 2: `∃ k ∈ [4, d]` with `1 / 2^(k - 2) ≤ |c k|`
  by_cases hex_k : ∃ k : ℕ, 4 ≤ k ∧ k ≤ d ∧ (1 : ℝ) / (2 : ℝ) ^ (k - 2) ≤ |c k|
  · obtain ⟨k, hk4, hkd, hck⟩ := hex_k
    -- Show `|c k| ≤ sup_{[0, m]} |p^{(k)}|` via truncating `hp_repr` + `k`-th Rolle on `{0,…,k}`
    have hder_k : |c k| ≤ intervalSupNorm (derivative^[k] p) 0 m := by
      let q : ℝ[X] := ∑ j ∈ range (k + 1), C (c j) * binomialBasisPoly j
      have hp_sub_q : p - q = ∑ j ∈ Finset.Ico (k + 1) (d + 1), C (c j) * binomialBasisPoly j := by
        have hsplit : range (d + 1) = range (k + 1) ∪ Finset.Ico (k + 1) (d + 1) := by
          ext j; simp only [mem_range, mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (range (k + 1)) (Finset.Ico (k + 1) (d + 1)) :=
          disjoint_left.mpr fun j h1 h2 ↦ by
            have := mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
        rw [hp_repr, hsplit, Finset.sum_union hdisj]
        simp [q]
      have hqk : derivative^[k] q = C (c k) := by
        have hlin : ∀ (s : Finset ℕ) (r : ℕ),
            derivative^[r] (∑ j ∈ s, C (c j) * binomialBasisPoly j) =
              ∑ j ∈ s, C (c j) * derivative^[r] (binomialBasisPoly j) := by
          intro s r
          induction r with
          | zero => simp
          | succ r ihr =>
            rw [Function.iterate_succ_apply', ihr, derivative_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [derivative_C_mul, Function.iterate_succ_apply']
        rw [hlin, Finset.sum_range_succ,
          Finset.sum_eq_zero fun j hj ↦ by
            rw [iterate_derivative_binomialBasisPoly_of_lt (mem_range.mp hj), mul_zero],
          zero_add, iterate_derivative_binomialBasisPoly_self, mul_one]
      have hroot : ∀ i : Fin (k + 1), (p - q).eval (i.1 : ℝ) = 0 := by
        intro i
        rw [hp_sub_q, eval_finsetSum]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hlt : i.1 < j := lt_of_lt_of_le i.2 (Finset.mem_Ico.mp hj).1
        rw [eval_mul, eval_C, binomialBasisPoly_eval_of_lt hlt, mul_zero]
      let pts : Fin (k + 1) → ℝ := fun i ↦ (i.1 : ℝ)
      have hmono : StrictMono pts := fun i j hij ↦ by dsimp only [pts]; exact_mod_cast hij
      have hmem : ∀ i : Fin (k + 1), pts i ∈ Set.Icc (0 : ℝ) (k : ℝ) := fun i ↦
        ⟨Nat.cast_nonneg _, by dsimp only [pts]; exact_mod_cast Nat.le_of_lt_succ i.2⟩
      obtain ⟨ξ, hξ_mem, hξ_root⟩ := exists_iterate_derivative_eq_zero (k := k) (by omega)
        hmono hmem hroot
      have hlin_sub : derivative^[k] (p - q) = derivative^[k] p - derivative^[k] q := by
        have h : ∀ r : ℕ, derivative^[r] (p - q) = derivative^[r] p - derivative^[r] q := by
          intro r; induction r with
          | zero => rfl
          | succ r ih =>
            rw [Function.iterate_succ_apply', ih, derivative_sub, Function.iterate_succ_apply',
              Function.iterate_succ_apply']
        exact h k
      rw [hlin_sub, eval_sub, hqk, eval_C, sub_eq_zero] at hξ_root
      have hkm : (k : ℝ) ≤ m := by exact_mod_cast (hkd.trans hd_le_m)
      have hle := abs_eval_le_intervalSupNorm (derivative^[k] p) (a := 0) (b := m)
        ⟨hξ_mem.1.le, hξ_mem.2.le.trans hkm⟩
      rwa [hξ_root] at hle
    have hder_k' : (1 : ℝ) / (2 : ℝ) ^ (k - 2) ≤ intervalSupNorm (derivative^[k] p) 0 m :=
      hck.trans hder_k
    have happ := exact_derivative_ratio_bound hpos (k := k) (by omega) (d := d) le_rfl
      (by positivity) hpI hder_k'
    rcases happ with hge | hrat
    · linarith
    · -- Split `k = 4` vs `k ≥ 5` (induction down to `k = 5` using `(2r + 1) / 4 > √6 > x`)
      by_cases hk4eq : k = 4
      · subst hk4eq
        rw [oddDoubleFactorial_four] at hrat
        have hx_ineq : (1 - x ^ 2 / 6) * (105 / 32) < x ^ 4 := by
          convert hrat using 1; simp only [x]; norm_num; ring
        have hx_gt : (1.17 : ℝ) < x := by
          by_contra hle; push Not at hle
          have h1 : x ^ 2 ≤ (1.17 : ℝ) ^ 2 := sq_le_sq' (by linarith) hle
          have h2 : x ^ 4 ≤ (1.17 : ℝ) ^ 4 := pow_le_pow_left₀ hx_nn hle 4
          nlinarith
        exact (le_div_iff₀ hmR).mp (h10_lt_117.trans hx_gt).le
      · have hk5 : 5 ≤ k := by omega
        -- Prove by induction on `k ≥ 5` that `(1 - x^2/6) * (945 / 128) < x^5`
        have hstep5 : ∀ r : ℕ, 5 ≤ r →
            (1 - x ^ 2 / 6) * ((oddDoubleFactorial r : ℝ) / (2 : ℝ) ^ (r - 1)) *
              ((1 : ℝ) / (2 : ℝ) ^ (r - 2)) < x ^ r →
            (1 - x ^ 2 / 6) * (945 / 128) < x ^ 5 := by
          intro r hr
          induction r, hr using Nat.le_induction with
          | base =>
            intro h
            rw [oddDoubleFactorial_five] at h
            convert h using 1; norm_num; ring
          | succ s hs ih =>
            intro h
            apply ih
            have h2s1 : (11 / 4 : ℝ) ≤ (2 * (s : ℝ) + 1) / 4 := by
              have hs5 : (5 : ℝ) ≤ s := by exact_mod_cast hs
              linarith
            have hx_lt_114 : x < 11 / 4 := by
              have : √(6 : ℝ) < 11 / 4 := by
                rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 4)]
                exact sqrt_lt_sqrt (by norm_num) (by norm_num)
              exact hx_lt_sq6.trans this
            have h1mx_pos : 0 < 1 - x ^ 2 / 6 := by
              have hsq : x ^ 2 < 6 := by
                have := sq_lt_sq' (by linarith [sqrt_nonneg 6]) hx_lt_sq6
                rwa [sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at this
              linarith
            have hrew : (1 - x ^ 2 / 6) * ((oddDoubleFactorial (s + 1) : ℝ) / (2 : ℝ) ^ s) *
                ((1 : ℝ) / (2 : ℝ) ^ (s - 1)) =
                ((2 * (s : ℝ) + 1) / 4) * ((1 - x ^ 2 / 6) *
                  ((oddDoubleFactorial s : ℝ) / (2 : ℝ) ^ (s - 1)) *
                  ((1 : ℝ) / (2 : ℝ) ^ (s - 2))) := by
              rw [oddDoubleFactorial_succ]
              have hp1 : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by
                have : s = (s - 1) + 1 := by omega
                conv_lhs => rw [this, pow_succ]
                ring
              have hp2 : (2 : ℝ) ^ (s - 1) = 2 * (2 : ℝ) ^ (s - 2) := by
                have : s - 1 = (s - 2) + 1 := by omega
                conv_lhs => rw [this, pow_succ]
                ring
              push_cast
              rw [hp1, hp2]
              ring
            have hsub1 : s + 1 - 1 = s := by omega
            have hsub2 : s + 1 - 2 = s - 1 := by omega
            rw [hsub1, hsub2, hrew] at h
            conv_rhs at h => rw [pow_succ']
            have hpos_A : 0 < (1 - x ^ 2 / 6) * ((oddDoubleFactorial s : ℝ) / (2 : ℝ) ^ (s - 1)) *
                ((1 : ℝ) / (2 : ℝ) ^ (s - 2)) := by
              have : (0 : ℝ) < oddDoubleFactorial s := by exact_mod_cast oddDoubleFactorial_pos s
              positivity
            have hx_pos : 0 < x := by
              rcases eq_or_lt_of_le hx_nn with hx0 | hxpos
              · exfalso
                rw [← hx0, zero_mul] at h
                rw [← hx0] at hpos_A
                have : 0 < (2 * (s : ℝ) + 1) / 4 := by positivity
                nlinarith only [h, hpos_A, this]
              · exact hxpos
            by_contra hge
            push Not at hge
            have h1 : x * x ^ s < ((2 * (s : ℝ) + 1) / 4) *
                ((1 - x ^ 2 / 6) * ((oddDoubleFactorial s : ℝ) / (2 : ℝ) ^ (s - 1)) *
                  ((1 : ℝ) / (2 : ℝ) ^ (s - 2))) := by
              calc x * x ^ s < ((2 * (s : ℝ) + 1) / 4) * x ^ s :=
                    mul_lt_mul_of_pos_right (hx_lt_114.trans_le h2s1) (pow_pos hx_pos s)
                _ ≤ ((2 * (s : ℝ) + 1) / 4) * ((1 - x ^ 2 / 6) *
                    ((oddDoubleFactorial s : ℝ) / (2 : ℝ) ^ (s - 1)) *
                    ((1 : ℝ) / (2 : ℝ) ^ (s - 2))) :=
                    mul_le_mul_of_nonneg_left hge (by positivity)
            linarith only [h, h1]
        have hx5 := hstep5 k hk5 hrat
        have hx_gt : (1.17 : ℝ) < x := by
          by_contra hle; push Not at hle
          have h1 : x ^ 2 ≤ (1.17 : ℝ) ^ 2 := sq_le_sq' (by linarith) hle
          have h2 : x ^ 5 ≤ (1.17 : ℝ) ^ 5 := pow_le_pow_left₀ hx_nn hle 5
          nlinarith
        exact (le_div_iff₀ hmR).mp (h10_lt_117.trans hx_gt).le
  -- Case 3: `p(3) ≥ 3/8` AND `∀ k ∈ [4, d], |c k| < 1 / 2^(k - 2)` -> bound `p'(0) > 3/2`!
  push Not at hex_k
  -- First note `d ≥ 2` since `m ≥ 4` (if `d ≤ 1` then `p(2) = 2 > 1`)
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hev : ∀ t : ℝ, p.eval t = p.coeff 0 + p.coeff 1 * t := fun t ↦ by
      rw [eval_eq_sum_range' (n := 2) (by omega), Finset.sum_range_succ, Finset.sum_range_one]
      simp [mul_comm]
    have hc0 : p.coeff 0 = 0 := by simpa [hev 0] using hp0
    have hc1 : p.coeff 1 = 1 := by simpa [hev 1, hc0] using hp1
    have hv2 : p.eval 2 = 2 := by rw [hev 2, hc0, hc1]; norm_num
    have hp2 : p.eval 2 ∈ Set.Icc (0 : ℝ) 1 := by simpa using hpI 2 (by omega)
    linarith [hp2.2]
  -- Evaluate `p(0), p(1), p(2), p(3)` in the binomial basis
  have heval_nat : ∀ j : ℕ, j ≤ d →
      p.eval (j : ℝ) = ∑ k ∈ range (j + 1), c k * (j.choose k : ℝ) := by
    intro j hj
    rw [hp_repr, eval_finsetSum]
    have hsplit : range (d + 1) = range (j + 1) ∪ Finset.Ico (j + 1) (d + 1) := by
      ext r; simp only [mem_range, mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (range (j + 1)) (Finset.Ico (j + 1) (d + 1)) :=
      disjoint_left.mpr fun r h1 h2 ↦ by
        have := mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
    have htail0 : ∑ r ∈ Finset.Ico (j + 1) (d + 1),
        (C (c r) * binomialBasisPoly r).eval (j : ℝ) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [eval_mul, eval_C, binomialBasisPoly_eval_of_lt (Finset.mem_Ico.mp hr).1, mul_zero]
    rw [hsplit, Finset.sum_union hdisj, htail0, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [eval_mul, eval_C, binomialBasisPoly_eval_natCast]
  have hc0 : c 0 = 0 := by
    have := heval_nat 0 (Nat.zero_le d); simpa [hp0] using this.symm
  have hc1 : c 1 = 1 := by
    have := heval_nat 1 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right, Nat.choose_self,
      Nat.cast_one, mul_one, hc0, zero_add, hp1] at this
    exact this.symm
  have hc2 : c 2 ≤ -1 := by
    have := heval_nat 2 hd2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right, Nat.choose_self,
      Nat.cast_one, Nat.cast_ofNat, mul_one, hc0, zero_add, hc1, one_mul] at this
    have hp2 : p.eval 2 ≤ 1 := by simpa using (hpI 2 (by omega)).2
    have h21 : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
    rw [h21] at this
    linarith
  -- Compute `p'(0) = ∑_{k=1}^d (-1)^(k+1) c_k / k`
  have hp'_zero : (derivative p).eval 0 =
      ∑ k ∈ Finset.Icc 1 d, (-1 : ℝ) ^ (k + 1) * c k / (k : ℝ) := by
    rw [hp_repr, derivative_sum, eval_finsetSum, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos d),
      binomialBasisPoly_zero, mul_one, derivative_C, eval_zero, zero_add]
    have hico : Finset.Ico 1 (d + 1) = Finset.Icc 1 d := by ext k; simp
    rw [hico]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [derivative_C_mul, eval_mul, eval_C,
      derivative_binomialBasisPoly_eval_zero (Finset.mem_Icc.mp hk).1]
    ring
  have hp'_gt : (3 / 2 : ℝ) < (derivative p).eval 0 := by
    by_cases hd3 : d = 2
    · -- If `d = 2`, then `p(3) = 3 c_1 + 3 c_2 ≤ 0`, contradicting `p(3) ≥ 3/8`!
      have hev3 : p.eval 3 = 3 * c 1 + 3 * c 2 := by
        rw [hp_repr, hd3, eval_finsetSum, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        simp only [eval_mul, eval_C, hc0, zero_mul, zero_add, hc1, one_mul]
        have h1 : (binomialBasisPoly 1).eval (3 : ℝ) = 3 := by
          simpa using binomialBasisPoly_eval_natCast 1 3
        have h2 : (binomialBasisPoly 2).eval (3 : ℝ) = 3 := by
          simpa using binomialBasisPoly_eval_natCast 2 3
        rw [h1, h2]; ring
      linarith
    have hd3ge : 3 ≤ d := by omega
    have hc3 : 3 / 8 ≤ c 3 := by
      have := heval_nat 3 hd3ge
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
        Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, mul_one, hc0, zero_add, hc1, one_mul] at this
      have h31 : (Nat.choose 3 1 : ℝ) = 3 := by norm_num
      have h32 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num
      rw [h31, h32] at this
      linarith
    have hsplit : Finset.Icc 1 d = {1, 2, 3} ∪ Finset.Icc 4 d := by
      ext k; simp only [Finset.mem_Icc, mem_union, mem_insert, mem_singleton]; omega
    have hdisj : Disjoint ({1, 2, 3} : Finset ℕ) (Finset.Icc 4 d) :=
      disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [mem_insert, mem_singleton] at h1
        have := (Finset.mem_Icc.mp h2).1
        omega
    rw [hp'_zero, hsplit, Finset.sum_union hdisj]
    have h123 : ∑ k ∈ ({1, 2, 3} : Finset ℕ), (-1 : ℝ) ^ (k + 1) * c k / (k : ℝ) =
        c 1 - c 2 / 2 + c 3 / 3 := by
      simp [Finset.sum_insert, Finset.sum_singleton]; ring
    have htail : -(∑ k ∈ Finset.Icc 4 d, (1 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k - 2))) ≤
        ∑ k ∈ Finset.Icc 4 d, (-1 : ℝ) ^ (k + 1) * c k / (k : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk4 := (Finset.mem_Icc.mp hk).1
      have hkd := (Finset.mem_Icc.mp hk).2
      have hck := (hex_k k hk4 hkd).le
      have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have habs : |(-1 : ℝ) ^ (k + 1) * c k / (k : ℝ)| ≤
          (1 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k - 2)) := by
        rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hkR,
          div_le_iff₀ hkR]
        calc |c k| ≤ 1 / (2 : ℝ) ^ (k - 2) := hck
          _ = 1 / ((k : ℝ) * (2 : ℝ) ^ (k - 2)) * (k : ℝ) := by field_simp [hkR.ne']
      linarith [(abs_le.mp habs).1]
    have hsum_lt := finset_sum_inv_mul_two_pow_lt_one_eighth d
    rw [h123]
    linarith
  have hder1 : (3 / 2 : ℝ) ≤ intervalSupNorm (derivative^[1] p) 0 m := by
    have hle := abs_eval_le_intervalSupNorm (derivative p) (a := 0) (b := m)
      (Set.left_mem_Icc.mpr hmR.le)
    simpa only [Function.iterate_one] using
      (hp'_gt.le.trans ((le_abs_self _).trans hle))
  have happ := exact_derivative_ratio_bound hpos (k := 1) le_rfl (d := d) le_rfl
    (by norm_num) hpI hder1
  rcases happ with hge | hrat
  · linarith
  · rw [oddDoubleFactorial_one] at hrat
    have hx_ineq : (1 - x ^ 2 / 6) * (3 / 2) < x := by simpa [x] using hrat
    have hsq : 10 < (x + 2) ^ 2 := by nlinarith
    have hx_ge : √10 - 2 ≤ x := by
      have : √10 ≤ x + 2 := by
        rw [← sqrt_sq (by linarith : 0 ≤ x + 2)]
        exact sqrt_le_sqrt hsq.le
      linarith
    exact (le_div_iff₀ hmR).mp hx_ge

/-! ### Corollaries 1 and 2 (repaired) -/

/-- **Corollary 1 of `arXiv:2101.08600` (repaired for `bs(f) ≠ 1`)**:
for every Boolean function `f : {0, 1}ⁿ → {0, 1}` with `bs(f) ≠ 1`,
`s(f)⁴ ≥ (√10 - 2) * bs(f)`, combining Theorem `\ref{main}` with Huang's bound `deg(f) ≤ s(f)²`. -/
theorem sensitivity_pow_four_ge_sqrt_ten_sub_two_mul_blockSensitivity {n : ℕ}
    (f : BooleanFunction n) (hbs : blockSensitivity f ≠ 1) :
    (√10 - 2 : ℝ) * (blockSensitivity f : ℝ) ≤ (sensitivity f : ℝ) ^ 4 := by
  have hmain := degree_sq_ge_sqrt_ten_sub_two_mul_blockSensitivity f hbs
  have hhuang : (degree f : ℝ) ≤ (sensitivity f : ℝ) ^ 2 := by
    exact_mod_cast degree_le_sensitivity_sq f
  have hsq : (degree f : ℝ) ^ 2 ≤ (sensitivity f : ℝ) ^ 4 := by
    calc (degree f : ℝ) ^ 2 ≤ ((sensitivity f : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hhuang 2
      _ = (sensitivity f : ℝ) ^ 4 := by ring
  exact hmain.trans hsq

/-- **Corollary 2 of `arXiv:2101.08600` (repaired for `D(f) ≠ 1`)**:
for every Boolean function `f : {0, 1}ⁿ → {0, 1}` with `D(f) ≠ 1`,
`deg(f)³ ≥ (√10 - 2) * D(f)`, combining Theorem `\ref{main}` with Midrijanis's bound
`D(f) ≤ deg(f) * bs(f)`. -/
theorem degree_cube_ge_sqrt_ten_sub_two_mul_complexity {n : ℕ} (f : BooleanFunction n)
    (hD : complexity f ≠ 1) :
    (√10 - 2 : ℝ) * (complexity f : ℝ) ≤ (degree f : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos (complexity f) with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero]; positivity
  have hbs_ne1 : blockSensitivity f ≠ 1 := by
    intro h1
    have hle := complexity_le_blockSensitivity_pow_three f
    rw [h1] at hle
    omega
  have hmain := degree_sq_ge_sqrt_ten_sub_two_mul_blockSensitivity f hbs_ne1
  have hmid : (complexity f : ℝ) ≤ (degree f : ℝ) * (blockSensitivity f : ℝ) := by
    exact_mod_cast complexity_le_degree_mul_blockSensitivity f
  have hsqrt_pos : (0 : ℝ) ≤ √10 - 2 := by
    have : (2 : ℝ) ≤ √10 := by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact sqrt_le_sqrt (by norm_num)
    linarith
  calc (√10 - 2 : ℝ) * (complexity f : ℝ)
      ≤ (√10 - 2 : ℝ) * ((degree f : ℝ) * (blockSensitivity f : ℝ)) :=
        mul_le_mul_of_nonneg_left hmid hsqrt_pos
    _ = (degree f : ℝ) * ((√10 - 2 : ℝ) * (blockSensitivity f : ℝ)) := by ring
    _ ≤ (degree f : ℝ) * (degree f : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _)
    _ = (degree f : ℝ) ^ 3 := by ring

/-! ### Compiling counterexamples for the unguarded `bs(f) = 1` statements -/

/-- The 1-variable dictatorship `f(x) = x₀` satisfies `deg(f) = bs(f) = s(f) = D(f) = 1`. -/
private theorem dictatorship_one_measures :
    let f : BooleanFunction 1 := fun x ↦ x 0
    degree f = 1 ∧ blockSensitivity f = 1 ∧ sensitivity f = 1 ∧ complexity f = 1 := by
  classical
  intro f
  have hf_eq : f = threshold 1 1 := by
    funext x
    have h0 : weight x = if x 0 = true then 1 else 0 := by
      cases hx : x 0 <;> simp [weight, Finset.univ_unique, Finset.filter_singleton, hx]
    cases hx : x 0 <;> simp [f, threshold, h0, hx]
  have hdeg : degree f = 1 := by rw [hf_eq, degree_threshold_self]
  have hfs : IsFullySensitiveAtZero f := by
    rw [hf_eq]
    exact isFullySensitiveAtZero_threshold_one 1
  have hsens_ge : 1 ≤ sensitivity f := by
    have h1 := sensitivityAt_le_sensitivity f (fun _ ↦ false)
    rw [hfs.2] at h1
    exact h1
  have hsens_le : sensitivity f ≤ 1 := by
    refine Finset.sup_le fun x _ ↦ ?_
    exact (card_le_univ _).trans_eq (by simp)
  have hsens : sensitivity f = 1 := le_antisymm hsens_le hsens_ge
  have hbs_ge : 1 ≤ blockSensitivity f :=
    hsens.symm.le.trans (sensitivity_le_blockSensitivity f)
  have hbs_le : blockSensitivity f ≤ 1 := blockSensitivity_le_one_of_degree_le_one hdeg.le
  have hbs : blockSensitivity f = 1 := le_antisymm hbs_le hbs_ge
  have hD_ge : 1 ≤ complexity f := hdeg.symm.le.trans (degree_le_complexity f)
  have hD_le : complexity f ≤ 1 := by
    have := complexity_le_blockSensitivity_pow_three f
    rw [hbs] at this; exact this
  exact ⟨hdeg, hbs, hsens, le_antisymm hD_le hD_ge⟩

/-- Counterexample showing the literal unguarded Theorem `\ref{warm-up}` fails when `bs(f) = 1`. -/
theorem not_warm_up_literal :
    ¬ ∀ (n : ℕ) (f : BooleanFunction n),
      √(6 / 5 : ℝ) * (blockSensitivity f : ℝ) ≤ (degree f : ℝ) ^ 2 := by
  intro hall
  obtain ⟨hd, hbs, -, -⟩ := dictatorship_one_measures
  have h := hall 1 (fun x ↦ x 0)
  rw [hd, hbs] at h
  have hgt : (1 : ℝ) < √(6 / 5 : ℝ) := by
    rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one (by norm_num)
  simp only [Nat.cast_one, mul_one, one_pow] at h
  linarith

/-- Counterexample showing the literal unguarded Theorem `\ref{main}` fails when `bs(f) = 1`. -/
theorem not_main_literal :
    ¬ ∀ (n : ℕ) (f : BooleanFunction n),
      (√10 - 2 : ℝ) * (blockSensitivity f : ℝ) ≤ (degree f : ℝ) ^ 2 := by
  intro hall
  obtain ⟨hd, hbs, -, -⟩ := dictatorship_one_measures
  have h := hall 1 (fun x ↦ x 0)
  rw [hd, hbs] at h
  have hgt : (3 : ℝ) < √10 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  norm_num at h
  linarith

/-- Counterexample showing the literal unguarded Corollary 1 fails when `bs(f) = 1`. -/
theorem not_corollary1_literal :
    ¬ ∀ (n : ℕ) (f : BooleanFunction n),
      (√10 - 2 : ℝ) * (blockSensitivity f : ℝ) ≤ (sensitivity f : ℝ) ^ 4 := by
  intro hall
  obtain ⟨-, hbs, hs, -⟩ := dictatorship_one_measures
  have h := hall 1 (fun x ↦ x 0)
  rw [hs, hbs] at h
  have hgt : (3 : ℝ) < √10 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  norm_num at h
  linarith

/-- Counterexample showing the literal unguarded Corollary 2 fails when `D(f) = 1`. -/
theorem not_corollary2_literal :
    ¬ ∀ (n : ℕ) (f : BooleanFunction n),
      (√10 - 2 : ℝ) * (complexity f : ℝ) ≤ (degree f : ℝ) ^ 3 := by
  intro hall
  obtain ⟨hd, -, -, hD⟩ := dictatorship_one_measures
  have h := hall 1 (fun x ↦ x 0)
  rw [hd, hD] at h
  have hgt : (3 : ℝ) < √10 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  norm_num at h
  linarith

end Papers.arxiv_2101_08600
