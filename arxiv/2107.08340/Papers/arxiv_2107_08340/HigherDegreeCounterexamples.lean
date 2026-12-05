module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cocommutative q-cycle coalgebra structures on the dual of the truncated
   polynomial algebra", arXiv:2107.08340 (v1), https://arxiv.org/abs/2107.08340. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2107_08340.StandardCycleCoalgebra

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Finite-Truncation Counterexamples and Non-Vacuity for Higher-Degree Involutive Coalgebras

This module constructs explicit finite-dimensional cycle coalgebras on `TruncPolyDual K 3`
(`n = 3, v₀ = 2`), `TruncPolyDual K 4` (`n = 4, v₀ = 2`), and `TruncPolyDual K 9`
(`n = 9, v₀ = 6`), proved under standard Lean axioms only, establishing five obstructions to the
literal finite-`n` statements in Section 5 of Guccione, Guccione, and Valqui
(`arXiv:2107.08340v1`, lines 1882–2140), together with a non-vacuity witness inhabiting all
Section 5 standing hypotheses over an algebraically closed field of characteristic zero
(`AlgebraicClosure ℚ`).

## Main declarations

* `Papers.arxiv_2107_08340.counterexSec5ACoeff`, `Papers.arxiv_2107_08340.counterexSec5A`,
  `Papers.arxiv_2107_08340.structCoeff_counterexSec5A`,
  `Papers.arxiv_2107_08340.isCycleCoalgebra_counterexSec5A`: Counterexample Family A on
  `TruncPolyDual K 3` (`v₀ = 2`, `\mathfrak{p}_{21}^1 = 2`, `\mathfrak{p}_{22}^1 = 0`).
* `Papers.arxiv_2107_08340.disproof_prop_5_3_finite`,
  `Papers.arxiv_2107_08340.no_qCycleIso_counterexSec5A_scc`,
  `Papers.arxiv_2107_08340.disproof_cor_5_7_finite`,
  `Papers.arxiv_2107_08340.disproof_cor_5_7_finite_qCycleIso`: finite-`n` refutations of the
  low-degree vanishing claim and the standard-cycle-coalgebra classification (under both scaling
  equivalences and arbitrary `q`-cycle coalgebra isomorphisms).
* `Papers.arxiv_2107_08340.counterexSec5BCoeff`, `Papers.arxiv_2107_08340.counterexSec5B`,
  `Papers.arxiv_2107_08340.structCoeff_counterexSec5B`,
  `Papers.arxiv_2107_08340.isCycleCoalgebra_counterexSec5B`,
  `Papers.arxiv_2107_08340.counterexSec5B_prop_5_2`,
  `Papers.arxiv_2107_08340.counterexSec5B_prop_5_3`,
  `Papers.arxiv_2107_08340.counterexSec5B_prop_5_4`: Counterexample Family B on
  `TruncPolyDual K 3` (`v₀ = 2`, `\mathfrak{p}_{21}^1 = 0`, `\mathfrak{p}_{22}^1 = c`).
* `Papers.arxiv_2107_08340.disproof_prop_5_5_finite`,
  `Papers.arxiv_2107_08340.counterexSec5B_one_ne_sccCoalgHom`,
  `Papers.arxiv_2107_08340.disproof_thm_5_6_finite`: finite-`n` refutations of the
  generating-series differential equation and determination by `\{\mathfrak{p}_{1j}^1\}`.
* `Papers.arxiv_2107_08340.counterexSec5CCoeff`, `Papers.arxiv_2107_08340.counterexSec5C`,
  `Papers.arxiv_2107_08340.structCoeff_counterexSec5C`,
  `Papers.arxiv_2107_08340.isCycleCoalgebra_counterexSec5C`,
  `Papers.arxiv_2107_08340.disproof_prop_5_4_finite`: Counterexample Family C on
  `TruncPolyDual K 9` (`v₀ = 6`, `\mathfrak{p}_{10}^1 = 1`, `\mathfrak{p}_{16}^1 = 1`,
  `\mathfrak{p}_{43}^1 = 2`, `\mathfrak{p}_{86}^2 = 4`), refuting the literal finite-`n`
  derivation-type identity for `\mathfrak{p}_{i, v₀}^k`.
* `Papers.arxiv_2107_08340.scaleCoalgHom_sccCoalgHom_of_pow_eq_one`,
  `Papers.arxiv_2107_08340.sccCoalgHom_four_nonunique_witness`,
  `Papers.arxiv_2107_08340.disproof_cor_5_7_uniqueness`: non-uniqueness of the equivalent
  standard cycle coalgebra under scaling automorphisms for `v₀ = 2, n = 4`.
* `Papers.arxiv_2107_08340.section5_standing_hypotheses_nonvacuous`: non-vacuity witness on
  `TruncPolyDual (AlgebraicClosure ℚ) 3`.

## Source correspondence

* `main.tex` (`arXiv:2107.08340v1`, Section 5, lines 1882–2140):
  * `` (Proposition 5.3, line 1970): refuted for literal
    finite `n` by `Papers.arxiv_2107_08340.disproof_prop_5_3_finite`.
  * `` (Proposition 5.4, line 2017): refuted for literal finite `n` by
    `Papers.arxiv_2107_08340.disproof_prop_5_4_finite`.
  * `` (Proposition 5.5, line 2042): refuted for literal finite `n`
    by `Papers.arxiv_2107_08340.disproof_prop_5_5_finite`.
  * `` (Theorem 5.6, line 2073): refuted for literal finite `n` by
    `Papers.arxiv_2107_08340.disproof_thm_5_6_finite`.
  * `` (Corollary 5.7, line 2119): refuted for literal finite `n` by
    `Papers.arxiv_2107_08340.disproof_cor_5_7_finite` and
    `Papers.arxiv_2107_08340.disproof_cor_5_7_finite_qCycleIso`; global uniqueness under `f_λ`
    refuted by `Papers.arxiv_2107_08340.disproof_cor_5_7_uniqueness`.

## Formalization notes

See `Papers/arxiv_2107_08340/README.md#formalization-notes` for full details of the
finite-truncation discrepancies in Section 5 (`arXiv:2107.08340v1`, lines 1970–2139).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08340

open PowerSeries
open scoped TensorProduct Coalgebra

/-! ### 1. Unified Two-Parameter Cycle Coalgebra Family on `TruncPolyDual K 3` -/

section UnifiedFamily

variable {K : Type*} [Field K]

private def sec5CounterexCoeff (a b : K) (i j k : ℕ) : K :=
  if k = 0 then if i = 0 ∧ j = 0 then 1 else 0
  else if k = 1 then
    if i = 1 ∧ j = 0 then 1
    else if i = 1 ∧ j = 2 then 1
    else if i = 2 ∧ j = 1 then a
    else if i = 2 ∧ j = 2 then b
    else 0
  else if k = 2 then
    if i = 2 ∧ j = 0 then 1
    else if i = 2 ∧ j = 2 then 2
    else 0
  else 0

private lemma sum_antidiagonal_zero {M : Type*} [AddCommMonoid M] (f : ℕ × ℕ → M) :
    ∑ ab ∈ Finset.antidiagonal 0, f ab = f (0, 0) := by simp

private lemma sum_antidiagonal_one {M : Type*} [AddCommMonoid M] (f : ℕ × ℕ → M) :
    ∑ ab ∈ Finset.antidiagonal 1, f ab = f (0, 1) + f (1, 0) := by
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

private lemma sum_antidiagonal_two {M : Type*} [AddCommMonoid M] (f : ℕ × ℕ → M) :
    ∑ ab ∈ Finset.antidiagonal 2, f ab = f (0, 2) + f (1, 1) + f (2, 0) := by
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp [add_assoc]

private lemma sec5CounterexCoeff_eq_zero_of_lt (a b : K) {i j k : ℕ} (hik : i < k) :
    sec5CounterexCoeff a b i j k = 0 := by
  simp only [sec5CounterexCoeff]; split_ifs <;> first | rfl | omega

private lemma sec5CounterexCoeff_counit (a b : K) :
    ∀ i < 3, ∀ j < 3, sec5CounterexCoeff a b i j 0 = if i + j = 0 then 1 else 0 := by
  intro i _ j _; simp only [sec5CounterexCoeff, ↓reduceIte, Nat.add_eq_zero_iff]

private lemma sec5CounterexCoeff_comul (a b : K) :
    ∀ i < 3, ∀ j < 3, ∀ l < 3, ∀ h < 3,
      (if l + h < 3 then sec5CounterexCoeff a b i j (l + h) else 0) =
        ∑ ab ∈ Finset.antidiagonal i, ∑ cd ∈ Finset.antidiagonal j,
          sec5CounterexCoeff a b ab.1 cd.1 l * sec5CounterexCoeff a b ab.2 cd.2 h := by
  intro i hi j hj l hl h hh
  by_cases hl0 : l = 0
  · subst hl0; simp only [zero_add, hh, ↓reduceIte]
    rw [Finset.sum_eq_single (0, i), Finset.sum_eq_single (0, j)]
    · simp [sec5CounterexCoeff]
    · intro cd hcd hne; have := Finset.mem_antidiagonal.mp hcd
      have hc0 : cd.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
      simp [sec5CounterexCoeff, hc0]
    · simp
    · intro ab hab hne; have := Finset.mem_antidiagonal.mp hab
      have ha0 : ab.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
      exact Finset.sum_eq_zero fun cd _ ↦ by simp [sec5CounterexCoeff, ha0]
    · simp
  · by_cases hh0 : h = 0
    · subst hh0; simp only [add_zero, hl, ↓reduceIte]
      rw [Finset.sum_eq_single (i, 0), Finset.sum_eq_single (j, 0)]
      · simp [sec5CounterexCoeff]
      · intro cd hcd hne; have := Finset.mem_antidiagonal.mp hcd
        have hc0 : cd.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
        simp [sec5CounterexCoeff, hc0]
      · simp
      · intro ab hab hne; have := Finset.mem_antidiagonal.mp hab
        have ha0 : ab.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
        exact Finset.sum_eq_zero fun cd _ ↦ by simp [sec5CounterexCoeff, ha0]
      · simp
    · by_cases hsum : l + h < 3
      · have hl1 : l = 1 := by omega
        have hh1 : h = 1 := by omega
        subst hl1; subst hh1
        interval_cases i <;> interval_cases j <;>
          simp only [sum_antidiagonal_zero, sum_antidiagonal_one, sum_antidiagonal_two,
            sec5CounterexCoeff] <;> norm_num
      · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hsum]; symm
        refine Finset.sum_eq_zero fun ab hab ↦ Finset.sum_eq_zero fun cd _ ↦ ?_
        have := Finset.mem_antidiagonal.mp hab
        by_cases h1 : ab.1 < l
        · rw [sec5CounterexCoeff_eq_zero_of_lt a b h1, zero_mul]
        · rw [sec5CounterexCoeff_eq_zero_of_lt a b (i := ab.2) (k := h) (by omega), mul_zero]

private def sec5Counterex (a b : K) :
    TruncPolyDual K 3 ⊗[K] TruncPolyDual K 3 →ₗc[K] TruncPolyDual K 3 :=
  coalgHomOfStructCoeff 3 (sec5CounterexCoeff a b)
    (sec5CounterexCoeff_counit a b) (sec5CounterexCoeff_comul a b)

private lemma structCoeff_sec5Counterex (a b : K) (i j k : ℕ) :
    structCoeff (sec5Counterex a b).toLinearMap i j k = sec5CounterexCoeff a b i j k := by
  by_cases hi : i < 3
  · by_cases hj : j < 3
    · by_cases hk : k < 3
      · exact structCoeff_coalgHomOfStructCoeff 3 (sec5CounterexCoeff a b) _ _ hi hj hk
      · rw [structCoeff_of_ge _ (Nat.le_of_not_lt hk)]
        simp only [sec5CounterexCoeff]; split_ifs <;> first | rfl | omega
    · rw [structCoeff_of_right_ge _ (Nat.le_of_not_lt hj)]
      simp only [sec5CounterexCoeff]; split_ifs <;> first | rfl | omega
  · rw [structCoeff_of_left_ge _ (Nat.le_of_not_lt hi)]
    simp only [sec5CounterexCoeff]; split_ifs <;> first | rfl | omega

private lemma sec5Counterex_braid_of_lt {a b : K} (ha : a * (a - 2) = 0)
    {i j k : ℕ} (hi : i < 3) (hjk : j < k) (hk : k < 3) :
    ternarySumLHS (sec5CounterexCoeff a b) (sec5CounterexCoeff a b)
        (sec5CounterexCoeff a b) i j k 1 =
      ternarySumLHS (sec5CounterexCoeff a b) (sec5CounterexCoeff a b)
        (sec5CounterexCoeff a b) i k j 1 := by
  rw [ternarySumLHS_def, ternarySumLHS_def]
  have hj : j < 3 := by omega
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp [sec5CounterexCoeff]
  · interval_cases i <;> interval_cases j <;> interval_cases k <;> try omega
    all_goals
      simp only [sum_antidiagonal_zero, sum_antidiagonal_one, sum_antidiagonal_two,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, sec5CounterexCoeff]
      norm_num
    linear_combination ha

private lemma isCycleCoalgebra_sec5Counterex [CharZero K] {a b : K} (ha : a * (a - 2) = 0) :
    IsCycleCoalgebra (sec5Counterex a b) := by
  have h101 : structCoeff (sec5Counterex a b).toLinearMap 1 0 1 ≠ 0 := by
    rw [structCoeff_sec5Counterex]; simp [sec5CounterexCoeff]
  rw [isCycleCoalgebra_iff_structCoeff_one (by omega) h101]
  intro i hi j hj k hk
  rw [ternarySumRHS_eq_ternarySumLHS]
  have hfun : structCoeff (sec5Counterex a b).toLinearMap = sec5CounterexCoeff a b := by
    funext u v w; exact structCoeff_sec5Counterex a b u v w
  rw [hfun]
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact sec5Counterex_braid_of_lt ha hi hlt hk
  · rfl
  · exact (sec5Counterex_braid_of_lt ha hi hgt hj).symm

private lemma sec5Counterex_zero_delta (a b : K) :
    ∀ j < 3, ∀ k < 3,
      structCoeff (sec5Counterex a b).toLinearMap j 0 k = if j = k then 1 else 0 := by
  intro j hj k hk; rw [structCoeff_sec5Counterex]
  interval_cases j <;> interval_cases k <;> simp [sec5CounterexCoeff]

private lemma sec5Counterex_one_gap (a b : K) :
    ∀ i, 0 < i → i < 2 → structCoeff (sec5Counterex a b).toLinearMap 1 i 1 = 0 := by
  intro i hi0 hi2; have hi1 : i = 1 := by omega
  subst hi1; rw [structCoeff_sec5Counterex]; simp [sec5CounterexCoeff]

end UnifiedFamily

/-! ### 2. Counterexample Family A (`n = 3`, `v₀ = 2`, `p_{21}^1 = 2`, `p_{22}^1 = 0`) -/

section CounterexampleFamilyA

/-- Structure constants for Counterexample Family A on `TruncPolyDual K 3` with
`\mathfrak{p}_{10}^1 = \mathfrak{p}_{12}^1 = 1`, `\mathfrak{p}_{21}^1 = 2`,
`\mathfrak{p}_{22}^1 = 0`, `\mathfrak{p}_{20}^2 = 1`, and `\mathfrak{p}_{22}^2 = 2`. -/
def counterexSec5ACoeff (K : Type*) [Field K] : ℕ → ℕ → ℕ → K :=
  sec5CounterexCoeff (K := K) 2 0

/-- Counterexample Family A coalgebra morphism on `TruncPolyDual K 3` (`v₀ = 2`), having nonzero
intermediate coefficient `\mathfrak{p}_{21}^1 = 2`. -/
def counterexSec5A (K : Type*) [Field K] :
    TruncPolyDual K 3 ⊗[K] TruncPolyDual K 3 →ₗc[K] TruncPolyDual K 3 :=
  sec5Counterex (K := K) 2 0

variable {K : Type*} [Field K]

/-- Unconditional formula for all structure constants of `counterexSec5A K`. -/
@[grind =] theorem structCoeff_counterexSec5A (i j k : ℕ) :
    structCoeff (counterexSec5A K).toLinearMap i j k = counterexSec5ACoeff K i j k :=
  structCoeff_sec5Counterex 2 0 i j k

/-- `counterexSec5A K` is a cycle coalgebra on `TruncPolyDual K 3` whenever `CharZero K`. -/
theorem isCycleCoalgebra_counterexSec5A [CharZero K] :
    IsCycleCoalgebra (counterexSec5A K) :=
  isCycleCoalgebra_sec5Counterex (by ring)

/-- Finite-dimensional refutation of the low-degree vanishing claim `\mathfrak{p}_{ij}^k = 0`
(`0 < j < v₀`) on `TruncPolyDual K 3` over any characteristic-zero field `K` (in particular any
algebraically closed field of characteristic zero), under all standing hypotheses together with
the diagonal zero-column condition `\mathfrak{p}_{j0}^k = \delta_{jk}`. -/
theorem disproof_prop_5_3_finite [CharZero K] :
    ¬ (∀ (n v₀ : ℕ)
        (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n),
        2 ≤ n → 1 < v₀ → v₀ < n → IsCycleCoalgebra p →
        structCoeff p.toLinearMap 1 0 1 = 1 →
        (∀ i, 0 < i → i < v₀ → structCoeff p.toLinearMap 1 i 1 = 0) →
        structCoeff p.toLinearMap 1 v₀ 1 ≠ 0 →
        (∀ j < n, ∀ k < n, structCoeff p.toLinearMap j 0 k = if j = k then 1 else 0) →
        ∀ i < n, ∀ j, 0 < j → j < v₀ → ∀ k < n, structCoeff p.toLinearMap i j k = 0) := by
  intro hall
  have h0 := hall 3 2 (counterexSec5A K) (by omega) (by omega) (by omega)
    isCycleCoalgebra_counterexSec5A
    (by rw [structCoeff_counterexSec5A]; simp [counterexSec5ACoeff, sec5CounterexCoeff])
    (sec5Counterex_one_gap 2 0)
    (by rw [structCoeff_counterexSec5A]; simp [counterexSec5ACoeff, sec5CounterexCoeff])
    (sec5Counterex_zero_delta 2 0)
    2 (by omega) 1 (by omega) (by omega) 1 (by omega)
  rw [structCoeff_counterexSec5A] at h0
  simp [counterexSec5ACoeff, sec5CounterexCoeff] at h0

private lemma sccCoalgHom_three_tmul_one_eq_zero [CharZero K]
    {f : PowerSeries K} (hf : IsStandardParamSeries f 2) (v : TruncPolyDual K 3) :
    sccCoalgHom 3 f 2 (v ⊗ₜ[K] dualElem 3 1) = 0 := by
  let b := truncPolyDualBasis K 3
  conv_lhs => rw [← b.sum_repr v]
  rw [TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← TensorProduct.smul_tmul', map_smul, ← dualElem_of_lt i.2]
  suffices h : sccCoalgHom 3 f 2 (dualElem 3 i.1 ⊗ₜ[K] dualElem 3 1) = 0 by rw [h, smul_zero]
  change (sccCoalgHom 3 f 2).toLinearMap (dualElem 3 i.1 ⊗ₜ[K] dualElem 3 1) = 0
  rw [apply_dualElem_tmul]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk3 : k < 3 := Finset.mem_range.mp hk
  rw [structCoeff_sccCoalgHom 3 f 2 i.2 (by omega) hk3]
  have hscc : sccCoeff f 2 i.1 1 k = 0 := by
    have hgap : ∀ m, 0 < m → m < 2 → coeff m f = 0 := fun _ ↦ hf.coeff_eq_zero_of_lt
    have hg1 : sccGSeq f 2 1 = 0 := sccGSeq_eq_zero_of_lt hgap (by omega) (by omega)
    have h1 : ∀ u, sccCoeff f 2 u 1 1 = 0 := fun u ↦ by
      rw [sccCoeff_one, bivarCoeff_sccBigG, hg1, map_zero]
    rcases k with _ | _ | _ | k
    · rw [sccCoeff_zero]; simp
    · exact h1 i.1
    · rw [sccCoeff_succ_succ]
      refine Finset.sum_eq_zero fun u12 _ ↦ Finset.sum_eq_zero fun v12 hv12 ↦ ?_
      have hv12' := Finset.mem_antidiagonal.mp hv12
      rcases Nat.eq_zero_or_pos v12.1 with hv1 | hv1
      · rw [show v12.2 = 1 by omega, h1 u12.2, mul_zero]
      · rw [show v12.1 = 1 by omega, h1 u12.1, zero_mul]
    · omega
  rw [hscc, zero_smul]

private lemma coalgEquiv_dualElem_one_eq_smul
    (e : TruncPolyDual K 3 ≃ₗc[K] TruncPolyDual K 3) :
    ∃ a : K, e (dualElem 3 1) = a • dualElem 3 1 := by
  let b := truncPolyDualBasis K 3
  set v := e (dualElem 3 1)
  set c0 := b.repr v 0; set c1 := b.repr v 1; set c2 := b.repr v 2
  have hb0 : b 0 = dualElem 3 0 := (dualElem_of_lt (by omega : 0 < 3)).symm
  have hb1 : b 1 = dualElem 3 1 := (dualElem_of_lt (by omega : 1 < 3)).symm
  have hb2 : b 2 = dualElem 3 2 := (dualElem_of_lt (by omega : 2 < 3)).symm
  have hv : v = c0 • dualElem 3 0 + c1 • dualElem 3 1 + c2 • dualElem 3 2 := by
    have hsum := (b.sum_repr v).symm; rw [Fin.sum_univ_three, hb0, hb1, hb2] at hsum; exact hsum
  have hc0 : c0 = 0 := by
    have hε : Coalgebra.counit (R := K) v = 0 := by
      have h := LinearMap.congr_fun e.counit_comp (dualElem 3 1)
      change Coalgebra.counit (R := K) v = Coalgebra.counit (R := K) (dualElem 3 1) at h
      rw [counit_dualElem_of_ne_zero (by omega)] at h; exact h
    rw [hv, map_add, map_add, map_smul, map_smul, map_smul,
      counit_dualElem_zero (by omega), counit_dualElem_of_ne_zero (by omega),
      counit_dualElem_of_ne_zero (by omega)] at hε
    simpa using hε
  have hgl : e (dualElem 3 0) = dualElem 3 0 :=
    (isGroupLikeElem_dual_iff (by omega) _).mp
      (((isGroupLikeElem_dual_iff (by omega) _).mpr rfl).map e.toCoalgHom)
  have hc2 : c2 = 0 := by
    have hΔ := LinearMap.congr_fun e.map_comp_comul (dualElem 3 1)
    have hΔ' : Coalgebra.comul (R := K) v =
        dualElem 3 0 ⊗ₜ[K] v + v ⊗ₜ[K] dualElem 3 0 := by
      change (TensorProduct.map e.toLinearMap e.toLinearMap)
        (Coalgebra.comul (R := K) (dualElem 3 1)) = Coalgebra.comul (R := K) v at hΔ
      rw [comul_dualElem (by omega : 1 < 3), sum_antidiagonal_one, map_add,
        TensorProduct.map_tmul, TensorProduct.map_tmul] at hΔ
      exact hΔ.symm.trans (by
        change e (dualElem 3 0) ⊗ₜ[K] v + v ⊗ₜ[K] e (dualElem 3 0) = _; rw [hgl])
    have hrepr := congrArg (fun z ↦ (b.tensorProduct b).repr z (1, 1)) hΔ'
    rw [hv, hc0, zero_smul, zero_add] at hrepr
    simp only [map_add, map_smul] at hrepr
    rw [comul_dualElem (by omega : 1 < 3), comul_dualElem (by omega : 2 < 3)] at hrepr
    simp only [sum_antidiagonal_one, sum_antidiagonal_two, map_add,
      TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', Finsupp.add_apply, Finsupp.smul_apply,
      Module.Basis.tensorProduct_repr_tmul_apply, ← hb0, ← hb1, ← hb2, b.repr_self] at hrepr
    simpa using hrepr
  exact ⟨c1, by rw [hv, hc0, hc2, zero_smul, zero_add, zero_smul, add_zero]⟩

/-- No `q`-cycle coalgebra isomorphism (in particular, no scaling automorphism `f_λ`) maps
`counterexSec5A K` to any standard cycle coalgebra `sccCoalgHom 3 f 2` with
`IsStandardParamSeries f 2`. -/
theorem no_qCycleIso_counterexSec5A_scc [CharZero K]
    {f : PowerSeries K} (hf : IsStandardParamSeries f 2) :
    IsEmpty (QCycleIso (counterexSec5A K) (counterexSec5A K)
      (sccCoalgHom 3 f 2) (sccCoalgHom 3 f 2)) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨a, ha⟩ := coalgEquiv_dualElem_one_eq_smul e.equiv
  have hmap := e.map_p_tmul (dualElem 3 2) (dualElem 3 1)
  rw [ha, TensorProduct.tmul_smul, map_smul, sccCoalgHom_three_tmul_one_eq_zero hf, smul_zero]
    at hmap
  have hp0 : counterexSec5A K (dualElem 3 2 ⊗ₜ[K] dualElem 3 1) = 0 :=
    e.equiv.toEquiv.injective (hmap.trans (map_zero e.equiv).symm)
  have hc : structCoeff (counterexSec5A K).toLinearMap 2 1 1 = 0 := by
    rw [structCoeff_eq_repr _ (by omega)]
    change (truncPolyDualBasis K 3).repr
      (counterexSec5A K (dualElem 3 2 ⊗ₜ[K] dualElem 3 1)) ⟨1, by omega⟩ = 0
    rw [hp0, map_zero, Finsupp.zero_apply]
  rw [structCoeff_counterexSec5A] at hc
  simp [counterexSec5ACoeff, sec5CounterexCoeff] at hc

/-- Finite-dimensional refutation over `AlgebraicClosure ℚ` of equivalence via scaling
automorphisms `f_λ` to a standard cycle coalgebra of degree `v₀`. -/
theorem disproof_cor_5_7_finite :
    ¬ (∀ (n v₀ : ℕ)
        (p : TruncPolyDual (AlgebraicClosure ℚ) n ⊗[AlgebraicClosure ℚ]
          TruncPolyDual (AlgebraicClosure ℚ) n →ₗc[AlgebraicClosure ℚ]
          TruncPolyDual (AlgebraicClosure ℚ) n),
        2 ≤ n → 1 < v₀ → v₀ < n → IsCycleCoalgebra p →
        structCoeff p.toLinearMap 1 0 1 = 1 →
        (∀ i, 0 < i → i < v₀ → structCoeff p.toLinearMap 1 i 1 = 0) →
        structCoeff p.toLinearMap 1 v₀ 1 ≠ 0 →
        ∃ (u : (AlgebraicClosure ℚ)ˣ) (f : PowerSeries (AlgebraicClosure ℚ)),
          IsStandardParamSeries f v₀ ∧ scaleCoalgHom u p = sccCoalgHom n f v₀) := by
  intro hall
  obtain ⟨u, f, hf, heq⟩ := hall 3 2 (counterexSec5A (AlgebraicClosure ℚ))
    (by omega) (by omega) (by omega)
    isCycleCoalgebra_counterexSec5A
    (by rw [structCoeff_counterexSec5A]; simp [counterexSec5ACoeff, sec5CounterexCoeff])
    (sec5Counterex_one_gap 2 0)
    (by rw [structCoeff_counterexSec5A]; simp [counterexSec5ACoeff, sec5CounterexCoeff])
  have hiso : QCycleIso (counterexSec5A (AlgebraicClosure ℚ))
      (counterexSec5A (AlgebraicClosure ℚ)) (sccCoalgHom 3 f 2) (sccCoalgHom 3 f 2) :=
    heq ▸ scaleQCycleIso u (counterexSec5A (AlgebraicClosure ℚ))
      (counterexSec5A (AlgebraicClosure ℚ))
  exact (no_qCycleIso_counterexSec5A_scc hf).false hiso

/-- Stronger finite-dimensional refutation over `AlgebraicClosure ℚ` ruling out any `q`-cycle
coalgebra isomorphism to a standard cycle coalgebra of degree `v₀`. -/
theorem disproof_cor_5_7_finite_qCycleIso :
    ¬ (∀ (n v₀ : ℕ)
        (p : TruncPolyDual (AlgebraicClosure ℚ) n ⊗[AlgebraicClosure ℚ]
          TruncPolyDual (AlgebraicClosure ℚ) n →ₗc[AlgebraicClosure ℚ]
          TruncPolyDual (AlgebraicClosure ℚ) n),
        2 ≤ n → 1 < v₀ → v₀ < n → IsCycleCoalgebra p →
        structCoeff p.toLinearMap 1 0 1 = 1 →
        (∀ i, 0 < i → i < v₀ → structCoeff p.toLinearMap 1 i 1 = 0) →
        structCoeff p.toLinearMap 1 v₀ 1 ≠ 0 →
        ∃ (f : PowerSeries (AlgebraicClosure ℚ)),
          IsStandardParamSeries f v₀ ∧
          Nonempty (QCycleIso p p (sccCoalgHom n f v₀) (sccCoalgHom n f v₀))) := by
  intro hall
  obtain ⟨f, hf, ⟨hiso⟩⟩ := hall 3 2 (counterexSec5A (AlgebraicClosure ℚ))
    (by omega) (by omega) (by omega)
    isCycleCoalgebra_counterexSec5A
    (by rw [structCoeff_counterexSec5A]; simp [counterexSec5ACoeff, sec5CounterexCoeff])
    (sec5Counterex_one_gap 2 0)
    (by rw [structCoeff_counterexSec5A]; simp [counterexSec5ACoeff, sec5CounterexCoeff])
  exact (no_qCycleIso_counterexSec5A_scc hf).false hiso

end CounterexampleFamilyA

/-! ### 3. Counterexample Family B (`n = 3`, `v₀ = 2`, `p_{21}^1 = 0`, `p_{22}^1 = c`) -/

section CounterexampleFamilyB

/-- Structure constants for Counterexample Family B on `TruncPolyDual K 3` with parameter `c`,
having `\mathfrak{p}_{10}^1 = \mathfrak{p}_{12}^1 = 1`, `\mathfrak{p}_{21}^1 = 0`,
`\mathfrak{p}_{22}^1 = c`, `\mathfrak{p}_{20}^2 = 1`, and `\mathfrak{p}_{22}^2 = 2`. -/
def counterexSec5BCoeff (K : Type*) [Field K] (c : K) : ℕ → ℕ → ℕ → K :=
  sec5CounterexCoeff (K := K) 0 c

/-- Counterexample Family B coalgebra morphism on `TruncPolyDual K 3` (`v₀ = 2`) with free
parameter `\mathfrak{p}_{22}^1 = c`. -/
def counterexSec5B (K : Type*) [Field K] (c : K) :
    TruncPolyDual K 3 ⊗[K] TruncPolyDual K 3 →ₗc[K] TruncPolyDual K 3 :=
  sec5Counterex (K := K) 0 c

variable {K : Type*} [Field K]

/-- Unconditional formula for all structure constants of `counterexSec5B K c`. -/
@[grind =] theorem structCoeff_counterexSec5B (c : K) (i j k : ℕ) :
    structCoeff (counterexSec5B K c).toLinearMap i j k = counterexSec5BCoeff K c i j k :=
  structCoeff_sec5Counterex 0 c i j k

/-- `counterexSec5B K c` is a cycle coalgebra on `TruncPolyDual K 3` for every `c : K` whenever
`CharZero K`. -/
theorem isCycleCoalgebra_counterexSec5B [CharZero K] (c : K) :
    IsCycleCoalgebra (counterexSec5B K c) :=
  isCycleCoalgebra_sec5Counterex (by ring)

/-- `counterexSec5B K c` satisfies the diagonal zero-column identity
`\mathfrak{p}_{j0}^k = \delta_{jk}` on `TruncPolyDual K 3`. -/
theorem counterexSec5B_prop_5_2 (c : K) :
    ∀ j < 3, ∀ k < 3,
      structCoeff (counterexSec5B K c).toLinearMap j 0 k = if j = k then 1 else 0 :=
  sec5Counterex_zero_delta 0 c

/-- `counterexSec5B K c` satisfies the low-degree vanishing identity `\mathfrak{p}_{ij}^k = 0`
for `0 < j < 2` on `TruncPolyDual K 3`. -/
theorem counterexSec5B_prop_5_3 (c : K) :
    ∀ i < 3, ∀ j, 0 < j → j < 2 → ∀ k < 3,
      structCoeff (counterexSec5B K c).toLinearMap i j k = 0 := by
  intro i hi j hj0 hj2 k hk
  have hj1 : j = 1 := by omega
  subst hj1
  rw [structCoeff_counterexSec5B]
  interval_cases i <;> interval_cases k <;> simp [counterexSec5BCoeff, sec5CounterexCoeff]

/-- `counterexSec5B K c` satisfies the derivation-type identity
`\mathfrak{p}_{i,2}^k = k\,\mathfrak{p}_{i - k + 1, 2}^1` (for `k ≤ i`, and `0` otherwise) on
`TruncPolyDual K 3`. -/
theorem counterexSec5B_prop_5_4 (c : K) :
    ∀ i < 3, ∀ k < 3,
      structCoeff (counterexSec5B K c).toLinearMap i 2 k =
        if k ≤ i then (k : K) * structCoeff (counterexSec5B K c).toLinearMap (i - k + 1) 2 1
        else 0 := by
  intro i hi k hk
  rw [structCoeff_counterexSec5B, structCoeff_counterexSec5B]
  interval_cases i <;> interval_cases k <;> simp [counterexSec5BCoeff, sec5CounterexCoeff]

private lemma derivative_one_add_X_sq :
    derivative (1 + X ^ 2 : PowerSeries K) = C (2 : K) * X := by
  rw [map_add, derivative_one, zero_add, derivative_pow, derivative_X, mul_one, pow_one,
    ← map_natCast (C (R := K)) 2]
  rfl

private lemma coeff_three_one_add_X_sq_mul_sub :
    coeff 3 ((1 + X ^ 2 : PowerSeries K) * ((1 + X ^ 2 : PowerSeries K) ^ 2 - 1)) = 0 := by
  have hmul : (1 + X ^ 2 : PowerSeries K) * ((1 + X ^ 2 : PowerSeries K) ^ 2 - 1) =
      C (2 : K) * X ^ 2 + C (3 : K) * X ^ 4 + X ^ 6 := by
    rw [map_ofNat (C (R := K)) 2, map_ofNat (C (R := K)) 3]
    ring
  rw [hmul, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow, coeff_X_pow]
  simp

/-- Finite-dimensional refutation of the formal-power-series differential equation
`g f' = f (f^{v₀} - 1)` on `TruncPolyDual K 3` over any characteristic-zero field `K` (in
particular any algebraically closed field of characteristic zero), even assuming the diagonal
zero-column, low-degree vanishing, and derivation-type identities. -/
theorem disproof_prop_5_5_finite [CharZero K] :
    ¬ (∀ (n v₀ : ℕ)
        (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n),
        2 ≤ n → 1 < v₀ → v₀ < n → IsCycleCoalgebra p →
        structCoeff p.toLinearMap 1 0 1 = 1 →
        (∀ i, 0 < i → i < v₀ → structCoeff p.toLinearMap 1 i 1 = 0) →
        structCoeff p.toLinearMap 1 v₀ 1 = 1 →
        (∀ j < n, ∀ k < n, structCoeff p.toLinearMap j 0 k = if j = k then 1 else 0) →
        (∀ i < n, ∀ j, 0 < j → j < v₀ → ∀ k < n, structCoeff p.toLinearMap i j k = 0) →
        (∀ i < n, ∀ k < n,
          structCoeff p.toLinearMap i v₀ k =
            if k ≤ i then (k : K) * structCoeff p.toLinearMap (i - k + 1) v₀ 1 else 0) →
        let g : PowerSeries K :=
          PowerSeries.mk fun i ↦ if 1 ≤ i then structCoeff p.toLinearMap i v₀ 1 else 0
        let f : PowerSeries K := PowerSeries.mk fun j ↦ structCoeff p.toLinearMap 1 j 1
        g * derivative f = f * (f ^ v₀ - 1)) := by
  intro hall
  have hde := hall 3 2 (counterexSec5B K 1) (by omega) (by omega) (by omega)
    (isCycleCoalgebra_counterexSec5B 1)
    (by rw [structCoeff_counterexSec5B]; simp [counterexSec5BCoeff, sec5CounterexCoeff])
    (sec5Counterex_one_gap 0 1)
    (by rw [structCoeff_counterexSec5B]; simp [counterexSec5BCoeff, sec5CounterexCoeff])
    (counterexSec5B_prop_5_2 1)
    (counterexSec5B_prop_5_3 1)
    (counterexSec5B_prop_5_4 1)
  have hf_eq : (PowerSeries.mk fun j ↦ structCoeff (counterexSec5B K 1).toLinearMap 1 j 1) =
      (1 + X ^ 2 : PowerSeries K) := by
    ext j
    rw [coeff_mk, structCoeff_counterexSec5B, map_add, coeff_one, coeff_X_pow]
    rcases j with _ | _ | _ | j <;> simp [counterexSec5BCoeff, sec5CounterexCoeff]
  have hg_eq : (PowerSeries.mk fun i ↦
        if 1 ≤ i then structCoeff (counterexSec5B K 1).toLinearMap i 2 1 else 0) =
      (X + X ^ 2 : PowerSeries K) := by
    ext i
    rw [coeff_mk, map_add, coeff_X, coeff_X_pow]
    rcases i with _ | _ | _ | i
    · simp
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, structCoeff_counterexSec5B]
      simp [counterexSec5BCoeff, sec5CounterexCoeff]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, structCoeff_counterexSec5B]
      simp [counterexSec5BCoeff, sec5CounterexCoeff]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, structCoeff_counterexSec5B]
      simp [counterexSec5BCoeff, sec5CounterexCoeff]
  dsimp only at hde
  rw [hf_eq, hg_eq] at hde
  have hc3 := congrArg (coeff 3) hde
  rw [derivative_one_add_X_sq (K := K), coeff_three_one_add_X_sq_mul_sub (K := K)] at hc3
  have hlhs : coeff 3 ((X + X ^ 2 : PowerSeries K) * (C (2 : K) * X)) = 2 := by
    have hmul : (X + X ^ 2 : PowerSeries K) * (C (2 : K) * X) =
        C (2 : K) * X ^ 2 + C (2 : K) * X ^ 3 := by ring
    rw [hmul, map_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
    simp
  rw [hlhs] at hc3
  exact two_ne_zero hc3

/-- `counterexSec5B K 1` does not coincide with `sccCoalgHom 3 (1 + X^2) 2` over any
characteristic-zero field `K`, even though both have identical first-row structure constants
`\mathfrak{p}_{1j}^1` for all `j`. -/
theorem counterexSec5B_one_ne_sccCoalgHom [CharZero K] :
    counterexSec5B K 1 ≠ sccCoalgHom 3 (1 + X ^ 2 : PowerSeries K) 2 := by
  intro heq
  have h221 := congrArg (fun p ↦ structCoeff p.toLinearMap 2 2 1) heq
  rw [structCoeff_counterexSec5B, structCoeff_sccCoalgHom 3 _ 2 (by omega) (by omega) (by omega),
    sccCoeff_one, bivarCoeff_sccBigG] at h221
  have hstd : IsStandardParamSeries (1 + X ^ 2 : PowerSeries K) 2 :=
    isStandardParamSeries_one_add_X_pow (by omega)
  have hg2 : sccGSeq (1 + X ^ 2 : PowerSeries K) 2 2 =
      sccSmallG (1 + X ^ 2 : PowerSeries K) 2 :=
    sccGSeq_self (by omega) (fun _ ↦ hstd.coeff_eq_zero_of_lt) hstd.coeff_self
  rw [hg2] at h221
  have hde := congrArg (coeff 3) hstd.sccSmallG_mul_derivative
  rw [derivative_one_add_X_sq (K := K), coeff_three_one_add_X_sq_mul_sub (K := K)] at hde
  have hlhs : coeff 3 (sccSmallG (1 + X ^ 2 : PowerSeries K) 2 * (C (2 : K) * X)) =
      2 * coeff 2 (sccSmallG (1 + X ^ 2 : PowerSeries K) 2) := by
    have hre : sccSmallG (1 + X ^ 2 : PowerSeries K) 2 * (C (2 : K) * X) =
        C (2 : K) * (X * sccSmallG (1 + X ^ 2 : PowerSeries K) 2) := by ring
    rw [hre, coeff_C_mul, coeff_succ_X_mul]
  rw [hlhs] at hde
  have hc2_zero : coeff 2 (sccSmallG (1 + X ^ 2 : PowerSeries K) 2) = 0 :=
    (mul_eq_zero.mp hde).resolve_left two_ne_zero
  rw [hc2_zero] at h221
  simp [counterexSec5BCoeff, sec5CounterexCoeff] at h221

/-- Finite-dimensional refutation of unique determination of a cycle coalgebra on
`TruncPolyDual K n` by its first-row parameters `\{\mathfrak{p}_{1j}^1\}` over any
characteristic-zero field `K` (in particular any algebraically closed field of characteristic
zero): `counterexSec5B K 0` and `counterexSec5B K 1` satisfy all standing hypotheses and all
intermediate structural identities and agree on `\mathfrak{p}_{1j}^1` for every `j : ℕ`, yet are
distinct. -/
theorem disproof_thm_5_6_finite [CharZero K] :
    ¬ (∀ (n v₀ : ℕ)
        (p₁ p₂ : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n),
        2 ≤ n → 1 < v₀ → v₀ < n →
        IsCycleCoalgebra p₁ → IsCycleCoalgebra p₂ →
        structCoeff p₁.toLinearMap 1 0 1 = 1 →
        structCoeff p₂.toLinearMap 1 0 1 = 1 →
        (∀ i, 0 < i → i < v₀ → structCoeff p₁.toLinearMap 1 i 1 = 0) →
        (∀ i, 0 < i → i < v₀ → structCoeff p₂.toLinearMap 1 i 1 = 0) →
        structCoeff p₁.toLinearMap 1 v₀ 1 = 1 →
        structCoeff p₂.toLinearMap 1 v₀ 1 = 1 →
        (∀ j < n, ∀ k < n, structCoeff p₁.toLinearMap j 0 k = if j = k then 1 else 0) →
        (∀ j < n, ∀ k < n, structCoeff p₂.toLinearMap j 0 k = if j = k then 1 else 0) →
        (∀ i < n, ∀ j, 0 < j → j < v₀ → ∀ k < n, structCoeff p₁.toLinearMap i j k = 0) →
        (∀ i < n, ∀ j, 0 < j → j < v₀ → ∀ k < n, structCoeff p₂.toLinearMap i j k = 0) →
        (∀ i < n, ∀ k < n,
          structCoeff p₁.toLinearMap i v₀ k =
            if k ≤ i then (k : K) * structCoeff p₁.toLinearMap (i - k + 1) v₀ 1 else 0) →
        (∀ i < n, ∀ k < n,
          structCoeff p₂.toLinearMap i v₀ k =
            if k ≤ i then (k : K) * structCoeff p₂.toLinearMap (i - k + 1) v₀ 1 else 0) →
        (∀ j, structCoeff p₁.toLinearMap 1 j 1 = structCoeff p₂.toLinearMap 1 j 1) →
        p₁ = p₂) := by
  intro hall
  have heq := hall 3 2 (counterexSec5B K 0) (counterexSec5B K 1)
    (by omega) (by omega) (by omega)
    (isCycleCoalgebra_counterexSec5B 0) (isCycleCoalgebra_counterexSec5B 1)
    (by rw [structCoeff_counterexSec5B]; simp [counterexSec5BCoeff, sec5CounterexCoeff])
    (by rw [structCoeff_counterexSec5B]; simp [counterexSec5BCoeff, sec5CounterexCoeff])
    (sec5Counterex_one_gap 0 0) (sec5Counterex_one_gap 0 1)
    (by rw [structCoeff_counterexSec5B]; simp [counterexSec5BCoeff, sec5CounterexCoeff])
    (by rw [structCoeff_counterexSec5B]; simp [counterexSec5BCoeff, sec5CounterexCoeff])
    (counterexSec5B_prop_5_2 0) (counterexSec5B_prop_5_2 1)
    (counterexSec5B_prop_5_3 0) (counterexSec5B_prop_5_3 1)
    (counterexSec5B_prop_5_4 0) (counterexSec5B_prop_5_4 1)
    (fun j ↦ by
      rw [structCoeff_counterexSec5B, structCoeff_counterexSec5B]
      simp [counterexSec5BCoeff, sec5CounterexCoeff])
  have h221 := congrArg (fun p ↦ structCoeff p.toLinearMap 2 2 1) heq
  rw [structCoeff_counterexSec5B, structCoeff_counterexSec5B] at h221
  simp [counterexSec5BCoeff, sec5CounterexCoeff] at h221

end CounterexampleFamilyB

/-! ### 4. Counterexample Family C (`n = 9`, `v₀ = 6`, `p_{43}^1 = 2`, `p_{86}^2 = 4`) -/

section CounterexampleFamilyC

section

variable {K : Type*} [Field K]

private def sec5CCoeff (i j k : ℕ) : K :=
  if i < 9 ∧ j < 9 ∧ k < 9 then
    if j = 0 ∧ i = k then 1
    else if j = 3 ∧ 1 ≤ k ∧ i = k + 3 then ((2 * k : ℕ) : K)
    else if j = 6 ∧ 1 ≤ k ∧ i = k then (k : K)
    else if i = 8 ∧ j = 6 ∧ k = 2 then 4
    else 0
  else 0

private lemma sec5CCoeff_eq_zero_of_lt {i j k : ℕ} (hik : i < k) :
    sec5CCoeff (K := K) i j k = 0 := by
  simp only [sec5CCoeff]; split_ifs <;> first | rfl | omega

private lemma sec5CCoeff_eq_zero_of_col_ne {i j k : ℕ}
    (hj0 : j ≠ 0) (hj3 : j ≠ 3) (hj6 : j ≠ 6) :
    sec5CCoeff (K := K) i j k = 0 := by
  simp [sec5CCoeff, hj0, hj3, hj6]

private lemma sec5CCoeff_col_zero {i k : ℕ} (hi : i < 9) (hk : k < 9) :
    sec5CCoeff (K := K) i 0 k = if i = k then 1 else 0 := by
  simp [sec5CCoeff, hi, hk]

private lemma sec5CCoeff_col_three {i k : ℕ} (hi : i < 9) (hk1 : 1 ≤ k) (hk : k < 9) :
    sec5CCoeff (K := K) i 3 k = if i = k + 3 then ((2 * k : ℕ) : K) else 0 := by
  simp [sec5CCoeff, hi, hk1, hk]

private lemma sec5CCoeff_col_six {i k : ℕ} (hi : i < 9) (hk1 : 1 ≤ k) (hk : k < 9) :
    sec5CCoeff (K := K) i 6 k =
      if i = k then (k : K) else if i = 8 ∧ k = 2 then 4 else 0 := by
  simp [sec5CCoeff, hi, hk1, hk]

private lemma sec5CCoeff_out_six {k b : ℕ} (hk : k < 9) (hb : b < 9) :
    sec5CCoeff (K := K) k b 6 =
      if k = 6 ∧ b = 0 then 1 else if k = 6 ∧ b = 6 then 6 else 0 := by
  simp only [sec5CCoeff, hk, hb, show (6 : ℕ) < 9 by omega, and_self, ↓reduceIte]
  by_cases hk6 : k = 6 <;> by_cases hb0 : b = 0 <;> by_cases hb3 : b = 3 <;>
    by_cases hb6 : b = 6 <;> simp [hk6, hb0, hb3, hb6] <;> omega

private lemma sec5CCoeff_out_three {k b : ℕ} (hk : k < 9) (hb : b < 9) :
    sec5CCoeff (K := K) k b 3 =
      if k = 3 ∧ b = 0 then 1
      else if k = 6 ∧ b = 3 then 6
      else if k = 3 ∧ b = 6 then 3
      else 0 := by
  simp only [sec5CCoeff, hk, hb, show (3 : ℕ) < 9 by omega, and_self, ↓reduceIte]
  by_cases hk3 : k = 3 <;> by_cases hk6 : k = 6 <;> by_cases hb0 : b = 0 <;>
    by_cases hb3 : b = 3 <;> by_cases hb6 : b = 6 <;>
    simp [hk3, hk6, hb0, hb3, hb6]

private lemma sum_antidiagonal_three_col {M : Type*} [AddCommMonoid M]
    (f : ℕ × ℕ → M) (h1 : f (1, 2) = 0) (h2 : f (2, 1) = 0) :
    ∑ cd ∈ Finset.antidiagonal 3, f cd = f (0, 3) + f (3, 0) := by
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h1, h2]
  simp

private lemma sum_antidiagonal_six_col {M : Type*} [AddCommMonoid M]
    (f : ℕ × ℕ → M) (h1 : f (1, 5) = 0) (h2 : f (2, 4) = 0)
    (h4 : f (4, 2) = 0) (h5 : f (5, 1) = 0) :
    ∑ cd ∈ Finset.antidiagonal 6, f cd = f (0, 6) + f (3, 3) + f (6, 0) := by
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h1, h2, h4, h5]
  simp [add_assoc]

private lemma sum_antidiagonal_eq_left (i u : ℕ) (g : ℕ × ℕ → K)
    (hg : ∀ ab ∈ Finset.antidiagonal i, ab.1 ≠ u → g ab = 0) :
    ∑ ab ∈ Finset.antidiagonal i, g ab = if u ≤ i then g (u, i - u) else 0 := by
  by_cases hui : u ≤ i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hui h, Finset.sum_eq_single (u, i - u)]
    · intro ab hab hne
      exact hg ab hab fun h0 ↦ hne (Prod.ext h0 (by have := Finset.mem_antidiagonal.mp hab; omega))
    · simp [Nat.add_sub_of_le hui]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hui]
    exact Finset.sum_eq_zero fun ab hab ↦
      hg ab hab (by have := Finset.mem_antidiagonal.mp hab; omega)

private lemma sum_antidiagonal_eq_right (i v : ℕ) (g : ℕ × ℕ → K)
    (hg : ∀ ab ∈ Finset.antidiagonal i, ab.2 ≠ v → g ab = 0) :
    ∑ ab ∈ Finset.antidiagonal i, g ab = if v ≤ i then g (i - v, v) else 0 := by
  by_cases hvi : v ≤ i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hvi h, Finset.sum_eq_single (i - v, v)]
    · intro ab hab hne
      exact hg ab hab fun h0 ↦ hne (Prod.ext (by have := Finset.mem_antidiagonal.mp hab; omega) h0)
    · simp [Nat.sub_add_cancel hvi]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvi]
    exact Finset.sum_eq_zero fun ab hab ↦
      hg ab hab (by have := Finset.mem_antidiagonal.mp hab; omega)

private lemma sum_antidiagonal_col_ne_zero {i c₁ c₂ l h : ℕ}
    (hc0 : c₁ ≠ 0) (hc3 : c₁ ≠ 3) (hc6 : c₁ ≠ 6) :
    ∑ ab ∈ Finset.antidiagonal i,
      sec5CCoeff (K := K) ab.1 c₁ l * sec5CCoeff ab.2 c₂ h = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ by rw [sec5CCoeff_eq_zero_of_col_ne hc0 hc3 hc6, zero_mul]

private lemma sec5CCoeff_counit :
    ∀ i < 9, ∀ j < 9, sec5CCoeff (K := K) i j 0 = if i + j = 0 then 1 else 0 := by
  intro i hi j hj
  simp [sec5CCoeff, hi, hj, Nat.add_eq_zero_iff, and_comm]

private lemma sec5CCoeff_comul :
    ∀ i < 9, ∀ j < 9, ∀ l < 9, ∀ h < 9,
      (if l + h < 9 then sec5CCoeff (K := K) i j (l + h) else 0) =
        ∑ ab ∈ Finset.antidiagonal i, ∑ cd ∈ Finset.antidiagonal j,
          sec5CCoeff ab.1 cd.1 l * sec5CCoeff ab.2 cd.2 h := by
  intro i hi j hj l hl h hh
  by_cases hl0 : l = 0
  · subst hl0; simp only [zero_add, hh, ↓reduceIte]
    rw [sum_antidiagonal_eq_left i 0 _ (fun ab _ h0 ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [sec5CCoeff, h0]), ite_eq_left_iff.mpr (fun hn ↦ absurd (Nat.zero_le _) hn),
      Nat.sub_zero, sum_antidiagonal_eq_left j 0 _ (fun cd _ h0 ↦ by simp [sec5CCoeff, h0]),
      ite_eq_left_iff.mpr (fun hn ↦ absurd (Nat.zero_le _) hn), Nat.sub_zero]
    simp [sec5CCoeff, hi, hj, hh]
  · by_cases hh0 : h = 0
    · subst hh0; simp only [add_zero, hl, ↓reduceIte]
      rw [sum_antidiagonal_eq_right i 0 _ (fun ab _ h0 ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [sec5CCoeff, h0]), ite_eq_left_iff.mpr (fun hn ↦ absurd (Nat.zero_le _) hn),
        Nat.sub_zero, sum_antidiagonal_eq_right j 0 _ (fun cd _ h0 ↦ by simp [sec5CCoeff, h0]),
        ite_eq_left_iff.mpr (fun hn ↦ absurd (Nat.zero_le _) hn), Nat.sub_zero]
      simp [sec5CCoeff, hi, hj, hl]
    · by_cases hsum : l + h < 9
      · rw [ite_eq_left_iff.mpr fun hlt ↦ absurd hsum hlt, Finset.sum_comm]
        have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl0
        have hh1 : 1 ≤ h := Nat.pos_of_ne_zero hh0
        have hlh1 : 1 ≤ l + h := by omega
        by_cases hj0 : j = 0
        · subst hj0
          rw [sec5CCoeff_col_zero hi hsum, sum_antidiagonal_zero,
            sum_antidiagonal_eq_left i l _ (fun ab hab hne ↦ by
              have := Finset.mem_antidiagonal.mp hab
              rw [sec5CCoeff_col_zero (by omega) hl]; simp [hne])]
          by_cases hilh : i = l + h
          · subst hilh; simp [sec5CCoeff_col_zero, hl, hh]
          · split_ifs with hli
            · have := Nat.add_sub_of_le hli
              simp [sec5CCoeff_col_zero (by omega : i - l < 9) hh, show i - l ≠ h by omega]
            · rfl
        · by_cases hj3 : j = 3
          · subst hj3
            rw [sec5CCoeff_col_three hi hlh1 hsum, sum_antidiagonal_three_col _
              (sum_antidiagonal_col_ne_zero (by omega) (by omega) (by omega))
              (sum_antidiagonal_col_ne_zero (by omega) (by omega) (by omega)),
              sum_antidiagonal_eq_left i l _ (fun ab hab hne ↦ by
                have := Finset.mem_antidiagonal.mp hab
                rw [sec5CCoeff_col_zero (by omega) hl]; simp [hne]),
              sum_antidiagonal_eq_right i h _ (fun ab hab hne ↦ by
                have := Finset.mem_antidiagonal.mp hab
                rw [sec5CCoeff_col_zero (by omega) hh]; simp [hne])]
            by_cases hilh : i = l + h + 3
            · subst hilh
              rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne),
                ite_eq_left_iff.mpr (fun hn ↦ absurd (by omega : l ≤ l + h + 3) hn),
                ite_eq_left_iff.mpr (fun hn ↦ absurd (by omega : h ≤ l + h + 3) hn),
                show l + h + 3 - l = h + 3 by omega, show l + h + 3 - h = l + 3 by omega,
                sec5CCoeff_col_zero (by omega) hl, sec5CCoeff_col_zero (by omega) hh,
                sec5CCoeff_col_three (by omega) hh1 hh, sec5CCoeff_col_three (by omega) hl1 hl]
              simp; ring
            · rw [ite_eq_right_iff.mpr (fun hne ↦ absurd hne hilh)]; symm
              split_ifs with hli hhi
              · rw [sec5CCoeff_col_zero (by omega) hl, sec5CCoeff_col_zero (by omega) hh,
                  sec5CCoeff_col_three (by omega) hh1 hh, sec5CCoeff_col_three (by omega) hl1 hl]
                simp [show i - l ≠ h + 3 by omega, show i - h ≠ l + 3 by omega]
              · rw [sec5CCoeff_col_zero (by omega) hl, sec5CCoeff_col_three (by omega) hh1 hh]
                simp [show i - l ≠ h + 3 by omega]
              · rw [sec5CCoeff_col_zero (by omega) hh, sec5CCoeff_col_three (by omega) hl1 hl]
                simp [show i - h ≠ l + 3 by omega]
              · simp
          · by_cases hj6 : j = 6
            · subst hj6
              rw [sec5CCoeff_col_six hi hlh1 hsum, sum_antidiagonal_six_col _
                (sum_antidiagonal_col_ne_zero (by omega) (by omega) (by omega))
                (sum_antidiagonal_col_ne_zero (by omega) (by omega) (by omega))
                (sum_antidiagonal_col_ne_zero (by omega) (by omega) (by omega))
                (sum_antidiagonal_col_ne_zero (by omega) (by omega) (by omega))]
              have h06 : ∑ ab ∈ Finset.antidiagonal i,
                  sec5CCoeff (K := K) ab.1 0 l * sec5CCoeff ab.2 6 h =
                    if i = l + h then (h : K) else 0 := by
                rw [sum_antidiagonal_eq_left i l _ (fun ab hab hne ↦ by
                  have := Finset.mem_antidiagonal.mp hab
                  rw [sec5CCoeff_col_zero (by omega) hl]; simp [hne])]; dsimp only
                split_ifs with hli hilh hilh
                · subst hilh; rw [show l + h - l = h by omega,
                    sec5CCoeff_col_zero (by omega) hl, sec5CCoeff_col_six (by omega) hh1 hh]; simp
                · rw [sec5CCoeff_col_zero (by omega) hl, sec5CCoeff_col_six (by omega) hh1 hh]
                  split_ifs <;> first | omega | simp
                · omega
                · rfl
              have h60 : ∑ ab ∈ Finset.antidiagonal i,
                  sec5CCoeff (K := K) ab.1 6 l * sec5CCoeff ab.2 0 h =
                    if i = l + h then (l : K) else 0 := by
                rw [sum_antidiagonal_eq_right i h _ (fun ab hab hne ↦ by
                  have := Finset.mem_antidiagonal.mp hab
                  rw [sec5CCoeff_col_zero (by omega) hh]; simp [hne])]; dsimp only
                split_ifs with hhi hilh hilh
                · subst hilh; rw [show l + h - h = l by omega,
                    sec5CCoeff_col_zero (by omega) hh, sec5CCoeff_col_six (by omega) hl1 hl]; simp
                · rw [sec5CCoeff_col_zero (by omega) hh, sec5CCoeff_col_six (by omega) hl1 hl]
                  split_ifs <;> first | omega | simp
                · omega
                · rfl
              have h33 : ∑ ab ∈ Finset.antidiagonal i,
                  sec5CCoeff (K := K) ab.1 3 l * sec5CCoeff ab.2 3 h =
                    if i = 8 ∧ l + h = 2 then 4 else 0 := by
                rw [sum_antidiagonal_eq_left i (l + 3) _ (fun ab hab hne ↦ by
                  have := Finset.mem_antidiagonal.mp hab
                  rw [sec5CCoeff_col_three (by omega) hl1 hl]; simp [hne])]; dsimp only
                split_ifs with hl3i h82 h82
                · have hl1' : l = 1 := by omega
                  have hh1' : h = 1 := by omega
                  obtain ⟨rfl, _⟩ := h82; subst hl1'; subst hh1'
                  rw [show 8 - (1 + 3) = 1 + 3 by omega, sec5CCoeff_col_three (by omega) hl1 hl]
                  simp; norm_num
                · rw [sec5CCoeff_col_three (by omega) hl1 hl,
                    sec5CCoeff_col_three (by omega) hh1 hh]; split_ifs <;> first | omega | simp
                · omega
                · rfl
              rw [h06, h33, h60]
              by_cases hilh : i = l + h
              · subst hilh; simp [show ¬ (l + h = 8 ∧ l + h = 2) by omega]; ring
              · simp [hilh]
            · rw [sec5CCoeff_eq_zero_of_col_ne hj0 hj3 hj6]; symm
              refine Finset.sum_eq_zero fun cd hcd ↦ Finset.sum_eq_zero fun ab _ ↦ ?_
              have := Finset.mem_antidiagonal.mp hcd
              by_cases hc1 : cd.1 = 0 ∨ cd.1 = 3 ∨ cd.1 = 6
              · have hc2 : cd.2 ≠ 0 ∧ cd.2 ≠ 3 ∧ cd.2 ≠ 6 := by omega
                rw [sec5CCoeff_eq_zero_of_col_ne hc2.1 hc2.2.1 hc2.2.2, mul_zero]
              · push Not at hc1
                rw [sec5CCoeff_eq_zero_of_col_ne hc1.1 hc1.2.1 hc1.2.2, zero_mul]
      · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hsum]; symm
        refine Finset.sum_eq_zero fun ab hab ↦ Finset.sum_eq_zero fun cd _ ↦ ?_
        have := Finset.mem_antidiagonal.mp hab
        by_cases h1 : ab.1 < l
        · rw [sec5CCoeff_eq_zero_of_lt h1, zero_mul]
        · rw [sec5CCoeff_eq_zero_of_lt (i := ab.2) (k := h) (by omega), mul_zero]

private lemma sum_range_succ_eq_ite {M : Type*} [AddCommMonoid M]
    (n a : ℕ) (g : ℕ → M) (hg : ∀ x, x ≠ a → g x = 0) :
    ∑ x ∈ Finset.range (n + 1), g x = if a ≤ n then g a else 0 := by
  induction n with
  | zero => by_cases ha : a = 0 <;> simp [ha, fun h ↦ hg 0 (Ne.symm h)]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases ha : n + 1 = a
    · obtain rfl : a = n + 1 := ha.symm; simp [show ¬ n + 1 ≤ n by omega]
    · rw [hg (n + 1) ha, add_zero]; simp only [show (a ≤ n + 1) ↔ (a ≤ n) by omega]

private lemma sum_range_succ_eq_ite_add {M : Type*} [AddCommMonoid M]
    (n a b : ℕ) (hne : a ≠ b) (g : ℕ → M) (hg : ∀ x, x ≠ a → x ≠ b → g x = 0) :
    ∑ x ∈ Finset.range (n + 1), g x =
      (if a ≤ n then g a else 0) + (if b ≤ n then g b else 0) := by
  induction n with
  | zero =>
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · exact absurd (ha.trans hb.symm) hne
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb, hg 0 (Ne.symm ha) (Ne.symm hb)]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases ha : n + 1 = a
    · obtain rfl : a = n + 1 := ha.symm
      have hnb : ¬ b = n + 1 := hne.symm
      simp [show ¬ n + 1 ≤ n by omega, show (b ≤ n + 1) ↔ (b ≤ n) by omega]; abel
    · by_cases hb : n + 1 = b
      · obtain rfl : b = n + 1 := hb.symm
        simp [show ¬ n + 1 ≤ n by omega, show (a ≤ n + 1) ↔ (a ≤ n) by omega]
      · rw [hg (n + 1) ha hb, add_zero]
        simp only [show (a ≤ n + 1) ↔ (a ≤ n) by omega,
          show (b ≤ n + 1) ↔ (b ≤ n) by omega]

private lemma sec5CCoeff_h_l_one {h l : ℕ} :
    sec5CCoeff (K := K) h l 1 =
      if h = 1 ∧ l = 0 then 1
      else if h = 1 ∧ l = 6 then 1
      else if h = 4 ∧ l = 3 then 2
      else 0 := by
  by_cases h10 : h = 1 ∧ l = 0
  · simp [sec5CCoeff, h10]
  · by_cases h16 : h = 1 ∧ l = 6
    · simp [sec5CCoeff, h16]
    · by_cases h43 : h = 4 ∧ l = 3
      · simp [sec5CCoeff, h43]
      · simp only [sec5CCoeff, h10, h16, h43, ↓reduceIte]
        split_ifs <;> first | rfl | omega

private lemma sum_range_sec5CCoeff_one (i k : ℕ) (f : ℕ → ℕ → K) :
    ∑ h ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (k + 1),
      f h l * sec5CCoeff (K := K) h l 1 =
      (if 1 ≤ i then f 1 0 else 0) +
      (if 1 ≤ i ∧ 6 ≤ k then f 1 6 else 0) +
      (if 4 ≤ i ∧ 3 ≤ k then 2 * f 4 3 else 0) := by
  rw [sum_range_succ_eq_ite_add i 1 4 (by omega) _ (fun h h1 h4 ↦ Finset.sum_eq_zero fun l _ ↦ by
    simp [sec5CCoeff_h_l_one, h1, h4])]
  have g1 : ∑ l ∈ Finset.range (k + 1), f 1 l * sec5CCoeff (K := K) 1 l 1 =
      f 1 0 + (if 6 ≤ k then f 1 6 else 0) := by
    rw [sum_range_succ_eq_ite_add k 0 6 (by omega) _ (fun l hl0 hl6 ↦ by
      simp [sec5CCoeff_h_l_one, hl0, hl6])]
    simp [sec5CCoeff_h_l_one]
  have g4 : ∑ l ∈ Finset.range (k + 1), f 4 l * sec5CCoeff (K := K) 4 l 1 =
      if 3 ≤ k then 2 * f 4 3 else 0 := by
    rw [sum_range_succ_eq_ite k 3 _ (fun l hl3 ↦ by simp [sec5CCoeff_h_l_one, hl3])]
    simp [sec5CCoeff_h_l_one, mul_comm]
  rw [g1, g4]
  by_cases hi1 : 1 ≤ i <;> by_cases hi4 : 4 ≤ i <;> simp [hi1, hi4, add_assoc]

private lemma sec5CCoeff_ternarySumLHS {i j k : ℕ} (hi : i < 9) (hj : j < 9) (hk : k < 9) :
    ternarySumLHS (sec5CCoeff (K := K)) sec5CCoeff sec5CCoeff i j k 1 =
      (if k = 0 then sec5CCoeff i j 1 else 0) +
      (if k = 6 then sec5CCoeff i j 1 + (if 6 ≤ j then sec5CCoeff i (j - 6) 1 * 6 else 0)
        else 0) +
      (if k = 3 then 2 * (sec5CCoeff i j 4 + (if 6 ≤ j then sec5CCoeff i (j - 6) 4 * 3 else 0))
       else if k = 6 then 2 * (if 3 ≤ j then sec5CCoeff i (j - 3) 4 * 6 else 0)
       else 0) := by
  rw [ternarySumLHS_def]
  have hinner : ∀ ab ∈ Finset.antidiagonal j,
      ∑ h ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (k + 1),
        sec5CCoeff (K := K) i ab.1 h * sec5CCoeff k ab.2 l * sec5CCoeff h l 1 =
      sec5CCoeff i ab.1 1 * sec5CCoeff k ab.2 0 +
      (if 6 ≤ k then sec5CCoeff i ab.1 1 * sec5CCoeff k ab.2 6 else 0) +
      (if 3 ≤ k then 2 * (sec5CCoeff i ab.1 4 * sec5CCoeff k ab.2 3) else 0) := by
    intro ab _
    rw [sum_range_sec5CCoeff_one]
    by_cases hi1 : 1 ≤ i
    · by_cases hi4 : 4 ≤ i
      · simp [hi1, hi4]
      · simp [hi1, hi4, sec5CCoeff_eq_zero_of_lt (by omega : i < 4)]
    · simp [hi1, show ¬ 4 ≤ i by omega,
        sec5CCoeff_eq_zero_of_lt (by omega : i < 1), sec5CCoeff_eq_zero_of_lt (by omega : i < 4)]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have s1 : ∑ ab ∈ Finset.antidiagonal j, sec5CCoeff (K := K) i ab.1 1 * sec5CCoeff k ab.2 0 =
      if k = 0 then sec5CCoeff i j 1 else 0 := by
    by_cases hk0 : k = 0
    · subst hk0
      rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), sum_antidiagonal_eq_right j 0 _
        (fun ab hab hne ↦ by
          have := Finset.mem_antidiagonal.mp hab
          rw [sec5CCoeff_counit 0 hk ab.2 (by omega)]; simp [hne])]
      simp [sec5CCoeff_counit 0 hk 0 (by omega)]
    · rw [ite_eq_right_iff.mpr (fun hne ↦ absurd hne hk0)]
      exact Finset.sum_eq_zero fun ab hab ↦ by
        have := Finset.mem_antidiagonal.mp hab
        rw [sec5CCoeff_counit k hk ab.2 (by omega)]; simp [hk0]
  have s2 : (∑ ab ∈ Finset.antidiagonal j,
      if 6 ≤ k then sec5CCoeff (K := K) i ab.1 1 * sec5CCoeff k ab.2 6 else 0) =
      if k = 6 then sec5CCoeff i j 1 + (if 6 ≤ j then sec5CCoeff i (j - 6) 1 * 6 else 0)
      else 0 := by
    by_cases hk6 : k = 6
    · subst hk6
      have hcongr : ∀ ab ∈ Finset.antidiagonal j,
          (if 6 ≤ 6 then sec5CCoeff (K := K) i ab.1 1 * sec5CCoeff 6 ab.2 6 else 0) =
            (if ab.2 = 0 then sec5CCoeff i ab.1 1 else 0) +
            (if ab.2 = 6 then sec5CCoeff i ab.1 1 * 6 else 0) := by
        intro ab hab; have := Finset.mem_antidiagonal.mp hab
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (by omega) hn),
          sec5CCoeff_out_six hk (by omega : ab.2 < 9)]
        by_cases h0 : ab.2 = 0 <;> by_cases h6 : ab.2 = 6 <;> simp [h0, h6]
      rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), Finset.sum_congr rfl hcongr,
        Finset.sum_add_distrib, sum_antidiagonal_eq_right j 0 _ (fun _ _ h ↦ by simp [h]),
        sum_antidiagonal_eq_right j 6 _ (fun _ _ h ↦ by simp [h])]
      simp
    · rw [ite_eq_right_iff.mpr (fun hne ↦ absurd hne hk6)]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have := Finset.mem_antidiagonal.mp hab
      split_ifs
      · rw [sec5CCoeff_out_six hk (by omega : ab.2 < 9)]; simp [hk6]
      · rfl
  have s3 : (∑ ab ∈ Finset.antidiagonal j,
      if 3 ≤ k then 2 * (sec5CCoeff (K := K) i ab.1 4 * sec5CCoeff k ab.2 3) else 0) =
      if k = 3 then 2 * (sec5CCoeff i j 4 + (if 6 ≤ j then sec5CCoeff i (j - 6) 4 * 3 else 0))
      else if k = 6 then 2 * (if 3 ≤ j then sec5CCoeff i (j - 3) 4 * 6 else 0)
      else 0 := by
    by_cases hk3 : k = 3
    · subst hk3
      have hcongr : ∀ ab ∈ Finset.antidiagonal j,
          (if 3 ≤ 3 then 2 * (sec5CCoeff (K := K) i ab.1 4 * sec5CCoeff 3 ab.2 3) else 0) =
            2 * ((if ab.2 = 0 then sec5CCoeff i ab.1 4 else 0) +
              (if ab.2 = 6 then sec5CCoeff i ab.1 4 * 3 else 0)) := by
        intro ab hab; have := Finset.mem_antidiagonal.mp hab
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (by omega) hn),
          sec5CCoeff_out_three hk (by omega : ab.2 < 9)]
        by_cases h0 : ab.2 = 0 <;> by_cases h6 : ab.2 = 6 <;> simp [h0, h6]
      rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), Finset.sum_congr rfl hcongr,
        ← Finset.mul_sum, Finset.sum_add_distrib,
        sum_antidiagonal_eq_right j 0 _ (fun _ _ h ↦ by simp [h]),
        sum_antidiagonal_eq_right j 6 _ (fun _ _ h ↦ by simp [h])]
      simp
    · by_cases hk6 : k = 6
      · subst hk6
        have hcongr : ∀ ab ∈ Finset.antidiagonal j,
            (if 3 ≤ 6 then 2 * (sec5CCoeff (K := K) i ab.1 4 * sec5CCoeff 6 ab.2 3) else 0) =
              2 * (if ab.2 = 3 then sec5CCoeff i ab.1 4 * 6 else 0) := by
          intro ab hab; have := Finset.mem_antidiagonal.mp hab
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (by omega) hn),
            sec5CCoeff_out_three hk (by omega : ab.2 < 9)]
          by_cases h3 : ab.2 = 3 <;> simp [h3]
        rw [ite_eq_right_iff.mpr (fun hne ↦ absurd hne hk3),
          ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), Finset.sum_congr rfl hcongr,
          ← Finset.mul_sum, sum_antidiagonal_eq_right j 3 _ (fun _ _ h ↦ by simp [h])]
        simp
      · rw [ite_eq_right_iff.mpr (fun hne ↦ absurd hne hk3),
          ite_eq_right_iff.mpr (fun hne ↦ absurd hne hk6)]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have := Finset.mem_antidiagonal.mp hab
        split_ifs
        · rw [sec5CCoeff_out_three hk (by omega : ab.2 < 9)]; simp [hk3, hk6]
        · rfl
  rw [s1, s2, s3]

private lemma sec5CCoeff_ternarySumLHS_col_ne {i j k : ℕ}
    (hi : i < 9) (hj : j < 9) (hk : k < 9) (hk0 : k ≠ 0) (hk3 : k ≠ 3) (hk6 : k ≠ 6) :
    ternarySumLHS (sec5CCoeff (K := K)) sec5CCoeff sec5CCoeff i j k 1 = 0 ∧
    ternarySumLHS (sec5CCoeff (K := K)) sec5CCoeff sec5CCoeff i k j 1 = 0 := by
  rw [sec5CCoeff_ternarySumLHS hi hj hk, sec5CCoeff_ternarySumLHS hi hk hj]
  refine ⟨by simp [hk0, hk3, hk6], ?_⟩
  have z1 : sec5CCoeff (K := K) i k 1 = 0 := sec5CCoeff_eq_zero_of_col_ne hk0 hk3 hk6
  have w1 : sec5CCoeff (K := K) i k 4 = 0 := sec5CCoeff_eq_zero_of_col_ne hk0 hk3 hk6
  have z6 : ∀ h6 : 6 ≤ k, sec5CCoeff (K := K) i (k - 6) 1 = 0 := fun _ ↦
    sec5CCoeff_eq_zero_of_col_ne (by omega) (by omega) (by omega)
  have w3 : ∀ h3 : 3 ≤ k, sec5CCoeff (K := K) i (k - 3) 4 = 0 := fun _ ↦
    sec5CCoeff_eq_zero_of_col_ne (by omega) (by omega) (by omega)
  have w6 : ∀ h6 : 6 ≤ k, sec5CCoeff (K := K) i (k - 6) 4 = 0 := fun _ ↦
    sec5CCoeff_eq_zero_of_col_ne (by omega) (by omega) (by omega)
  simp only [z1, w1, zero_add]
  split_ifs <;> simp [*]

private lemma sec5CCoeff_braid_aux (i : ℕ) (hi : i < 9) :
    sec5CCoeff (K := K) i 0 1 = (if i = 1 then 1 else 0) ∧
    sec5CCoeff (K := K) i 3 1 = (if i = 4 then 2 else 0) ∧
    sec5CCoeff (K := K) i 6 1 = (if i = 1 then 1 else 0) ∧
    sec5CCoeff (K := K) i 0 4 = (if i = 4 then 1 else 0) ∧
    sec5CCoeff (K := K) i 6 4 = (if i = 4 then 4 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using sec5CCoeff_col_zero hi (by omega : 1 < 9)
  · simpa using sec5CCoeff_col_three hi (by omega) (by omega : 1 < 9)
  · rw [sec5CCoeff_col_six hi (by omega) (by omega : 1 < 9)]; simp
  · simpa using sec5CCoeff_col_zero hi (by omega : 4 < 9)
  · rw [sec5CCoeff_col_six hi (by omega) (by omega : 4 < 9)]; simp

private lemma sec5CCoeff_braid {i j k : ℕ} (hi : i < 9) (hj : j < 9) (hk : k < 9) :
    ternarySumLHS (sec5CCoeff (K := K)) sec5CCoeff sec5CCoeff i j k 1 =
      ternarySumLHS (sec5CCoeff (K := K)) sec5CCoeff sec5CCoeff i k j 1 := by
  by_cases hkn : k ≠ 0 ∧ k ≠ 3 ∧ k ≠ 6
  · obtain ⟨h1, h2⟩ := sec5CCoeff_ternarySumLHS_col_ne (K := K) hi hj hk hkn.1 hkn.2.1 hkn.2.2
    rw [h1, h2]
  · by_cases hjn : j ≠ 0 ∧ j ≠ 3 ∧ j ≠ 6
    · obtain ⟨h1, h2⟩ := sec5CCoeff_ternarySumLHS_col_ne (K := K) hi hk hj hjn.1 hjn.2.1 hjn.2.2
      rw [h2, h1]
    · rw [sec5CCoeff_ternarySumLHS hi hj hk, sec5CCoeff_ternarySumLHS hi hk hj]
      obtain ⟨e01, e31, e61, e04, e64⟩ := sec5CCoeff_braid_aux (K := K) i hi
      push Not at hkn hjn
      rcases (by omega : j = 0 ∨ j = 3 ∨ j = 6) with rfl | rfl | rfl <;>
        rcases (by omega : k = 0 ∨ k = 3 ∨ k = 6) with rfl | rfl | rfl <;>
        simp [e01, e31, e61, e04, e64]
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num

end

/-- Structure constants for Counterexample Family C on `TruncPolyDual K 9` (`v₀ = 6`), generated
by `\mathfrak{p}_{10}^1 = 1`, `\mathfrak{p}_{16}^1 = 1`, `\mathfrak{p}_{43}^1 = 2`, with
`\mathfrak{p}_{86}^2 = 4`, truncated to `0` when `i ≥ 9`, `j ≥ 9`, or `k ≥ 9`. -/
def counterexSec5CCoeff (K : Type*) [Field K] : ℕ → ℕ → ℕ → K :=
  sec5CCoeff

/-- Counterexample Family C coalgebra morphism on `TruncPolyDual K 9` (`v₀ = 6`), having
nonzero intermediate coefficient `\mathfrak{p}_{43}^1 = 2` and `\mathfrak{p}_{86}^2 = 4`. -/
def counterexSec5C (K : Type*) [Field K] :
    TruncPolyDual K 9 ⊗[K] TruncPolyDual K 9 →ₗc[K] TruncPolyDual K 9 :=
  coalgHomOfStructCoeff 9 sec5CCoeff sec5CCoeff_counit sec5CCoeff_comul

variable {K : Type*} [Field K]

/-- Unconditional formula for all structure constants of `counterexSec5C K`. -/
@[grind =] theorem structCoeff_counterexSec5C (i j k : ℕ) :
    structCoeff (counterexSec5C K).toLinearMap i j k = counterexSec5CCoeff K i j k := by
  by_cases hi : i < 9
  · by_cases hj : j < 9
    · by_cases hk : k < 9
      · exact structCoeff_coalgHomOfStructCoeff 9 sec5CCoeff _ _ hi hj hk
      · rw [structCoeff_of_ge _ (Nat.le_of_not_lt hk)]
        simp [counterexSec5CCoeff, sec5CCoeff, hk]
    · rw [structCoeff_of_right_ge _ (Nat.le_of_not_lt hj)]
      simp [counterexSec5CCoeff, sec5CCoeff, hj]
  · rw [structCoeff_of_left_ge _ (Nat.le_of_not_lt hi)]
    simp [counterexSec5CCoeff, sec5CCoeff, hi]

/-- `counterexSec5C K` is a cycle coalgebra on `TruncPolyDual K 9` whenever `CharZero K`. -/
theorem isCycleCoalgebra_counterexSec5C [CharZero K] :
    IsCycleCoalgebra (counterexSec5C K) := by
  have h101 : structCoeff (counterexSec5C K).toLinearMap 1 0 1 ≠ 0 := by
    rw [structCoeff_counterexSec5C]; simp [counterexSec5CCoeff, sec5CCoeff]
  rw [isCycleCoalgebra_iff_structCoeff_one (by omega) h101]
  intro i hi j hj k hk
  rw [ternarySumRHS_eq_ternarySumLHS]
  have hfun : structCoeff (counterexSec5C K).toLinearMap = sec5CCoeff := by
    funext u v w; exact structCoeff_counterexSec5C u v w
  rw [hfun]
  exact sec5CCoeff_braid hi hj hk

/-- Finite-dimensional refutation of the derivation-type identity
`\mathfrak{p}_{i, v₀}^k = k\,\mathfrak{p}_{i - k + 1, v₀}^1` (`k ≤ i`, and `0` otherwise) on
`TruncPolyDual K 9` (`v₀ = 6`) over any characteristic-zero field `K`, under all standing
hypotheses together with the diagonal zero-column condition `\mathfrak{p}_{j0}^k = \delta_{jk}`.
-/
theorem disproof_prop_5_4_finite [CharZero K] :
    ¬ (∀ (n v₀ : ℕ)
        (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n),
        2 ≤ n → 1 < v₀ → v₀ < n → IsCycleCoalgebra p →
        structCoeff p.toLinearMap 1 0 1 = 1 →
        (∀ i, 0 < i → i < v₀ → structCoeff p.toLinearMap 1 i 1 = 0) →
        structCoeff p.toLinearMap 1 v₀ 1 ≠ 0 →
        (∀ j < n, ∀ k < n, structCoeff p.toLinearMap j 0 k = if j = k then 1 else 0) →
        ∀ i < n, ∀ k < n,
          structCoeff p.toLinearMap i v₀ k =
            if k ≤ i then (k : K) * structCoeff p.toLinearMap (i - k + 1) v₀ 1 else 0) := by
  intro hall
  have h862 := hall 9 6 (counterexSec5C K) (by omega) (by omega) (by omega)
    isCycleCoalgebra_counterexSec5C
    (by rw [structCoeff_counterexSec5C]; simp [counterexSec5CCoeff, sec5CCoeff])
    (fun i hi0 hi6 ↦ by
      rw [structCoeff_counterexSec5C]
      by_cases hi3 : i = 3 <;> simp [counterexSec5CCoeff, sec5CCoeff, hi0.ne', hi3, hi6.ne])
    (by rw [structCoeff_counterexSec5C]; simp [counterexSec5CCoeff, sec5CCoeff])
    (fun j hj k hk ↦ by
      rw [structCoeff_counterexSec5C]
      exact sec5CCoeff_col_zero hj hk)
    8 (by omega) 2 (by omega)
  rw [structCoeff_counterexSec5C, structCoeff_counterexSec5C] at h862
  simp [counterexSec5CCoeff, sec5CCoeff] at h862

end CounterexampleFamilyC

/-! ### 5. Scaling Equivariance of `SCC(f)` and Non-Uniqueness for `v₀ = 2`, `n = 4` -/

section ScalingNonUniqueness

variable {K : Type*} [Field K]

private lemma rescale_smul (a c : K) (h : PowerSeries K) :
    PowerSeries.rescale a (c • h) = c • PowerSeries.rescale a h := by
  ext m
  rw [coeff_rescale, coeff_smul, coeff_smul, coeff_rescale, smul_eq_mul, smul_eq_mul]
  ring

private lemma derivative_rescale (a : K) (h : PowerSeries K) :
    derivative (PowerSeries.rescale a h) = a • PowerSeries.rescale a (derivative h) := by
  ext m
  rw [coeff_derivative, coeff_rescale, coeff_smul, coeff_rescale, coeff_derivative, smul_eq_mul,
    pow_succ]
  ring

private lemma rescale_inv_eq_inv_rescale (a : K) (h : PowerSeries K) (hh : constantCoeff h ≠ 0) :
    PowerSeries.rescale a h⁻¹ = (PowerSeries.rescale a h)⁻¹ := by
  have hconst : constantCoeff (PowerSeries.rescale a h) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply]
    exact hh
  have hmul : PowerSeries.rescale a h * PowerSeries.rescale a h⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel h hh, map_one]
  calc
    PowerSeries.rescale a h⁻¹
        = (PowerSeries.rescale a h)⁻¹ * (PowerSeries.rescale a h * PowerSeries.rescale a h⁻¹) := by
          rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hconst, one_mul]
    _ = (PowerSeries.rescale a h)⁻¹ := by rw [hmul, mul_one]

private lemma sccSmallG_rescale_of_pow_eq_one [CharZero K] {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) {u : Kˣ} (hu : (u : K) ^ v₀ = 1) :
    sccSmallG (PowerSeries.rescale (u : K)⁻¹ f) v₀ =
      (u : K) • PowerSeries.rescale (u : K)⁻¹ (sccSmallG f v₀) := by
  have hinv_pow : ((u : K)⁻¹) ^ v₀ = 1 := by rw [inv_pow, hu, inv_one]
  have hshiftDeriv : sccShiftDeriv (PowerSeries.rescale (u : K)⁻¹ f) v₀ =
      PowerSeries.rescale (u : K)⁻¹ (sccShiftDeriv f v₀) := by
    ext m
    rw [coeff_sccShiftDeriv, coeff_rescale, coeff_rescale, coeff_sccShiftDeriv, pow_add, hinv_pow,
      mul_one, mul_assoc]
  have hshiftPow : sccShiftPowSubOne (PowerSeries.rescale (u : K)⁻¹ f) v₀ =
      PowerSeries.rescale (u : K)⁻¹ (sccShiftPowSubOne f v₀) := by
    ext m
    have hsub : (PowerSeries.rescale (u : K)⁻¹ f) ^ v₀ - 1 =
        PowerSeries.rescale (u : K)⁻¹ (f ^ v₀ - 1) := by
      rw [map_sub, map_pow, map_one]
    rw [coeff_sccShiftPowSubOne, hsub, coeff_rescale, coeff_rescale, coeff_sccShiftPowSubOne,
      pow_add, hinv_pow, mul_one]
  have hconst : constantCoeff (sccShiftDeriv f v₀) ≠ 0 := by
    rw [constantCoeff_sccShiftDeriv, hf.coeff_self, one_mul]
    exact Nat.cast_ne_zero.mpr (by have := hf.one_le; omega)
  have hX : (X : PowerSeries K) = (u : K) • PowerSeries.rescale (u : K)⁻¹ (X : PowerSeries K) := by
    rw [rescale_X, smul_eq_C_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ u.ne_zero, map_one,
      one_mul]
  rw [sccSmallG_def, hshiftDeriv, hshiftPow, ← rescale_inv_eq_inv_rescale _ _ hconst, hX,
    smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, ← map_mul, ← map_mul, ← map_mul,
    ← sccSmallG_def]

private lemma sccGSeq_rescale_of_pow_eq_one [CharZero K] {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) {u : Kˣ} (hu : (u : K) ^ v₀ = 1) :
    ∀ v : ℕ, sccGSeq (PowerSeries.rescale (u : K)⁻¹ f) v₀ v =
      ((u : K) * ((u : K)⁻¹) ^ v) • PowerSeries.rescale (u : K)⁻¹ (sccGSeq f v₀ v) := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rcases v with _ | v
    · rw [sccGSeq_zero, sccGSeq_zero, pow_zero, mul_one, rescale_X, smul_eq_C_mul, ← mul_assoc,
        ← map_mul, mul_inv_cancel₀ u.ne_zero, map_one, one_mul]
    · rw [sccGSeq_succ, sccGSeq_succ, sccSmallG_rescale_of_pow_eq_one hf hu]
      have hterm1 :
          (u : K) • PowerSeries.rescale (u : K)⁻¹ (sccSmallG f v₀) *
            (∑ l : Fin (v + 1),
              (((v - l.1 + 1 : ℕ) : K) * coeff (v - l.1 + 1) (PowerSeries.rescale (u : K)⁻¹ f)) •
                derivative (sccGSeq (PowerSeries.rescale (u : K)⁻¹ f) v₀ l.1)) =
          ((u : K) * ((u : K)⁻¹) ^ (v + 1)) •
            PowerSeries.rescale (u : K)⁻¹ (sccSmallG f v₀ *
              ∑ l : Fin (v + 1),
                (((v - l.1 + 1 : ℕ) : K) * coeff (v - l.1 + 1) f) •
                  derivative (sccGSeq f v₀ l.1)) := by
        rw [map_mul, map_sum, smul_mul_assoc, mul_smul (u : K) (((u : K)⁻¹) ^ (v + 1))]
        congr 1
        rw [← mul_smul_comm, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hd_smul : ∀ (c : K) (h : PowerSeries K), derivative (c • h) = c • derivative h :=
          fun c h ↦ by ext m; rw [coeff_derivative, coeff_smul, coeff_smul, coeff_derivative,
            smul_eq_mul, smul_eq_mul]; ring
        rw [ih l.1 (by omega), hd_smul, derivative_rescale, coeff_rescale, smul_smul, smul_smul,
          rescale_smul, smul_smul]
        congr 1
        have hpow : ((u : K)⁻¹) ^ (v - l.1 + 1) * ((u : K)⁻¹) ^ l.1 =
            ((u : K)⁻¹) ^ (v + 1) := by
          rw [← pow_add, show v - l.1 + 1 + l.1 = v + 1 by omega]
        calc
          ((v - l.1 + 1 : ℕ) : K) * (((u : K)⁻¹) ^ (v - l.1 + 1) * coeff (v - l.1 + 1) f) *
              ((u : K) * ((u : K)⁻¹) ^ l.1) * (u : K)⁻¹
              = ((u : K) * (u : K)⁻¹) * (((u : K)⁻¹) ^ (v - l.1 + 1) * ((u : K)⁻¹) ^ l.1) *
                  (((v - l.1 + 1 : ℕ) : K) * coeff (v - l.1 + 1) f) := by ring
          _ = ((u : K)⁻¹) ^ (v + 1) * (((v - l.1 + 1 : ℕ) : K) * coeff (v - l.1 + 1) f) := by
                rw [mul_inv_cancel₀ u.ne_zero, one_mul, hpow]
      have hterm2 :
          (∑ l : Fin v,
            (coeff (v - l.1) (PowerSeries.rescale (u : K)⁻¹ f) * ((l.1 + 1 : ℕ) : K)) •
              sccGSeq (PowerSeries.rescale (u : K)⁻¹ f) v₀ (l.1 + 1)) =
          ((u : K) * ((u : K)⁻¹) ^ (v + 1)) •
            PowerSeries.rescale (u : K)⁻¹ (∑ l : Fin v,
              (coeff (v - l.1) f * ((l.1 + 1 : ℕ) : K)) • sccGSeq f v₀ (l.1 + 1)) := by
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [ih (l.1 + 1) (by omega), coeff_rescale, smul_smul, rescale_smul, smul_smul]
        congr 1
        have hpow : ((u : K)⁻¹) ^ (v - l.1) * ((u : K)⁻¹) ^ (l.1 + 1) =
            ((u : K)⁻¹) ^ (v + 1) := by
          rw [← pow_add, show v - l.1 + (l.1 + 1) = v + 1 by omega]
        calc
          ((u : K)⁻¹) ^ (v - l.1) * coeff (v - l.1) f * ((l.1 + 1 : ℕ) : K) *
              ((u : K) * ((u : K)⁻¹) ^ (l.1 + 1))
              = (u : K) * (((u : K)⁻¹) ^ (v - l.1) * ((u : K)⁻¹) ^ (l.1 + 1)) *
                  (coeff (v - l.1) f * ((l.1 + 1 : ℕ) : K)) := by ring
          _ = (u : K) * ((u : K)⁻¹) ^ (v + 1) *
                (coeff (v - l.1) f * ((l.1 + 1 : ℕ) : K)) := by rw [hpow]
      rw [hterm1, hterm2, ← smul_sub, ← map_sub, smul_smul, rescale_smul, smul_smul,
        mul_comm (((v + 1 : ℕ) : K)⁻¹)]

private lemma sccCoeff_rescale_of_pow_eq_one [CharZero K] {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) {u : Kˣ} (hu : (u : K) ^ v₀ = 1) :
    ∀ k i j : ℕ, sccCoeff (PowerSeries.rescale (u : K)⁻¹ f) v₀ i j k =
      scaleStructCoeff u (sccCoeff f v₀) i j k := by
  intro k
  induction k with
  | zero =>
    intro i j
    rw [sccCoeff_zero, scaleStructCoeff_def, sccCoeff_zero]
    split_ifs with h0
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h0
      simp
    · simp
  | succ k ih =>
    intro i j
    rw [sccCoeff_succ, scaleStructCoeff_def, sccCoeff_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u12 hu12 ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v12 hv12 ↦ ?_
    have hu12' := Finset.mem_antidiagonal.mp hu12
    have hv12' := Finset.mem_antidiagonal.mp hv12
    rw [sccCoeff_one, bivarCoeff_sccBigG, sccGSeq_rescale_of_pow_eq_one hf hu v12.1, coeff_smul,
      coeff_rescale, smul_eq_mul, ← bivarCoeff_sccBigG, ← sccCoeff_one, ih u12.2 v12.2,
      scaleStructCoeff_def]
    have hpow1 : (u : K) * ((u : K)⁻¹) ^ v12.1 * ((u : K)⁻¹) ^ u12.1 =
        (u : K) ^ ((1 : ℤ) - u12.1 - v12.1) := by
      rw [zpow_sub₀ u.ne_zero, zpow_sub₀ u.ne_zero, zpow_one, zpow_natCast, zpow_natCast,
        div_eq_mul_inv, div_eq_mul_inv, inv_pow, inv_pow]
      ring
    have hexp : ((1 : ℤ) - u12.1 - v12.1) + ((k : ℤ) - u12.2 - v12.2) =
        (((k + 1 : ℕ) : ℤ) - i - j) := by
      omega
    calc
      (u : K) * ((u : K)⁻¹) ^ v12.1 * (((u : K)⁻¹) ^ u12.1 * sccCoeff f v₀ u12.1 v12.1 1) *
          ((u : K) ^ ((k : ℤ) - u12.2 - v12.2) * sccCoeff f v₀ u12.2 v12.2 k)
          = ((u : K) * ((u : K)⁻¹) ^ v12.1 * ((u : K)⁻¹) ^ u12.1 *
              (u : K) ^ ((k : ℤ) - u12.2 - v12.2)) *
              (sccCoeff f v₀ u12.1 v12.1 1 * sccCoeff f v₀ u12.2 v12.2 k) := by ring
      _ = (u : K) ^ (((k + 1 : ℕ) : ℤ) - i - j) *
            (sccCoeff f v₀ u12.1 v12.1 1 * sccCoeff f v₀ u12.2 v12.2 k) := by
            rw [hpow1, ← zpow_add₀ u.ne_zero, hexp]

/-- Scaling equivariance of standard cycle coalgebras: for any `v₀`-th root of unity `u : Kˣ`,
conjugating `sccCoalgHom n f v₀` by `f_u` yields `sccCoalgHom n (PowerSeries.rescale u⁻¹ f) v₀`. -/
theorem scaleCoalgHom_sccCoalgHom_of_pow_eq_one [CharZero K] {n v₀ : ℕ}
    {f : PowerSeries K} (hf : IsStandardParamSeries f v₀) {u : Kˣ} (hu : (u : K) ^ v₀ = 1) :
    scaleCoalgHom u (sccCoalgHom n f v₀) =
      sccCoalgHom n (PowerSeries.rescale (u : K)⁻¹ f) v₀ := by
  refine coalgHom_ext_structCoeff fun i hi j hj k hk ↦ ?_
  rw [structCoeff_scaleCoalgHom, structCoeff_sccCoalgHom n _ v₀ hi hj hk,
    scaleStructCoeff_def, structCoeff_sccCoalgHom n _ v₀ hi hj hk, ← scaleStructCoeff_def,
    sccCoeff_rescale_of_pow_eq_one hf hu k i j]

/-- Explicit non-uniqueness witness on `TruncPolyDual (AlgebraicClosure ℚ) 4` (`v₀ = 2`):
`f₁ = 1 + X^2 + X^3` and `f₂ = 1 + X^2 - X^3` are standard parameter series producing distinct
standard cycle coalgebras that are equivalent via `scaleCoalgHom (-1)` (and `scaleQCycleIso (-1)`).
-/
theorem sccCoalgHom_four_nonunique_witness :
    let K := AlgebraicClosure ℚ
    let f₁ : PowerSeries K := 1 + X ^ 2 + X ^ 3
    let f₂ : PowerSeries K := 1 + X ^ 2 - X ^ 3
    IsStandardParamSeries f₁ 2 ∧ IsStandardParamSeries f₂ 2 ∧
      sccCoalgHom 4 f₁ 2 ≠ sccCoalgHom 4 f₂ 2 ∧
      scaleCoalgHom (-1 : Kˣ) (sccCoalgHom 4 f₁ 2) = sccCoalgHom 4 f₂ 2 ∧
      Nonempty (QCycleIso (sccCoalgHom 4 f₁ 2) (sccCoalgHom 4 f₁ 2)
        (sccCoalgHom 4 f₂ 2) (sccCoalgHom 4 f₂ 2)) := by
  let K := AlgebraicClosure ℚ
  let f₁ : PowerSeries K := 1 + X ^ 2 + X ^ 3
  let f₂ : PowerSeries K := 1 + X ^ 2 - X ^ 3
  have hf₁ : IsStandardParamSeries f₁ 2 := by
    rw [isStandardParamSeries_iff]
    refine ⟨by omega, ?_, fun v hv0 hv2 ↦ ?_, ?_⟩
    · simp [f₁]
    · have hv1 : v = 1 := by omega
      subst hv1
      simp [f₁]
    · simp [f₁]
  have hf₂ : IsStandardParamSeries f₂ 2 := by
    rw [isStandardParamSeries_iff]
    refine ⟨by omega, ?_, fun v hv0 hv2 ↦ ?_, ?_⟩
    · simp [f₂]
    · have hv1 : v = 1 := by omega
      subst hv1
      simp [f₂]
    · simp [f₂]
  have hne : sccCoalgHom 4 f₁ 2 ≠ sccCoalgHom 4 f₂ 2 := by
    intro heq
    have h131 := congrArg (fun p ↦ structCoeff p.toLinearMap 1 3 1) heq
    rw [structCoeff_sccCoalgHom_one_one (by omega) hf₁ (by omega),
      structCoeff_sccCoalgHom_one_one (by omega) hf₂ (by omega)] at h131
    simp only [f₁, f₂, map_add, map_sub, coeff_one, coeff_X_pow] at h131
    norm_num at h131
  have hrescale : PowerSeries.rescale (((-1 : Kˣ) : K)⁻¹) f₁ = f₂ := by
    ext m
    rw [coeff_rescale]
    simp only [f₁, f₂, map_add, map_sub, coeff_one, coeff_X_pow, Units.val_neg, Units.val_one,
      inv_neg, inv_one]
    rcases m with _ | _ | _ | _ | m <;> simp
    ring
  have hscale : scaleCoalgHom (-1 : Kˣ) (sccCoalgHom 4 f₁ 2) = sccCoalgHom 4 f₂ 2 := by
    rw [scaleCoalgHom_sccCoalgHom_of_pow_eq_one hf₁ (by simp), hrescale]
  have hiso : Nonempty (QCycleIso (sccCoalgHom 4 f₁ 2) (sccCoalgHom 4 f₁ 2)
      (sccCoalgHom 4 f₂ 2) (sccCoalgHom 4 f₂ 2)) :=
    ⟨hscale ▸ scaleQCycleIso (-1 : Kˣ) (sccCoalgHom 4 f₁ 2) (sccCoalgHom 4 f₁ 2)⟩
  exact ⟨hf₁, hf₂, hne, hscale, hiso⟩

/-- Refutation of uniqueness of the standard cycle coalgebra equivalent to a given cycle coalgebra
via scaling automorphisms `f_λ` when `v₀ > 1`. -/
theorem disproof_cor_5_7_uniqueness :
    ¬ (∀ (n v₀ : ℕ) (f₁ f₂ : PowerSeries (AlgebraicClosure ℚ)) (u : (AlgebraicClosure ℚ)ˣ),
        2 ≤ n → 1 < v₀ → v₀ < n →
        IsStandardParamSeries f₁ v₀ → IsStandardParamSeries f₂ v₀ →
        scaleCoalgHom u (sccCoalgHom n f₁ v₀) = sccCoalgHom n f₂ v₀ →
        sccCoalgHom n f₁ v₀ = sccCoalgHom n f₂ v₀) := by
  intro hall
  obtain ⟨hf₁, hf₂, hne, hscale, _⟩ := sccCoalgHom_four_nonunique_witness
  exact hne (hall 4 2 _ _ (-1) (by omega) (by omega) (by omega) hf₁ hf₂ hscale)

end ScalingNonUniqueness

/-! ### 6. Non-Vacuity of the Standing Hypotheses -/

section NonVacuity

/-- Non-vacuity witness: `sccCoalgHom 3 (1 + X^2) 2` on `TruncPolyDual (AlgebraicClosure ℚ) 3`
simultaneously inhabits every standing hypothesis of the higher-degree involutive classification
over an algebraically closed field of characteristic zero. -/
theorem section5_standing_hypotheses_nonvacuous :
    ∃ (n v₀ : ℕ)
      (p : TruncPolyDual (AlgebraicClosure ℚ) n ⊗[AlgebraicClosure ℚ]
        TruncPolyDual (AlgebraicClosure ℚ) n →ₗc[AlgebraicClosure ℚ]
        TruncPolyDual (AlgebraicClosure ℚ) n),
      2 ≤ n ∧ 1 < v₀ ∧ v₀ < n ∧ IsCycleCoalgebra p ∧
      structCoeff p.toLinearMap 1 0 1 = 1 ∧
      (∀ i, 0 < i → i < v₀ → structCoeff p.toLinearMap 1 i 1 = 0) ∧
      structCoeff p.toLinearMap 1 v₀ 1 = 1 ∧
      structCoeff p.toLinearMap 1 v₀ 1 ≠ 0 := by
  let f : PowerSeries (AlgebraicClosure ℚ) := 1 + X ^ 2
  have hf : IsStandardParamSeries f 2 := isStandardParamSeries_one_add_X_pow (by omega)
  refine ⟨3, 2, sccCoalgHom 3 f 2, by omega, by omega, by omega,
    isCycleCoalgebra_sccCoalgHom (by omega) hf, ?_, ?_, ?_, ?_⟩
  · rw [structCoeff_sccCoalgHom_one_one (by omega) hf (by omega)]
    exact hf.coeff_zero
  · intro i hi0 hi2
    rw [structCoeff_sccCoalgHom_one_one (by omega) hf (by omega)]
    exact hf.coeff_eq_zero_of_lt hi0 hi2
  · rw [structCoeff_sccCoalgHom_one_one (by omega) hf (by omega)]
    exact hf.coeff_self
  · rw [structCoeff_sccCoalgHom_one_one (by omega) hf (by omega), hf.coeff_self]
    exact one_ne_zero

end NonVacuity

end Papers.arxiv_2107_08340

end

end
