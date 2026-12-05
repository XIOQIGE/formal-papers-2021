module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinny Pagano, "A $p$-adic Approach To
   Piecewise Polynomial Dynamical Systems", arXiv:2103.12251, https://arxiv.org/abs/2103.12251.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2103_12251.CycleStats
public import Papers.arxiv_2103_12251.PadicCorrespondence

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Cycle Equations and Cycle Statistics for Piecewise Polynomial Systems

Integer cycle identities derived from periodic piecewise polynomial orbits: the weighted
$(p^m - 1)\alpha_j$ cycle identity (proved both by telescoping in $\mathbb{Z}$ and via $p$-adic
geometric-series factoring in $\mathbb{Z}_p$), the summed $(p - 1) S$ cycle identity, and the
main cycle-statistics equation expressing $(p - 1) S$ in terms of branch counts, orbit sums,
and power sums. All proofs rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_12251.cycle_mul_pow_sub_one_eq_branchDiff`,
  `Papers.arxiv_2103_12251.cycle_mul_pow_sub_one_eq`,
  `Papers.arxiv_2103_12251.cycle_mul_pow_sub_one_eq_Icc`,
  `Papers.arxiv_2103_12251.cycle_mul_pow_sub_one_eq_of_coeff`,
  `Papers.arxiv_2103_12251.cycle_mul_pow_sub_one_eq_of_padic`:
  the weighted $\mathbb{Z}_p$-to-$\mathbb{Z}$ cycle identity for $\alpha_j (p^m - 1)$,
  including both elementary telescoping and $p$-adic geometric-series proofs.
- `Papers.arxiv_2103_12251.cycle_p_sub_one_mul_totalOrbitSum_eq_branchDiff`,
  `Papers.arxiv_2103_12251.cycle_p_sub_one_mul_totalOrbitSum_eq`,
  `Papers.arxiv_2103_12251.cycle_p_sub_one_mul_totalOrbitSum_eq_Icc`,
  `Papers.arxiv_2103_12251.cycle_p_sub_one_mul_totalOrbitSum_eq_of_coeff`,
  `Papers.arxiv_2103_12251.cycle_p_sub_one_mul_totalOrbitSum_eq_of_pow_sub_one`:
  the summed cycle identity for $(p - 1) S$ and its derivation by summing over cycle shifts.
- `Papers.arxiv_2103_12251.piecewisePoly_cycle_stat_eq`,
  `Papers.arxiv_2103_12251.piecewisePoly_cycle_stat_eq_Icc`,
  `Papers.arxiv_2103_12251.piecewisePoly_cycle_stat_eq_of_coeff`:
  the main cycle-statistics identity expressing $(p - 1) S$ in terms of branch counts
  $N_{p \mid x}, N_{p \nmid x}$, orbit sums $S_{p \mid x}, S_{p \nmid x}$, and higher-degree
  power sums $S_{p \mid x}^k, S_{p \nmid x}^k$.

## Source correspondence

- `arXiv:2103.12251` (`main.tex`, Theorem `` at lines 84–101):
  `cycle_mul_pow_sub_one_eq_branchDiff`, `cycle_mul_pow_sub_one_eq`,
  `cycle_mul_pow_sub_one_eq_Icc`, `cycle_mul_pow_sub_one_eq_of_coeff`, and
  `cycle_mul_pow_sub_one_eq_of_padic`.
- `arXiv:2103.12251` (`main.tex`, Theorem `` at lines 103–129):
  `cycle_p_sub_one_mul_totalOrbitSum_eq_branchDiff`,
  `cycle_p_sub_one_mul_totalOrbitSum_eq`, `cycle_p_sub_one_mul_totalOrbitSum_eq_Icc`,
  `cycle_p_sub_one_mul_totalOrbitSum_eq_of_coeff`, and
  `cycle_p_sub_one_mul_totalOrbitSum_eq_of_pow_sub_one`.
- `arXiv:2103.12251` (`main.tex`, Theorem `` at lines 49–56 and line 130):
  `piecewisePoly_cycle_stat_eq`, `piecewisePoly_cycle_stat_eq_Icc`, and
  `piecewisePoly_cycle_stat_eq_of_coeff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_12251

open Filter Polynomial Topology

section PrivateHelpers

private def branchTermDvd (P : ℤ[X]) (x : ℤ) : ℤ :=
  P.coeff 0 + (P.coeff 1 - 1) * x + ∑ k ∈ P.support.filter (2 ≤ ·), P.coeff k * x ^ k

private def branchTermNotDvd (p : ℕ) (Q : ℤ[X]) (x : ℤ) : ℤ :=
  (p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * x +
    ∑ k ∈ Q.support.filter (2 ≤ ·), (p : ℤ) * Q.coeff k * x ^ k

private lemma branchDiffTerm_eq_ite (p : ℕ) (P Q : ℤ[X]) (x : ℤ) :
    branchDiffTerm p P Q x =
      (if (p : ℤ) ∣ x then branchTermDvd P x else 0) +
        (if ¬ (p : ℤ) ∣ x then branchTermNotDvd p Q x else 0) := by
  by_cases hx : (p : ℤ) ∣ x
  · rw [branchDiffTerm_of_dvd P Q hx]
    simp [branchTermDvd, hx]
  · rw [branchDiffTerm_of_not_dvd P Q hx]
    simp [branchTermNotDvd, hx]

private lemma branchTermDvd_eq_Icc (P : ℤ[X]) (N₁ : ℕ) (hP : ∀ k, N₁ < k → P.coeff k = 0)
    (x : ℤ) :
    branchTermDvd P x =
      P.coeff 0 + (P.coeff 1 - 1) * x + ∑ k ∈ Finset.Icc 2 N₁, P.coeff k * x ^ k := by
  have hev := eval_eq_split_Icc P N₁ hP x
  have hevs := eval_eq_split_support P x
  have hsum :
      ∑ k ∈ P.support.filter (2 ≤ ·), P.coeff k * x ^ k =
        ∑ k ∈ Finset.Icc 2 N₁, P.coeff k * x ^ k :=
    add_left_cancel (hevs.symm.trans hev)
  simp [branchTermDvd, hsum]

private lemma branchTermNotDvd_eq_Icc (p : ℕ) (Q : ℤ[X]) (N₂ : ℕ)
    (hQ : ∀ k, N₂ < k → Q.coeff k = 0) (x : ℤ) :
    branchTermNotDvd p Q x =
      (p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * x +
        ∑ k ∈ Finset.Icc 2 N₂, (p : ℤ) * Q.coeff k * x ^ k := by
  have hev := eval_eq_split_Icc Q N₂ hQ x
  have hevs := eval_eq_split_support Q x
  have hsum :
      ∑ k ∈ Q.support.filter (2 ≤ ·), Q.coeff k * x ^ k =
        ∑ k ∈ Finset.Icc 2 N₂, Q.coeff k * x ^ k :=
    add_left_cancel (hevs.symm.trans hev)
  have hmul1 :
      ∑ k ∈ Q.support.filter (2 ≤ ·), (p : ℤ) * Q.coeff k * x ^ k =
        (p : ℤ) * ∑ k ∈ Q.support.filter (2 ≤ ·), Q.coeff k * x ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hmul2 :
      ∑ k ∈ Finset.Icc 2 N₂, (p : ℤ) * Q.coeff k * x ^ k =
        (p : ℤ) * ∑ k ∈ Finset.Icc 2 N₂, Q.coeff k * x ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [branchTermNotDvd, hmul1, hsum, ← hmul2]

private lemma sum_ite_branch_eq (m : ℕ) (R : ℤ → Prop) [DecidablePred R] (α : ℕ → ℤ)
    (c₀ c₁ : ℤ) (S : Finset ℕ) (c : ℕ → ℤ) :
    (∑ i ∈ Finset.range m,
      if R (α i) then c₀ + c₁ * α i + ∑ k ∈ S, c k * α i ^ k else 0) =
      c₀ * (orbitCount m R α : ℤ) + c₁ * orbitSum m R α +
        ∑ k ∈ S, c k * orbitPowSum m k R α := by
  have hsplit :
      (∑ i ∈ Finset.range m,
        if R (α i) then c₀ + c₁ * α i + ∑ k ∈ S, c k * α i ^ k else 0) =
        (∑ i ∈ Finset.range m, if R (α i) then c₀ else 0) +
          (∑ i ∈ Finset.range m, if R (α i) then c₁ * α i else 0) +
            ∑ i ∈ Finset.range m,
              if R (α i) then ∑ k ∈ S, c k * α i ^ k else 0 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit]
  have h0 : (∑ i ∈ Finset.range m, if R (α i) then c₀ else 0) =
      c₀ * (orbitCount m R α : ℤ) := by
    rw [orbitCount_def, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have h1 : (∑ i ∈ Finset.range m, if R (α i) then c₁ * α i else 0) = c₁ * orbitSum m R α := by
    rw [orbitSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have h2 :
      (∑ i ∈ Finset.range m, if R (α i) then ∑ k ∈ S, c k * α i ^ k else 0) =
        ∑ k ∈ S, c k * orbitPowSum m k R α := by
    have hite :
        (∑ i ∈ Finset.range m, if R (α i) then ∑ k ∈ S, c k * α i ^ k else 0) =
          ∑ i ∈ Finset.range m, ∑ k ∈ S, c k * (if R (α i) then α i ^ k else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [orbitPowSum_def, Finset.mul_sum]
  rw [h0, h1, h2]

private noncomputable def coeffPoly (N : ℕ) (a : ℕ → ℤ) : ℤ[X] :=
  ∑ k ∈ Finset.range (N + 1), C (a k) * X ^ k

private lemma coeff_coeffPoly_eq_zero {N : ℕ} (a : ℕ → ℤ) (k : ℕ) (hk : N < k) :
    (coeffPoly N a).coeff k = 0 := by
  simp [coeffPoly, show ¬ k < N + 1 by omega]

private lemma coeff_coeffPoly_of_le {N : ℕ} (a : ℕ → ℤ) {k : ℕ} (hk : k ≤ N) :
    (coeffPoly N a).coeff k = a k := by
  simp [coeffPoly, show k < N + 1 by omega]

private lemma sum_Icc_coeffPoly {N : ℕ} (a : ℕ → ℤ) (g : ℕ → ℤ → ℤ) :
    ∑ k ∈ Finset.Icc 2 N, g k ((coeffPoly N a).coeff k) = ∑ k ∈ Finset.Icc 2 N, g k (a k) :=
  Finset.sum_congr rfl fun k hk ↦ by rw [coeff_coeffPoly_of_le a (Finset.mem_Icc.mp hk).2]

private lemma sum_Icc_coeffPoly_mul_pow {N : ℕ} (a : ℕ → ℤ) (x : ℤ) :
    ∑ k ∈ Finset.Icc 2 N, (coeffPoly N a).coeff k * x ^ k =
      ∑ k ∈ Finset.Icc 2 N, a k * x ^ k :=
  sum_Icc_coeffPoly a (fun k c ↦ c * x ^ k)

private lemma sum_Icc_mul_coeffPoly_mul_pow (p : ℕ) {N : ℕ} (b : ℕ → ℤ) (x : ℤ) :
    ∑ k ∈ Finset.Icc 2 N, (p : ℤ) * (coeffPoly N b).coeff k * x ^ k =
      ∑ k ∈ Finset.Icc 2 N, (p : ℤ) * b k * x ^ k :=
  sum_Icc_coeffPoly b (fun k c ↦ (p : ℤ) * c * x ^ k)

end PrivateHelpers

section ZpToZ

/-- Telescoping single-sum form of the weighted integer cycle identity: for any `m`-periodic
integer orbit satisfying `IsPiecewisePolyStep p P Q`, `α j * (p ^ m - 1)` equals the
`p ^ i`-weighted sum of `branchDiffTerm p P Q (α (i + j))` over `0 ≤ i < m`. -/
theorem cycle_mul_pow_sub_one_eq_branchDiff {p m : ℕ} {P Q : ℤ[X]} {α : ℕ → ℤ}
    (hstep : ∀ i, IsPiecewisePolyStep p P Q (α i) (α (i + 1)))
    (hper : ∀ i, α (i + m) = α i) (j : ℕ) :
    α j * ((p : ℤ) ^ m - 1) =
      ∑ i ∈ Finset.range m, branchDiffTerm p P Q (α (i + j)) * (p : ℤ) ^ i := by
  have htelescope :
      ∑ i ∈ Finset.range m, branchDiffTerm p P Q (α (i + j)) * (p : ℤ) ^ i =
        ∑ i ∈ Finset.range m,
          (α (i + 1 + j) * (p : ℤ) ^ (i + 1) - α (i + j) * (p : ℤ) ^ i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hst := mul_sub_eq_branchDiffTerm (hstep (i + j))
    have hidx : i + j + 1 = i + 1 + j := by omega
    rw [hidx] at hst
    calc
      branchDiffTerm p P Q (α (i + j)) * (p : ℤ) ^ i =
          ((p : ℤ) * α (i + 1 + j) - α (i + j)) * (p : ℤ) ^ i := by rw [hst]
      _ = α (i + 1 + j) * (p : ℤ) ^ (i + 1) - α (i + j) * (p : ℤ) ^ i := by
          rw [pow_succ']
          ring
  rw [htelescope, Finset.sum_range_sub (fun i ↦ α (i + j) * (p : ℤ) ^ i) m]
  have hmper : α (m + j) = α j := by rw [add_comm, hper j]
  rw [hmper, zero_add, pow_zero, mul_one]
  ring

/-- Weighted integer cycle identity: for any `m`-periodic integer orbit satisfying
`IsPiecewisePolyStep p P Q`, `α j * (p ^ m - 1)` equals the split `p ^ i`-weighted sum over the
`p ∣ α (i + j)` and `¬ (p : ℤ) ∣ α (i + j)` branches for `0 ≤ i < m`. -/
theorem cycle_mul_pow_sub_one_eq {p m : ℕ} {P Q : ℤ[X]} {α : ℕ → ℤ}
    (hstep : ∀ i, IsPiecewisePolyStep p P Q (α i) (α (i + 1)))
    (hper : ∀ i, α (i + m) = α i) (j : ℕ) :
    α j * ((p : ℤ) ^ m - 1) =
      (∑ i ∈ Finset.range m, if (p : ℤ) ∣ α (i + j) then
        (P.coeff 0 + (P.coeff 1 - 1) * α (i + j) +
          ∑ k ∈ P.support.filter (2 ≤ ·), P.coeff k * α (i + j) ^ k) * (p : ℤ) ^ i
      else 0) +
      (∑ i ∈ Finset.range m, if ¬ (p : ℤ) ∣ α (i + j) then
        ((p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * α (i + j) +
          ∑ k ∈ Q.support.filter (2 ≤ ·), (p : ℤ) * Q.coeff k * α (i + j) ^ k) *
          (p : ℤ) ^ i
      else 0) := by
  rw [cycle_mul_pow_sub_one_eq_branchDiff hstep hper j, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [branchDiffTerm_eq_ite p P Q (α (i + j))]
  by_cases hx : (p : ℤ) ∣ α (i + j) <;> simp [branchTermDvd, branchTermNotDvd, hx]

/-- Explicit `Finset.Icc 2 N₁` / `Finset.Icc 2 N₂` form of `cycle_mul_pow_sub_one_eq`. -/
theorem cycle_mul_pow_sub_one_eq_Icc {p m N₁ N₂ : ℕ} {P Q : ℤ[X]}
    (hP : ∀ k, N₁ < k → P.coeff k = 0) (hQ : ∀ k, N₂ < k → Q.coeff k = 0)
    {α : ℕ → ℤ} (hstep : ∀ i, IsPiecewisePolyStep p P Q (α i) (α (i + 1)))
    (hper : ∀ i, α (i + m) = α i) (j : ℕ) :
    α j * ((p : ℤ) ^ m - 1) =
      (∑ i ∈ Finset.range m, if (p : ℤ) ∣ α (i + j) then
        (P.coeff 0 + (P.coeff 1 - 1) * α (i + j) +
          ∑ k ∈ Finset.Icc 2 N₁, P.coeff k * α (i + j) ^ k) * (p : ℤ) ^ i
      else 0) +
      (∑ i ∈ Finset.range m, if ¬ (p : ℤ) ∣ α (i + j) then
        ((p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * α (i + j) +
          ∑ k ∈ Finset.Icc 2 N₂, (p : ℤ) * Q.coeff k * α (i + j) ^ k) *
          (p : ℤ) ^ i
      else 0) := by
  have h := cycle_mul_pow_sub_one_eq (p := p) hstep hper j
  have hs1 :
      (∑ i ∈ Finset.range m, if (p : ℤ) ∣ α (i + j) then
        (P.coeff 0 + (P.coeff 1 - 1) * α (i + j) +
          ∑ k ∈ P.support.filter (2 ≤ ·), P.coeff k * α (i + j) ^ k) * (p : ℤ) ^ i else 0) =
      ∑ i ∈ Finset.range m, if (p : ℤ) ∣ α (i + j) then
        (P.coeff 0 + (P.coeff 1 - 1) * α (i + j) +
          ∑ k ∈ Finset.Icc 2 N₁, P.coeff k * α (i + j) ^ k) * (p : ℤ) ^ i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hx : (p : ℤ) ∣ α (i + j)
    · have hb := branchTermDvd_eq_Icc P N₁ hP (α (i + j))
      simp only [branchTermDvd] at hb
      simp [hx, hb]
    · simp [hx]
  have hs2 :
      (∑ i ∈ Finset.range m, if ¬ (p : ℤ) ∣ α (i + j) then
        ((p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * α (i + j) +
          ∑ k ∈ Q.support.filter (2 ≤ ·), (p : ℤ) * Q.coeff k * α (i + j) ^ k) *
          (p : ℤ) ^ i else 0) =
      ∑ i ∈ Finset.range m, if ¬ (p : ℤ) ∣ α (i + j) then
        ((p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * α (i + j) +
          ∑ k ∈ Finset.Icc 2 N₂, (p : ℤ) * Q.coeff k * α (i + j) ^ k) *
          (p : ℤ) ^ i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hx : (p : ℤ) ∣ α (i + j)
    · simp [hx]
    · have hb := branchTermNotDvd_eq_Icc p Q N₂ hQ (α (i + j))
      simp only [branchTermNotDvd] at hb
      simp [hx, hb]
  rw [← hs1, ← hs2]
  exact h

/-- Explicit coefficient-sequence and rational `piecewisePolyMap` form of the weighted integer
cycle identity for `1 ≤ p`, `1 ≤ N₁`, and `1 ≤ N₂`. -/
theorem cycle_mul_pow_sub_one_eq_of_coeff {p m N₁ N₂ : ℕ} (hp : 1 ≤ p)
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (a b : ℕ → ℤ) {α : ℕ → ℤ}
    (hstep : ∀ i, ((α (i + 1) : ℤ) : ℚ) =
      piecewisePolyMap p
        (∑ k ∈ Finset.range (N₁ + 1), C (a k) * X ^ k)
        (∑ k ∈ Finset.range (N₂ + 1), C (b k) * X ^ k) (α i))
    (hper : ∀ i, α (i + m) = α i) (j : ℕ) :
    α j * ((p : ℤ) ^ m - 1) =
      (∑ i ∈ Finset.range m, if (p : ℤ) ∣ α (i + j) then
        (a 0 + (a 1 - 1) * α (i + j) +
          ∑ k ∈ Finset.Icc 2 N₁, a k * α (i + j) ^ k) * (p : ℤ) ^ i
      else 0) +
      (∑ i ∈ Finset.range m, if ¬ (p : ℤ) ∣ α (i + j) then
        ((p : ℤ) * b 0 + ((p : ℤ) * b 1 - 1) * α (i + j) +
          ∑ k ∈ Finset.Icc 2 N₂, (p : ℤ) * b k * α (i + j) ^ k) * (p : ℤ) ^ i
      else 0) := by
  have hst : ∀ i, IsPiecewisePolyStep p (coeffPoly N₁ a) (coeffPoly N₂ b) (α i) (α (i + 1)) :=
    fun i ↦ (isPiecewisePolyStep_iff_cast_eq hp _ _ (α i) (α (i + 1))).mpr (hstep i)
  have hcyc := cycle_mul_pow_sub_one_eq_Icc (coeff_coeffPoly_eq_zero a)
    (coeff_coeffPoly_eq_zero b) hst hper j
  simpa only [coeff_coeffPoly_of_le a (Nat.zero_le N₁), coeff_coeffPoly_of_le a hN₁,
    coeff_coeffPoly_of_le b (Nat.zero_le N₂), coeff_coeffPoly_of_le b hN₂,
    sum_Icc_coeffPoly_mul_pow, sum_Icc_mul_coeffPoly_mul_pow] using hcyc

/-- $p$-adic proof of `cycle_mul_pow_sub_one_eq_branchDiff`: for prime `p` and `1 ≤ m`, deduces
the integer cycle identity directly from `padic_correspondence_branchDiff` via periodic
geometric-series factoring and cancellation of `1 - (p : ℤ_[p]) ^ m`. -/
theorem cycle_mul_pow_sub_one_eq_of_padic {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    {P Q : ℤ[X]} {α : ℕ → ℤ}
    (hstep : ∀ i, IsPiecewisePolyStep p P Q (α i) (α (i + 1)))
    (hper : ∀ i, α (i + m) = α i) (j : ℕ) :
    α j * ((p : ℤ) ^ m - 1) =
      ∑ i ∈ Finset.range m, branchDiffTerm p P Q (α (i + j)) * (p : ℤ) ^ i := by
  let β : ℕ → ℤ := fun i ↦ α (i + j)
  let c : ℕ → ℤ := fun i ↦ branchDiffTerm p P Q (β i)
  have hstepβ : ∀ i, IsPiecewisePolyStep p P Q (β i) (β (i + 1)) := fun i ↦ by
    simpa [β, add_assoc, add_comm 1 j] using hstep (i + j)
  have hperβ : ∀ i, β (i + m) = β i := fun i ↦ by
    dsimp only [β]
    have hidx : i + m + j = i + j + m := by omega
    rw [hidx, hper]
  have hperc : ∀ i, c (i + m) = c i := fun i ↦ by
    simp [c, hperβ i]
  have hper_mul : ∀ k i : ℕ, c (k * m + i) = c i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro i
      have hidx : (k + 1) * m + i = (k * m + i) + m := by ring
      rw [hidx, hperc, ih]
  have hcorr := padic_correspondence_branchDiff (p := p) hstepβ
  have hsumc : Summable fun i : ℕ ↦ (c i : ℤ_[p]) * (p : ℤ_[p]) ^ i :=
    summable_int_mul_pow_padicInt c
  have hnorm_pm : ‖(p : ℤ_[p]) ^ m‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) PadicInt.norm_p_lt_one (by omega)
  have hgeom : Summable fun ℓ : ℕ ↦ ((p : ℤ_[p]) ^ m) ^ ℓ :=
    summable_geometric_of_norm_lt_one hnorm_pm
  let S₀ : ℤ_[p] := ∑ i ∈ Finset.range m, (c i : ℤ_[p]) * (p : ℤ_[p]) ^ i
  have hpart : ∀ k : ℕ,
      (∑ i ∈ Finset.range (k * m), (c i : ℤ_[p]) * (p : ℤ_[p]) ^ i) =
        S₀ * ∑ ℓ ∈ Finset.range k, ((p : ℤ_[p]) ^ m) ^ ℓ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul : (k + 1) * m = k * m + m := by ring
      rw [hmul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      dsimp only [S₀]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hper_mul k i, pow_add, pow_mul]
      ring
  have htend_lhs :
      Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range (k * m), (c i : ℤ_[p]) * (p : ℤ_[p]) ^ i)
        atTop (𝓝 (∑' i : ℕ, (c i : ℤ_[p]) * (p : ℤ_[p]) ^ i)) :=
    hsumc.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop_of_monotone
      (fun a b hab ↦ Nat.mul_le_mul_right m hab) fun b ↦ ⟨b, Nat.le_mul_of_pos_right b hm⟩)
  have htend_rhs :
      Tendsto (fun k : ℕ ↦ S₀ * ∑ ℓ ∈ Finset.range k, ((p : ℤ_[p]) ^ m) ^ ℓ)
        atTop (𝓝 (S₀ * ∑' ℓ : ℕ, ((p : ℤ_[p]) ^ m) ^ ℓ)) :=
    tendsto_const_nhds.mul hgeom.hasSum.tendsto_sum_nat
  have htsum_factor :
      (∑' i : ℕ, (c i : ℤ_[p]) * (p : ℤ_[p]) ^ i) =
        S₀ * ∑' ℓ : ℕ, ((p : ℤ_[p]) ^ m) ^ ℓ :=
    tendsto_nhds_unique (htend_lhs.congr hpart) htend_rhs
  have hpadic_id :
      -((α j : ℤ) : ℤ_[p]) * (1 - (p : ℤ_[p]) ^ m) = S₀ := by
    have h0 : β 0 = α j := by simp [β]
    calc
      -((α j : ℤ) : ℤ_[p]) * (1 - (p : ℤ_[p]) ^ m) =
          (∑' i : ℕ, (c i : ℤ_[p]) * (p : ℤ_[p]) ^ i) * (1 - (p : ℤ_[p]) ^ m) := by
        rw [← h0, hcorr]
      _ = (S₀ * ∑' ℓ : ℕ, ((p : ℤ_[p]) ^ m) ^ ℓ) * (1 - (p : ℤ_[p]) ^ m) := by
        rw [htsum_factor]
      _ = S₀ * ((∑' ℓ : ℕ, ((p : ℤ_[p]) ^ m) ^ ℓ) * (1 - (p : ℤ_[p]) ^ m)) := by
        ring
      _ = S₀ := by
        rw [geom_series_mul_neg _ hnorm_pm, mul_one]
  refine Int.cast_injective (α := ℤ_[p]) ?_
  calc
    ((α j * ((p : ℤ) ^ m - 1) : ℤ) : ℤ_[p]) =
        -((α j : ℤ) : ℤ_[p]) * (1 - (p : ℤ_[p]) ^ m) := by
      push_cast
      ring
    _ = S₀ := hpadic_id
    _ = ((∑ i ∈ Finset.range m, branchDiffTerm p P Q (α (i + j)) * (p : ℤ) ^ i : ℤ) : ℤ_[p]) := by
      simp [S₀, c, β]

end ZpToZ

section MainTheorem

/-- Single-sum form of the summed cycle identity: `(p - 1) * totalOrbitSum m α` equals the sum of
`branchDiffTerm p P Q (α i)` over `0 ≤ i < m`. -/
theorem cycle_p_sub_one_mul_totalOrbitSum_eq_branchDiff {p m : ℕ} {P Q : ℤ[X]} {α : ℕ → ℤ}
    (hstep : ∀ i, IsPiecewisePolyStep p P Q (α i) (α (i + 1)))
    (hper : ∀ i, α (i + m) = α i) :
    (p - 1 : ℤ) * totalOrbitSum m α = ∑ i ∈ Finset.range m, branchDiffTerm p P Q (α i) := by
  have hsum_succ : ∑ i ∈ Finset.range m, α (i + 1) = totalOrbitSum m α := by
    simpa [totalOrbitSum_def] using sum_range_shift m α hper 1
  calc
    (p - 1 : ℤ) * totalOrbitSum m α =
        (p : ℤ) * ∑ i ∈ Finset.range m, α (i + 1) - ∑ i ∈ Finset.range m, α i := by
      rw [hsum_succ, totalOrbitSum_def]
      ring
    _ = ∑ i ∈ Finset.range m, ((p : ℤ) * α (i + 1) - α i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ = ∑ i ∈ Finset.range m, branchDiffTerm p P Q (α i) := by
      refine Finset.sum_congr rfl fun i _ ↦ mul_sub_eq_branchDiffTerm (hstep i)

/-- Summed cycle identity: `(p - 1) * totalOrbitSum m α` splits into the `p ∣ α i` and
`¬ (p : ℤ) ∣ α i` branch sums over `0 ≤ i < m`. -/
theorem cycle_p_sub_one_mul_totalOrbitSum_eq {p m : ℕ} {P Q : ℤ[X]} {α : ℕ → ℤ}
    (hstep : ∀ i, IsPiecewisePolyStep p P Q (α i) (α (i + 1)))
    (hper : ∀ i, α (i + m) = α i) :
    (p - 1 : ℤ) * totalOrbitSum m α =
      (∑ i ∈ Finset.range m, if (p : ℤ) ∣ α i then
        P.coeff 0 + (P.coeff 1 - 1) * α i +
          ∑ k ∈ P.support.filter (2 ≤ ·), P.coeff k * α i ^ k
      else 0) +
      (∑ i ∈ Finset.range m, if ¬ (p : ℤ) ∣ α i then
        (p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * α i +
          ∑ k ∈ Q.support.filter (2 ≤ ·), (p : ℤ) * Q.coeff k * α i ^ k
      else 0) := by
  rw [cycle_p_sub_one_mul_totalOrbitSum_eq_branchDiff hstep hper, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [branchDiffTerm_eq_ite p P Q (α i)]
  rfl

/-- Explicit `Finset.Icc 2 N₁` / `Finset.Icc 2 N₂` form of
`cycle_p_sub_one_mul_totalOrbitSum_eq`. -/
theorem cycle_p_sub_one_mul_totalOrbitSum_eq_Icc {p m N₁ N₂ : ℕ} {P Q : ℤ[X]}
    (hP : ∀ k, N₁ < k → P.coeff k = 0) (hQ : ∀ k, N₂ < k → Q.coeff k = 0)
    {α : ℕ → ℤ} (hstep : ∀ i, IsPiecewisePolyStep p P Q (α i) (α (i + 1)))
    (hper : ∀ i, α (i + m) = α i) :
    (p - 1 : ℤ) * totalOrbitSum m α =
      (∑ i ∈ Finset.range m, if (p : ℤ) ∣ α i then
        P.coeff 0 + (P.coeff 1 - 1) * α i +
          ∑ k ∈ Finset.Icc 2 N₁, P.coeff k * α i ^ k
      else 0) +
      (∑ i ∈ Finset.range m, if ¬ (p : ℤ) ∣ α i then
        (p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * α i +
          ∑ k ∈ Finset.Icc 2 N₂, (p : ℤ) * Q.coeff k * α i ^ k
      else 0) := by
  have h := cycle_p_sub_one_mul_totalOrbitSum_eq (p := p) hstep hper
  have hs1 :
      (∑ i ∈ Finset.range m, if (p : ℤ) ∣ α i then
        P.coeff 0 + (P.coeff 1 - 1) * α i +
          ∑ k ∈ P.support.filter (2 ≤ ·), P.coeff k * α i ^ k else 0) =
      ∑ i ∈ Finset.range m, if (p : ℤ) ∣ α i then
        P.coeff 0 + (P.coeff 1 - 1) * α i +
          ∑ k ∈ Finset.Icc 2 N₁, P.coeff k * α i ^ k else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hx : (p : ℤ) ∣ α i
    · have hb := branchTermDvd_eq_Icc P N₁ hP (α i)
      simp only [branchTermDvd] at hb
      simp [hx, hb]
    · simp [hx]
  have hs2 :
      (∑ i ∈ Finset.range m, if ¬ (p : ℤ) ∣ α i then
        (p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * α i +
          ∑ k ∈ Q.support.filter (2 ≤ ·), (p : ℤ) * Q.coeff k * α i ^ k else 0) =
      ∑ i ∈ Finset.range m, if ¬ (p : ℤ) ∣ α i then
        (p : ℤ) * Q.coeff 0 + ((p : ℤ) * Q.coeff 1 - 1) * α i +
          ∑ k ∈ Finset.Icc 2 N₂, (p : ℤ) * Q.coeff k * α i ^ k else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hx : (p : ℤ) ∣ α i
    · simp [hx]
    · have hb := branchTermNotDvd_eq_Icc p Q N₂ hQ (α i)
      simp only [branchTermNotDvd] at hb
      simp [hx, hb]
  rw [← hs1, ← hs2]
  exact h

/-- Explicit coefficient-sequence and rational `piecewisePolyMap` form of the summed cycle
identity for `1 ≤ p`, `1 ≤ N₁`, and `1 ≤ N₂`. -/
theorem cycle_p_sub_one_mul_totalOrbitSum_eq_of_coeff {p m N₁ N₂ : ℕ} (hp : 1 ≤ p)
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (a b : ℕ → ℤ) {α : ℕ → ℤ}
    (hstep : ∀ i, ((α (i + 1) : ℤ) : ℚ) =
      piecewisePolyMap p
        (∑ k ∈ Finset.range (N₁ + 1), C (a k) * X ^ k)
        (∑ k ∈ Finset.range (N₂ + 1), C (b k) * X ^ k) (α i))
    (hper : ∀ i, α (i + m) = α i) :
    (p - 1 : ℤ) * totalOrbitSum m α =
      (∑ i ∈ Finset.range m, if (p : ℤ) ∣ α i then
        a 0 + (a 1 - 1) * α i + ∑ k ∈ Finset.Icc 2 N₁, a k * α i ^ k
      else 0) +
      (∑ i ∈ Finset.range m, if ¬ (p : ℤ) ∣ α i then
        (p : ℤ) * b 0 + ((p : ℤ) * b 1 - 1) * α i +
          ∑ k ∈ Finset.Icc 2 N₂, (p : ℤ) * b k * α i ^ k
      else 0) := by
  have hst : ∀ i, IsPiecewisePolyStep p (coeffPoly N₁ a) (coeffPoly N₂ b) (α i) (α (i + 1)) :=
    fun i ↦ (isPiecewisePolyStep_iff_cast_eq hp _ _ (α i) (α (i + 1))).mpr (hstep i)
  have hcyc := cycle_p_sub_one_mul_totalOrbitSum_eq_Icc (coeff_coeffPoly_eq_zero a)
    (coeff_coeffPoly_eq_zero b) hst hper
  simpa only [coeff_coeffPoly_of_le a (Nat.zero_le N₁), coeff_coeffPoly_of_le a hN₁,
    coeff_coeffPoly_of_le b (Nat.zero_le N₂), coeff_coeffPoly_of_le b hN₂,
    sum_Icc_coeffPoly_mul_pow, sum_Icc_mul_coeffPoly_mul_pow] using hcyc

/-- Derivation of `cycle_p_sub_one_mul_totalOrbitSum_eq_branchDiff` from
`cycle_mul_pow_sub_one_eq_branchDiff` for `1 ≤ m` by summing over `j ∈ Finset.range m` and
cancelling the positive geometric factor `∑ i ∈ Finset.range m, (p : ℤ) ^ i`. -/
theorem cycle_p_sub_one_mul_totalOrbitSum_eq_of_pow_sub_one {p m : ℕ} (hm : 1 ≤ m)
    {P Q : ℤ[X]} {α : ℕ → ℤ}
    (hstep : ∀ i, IsPiecewisePolyStep p P Q (α i) (α (i + 1)))
    (hper : ∀ i, α (i + m) = α i) :
    (p - 1 : ℤ) * totalOrbitSum m α = ∑ i ∈ Finset.range m, branchDiffTerm p P Q (α i) := by
  let G : ℤ := ∑ i ∈ Finset.range m, (p : ℤ) ^ i
  have hG_pos : 0 < G := by
    have hmem : 0 ∈ Finset.range m := Finset.mem_range.mpr hm
    have hnonneg : ∀ i ∈ Finset.range m, (0 : ℤ) ≤ (p : ℤ) ^ i :=
      fun i _ ↦ pow_nonneg (Nat.cast_nonneg p) i
    have hle := Finset.single_le_sum hnonneg hmem
    rw [pow_zero] at hle
    exact Int.lt_of_lt_of_le Int.zero_lt_one hle
  have hsum_j :
      (∑ j ∈ Finset.range m, α j * ((p : ℤ) ^ m - 1)) =
        ∑ j ∈ Finset.range m,
          ∑ i ∈ Finset.range m, branchDiffTerm p P Q (α (i + j)) * (p : ℤ) ^ i :=
    Finset.sum_congr rfl fun j _ ↦ cycle_mul_pow_sub_one_eq_branchDiff hstep hper j
  have hgeom : (p : ℤ) ^ m - 1 = (p - 1 : ℤ) * G := by
    simpa [G, mul_comm] using (geom_sum_mul (p : ℤ) m).symm
  have hL : (∑ j ∈ Finset.range m, α j * ((p : ℤ) ^ m - 1)) =
      G * ((p - 1 : ℤ) * totalOrbitSum m α) := by
    rw [← Finset.sum_mul, hgeom, totalOrbitSum_def]
    ring
  have hR :
      (∑ j ∈ Finset.range m,
        ∑ i ∈ Finset.range m, branchDiffTerm p P Q (α (i + j)) * (p : ℤ) ^ i) =
        G * ∑ i ∈ Finset.range m, branchDiffTerm p P Q (α i) := by
    rw [Finset.sum_comm]
    calc
      (∑ i ∈ Finset.range m,
        ∑ j ∈ Finset.range m, branchDiffTerm p P Q (α (i + j)) * (p : ℤ) ^ i) =
          ∑ i ∈ Finset.range m,
            (∑ j ∈ Finset.range m, branchDiffTerm p P Q (α (j + i))) * (p : ℤ) ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [add_comm i j]
      _ = ∑ i ∈ Finset.range m, (∑ j ∈ Finset.range m, branchDiffTerm p P Q (α j)) *
            (p : ℤ) ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sum_range_shift m (fun t ↦ branchDiffTerm p P Q (α t)) (fun t ↦ by rw [hper t]) i]
      _ = G * ∑ j ∈ Finset.range m, branchDiffTerm p P Q (α j) := by
        rw [← Finset.mul_sum, mul_comm]
  exact mul_left_cancel₀ hG_pos.ne' (hL.symm.trans (hsum_j.trans hR))

/-- Main piecewise polynomial cycle-statistics identity: relates `(p - 1) * totalOrbitSum m α` to
branch counts `orbitCount`, branch orbit sums `orbitSum`, and higher-degree branch power sums
`orbitPowSum` over the degree-`≥ 2` polynomial supports. -/
theorem piecewisePoly_cycle_stat_eq {p m : ℕ} {P Q : ℤ[X]} {α : ℕ → ℤ}
    (hstep : ∀ i, IsPiecewisePolyStep p P Q (α i) (α (i + 1)))
    (hper : ∀ i, α (i + m) = α i) :
    (p - 1 : ℤ) * totalOrbitSum m α =
      P.coeff 0 * (orbitCount m (fun x ↦ (p : ℤ) ∣ x) α : ℤ) +
        (P.coeff 1 - 1) * orbitSum m (fun x ↦ (p : ℤ) ∣ x) α +
        (∑ k ∈ P.support.filter (2 ≤ ·),
          P.coeff k * orbitPowSum m k (fun x ↦ (p : ℤ) ∣ x) α) +
        (p : ℤ) * Q.coeff 0 * (orbitCount m (fun x ↦ ¬ (p : ℤ) ∣ x) α : ℤ) +
        ((p : ℤ) * Q.coeff 1 - 1) * orbitSum m (fun x ↦ ¬ (p : ℤ) ∣ x) α +
        ∑ k ∈ Q.support.filter (2 ≤ ·),
          (p : ℤ) * Q.coeff k * orbitPowSum m k (fun x ↦ ¬ (p : ℤ) ∣ x) α := by
  rw [cycle_p_sub_one_mul_totalOrbitSum_eq hstep hper,
    sum_ite_branch_eq m (fun x ↦ (p : ℤ) ∣ x) α (P.coeff 0) (P.coeff 1 - 1)
      (P.support.filter (2 ≤ ·)) P.coeff,
    sum_ite_branch_eq m (fun x ↦ ¬ (p : ℤ) ∣ x) α ((p : ℤ) * Q.coeff 0)
      ((p : ℤ) * Q.coeff 1 - 1) (Q.support.filter (2 ≤ ·)) (fun k ↦ (p : ℤ) * Q.coeff k)]
  ring

/-- Explicit `Finset.Icc 2 N₁` / `Finset.Icc 2 N₂` form of `piecewisePoly_cycle_stat_eq`. -/
theorem piecewisePoly_cycle_stat_eq_Icc {p m N₁ N₂ : ℕ} {P Q : ℤ[X]}
    (hP : ∀ k, N₁ < k → P.coeff k = 0) (hQ : ∀ k, N₂ < k → Q.coeff k = 0)
    {α : ℕ → ℤ} (hstep : ∀ i, IsPiecewisePolyStep p P Q (α i) (α (i + 1)))
    (hper : ∀ i, α (i + m) = α i) :
    (p - 1 : ℤ) * totalOrbitSum m α =
      P.coeff 0 * (orbitCount m (fun x ↦ (p : ℤ) ∣ x) α : ℤ) +
        (P.coeff 1 - 1) * orbitSum m (fun x ↦ (p : ℤ) ∣ x) α +
        (∑ k ∈ Finset.Icc 2 N₁,
          P.coeff k * orbitPowSum m k (fun x ↦ (p : ℤ) ∣ x) α) +
        (p : ℤ) * Q.coeff 0 * (orbitCount m (fun x ↦ ¬ (p : ℤ) ∣ x) α : ℤ) +
        ((p : ℤ) * Q.coeff 1 - 1) * orbitSum m (fun x ↦ ¬ (p : ℤ) ∣ x) α +
        ∑ k ∈ Finset.Icc 2 N₂,
          (p : ℤ) * Q.coeff k * orbitPowSum m k (fun x ↦ ¬ (p : ℤ) ∣ x) α := by
  rw [cycle_p_sub_one_mul_totalOrbitSum_eq_Icc hP hQ hstep hper,
    sum_ite_branch_eq m (fun x ↦ (p : ℤ) ∣ x) α (P.coeff 0) (P.coeff 1 - 1)
      (Finset.Icc 2 N₁) P.coeff,
    sum_ite_branch_eq m (fun x ↦ ¬ (p : ℤ) ∣ x) α ((p : ℤ) * Q.coeff 0)
      ((p : ℤ) * Q.coeff 1 - 1) (Finset.Icc 2 N₂) (fun k ↦ (p : ℤ) * Q.coeff k)]
  ring

/-- Explicit coefficient-sequence and rational `piecewisePolyMap` form of the main
cycle-statistics identity for `1 ≤ p`, `1 ≤ N₁`, and `1 ≤ N₂`. -/
theorem piecewisePoly_cycle_stat_eq_of_coeff {p m N₁ N₂ : ℕ} (hp : 1 ≤ p)
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (a b : ℕ → ℤ) {α : ℕ → ℤ}
    (hstep : ∀ i, ((α (i + 1) : ℤ) : ℚ) =
      piecewisePolyMap p
        (∑ k ∈ Finset.range (N₁ + 1), C (a k) * X ^ k)
        (∑ k ∈ Finset.range (N₂ + 1), C (b k) * X ^ k) (α i))
    (hper : ∀ i, α (i + m) = α i) :
    (p - 1 : ℤ) * totalOrbitSum m α =
      a 0 * (orbitCount m (fun x ↦ (p : ℤ) ∣ x) α : ℤ) +
        (a 1 - 1) * orbitSum m (fun x ↦ (p : ℤ) ∣ x) α +
        (∑ k ∈ Finset.Icc 2 N₁, a k * orbitPowSum m k (fun x ↦ (p : ℤ) ∣ x) α) +
        (p : ℤ) * b 0 * (orbitCount m (fun x ↦ ¬ (p : ℤ) ∣ x) α : ℤ) +
        ((p : ℤ) * b 1 - 1) * orbitSum m (fun x ↦ ¬ (p : ℤ) ∣ x) α +
        ∑ k ∈ Finset.Icc 2 N₂, (p : ℤ) * b k * orbitPowSum m k (fun x ↦ ¬ (p : ℤ) ∣ x) α := by
  have hst : ∀ i, IsPiecewisePolyStep p (coeffPoly N₁ a) (coeffPoly N₂ b) (α i) (α (i + 1)) :=
    fun i ↦ (isPiecewisePolyStep_iff_cast_eq hp _ _ (α i) (α (i + 1))).mpr (hstep i)
  have hmain := piecewisePoly_cycle_stat_eq_Icc (coeff_coeffPoly_eq_zero a)
    (coeff_coeffPoly_eq_zero b) hst hper
  simpa only [coeff_coeffPoly_of_le a (Nat.zero_le N₁), coeff_coeffPoly_of_le a hN₁,
    coeff_coeffPoly_of_le b (Nat.zero_le N₂), coeff_coeffPoly_of_le b hN₂,
    sum_Icc_coeffPoly a (fun k c ↦ c * orbitPowSum m k (fun x ↦ (p : ℤ) ∣ x) α),
    sum_Icc_coeffPoly b (fun k c ↦ (p : ℤ) * c * orbitPowSum m k (fun x ↦ ¬ (p : ℤ) ∣ x) α)]
    using hmain

end MainTheorem

end Papers.arxiv_2103_12251
