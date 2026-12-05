module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaowei Wang, "On Some Integral Representation Of \zeta(n) Involving Nielsen's Generalized
Polylogarithms And The Related Partition Problem", arXiv:2101.03421,
https://arxiv.org/abs/2101.03421. Original paper copyright (c) 2021 Xiaowei Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2101_03421.PartitionRelation

import PaperLib.NumberTheory.Harmonic.OddHarmonic

/-!
# Two-Part Partition Formulas for $Lz(a, 2)$ (`arXiv:2101.03421`)

Formalizes Proposition 3 from Section 4 of Xiaowei Wang's preprint
*On Some Integral Representation Of $\zeta(n)$ Involving Nielsen's Generalized Polylogarithms And
The Related Partition Problem* (`arXiv:2101.03421`, lines 452–498):
- Case I ($N = 2n + 1$, $n \ge 1$):
  $$Lz(2n - 1, 2) = n \zeta(2n + 1) - \sum_{j=2}^{n} \zeta(j)\zeta(2n - j + 1);$$
- Case II ($N = 2n$, $n \ge 2$, repaired):
  $$Lz(2n - 2, 2) = -\left(n - \frac{1}{2}\right)\zeta(2n)
    + \sum_{j=2}^{n-1} \zeta(j)\zeta(2n - j) + \frac{1}{2}\zeta(n)^2;$$
- Unified formula ($a \ge 1$, repaired):
  $$Lz(a, 2) = (-1)^{a+1}\left(\frac{a + 1}{2}\zeta(a + 2)
    - \sum_{j=2}^{\lfloor(a+1)/2\rfloor} \zeta(j)\zeta(a + 2 - j)
    - \mathbf{1}_{2 \mid a}\frac{1}{2}\zeta\!\left(\frac{a}{2} + 1\right)^2\right);$$
- Exact evaluation $Lz(2, 2) = -\frac{1}{4}\zeta(4)$ and counterexamples at $n = 2$ ($a = 2$)
  witnessing the discrepancies in the unrepaired even, unified, and sign-only formulas.

## Main declarations

- `Papers.«arxiv-2101.03421».nielsenLz_two_mul_sub_one_two`
- `Papers.«arxiv-2101.03421».nielsenLz_two_mul_sub_two_two`
- `Papers.«arxiv-2101.03421».nielsenLz_two_right`
- `Papers.«arxiv-2101.03421».nielsenLz_two_two`
- `Papers.«arxiv-2101.03421».prop3_even_unrepaired_counterexample`
- `Papers.«arxiv-2101.03421».prop3_unified_unrepaired_counterexample`
- `Papers.«arxiv-2101.03421».prop3_even_sign_only_repair_counterexample`

## Source correspondence

Corresponds to Section 4, Proposition 3 (`Integral_Representation_zeta.tex`,
`arXiv:2101.03421`, lines 452–498):
- Case I (`N = 2n + 1`, lines 454 and 466–479):
  `Papers.«arxiv-2101.03421».nielsenLz_two_mul_sub_one_two`.
- Case II (`N = 2n`, lines 457 and 480–493, repaired):
  `Papers.«arxiv-2101.03421».nielsenLz_two_mul_sub_two_two`.
- Unified formula (lines 461 and 494–497, repaired):
  `Papers.«arxiv-2101.03421».nielsenLz_two_right`.
- Counterexamples to unrepaired lines 457 and 461 at $n = 2$ ($a = 2$):
  `Papers.«arxiv-2101.03421».prop3_even_unrepaired_counterexample`,
  `Papers.«arxiv-2101.03421».prop3_unified_unrepaired_counterexample`,
  `Papers.«arxiv-2101.03421».prop3_even_sign_only_repair_counterexample`.

## Formalization notes

Two statement and proof discrepancies in `arXiv:2101.03421` (Proposition 3, lines 457, 461, and
487–497) are documented and repaired:

1. **Sign discrepancy in Case II ($N = 2n$) and unified formula**: for $N = 2n$, the one-part
partition
   $X_1 = \{2n\}$ has $(-1)^{N + \|X_1\|} = (-1)^{2n + 1} = -1$ (so $c_2(X_1) = -(n - 1/2)$,
   not $+(n - 1/2)$), and each distinct two-part partition $X_{2,j} = \{j, 2n - j\}$
   ($2 \le j < n$) has $(-1)^{N + \|X_{2,j}\|} = (-1)^{2n + 2} = +1$ (so $c_2(X_{2,j}) = +1$,
   not $-1$).
2. **Missing diagonal multiplicity factor $k_1 = 2$ in Case II ($N = 2n$)**: at $j = n$, the
   partition $X_{2,n} = \{n, n\}$ has a single part of multiplicity $2$ (not two distinct parts of
   multiplicity $1$), giving $c_2(\{n, n\}) = \frac{1}{2! \cdot n^2} \cdot n^2 = +\frac{1}{2}$
   rather than $\pm 1$.
-/

public section

namespace Papers.arxiv_2101_03421

section TwoPartReduction

private lemma two_mul_choose_two (N : ℕ) : 2 * N.choose 2 = N * (N - 1) := by
  rw [Nat.choose_two_right]
  rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) by ring,
      Nat.mul_div_right _ (by decide)]
  · cases k with
    | zero => simp
    | succ k =>
      rw [show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega,
        show (2 * (k + 1) + 1) * (2 * (k + 1)) =
          2 * ((2 * (k + 1) + 1) * (k + 1)) by ring,
        Nat.mul_div_right _ (by decide)]

private def twoPartPartition {N j : ℕ} (hj1 : 2 ≤ j) (hj2 : 2 * j ≤ N) :
    Nat.Partition N where
  parts := {j, N - j}
  parts_pos := by
    intro m hm
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> omega
  parts_sum := by
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    omega

private lemma prod_partSupp_zeta_one_part {N : ℕ} (hN : N ≠ 0) :
    (∏ ab ∈ partSupp (Nat.Partition.indiscrete N), (riemannZeta (ab.1 : ℂ)).re ^ ab.2) =
      (riemannZeta (N : ℂ)).re := by
  have hparts : (Nat.Partition.indiscrete N).parts = {N} := Nat.Partition.indiscrete_parts hN
  rw [prod_partSupp_eq (Nat.Partition.indiscrete N) (fun m k ↦ (riemannZeta (m : ℂ)).re ^ k),
    hparts, Multiset.toFinset_singleton, Finset.prod_singleton, partMult_def, hparts,
    Multiset.count_singleton_self, pow_one]

private lemma prod_partSupp_zeta_two_distinct {N p q : ℕ} {X : Nat.Partition N}
    (hpq : p ≠ q) (hparts : X.parts = {p, q}) :
    (∏ ab ∈ partSupp X, (riemannZeta (ab.1 : ℂ)).re ^ ab.2) =
      (riemannZeta (p : ℂ)).re * (riemannZeta (q : ℂ)).re := by
  have hfin : X.parts.toFinset = {p, q} := by
    rw [hparts, Multiset.insert_eq_cons, Multiset.toFinset_cons, Multiset.toFinset_singleton]
  have hcnt_p : partMult X p = 1 := by
    rw [partMult_def, hparts, Multiset.insert_eq_cons, Multiset.count_cons_self,
      Multiset.count_singleton, ite_eq_right hpq]
  have hcnt_q : partMult X q = 1 := by
    rw [partMult_def, hparts, Multiset.insert_eq_cons, Multiset.count_cons_of_ne hpq.symm,
      Multiset.count_singleton_self]
  rw [prod_partSupp_eq X (fun m k ↦ (riemannZeta (m : ℂ)).re ^ k), hfin, Finset.prod_pair hpq,
    hcnt_p, hcnt_q, pow_one, pow_one]

private lemma prod_partSupp_zeta_two_equal {N m : ℕ} {X : Nat.Partition N}
    (hparts : X.parts = {m, m}) :
    (∏ ab ∈ partSupp X, (riemannZeta (ab.1 : ℂ)).re ^ ab.2) =
      (riemannZeta (m : ℂ)).re ^ 2 := by
  have hfin : X.parts.toFinset = {m} := by
    rw [hparts, Multiset.insert_eq_cons, Multiset.toFinset_cons, Multiset.toFinset_singleton,
      Finset.insert_eq_of_mem (Finset.mem_singleton_self m)]
  have hcnt : partMult X m = 2 := by
    rw [partMult_def, hparts, Multiset.insert_eq_cons, Multiset.count_cons_self,
      Multiset.count_singleton_self]
  rw [prod_partSupp_eq X (fun m k ↦ (riemannZeta (m : ℂ)).re ^ k), hfin, Finset.prod_singleton,
    hcnt]

private lemma nielsenLz_sub_two_two_eq {N : ℕ} (hN : 3 ≤ N) :
    nielsenLz (N - 2) 2 =
      (-1 : ℝ) ^ (N + 1) * (((N : ℝ) - 1) / 2) * (riemannZeta (N : ℂ)).re +
        ∑ j ∈ Finset.Icc 2 (N / 2),
          (if j = N - j then (1 / 2 : ℝ) * (riemannZeta (j : ℂ)).re ^ 2
           else (-1 : ℝ) ^ N *
             ((riemannZeta (j : ℂ)).re * (riemannZeta ((N - j : ℕ) : ℂ)).re)) := by
  have hthm7 := nielsenLz_eq_sum_partitionCoeff_le_right (a := N - 2) (b := 2)
    (by omega) (by decide)
  rw [show N - 2 + 2 = N by omega] at hthm7
  rw [hthm7]
  let S : Finset (Nat.Partition N) := (partGe 2 N).filter fun X ↦ partNorm X ≤ 2
  rw [← Finset.sum_filter_add_sum_filter_not S (fun X ↦ X.parts.card = 1)]
  have hcard1 : S.filter (fun X ↦ X.parts.card = 1) = {Nat.Partition.indiscrete N} := by
    ext X
    dsimp only [S]
    rw [Finset.mem_filter, Finset.mem_filter, mem_partGe_iff, partNorm_def, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, _⟩, h1⟩
      obtain ⟨m, hm⟩ := Multiset.card_eq_one.mp h1
      have hsum : m = N := by simpa [hm] using X.parts_sum
      subst hsum
      exact Nat.Partition.ext (hm.trans (Nat.Partition.indiscrete_parts (by omega)).symm)
    · rintro rfl
      have hparts : (Nat.Partition.indiscrete N).parts = {N} :=
        Nat.Partition.indiscrete_parts (by omega)
      refine ⟨⟨fun m hm ↦ ?_, ?_⟩, ?_⟩
      · rw [hparts, Multiset.mem_singleton] at hm; omega
      · rw [hparts, Multiset.card_singleton]; decide
      · rw [hparts, Multiset.card_singleton]
  have hone :
      (∑ X ∈ S.filter (fun X ↦ X.parts.card = 1),
          (partitionCoeff 2 X : ℝ) * ∏ ab ∈ partSupp X, (riemannZeta (ab.1 : ℂ)).re ^ ab.2) =
        (-1 : ℝ) ^ (N + 1) * (((N : ℝ) - 1) / 2) * (riemannZeta (N : ℂ)).re := by
    rw [hcard1, Finset.sum_singleton,
      partitionCoeff_one_part 2 (by omega) (by decide) (by omega),
      prod_partSupp_zeta_one_part (by omega)]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hch : (N.choose 2 : ℝ) / (N : ℝ) = ((N : ℝ) - 1) / 2 := by
      have h2 : 2 * (N.choose 2 : ℝ) = (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
        exact_mod_cast two_mul_choose_two N
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h2
      field_simp [hN0]
      linarith
    push_cast
    rw [mul_div_assoc, hch]
  have htwo :
      (∑ X ∈ S.filter (fun X ↦ ¬ X.parts.card = 1),
          (partitionCoeff 2 X : ℝ) * ∏ ab ∈ partSupp X, (riemannZeta (ab.1 : ℂ)).re ^ ab.2) =
        ∑ j ∈ Finset.Icc 2 (N / 2),
          (if j = N - j then (1 / 2 : ℝ) * (riemannZeta (j : ℂ)).re ^ 2
           else (-1 : ℝ) ^ N *
             ((riemannZeta (j : ℂ)).re * (riemannZeta ((N - j : ℕ) : ℂ)).re)) := by
    symm
    refine Finset.sum_bij
      (fun j hj ↦ twoPartPartition (Finset.mem_Icc.mp hj).1
        (by have := (Finset.mem_Icc.mp hj).2; omega))
      (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun X hX ↦ ?_) (fun j hj ↦ ?_)
    · have hjIcc := Finset.mem_Icc.mp hj
      dsimp only [S]
      rw [Finset.mem_filter, Finset.mem_filter, mem_partGe_iff, partNorm_def]
      refine ⟨⟨fun m hm ↦ ?_, ?_⟩, ?_⟩
      · dsimp only [twoPartPartition] at hm
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> omega
      · simp [twoPartPartition]
      · simp [twoPartPartition]
    · have hj₁' := Finset.mem_Icc.mp hj₁
      have hj₂' := Finset.mem_Icc.mp hj₂
      have hparts : ({j₁, N - j₁} : Multiset ℕ) = {j₂, N - j₂} :=
        congrArg Nat.Partition.parts heq
      have hmem : j₁ ∈ ({j₂, N - j₂} : Multiset ℕ) := by
        rw [← hparts]; simp [Multiset.insert_eq_cons]
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
      rcases hmem with rfl | hEq
      · rfl
      · omega
    · dsimp only [S] at hX
      rw [Finset.mem_filter, Finset.mem_filter, mem_partGe_iff, partNorm_def] at hX
      have hcard2 : X.parts.card = 2 := by
        rcases Nat.lt_trichotomy X.parts.card 1 with h0 | h1 | h2
        · have hem : X.parts = 0 := Multiset.card_eq_zero.mp (by omega)
          have hsum := X.parts_sum
          rw [hem, Multiset.sum_zero] at hsum
          omega
        · exact absurd h1 hX.2
        · have := hX.1.2; omega
      obtain ⟨p, q, hpq⟩ := Multiset.card_eq_two.mp hcard2
      have hpq_sum : p + q = N := by
        simpa [hpq, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] using
          X.parts_sum
      have hp2 : 2 ≤ p := hX.1.1 p (by rw [hpq]; simp [Multiset.insert_eq_cons])
      have hq2 : 2 ≤ q := hX.1.1 q (by rw [hpq]; simp [Multiset.insert_eq_cons])
      refine ⟨min p q, Finset.mem_Icc.mpr ⟨le_min hp2 hq2, by omega⟩, ?_⟩
      refine Nat.Partition.ext ?_
      dsimp only [twoPartPartition]
      rw [hpq]
      by_cases hle : p ≤ q
      · rw [min_eq_left hle, show N - p = q by omega]
      · rw [min_eq_right (by omega), show N - q = p by omega, Multiset.pair_comm]
    · have hjIcc := Finset.mem_Icc.mp hj
      let X := twoPartPartition (N := N) (j := j) hjIcc.1 (by omega)
      change (if j = N - j then (1 / 2 : ℝ) * (riemannZeta (j : ℂ)).re ^ 2
        else (-1 : ℝ) ^ N *
          ((riemannZeta (j : ℂ)).re * (riemannZeta ((N - j : ℕ) : ℂ)).re)) =
        (partitionCoeff 2 X : ℝ) * ∏ ab ∈ partSupp X, (riemannZeta (ab.1 : ℂ)).re ^ ab.2
      by_cases hdiag : j = N - j
      · have hparts : X.parts = {j, j} := by
          dsimp only [X, twoPartPartition]; rw [← hdiag]
        rw [ite_eq_left hdiag, partitionCoeff_two_equal_parts_two hjIcc.1 hparts,
          prod_partSupp_zeta_two_equal hparts]
        push_cast; rfl
      · rw [ite_eq_right hdiag,
          partitionCoeff_two_distinct_parts_two (p := j) (q := N - j)
            hjIcc.1 (by omega) hdiag rfl,
          prod_partSupp_zeta_two_distinct (p := j) (q := N - j) hdiag rfl]
        push_cast; rfl
  rw [hone, htwo]

end TwoPartReduction

section PropositionThree

/-- Odd two-part partition formula ($N = 2n + 1$, $n \ge 1$):
$$Lz(2n - 1, 2) = n\,\mathrm{Re}\,\zeta(2n + 1) -
  \sum_{j=2}^{n} \mathrm{Re}\,\zeta(j)\,\mathrm{Re}\,\zeta(2n - j + 1).$$ -/
theorem nielsenLz_two_mul_sub_one_two {n : ℕ} (hn : 1 ≤ n) :
    nielsenLz (2 * n - 1) 2 =
      (n : ℝ) * (riemannZeta ((2 * n + 1 : ℕ) : ℂ)).re -
        ∑ j ∈ Finset.Icc 2 n,
          (riemannZeta (j : ℂ)).re * (riemannZeta ((2 * n - j + 1 : ℕ) : ℂ)).re := by
  have h := nielsenLz_sub_two_two_eq (N := 2 * n + 1) (by omega)
  rw [show 2 * n + 1 - 2 = 2 * n - 1 by omega,
    show (2 * n + 1) / 2 = n by omega] at h
  have hpow1 : (-1 : ℝ) ^ (2 * n + 1 + 1) = 1 := by
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, pow_mul]; norm_num
  have hpow2 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
    rw [pow_succ, show (-1 : ℝ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num]; norm_num
  have hcoeff : (((2 * n + 1 : ℕ) : ℝ) - 1) / 2 = (n : ℝ) := by push_cast; ring
  rw [h, hpow1, one_mul, hcoeff, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjIcc := Finset.mem_Icc.mp hj
  rw [ite_eq_right (by omega : j ≠ 2 * n + 1 - j), hpow2,
    show 2 * n + 1 - j = 2 * n - j + 1 by omega]
  ring

/-- Even two-part partition formula ($N = 2n$, $n \ge 2$):
$$Lz(2n - 2, 2) = -\left(n - \frac{1}{2}\right)\mathrm{Re}\,\zeta(2n) +
  \sum_{j=2}^{n-1} \mathrm{Re}\,\zeta(j)\,\mathrm{Re}\,\zeta(2n - j) +
  \frac{1}{2}(\mathrm{Re}\,\zeta(n))^2.$$ -/
theorem nielsenLz_two_mul_sub_two_two {n : ℕ} (hn : 2 ≤ n) :
    nielsenLz (2 * n - 2) 2 =
      -((n : ℝ) - 1 / 2) * (riemannZeta ((2 * n : ℕ) : ℂ)).re +
        (∑ j ∈ Finset.Ico 2 n,
          (riemannZeta (j : ℂ)).re * (riemannZeta ((2 * n - j : ℕ) : ℂ)).re) +
        (1 / 2 : ℝ) * (riemannZeta (n : ℂ)).re ^ 2 := by
  have h := nielsenLz_sub_two_two_eq (N := 2 * n) (by omega)
  rw [show (2 * n) / 2 = n by omega] at h
  have hpow1 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
    rw [pow_succ, show (-1 : ℝ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num]; norm_num
  have hpow2 : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
  have hfirst : (-1 : ℝ) * ((((2 * n : ℕ) : ℝ) - 1) / 2) = -((n : ℝ) - 1 / 2) := by
    push_cast; ring
  have hsplit : Finset.Icc 2 n = insert n (Finset.Ico 2 n) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hn_not : n ∉ Finset.Ico 2 n := by simp
  rw [h, hpow1, hfirst, hsplit, Finset.sum_insert hn_not, ite_eq_left (by omega : n = 2 * n - n)]
  have hico :
      (∑ j ∈ Finset.Ico 2 n,
          (if j = 2 * n - j then (1 / 2 : ℝ) * (riemannZeta (j : ℂ)).re ^ 2
           else (-1 : ℝ) ^ (2 * n) *
             ((riemannZeta (j : ℂ)).re * (riemannZeta ((2 * n - j : ℕ) : ℂ)).re))) =
        ∑ j ∈ Finset.Ico 2 n,
          (riemannZeta (j : ℂ)).re * (riemannZeta ((2 * n - j : ℕ) : ℂ)).re := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjIco := Finset.mem_Ico.mp hj
    rw [ite_eq_right (by omega : j ≠ 2 * n - j), hpow2, one_mul]
  rw [hico]
  ring

/-- Unified two-part partition formula for $Lz(a, 2)$ ($a \ge 1$):
$$Lz(a, 2) = (-1)^{a+1}\left(\frac{a + 1}{2}\mathrm{Re}\,\zeta(a + 2) -
  \sum_{j=2}^{\lfloor(a+1)/2\rfloor} \mathrm{Re}\,\zeta(j)\,\mathrm{Re}\,\zeta(a + 2 - j) -
  \mathbf{1}_{2 \mid a}\frac{1}{2}(\mathrm{Re}\,\zeta(a / 2 + 1))^2\right).$$ -/
theorem nielsenLz_two_right {a : ℕ} (ha : 1 ≤ a) :
    nielsenLz a 2 =
      (-1 : ℝ) ^ (a + 1) *
        (((a + 1 : ℝ) / 2) * (riemannZeta ((a + 2 : ℕ) : ℂ)).re -
          (∑ j ∈ Finset.Icc 2 ((a + 1) / 2),
            (riemannZeta (j : ℂ)).re * (riemannZeta ((a + 2 - j : ℕ) : ℂ)).re) -
          if Even a then (1 / 2 : ℝ) * (riemannZeta ((a / 2 + 1 : ℕ) : ℂ)).re ^ 2 else 0) := by
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h := nielsenLz_two_mul_sub_two_two (n := k + 1) (by omega)
    rw [show 2 * (k + 1) - 2 = k + k by omega, show 2 * (k + 1) = k + k + 2 by omega] at h
    have hpow : (-1 : ℝ) ^ (k + k + 1) = -1 := by
      rw [pow_succ, show (-1 : ℝ) ^ (k + k) = 1 by rw [← two_mul, pow_mul]; norm_num]; norm_num
    have hev : Even (k + k) := ⟨k, rfl⟩
    have hdiv1 : (k + k + 1) / 2 = k := by omega
    have hdiv2 : (k + k) / 2 + 1 = k + 1 := by omega
    have hicc : Finset.Icc 2 k = Finset.Ico 2 (k + 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [h, hpow, ite_eq_left hev, hdiv1, hdiv2, hicc]
    have hsum :
        (∑ j ∈ Finset.Ico 2 (k + 1),
            (riemannZeta (j : ℂ)).re * (riemannZeta ((k + k + 2 - j : ℕ) : ℂ)).re) =
          ∑ j ∈ Finset.Ico 2 (k + 1),
            (riemannZeta (j : ℂ)).re * (riemannZeta ((2 * (k + 1) - j : ℕ) : ℂ)).re := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show k + k + 2 - j = 2 * (k + 1) - j by omega]
    rw [hsum]
    push_cast
    ring
  · have h := nielsenLz_two_mul_sub_one_two (n := k + 1) (by omega)
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega] at h
    have hpow : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; norm_num
    have hodd : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    have hdiv1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h, hpow, one_mul, ite_eq_right hodd, hdiv1, sub_zero]
    have hsum :
        (∑ j ∈ Finset.Icc 2 (k + 1),
            (riemannZeta (j : ℂ)).re * (riemannZeta ((2 * k + 1 + 2 - j : ℕ) : ℂ)).re) =
          ∑ j ∈ Finset.Icc 2 (k + 1),
            (riemannZeta (j : ℂ)).re * (riemannZeta ((2 * (k + 1) - j + 1 : ℕ) : ℂ)).re := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have := Finset.mem_Icc.mp hj
      rw [show 2 * k + 1 + 2 - j = 2 * (k + 1) - j + 1 by omega]
    rw [hsum]
    push_cast
    ring

end PropositionThree

section PropositionThreeCounterexamples

private lemma riemannZeta_four_re_pos : 0 < (riemannZeta (4 : ℂ)).re := by
  rw [Harmonic.riemannZeta_four_re]
  have hpi := Real.pi_pos
  positivity

private lemma sum_Icc_two_two_zeta :
    (∑ j ∈ Finset.Icc (2 : ℕ) 2,
      (riemannZeta (j : ℂ)).re * (riemannZeta ((2 * 2 - j : ℕ) : ℂ)).re) =
      (5 / 2 : ℝ) * (riemannZeta (4 : ℂ)).re := by
  rw [show Finset.Icc (2 : ℕ) 2 = {2} by decide, Finset.sum_singleton]
  norm_num
  rw [← sq, Harmonic.riemannZeta_two_re_sq]

/-- Exact closed-form evaluation at $(a, b) = (2, 2)$:
$Lz(2, 2) = -\frac{1}{4}\mathrm{Re}\,\zeta(4)$. -/
theorem nielsenLz_two_two :
    nielsenLz 2 2 = -(1 / 4 : ℝ) * (riemannZeta (4 : ℂ)).re := by
  have h := nielsenLz_two_mul_sub_two_two (n := 2) (by decide)
  rw [show 2 * 2 - 2 = 2 by decide, show (Finset.Ico 2 2) = ∅ by decide, Finset.sum_empty] at h
  norm_num at h
  rw [h, Harmonic.riemannZeta_two_re_sq]
  ring

/-- Counterexample at $n = 2$ showing the unsigned even formula without the diagonal factor
disagrees with $Lz(2, 2)$: that right-hand side equals $-\mathrm{Re}\,\zeta(4)$, whereas
$Lz(2, 2) = -\frac{1}{4}\mathrm{Re}\,\zeta(4)$. -/
theorem prop3_even_unrepaired_counterexample :
    nielsenLz (2 * 2 - 2) 2 ≠
      ((2 : ℝ) - 1 / 2) * (riemannZeta (4 : ℂ)).re -
        ∑ j ∈ Finset.Icc (2 : ℕ) 2,
          (riemannZeta (j : ℂ)).re * (riemannZeta ((2 * 2 - j : ℕ) : ℂ)).re := by
  have h4pos := riemannZeta_four_re_pos
  rw [show 2 * 2 - 2 = 2 by decide, nielsenLz_two_two, sum_Icc_two_two_zeta]
  intro heq
  linarith

/-- Counterexample at $a = 2$ showing the unsigned unified formula without the diagonal parity term
disagrees with $Lz(2, 2)$: that right-hand side equals $-\mathrm{Re}\,\zeta(4)$, whereas
$Lz(2, 2) = -\frac{1}{4}\mathrm{Re}\,\zeta(4)$. -/
theorem prop3_unified_unrepaired_counterexample :
    nielsenLz 2 2 ≠
      ((2 + 1 : ℝ) / 2) * (riemannZeta ((2 + 2 : ℕ) : ℂ)).re -
        ∑ j ∈ Finset.Icc (2 : ℕ) (2 / 2 + 1),
          (riemannZeta (j : ℂ)).re * (riemannZeta ((2 + 2 - j : ℕ) : ℂ)).re := by
  have h4pos := riemannZeta_four_re_pos
  rw [show (2 / 2 + 1 : ℕ) = 2 by decide,
    show (∑ j ∈ Finset.Icc (2 : ℕ) 2,
      (riemannZeta (j : ℂ)).re * (riemannZeta ((2 + 2 - j : ℕ) : ℂ)).re) =
      (5 / 2 : ℝ) * (riemannZeta (4 : ℂ)).re from sum_Icc_two_two_zeta,
    nielsenLz_two_two]
  norm_num
  intro heq
  linarith

/-- Counterexample at $n = 2$ showing that flipping the global sign of the even formula without
including the $\frac{1}{2}$ diagonal multiplicity factor still disagrees with $Lz(2, 2)$: the
sign-only formula yields $+\mathrm{Re}\,\zeta(4)$, whereas
$Lz(2, 2) = -\frac{1}{4}\mathrm{Re}\,\zeta(4)$. -/
theorem prop3_even_sign_only_repair_counterexample :
    nielsenLz (2 * 2 - 2) 2 ≠
      -((2 : ℝ) - 1 / 2) * (riemannZeta (4 : ℂ)).re +
        ∑ j ∈ Finset.Icc (2 : ℕ) 2,
          (riemannZeta (j : ℂ)).re * (riemannZeta ((2 * 2 - j : ℕ) : ℂ)).re := by
  have h4pos := riemannZeta_four_re_pos
  rw [show 2 * 2 - 2 = 2 by decide, nielsenLz_two_two, sum_Icc_two_two_zeta]
  intro heq
  linarith

end PropositionThreeCounterexamples

end Papers.arxiv_2101_03421
