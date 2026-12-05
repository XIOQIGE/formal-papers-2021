module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roudy El Haddad, "Multiple Sums and
   Partition Identities", arXiv:2102.00821, https://arxiv.org/abs/2102.00821, DOI:
   https://doi.org/10.7546/nntdm.2022.28.2.200-233. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct
import PaperLib.NumberTheory.MultipleZeta.FiniteBernoulli
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Papers.arxiv_2102_00821.Defs
import Papers.arxiv_2102_00821.EvenZetaBlocks
import Papers.arxiv_2102_00821.MultipleZetaLimits
import Papers.arxiv_2102_00821.Partitions
import Papers.arxiv_2102_00821.Reduction

/-!
# Even-Weight Multiple Zeta Evaluations and MZV Product Identities

This module formalizes the multiple harmonic series results from Section 5.2 (`Theorem 5.2`,
`Corollary 5.2`, the even Riemann zeta value table, `Theorem 5.3`, the `m = 4` example,
`Theorem 5.4`, `Conjecture 5.1`, `Conjecture 5.2`, and their `m = 3` examples) of Roudy El Haddad,
*Multiple Sums and Partition Identities* (`arXiv:2102.00821v1`), all proved unconditionally under
standard Lean axioms.

## Main declarations

- **General even-weight reduction (`Theorem 5.2`, `Corollary 5.2`)**:
  `multipleZeta_replicate_two_mul_eq_sum_partitions`,
  `multipleZeta_replicate_two_mul_eq_sum_bernoulli`, `corollary_5_2_zeta`,
  `corollary_5_2_bernoulli`.
- **Even zeta table**: `riemannZeta_two_re`, `riemannZeta_four_re`, `riemannZeta_six_re`,
  `riemannZeta_eight_re`, `riemannZeta_ten_re`, `riemannZeta_twelve_re`,
  `riemannZeta_fourteen_re`, `riemannZeta_sixteen_re`, `riemannZeta_eighteen_re`.
- **Blocks of twos (`Theorem 5.3`, `Example m = 4`, `Theorem 5.4`)**: `theorem_5_3_zeta`,
  `theorem_5_3_missing_sign_counterexample`, `theorem_5_3_bernoulli`, `example_5_3_four`,
  `tendsto_multipleZeta_replicate_atTop`.
- **Blocks of fours and sixes (`Conjecture 5.1`, `Conjecture 5.2`, and `m = 3` examples)**:
  `conjecture_5_1_zeta`, `conjecture_5_1_missing_sign_counterexample`, `conjecture_5_1_bernoulli`,
  `conjecture_5_1_example_three`, `conjecture_5_1_example_three_finite_n_counterexample`,
  `conjecture_5_2_zeta`, `conjecture_5_2_missing_sign_counterexample`, `conjecture_5_2_bernoulli`,
  `conjecture_5_2_example_three`, `conjecture_5_2_example_three_finite_n_counterexample`.

## Source correspondence

Source file: `Multiple_Sums_Arxiv.tex` (`arXiv:2102.00821v1`),
Section 5.2 (`lines 1296–1505`):

- `` (`lines 1302–1333`):
  `multipleZeta_replicate_two_mul_eq_sum_partitions`,
  `multipleZeta_replicate_two_mul_eq_sum_bernoulli`.
- `` (`lines 1335–1353`): `corollary_5_2_zeta`,
  `corollary_5_2_bernoulli`.
- Zeta table (`lines 1355–1366`): `riemannZeta_*_re`.
- `` (`lines 1369–1394`) and `Example m = 4` (`lines 1395–1407`):
  `theorem_5_3_zeta`, `theorem_5_3_missing_sign_counterexample`, `theorem_5_3_bernoulli`,
  `example_5_3_four`.
- `` (`lines 1410–1433`): `tendsto_multipleZeta_replicate_atTop`.
- `` (`lines 1435–1458`) and `Example m = 3` (`lines 1459–1470`):
  `conjecture_5_1_zeta`, `conjecture_5_1_missing_sign_counterexample`,
  `conjecture_5_1_bernoulli`, `conjecture_5_1_example_three`,
  `conjecture_5_1_example_three_finite_n_counterexample`.
- `` (`lines 1472–1493`) and `Example m = 3` (`lines 1494–1505`):
  `conjecture_5_2_zeta`, `conjecture_5_2_missing_sign_counterexample`,
  `conjecture_5_2_bernoulli`, `conjecture_5_2_example_three`,
  `conjecture_5_2_example_three_finite_n_counterexample`.

## Formalization Notes

1. **Omitted `(-1)^m` factor in `Theorem 5.3` (`line 1373`), `Conjecture 5.1` (`line 1439`), and
   `Conjecture 5.2` (`line 1476`)**: the middle partition-sum expressions omit the leading sign
   `(-1)^m` from the general even-weight reduction, causing a sign mismatch for odd `m` (refuted
   at `m = 1`, while the proofs apply the general reduction and the `m = 3` examples include
   `(-1)^3`). We prove the repaired statements with `(-1)^m` and record the `m = 1`
   counterexamples.
2. **Upper-limit typo in the `m = 3` examples (`lines 1463–1465` and `lines 1498–1500`)**: the
   displayed series sums write finite upper bound `n` instead of `\infty` (refuted at `n = 1`);
   the repaired statements evaluate the infinite series $\zeta(4), \zeta(8), \zeta(12)$ and
   $\zeta(6), \zeta(12), \zeta(18)$.
-/

public section

namespace Papers.arxiv_2102_00821

open Filter Finset MultipleZeta
open scoped Nat Topology

/-! ### General even-weight partition and Bernoulli reductions -/

/-- Zeta partition reduction for constant even-weight MZV blocks: for all `m : ℕ` and `1 ≤ p`,
$\zeta(\{2p\}^m) = (-1)^m \sum_{q \vdash m} \prod_{i=1}^m
\frac{(-1)^{c_i(q)}}{c_i(q)!\, i^{c_i(q)}} \zeta(2ip)^{c_i(q)}$. -/
theorem multipleZeta_replicate_two_mul_eq_sum_partitions (m : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    MultipleZeta.multipleZeta (List.replicate m (2 * p)) =
      (-1 : ℝ) ^ m * ∑ q : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          ((-1 : ℝ) ^ q.parts.count i /
            (((q.parts.count i)! : ℝ) * (i : ℝ) ^ q.parts.count i)) *
            (riemannZeta ((2 * i * p : ℕ) : ℂ)).re ^ q.parts.count i := by
  have hlim1 := tendsto_intervalMultipleHarmonicSum_replicate m (by omega : 2 ≤ 2 * p)
  have hlim1' : Tendsto
      (fun n : ℕ ↦ symmMultipleSum m 1 n (fun N ↦ (1 : ℝ) / (N : ℝ) ^ (2 * p)))
      atTop (𝓝 (MultipleZeta.multipleZeta (List.replicate m (2 * p)))) :=
    hlim1.congr fun n ↦ intervalMultipleHarmonicSum_replicate_eq_symmMultipleSum n m (2 * p)
  have hlim2 : Tendsto
      (fun n : ℕ ↦ symmMultipleSum m 1 n (fun N ↦ (1 : ℝ) / (N : ℝ) ^ (2 * p)))
      atTop
      (𝓝 ((-1 : ℝ) ^ m * ∑ q : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          ((-1 : ℝ) ^ q.parts.count i /
            (((q.parts.count i)! : ℝ) * (i : ℝ) ^ q.parts.count i)) *
            (riemannZeta ((2 * i * p : ℕ) : ℂ)).re ^ q.parts.count i)) := by
    simp_rw [symmMultipleSum_one_eq_sum_partitions]
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun q _ ↦
      tendsto_finsetProd _ fun i hi ↦ ?_)
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hk2 : 2 ≤ 2 * i * p := by
      have : 1 ≤ i * p := Nat.mul_pos hi1 hp
      rw [mul_assoc]; omega
    have hpow_lim := (tendsto_sum_Icc_one_div_pow hk2).pow (q.parts.count i)
    have hpow_lim' : Tendsto (fun n : ℕ ↦
        (∑ N ∈ Finset.Icc 1 n, ((1 : ℝ) / (N : ℝ) ^ (2 * p)) ^ i) ^ q.parts.count i)
        atTop (𝓝 ((riemannZeta ((2 * i * p : ℕ) : ℂ)).re ^ q.parts.count i)) := by
      refine hpow_lim.congr fun n ↦
        congrArg (· ^ q.parts.count i) (Finset.sum_congr rfl fun N _ ↦ ?_)
      rw [one_div_pow, ← pow_mul, show 2 * p * i = 2 * i * p by ring]
    refine ((tendsto_const_nhds (x := (-1 : ℝ) ^ q.parts.count i /
      (((q.parts.count i)! : ℝ) * (i : ℝ) ^ q.parts.count i))).mul hpow_lim').congr fun n ↦ ?_
    rw [div_pow]; ring
  exact tendsto_nhds_unique hlim1' hlim2

/-- Bernoulli partition reduction for constant even-weight MZV blocks: for all `m : ℕ` and
`1 ≤ p`,
$\zeta(\{2p\}^m) = (-1)^{(p+1)m} (2\pi)^{2pm} \sum_{q \vdash m} \prod_{i=1}^m
\frac{1}{c_i(q)!} \left(\frac{B_{2ip}}{2i (2ip)!}\right)^{c_i(q)}$. -/
theorem multipleZeta_replicate_two_mul_eq_sum_bernoulli (m : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    MultipleZeta.multipleZeta (List.replicate m (2 * p)) =
      (-1 : ℝ) ^ ((p + 1) * m) * (2 * Real.pi) ^ (2 * p * m) *
        ∑ q : m.Partition,
          ∏ i ∈ Finset.Icc 1 m,
            (1 / ((q.parts.count i)! : ℝ)) *
              ((bernoulli (2 * i * p) : ℝ) / ((2 * i : ℝ) * ((2 * i * p)! : ℝ))) ^
                q.parts.count i := by
  rw [multipleZeta_replicate_two_mul_eq_sum_partitions m hp]
  have hsum : ∀ q : m.Partition,
      (∏ i ∈ Finset.Icc 1 m,
        ((-1 : ℝ) ^ q.parts.count i /
          (((q.parts.count i)! : ℝ) * (i : ℝ) ^ q.parts.count i)) *
          (riemannZeta ((2 * i * p : ℕ) : ℂ)).re ^ q.parts.count i) =
        (-1 : ℝ) ^ (p * m) * (2 * Real.pi) ^ (2 * p * m) *
          ∏ i ∈ Finset.Icc 1 m,
            (1 / ((q.parts.count i)! : ℝ)) *
              ((bernoulli (2 * i * p) : ℝ) / ((2 * i : ℝ) * ((2 * i * p)! : ℝ))) ^
                q.parts.count i := by
    intro q
    have hterm : ∀ i ∈ Finset.Icc 1 m,
        ((-1 : ℝ) ^ q.parts.count i /
          (((q.parts.count i)! : ℝ) * (i : ℝ) ^ q.parts.count i)) *
          (riemannZeta ((2 * i * p : ℕ) : ℂ)).re ^ q.parts.count i =
          ((-1 : ℝ) ^ (p * (i * q.parts.count i)) *
            (2 * Real.pi) ^ (2 * p * (i * q.parts.count i))) *
            ((1 / ((q.parts.count i)! : ℝ)) *
              ((bernoulli (2 * i * p) : ℝ) / ((2 * i : ℝ) * ((2 * i * p)! : ℝ))) ^
                q.parts.count i) := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hip : i * p ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      have hzeta : (riemannZeta ((2 * i * p : ℕ) : ℂ)).re =
          (-1 : ℝ) ^ (i * p + 1) * (2 : ℝ) ^ (2 * (i * p) - 1) * Real.pi ^ (2 * (i * p)) *
            (bernoulli (2 * (i * p)) : ℝ) / ((2 * (i * p)).factorial : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
          Harmonic.riemannZeta_two_mul_nat_re hip
      have h2pow : (2 : ℝ) ^ (2 * (i * p) - 1) * (2 : ℝ) = (2 : ℝ) ^ (2 * (i * p)) := by
        have hpos : 1 ≤ 2 * (i * p) := by have := Nat.pos_of_ne_zero hip; omega
        rw [← pow_succ, Nat.sub_add_cancel hpos]
      have hzeta' : (riemannZeta ((2 * i * p : ℕ) : ℂ)).re =
          (-1 : ℝ) ^ (i * p + 1) * (2 * Real.pi) ^ (2 * i * p) *
            ((bernoulli (2 * i * p) : ℝ) / (2 * ((2 * i * p)! : ℝ))) := by
        rw [hzeta, show 2 * (i * p) = 2 * i * p by ring, mul_pow]
        have h2pow' : (2 : ℝ) ^ (2 * i * p - 1) = (2 : ℝ) ^ (2 * i * p) / 2 :=
          eq_div_of_mul_eq (by norm_num) (by simpa [mul_assoc] using h2pow)
        rw [h2pow']
        ring
      rw [hzeta']
      have hsign :
          (-1 : ℝ) ^ q.parts.count i * ((-1 : ℝ) ^ (i * p + 1)) ^ q.parts.count i =
            (-1 : ℝ) ^ (p * (i * q.parts.count i)) := by
        rw [← mul_pow, pow_succ, show (-1 : ℝ) * ((-1 : ℝ) ^ (i * p) * -1) =
          (-1 : ℝ) ^ (i * p) by ring, ← pow_mul]
        congr 1; ring
      have hpi :
          ((2 * Real.pi) ^ (2 * i * p)) ^ q.parts.count i =
            (2 * Real.pi) ^ (2 * p * (i * q.parts.count i)) := by
        rw [← pow_mul]
        congr 1; ring
      have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac_ne : ((q.parts.count i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2fac_ne : ((2 * i * p)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      calc ((-1 : ℝ) ^ q.parts.count i /
              (((q.parts.count i)! : ℝ) * (i : ℝ) ^ q.parts.count i)) *
            ((-1 : ℝ) ^ (i * p + 1) * (2 * Real.pi) ^ (2 * i * p) *
              ((bernoulli (2 * i * p) : ℝ) / (2 * ((2 * i * p)! : ℝ)))) ^ q.parts.count i
          = ((-1 : ℝ) ^ q.parts.count i * ((-1 : ℝ) ^ (i * p + 1)) ^ q.parts.count i) *
              ((2 * Real.pi) ^ (2 * i * p)) ^ q.parts.count i *
              ((1 / ((q.parts.count i)! : ℝ)) *
                ((bernoulli (2 * i * p) : ℝ) /
                  ((2 * i : ℝ) * ((2 * i * p)! : ℝ))) ^ q.parts.count i) := by
            simp only [mul_pow, div_pow]
            field_simp [hi_ne, hfac_ne, h2fac_ne]
        _ = ((-1 : ℝ) ^ (p * (i * q.parts.count i)) *
              (2 * Real.pi) ^ (2 * p * (i * q.parts.count i))) *
              ((1 / ((q.parts.count i)! : ℝ)) *
                ((bernoulli (2 * i * p) : ℝ) /
                  ((2 * i : ℝ) * ((2 * i * p)! : ℝ))) ^ q.parts.count i) := by
            rw [hsign, hpi]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    simp_rw [← Finset.mul_sum, sum_Icc_self_mul_count_parts q]
  simp_rw [hsum, ← Finset.mul_sum]
  rw [← mul_assoc, ← mul_assoc, ← pow_add, show m + p * m = (p + 1) * m by ring]

/-- Depth-two even-weight MZV zeta evaluation: for any `1 ≤ p`,
$\zeta(2p, 2p) = \frac{1}{2}\bigl(\zeta(2p)^2 - \zeta(4p)\bigr)$. -/
theorem corollary_5_2_zeta {p : ℕ} (hp : 1 ≤ p) :
    MultipleZeta.multipleZeta (List.replicate 2 (2 * p)) =
      (1 / 2 : ℝ) * ((riemannZeta ((2 * p : ℕ) : ℂ)).re ^ 2 -
        (riemannZeta ((4 * p : ℕ) : ℂ)).re) := by
  have hlim1 := tendsto_intervalMultipleHarmonicSum_replicate 2 (by omega : 2 ≤ 2 * p)
  have hlim1' : Tendsto
      (fun n : ℕ ↦ symmMultipleSum 2 1 n (fun N ↦ (1 : ℝ) / (N : ℝ) ^ (2 * p)))
      atTop (𝓝 (MultipleZeta.multipleZeta (List.replicate 2 (2 * p)))) :=
    hlim1.congr fun n ↦ intervalMultipleHarmonicSum_replicate_eq_symmMultipleSum n 2 (2 * p)
  have hlim2 : Tendsto
      (fun n : ℕ ↦ symmMultipleSum 2 1 n (fun N ↦ (1 : ℝ) / (N : ℝ) ^ (2 * p)))
      atTop (𝓝 ((1 / 2 : ℝ) * ((riemannZeta ((2 * p : ℕ) : ℂ)).re ^ 2 -
        (riemannZeta ((4 * p : ℕ) : ℂ)).re))) := by
    simp_rw [symmMultipleSum_two_one]
    have h1 := ((tendsto_sum_Icc_one_div_pow (by omega : 2 ≤ 2 * p)).pow 2).const_mul (1 / 2 : ℝ)
    have hsum_sq : ∀ n : ℕ,
        (∑ N ∈ Finset.Icc 1 n, ((1 : ℝ) / (N : ℝ) ^ (2 * p)) ^ 2) =
          ∑ N ∈ Finset.Icc 1 n, (1 : ℝ) / (N : ℝ) ^ (4 * p) := fun n ↦
      Finset.sum_congr rfl fun N _ ↦ by rw [one_div_pow, ← pow_mul, show 2 * p * 2 = 4 * p by ring]
    simp_rw [hsum_sq]
    have h2 := (tendsto_sum_Icc_one_div_pow (by omega : 2 ≤ 4 * p)).const_mul (1 / 2 : ℝ)
    simpa [mul_sub] using h1.sub h2
  exact tendsto_nhds_unique hlim1' hlim2

/-- Depth-two even-weight MZV Bernoulli evaluation: for any `1 ≤ p`,
$\zeta(2p, 2p) = \frac{(2\pi)^{4p}}{4(4p)!}
\left(\binom{4p}{2p}\frac{B_{2p}^2}{2} + B_{4p}\right)$. -/
theorem corollary_5_2_bernoulli {p : ℕ} (hp : 1 ≤ p) :
    MultipleZeta.multipleZeta (List.replicate 2 (2 * p)) =
      (2 * Real.pi) ^ (4 * p) / (4 * ((4 * p)! : ℝ)) *
        (((4 * p).choose (2 * p) : ℝ) * (bernoulli (2 * p) : ℝ) ^ 2 / 2 +
          (bernoulli (4 * p) : ℝ)) := by
  rw [corollary_5_2_zeta hp]
  have h2p : (riemannZeta ((2 * p : ℕ) : ℂ)).re =
      (-1 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (2 * p - 1) * Real.pi ^ (2 * p) *
        (bernoulli (2 * p) : ℝ) / ((2 * p)! : ℝ) := by
    simpa using Harmonic.riemannZeta_two_mul_nat_re (by omega : p ≠ 0)
  have h4p : (riemannZeta ((4 * p : ℕ) : ℂ)).re =
      (-1 : ℝ) ^ (2 * p + 1) * (2 : ℝ) ^ (4 * p - 1) * Real.pi ^ (4 * p) *
        (bernoulli (4 * p) : ℝ) / ((4 * p)! : ℝ) := by
    have h4c : ((4 * p : ℕ) : ℂ) = 2 * ((2 * p : ℕ) : ℂ) := by push_cast; ring
    rw [h4c]
    simpa [show 2 * (2 * p) = 4 * p by ring] using
      Harmonic.riemannZeta_two_mul_nat_re (by omega : 2 * p ≠ 0)
  have h2_2p : (2 : ℝ) ^ (2 * p - 1) * 2 = (2 : ℝ) ^ (2 * p) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * p)]
  have h2_4p : (2 : ℝ) ^ (4 * p - 1) * 2 = (2 : ℝ) ^ (4 * p) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 4 * p)]
  have h2_2p' : (2 : ℝ) ^ (2 * p - 1) = (2 : ℝ) ^ (2 * p) / 2 :=
    eq_div_of_mul_eq (by norm_num) h2_2p
  have h2_4p' : (2 : ℝ) ^ (4 * p - 1) = (2 : ℝ) ^ (4 * p) / 2 :=
    eq_div_of_mul_eq (by norm_num) h2_4p
  have hchoose : ((4 * p).choose (2 * p) : ℝ) * ((2 * p)! : ℝ) * ((2 * p)! : ℝ) =
      ((4 * p)! : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * p ≤ 4 * p)
    rw [show 4 * p - 2 * p = 2 * p by omega] at hnat
    exact_mod_cast hnat
  have hsign1 : ((-1 : ℝ) ^ (p + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hsign2 : (-1 : ℝ) ^ (2 * p + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  have hfac2 : ((2 * p)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac4 : ((4 * p)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdiv_choose :
      (1 : ℝ) / (((2 * p)! : ℝ) * ((2 * p)! : ℝ)) =
        ((4 * p).choose (2 * p) : ℝ) / ((4 * p)! : ℝ) := by
    rw [div_eq_div_iff (mul_ne_zero hfac2 hfac2) hfac4, one_mul, ← hchoose, mul_assoc]
  rw [h2p, h4p, h2_2p', h2_4p', hsign2]
  calc (1 / 2 : ℝ) *
        (((-1 : ℝ) ^ (p + 1) * ((2 : ℝ) ^ (2 * p) / 2) * Real.pi ^ (2 * p) *
            (bernoulli (2 * p) : ℝ) / ((2 * p)! : ℝ)) ^ 2 -
          (-1 * ((2 : ℝ) ^ (4 * p) / 2) * Real.pi ^ (4 * p) *
            (bernoulli (4 * p) : ℝ) / ((4 * p)! : ℝ)))
      = ((2 * Real.pi) ^ (4 * p) / 4) *
          ((bernoulli (2 * p) : ℝ) ^ 2 / 2 * (1 / (((2 * p)! : ℝ) * ((2 * p)! : ℝ))) +
            (bernoulli (4 * p) : ℝ) / ((4 * p)! : ℝ)) := by
          simp only [div_pow, mul_pow, hsign1, ← pow_mul, show 2 * p * 2 = 4 * p by ring]
          ring
    _ = (2 * Real.pi) ^ (4 * p) / (4 * ((4 * p)! : ℝ)) *
          (((4 * p).choose (2 * p) : ℝ) * (bernoulli (2 * p) : ℝ) ^ 2 / 2 +
            (bernoulli (4 * p) : ℝ)) := by
          rw [hdiv_choose]
          ring

/-! ### Even Riemann zeta value table (`2k = 2..18`) -/

private def bNum : ℕ → ℤ
  | 0 => 9699690
  | 1 => -4849845
  | 2 => 1616615
  | 4 => -323323
  | 6 => 230945
  | 8 => -323323
  | 10 => 734825
  | 12 => -2455123
  | 14 => 11316305
  | 16 => -68791723
  | 18 => 533203385
  | _ => 0

private def bVal (n : ℕ) : ℚ := (bNum n : ℚ) / 9699690

private lemma sum_range_eq_list_sum {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.range n, f j = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, ih]

private lemma bVal_sum_check (k : ℕ) (hk2 : 2 ≤ k) (hk9 : k ≤ 9) :
    (∑ j ∈ Finset.range (2 * k), ((2 * k + 1).choose j : ℚ) * bVal j) +
      ((2 * k + 1 : ℕ) : ℚ) * bVal (2 * k) = 0 := by
  have hint :
      ∀ m ∈ ([2, 3, 4, 5, 6, 7, 8, 9] : List ℕ),
        ((List.range (2 * m)).map (fun j ↦ ((2 * m + 1).choose j : ℤ) * bNum j)).sum +
          ((2 * m + 1 : ℕ) : ℤ) * bNum (2 * m) = 0 := by
    decide
  have hmem : k ∈ ([2, 3, 4, 5, 6, 7, 8, 9] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hsum := hint k hmem
  rw [← sum_range_eq_list_sum] at hsum
  have hsum_eq :
      (∑ j ∈ Finset.range (2 * k), ((2 * k + 1).choose j : ℚ) * bVal j) +
        ((2 * k + 1 : ℕ) : ℚ) * bVal (2 * k) =
      ((∑ j ∈ Finset.range (2 * k), ((2 * k + 1).choose j : ℤ) * bNum j +
        ((2 * k + 1 : ℕ) : ℤ) * bNum (2 * k) : ℤ) : ℚ) / 9699690 := by
    push_cast
    rw [add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [bVal]; ring
    · simp [bVal]; ring
  rw [hsum_eq, hsum, Int.cast_zero, zero_div]

private lemma bernoulli_eq_bVal : ∀ n ≤ 18, bernoulli n = bVal n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | n'
    · rw [bernoulli_zero, bVal, show bNum 0 = 9699690 from rfl]; norm_num
    · rw [bernoulli_one, bVal, show bNum 1 = -4849845 from rfl]; norm_num
    · rw [bernoulli_two, bVal, show bNum 2 = 1616615 from rfl]; norm_num
    · rw [bernoulli_eq_zero_of_odd (by decide) (by decide), bVal,
        show bNum 3 = 0 from rfl]; norm_num
    · set m := n' + 4
      have hm : m = n' + 4 := rfl
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | hodd
      · have hk2 : 2 ≤ k := by omega
        have hk9 : k ≤ 9 := by omega
        have hsum := sum_bernoulli (2 * k + 1)
        have hne1 : 2 * k + 1 ≠ 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1), Finset.sum_range_succ,
          Nat.choose_succ_self_right] at hsum
        have hcongr :
            (∑ j ∈ Finset.range (2 * k), ((2 * k + 1).choose j : ℚ) * bernoulli j) =
              ∑ j ∈ Finset.range (2 * k), ((2 * k + 1).choose j : ℚ) * bVal j :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [ih j (by have := Finset.mem_range.mp hj; omega)
              (by have := Finset.mem_range.mp hj; omega)]
        rw [hcongr] at hsum
        have hchk := bVal_sum_check k hk2 hk9
        have hpos : ((2 * k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have h2k : m = 2 * k := by omega
        rw [h2k]
        have hmul :
            ((2 * k + 1 : ℕ) : ℚ) * bernoulli (2 * k) =
              ((2 * k + 1 : ℕ) : ℚ) * bVal (2 * k) := by
          linarith
        exact mul_left_cancel₀ hpos hmul
      · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
        rcases hodd with ⟨k, hk⟩
        have hk' : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
        have hb0 : bNum m = 0 := by
          rw [hk]
          rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        simp [bVal, hb0]

/-- $\mathrm{Re}\,\zeta(2) = \pi^2 / 6$. -/
theorem riemannZeta_two_re : (riemannZeta 2).re = Real.pi ^ 2 / 6 :=
  Harmonic.riemannZeta_two_re

/-- $\mathrm{Re}\,\zeta(4) = \pi^4 / 90$. -/
theorem riemannZeta_four_re : (riemannZeta 4).re = Real.pi ^ 4 / 90 :=
  Harmonic.riemannZeta_four_re

/-- $\mathrm{Re}\,\zeta(6) = \pi^6 / 945$. -/
theorem riemannZeta_six_re : (riemannZeta 6).re = Real.pi ^ 6 / 945 :=
  Harmonic.riemannZeta_six_re

/-- $\mathrm{Re}\,\zeta(8) = \pi^8 / 9450$. -/
theorem riemannZeta_eight_re : (riemannZeta 8).re = Real.pi ^ 8 / 9450 :=
  Harmonic.riemannZeta_eight_re

/-- $\mathrm{Re}\,\zeta(10) = \pi^{10} / 93555$. -/
theorem riemannZeta_ten_re : (riemannZeta 10).re = Real.pi ^ 10 / 93555 := by
  have h10 : (10 : ℂ) = 2 * ((5 : ℕ) : ℂ) := by norm_num
  have hb10 : bernoulli 10 = 5 / 66 := by
    rw [bernoulli_eq_bVal 10 (by decide), bVal, show bNum 10 = 734825 from rfl]; norm_num
  rw [h10, Harmonic.riemannZeta_two_mul_nat_re (by decide), hb10]
  norm_num [Nat.factorial]; ring

/-- $\mathrm{Re}\,\zeta(12) = 691\pi^{12} / 638512875$. -/
theorem riemannZeta_twelve_re : (riemannZeta 12).re = 691 * Real.pi ^ 12 / 638512875 := by
  have h12 : (12 : ℂ) = 2 * ((6 : ℕ) : ℂ) := by norm_num
  have hb12 : bernoulli 12 = -691 / 2730 := by
    rw [bernoulli_eq_bVal 12 (by decide), bVal, show bNum 12 = -2455123 from rfl]; norm_num
  rw [h12, Harmonic.riemannZeta_two_mul_nat_re (by decide), hb12]
  norm_num [Nat.factorial]; ring

/-- $\mathrm{Re}\,\zeta(14) = 2\pi^{14} / 18243225$. -/
theorem riemannZeta_fourteen_re : (riemannZeta 14).re = 2 * Real.pi ^ 14 / 18243225 := by
  have h14 : (14 : ℂ) = 2 * ((7 : ℕ) : ℂ) := by norm_num
  have hb14 : bernoulli 14 = 7 / 6 := by
    rw [bernoulli_eq_bVal 14 (by decide), bVal, show bNum 14 = 11316305 from rfl]; norm_num
  rw [h14, Harmonic.riemannZeta_two_mul_nat_re (by decide), hb14]
  norm_num [Nat.factorial]; ring

/-- $\mathrm{Re}\,\zeta(16) = 3617\pi^{16} / 325641566250$. -/
theorem riemannZeta_sixteen_re :
    (riemannZeta 16).re = 3617 * Real.pi ^ 16 / 325641566250 := by
  have h16 : (16 : ℂ) = 2 * ((8 : ℕ) : ℂ) := by norm_num
  have hb16 : bernoulli 16 = -3617 / 510 := by
    rw [bernoulli_eq_bVal 16 (by decide), bVal, show bNum 16 = -68791723 from rfl]; norm_num
  rw [h16, Harmonic.riemannZeta_two_mul_nat_re (by decide), hb16]
  norm_num [Nat.factorial]; ring

/-- $\mathrm{Re}\,\zeta(18) = 43867\pi^{18} / 38979295480125$. -/
theorem riemannZeta_eighteen_re :
    (riemannZeta 18).re = 43867 * Real.pi ^ 18 / 38979295480125 := by
  have h18 : (18 : ℂ) = 2 * ((9 : ℕ) : ℂ) := by norm_num
  have hb18 : bernoulli 18 = 43867 / 798 := by
    rw [bernoulli_eq_bVal 18 (by decide), bVal, show bNum 18 = 533203385 from rfl]; norm_num
  rw [h18, Harmonic.riemannZeta_two_mul_nat_re (by decide), hb18]
  norm_num [Nat.factorial]; ring

/-! ### Blocks of twos and decay as depth grows -/

/-- Zeta-partition and closed-form evaluation for $\zeta(\{2\}^m)$ (including the leading
`(-1)^m` factor in the partition sum): for all `m : ℕ`,
$\zeta(\{2\}^m) = (-1)^m \sum_{q \vdash m} \prod_{i=1}^m
\frac{(-1)^{c_i(q)}}{c_i(q)!\, i^{c_i(q)}} \zeta(2i)^{c_i(q)} = \frac{\pi^{2m}}{(2m+1)!}$. -/
theorem theorem_5_3_zeta (m : ℕ) :
    MultipleZeta.multipleZeta (List.replicate m 2) =
        (-1 : ℝ) ^ m * ∑ q : m.Partition,
          ∏ i ∈ Finset.Icc 1 m,
            ((-1 : ℝ) ^ q.parts.count i /
              (((q.parts.count i)! : ℝ) * (i : ℝ) ^ q.parts.count i)) *
              (riemannZeta ((2 * i : ℕ) : ℂ)).re ^ q.parts.count i ∧
      (-1 : ℝ) ^ m * ∑ q : m.Partition,
          ∏ i ∈ Finset.Icc 1 m,
            ((-1 : ℝ) ^ q.parts.count i /
              (((q.parts.count i)! : ℝ) * (i : ℝ) ^ q.parts.count i)) *
              (riemannZeta ((2 * i : ℕ) : ℂ)).re ^ q.parts.count i =
        Real.pi ^ (2 * m) / ((2 * m + 1)! : ℝ) := by
  have h52 := multipleZeta_replicate_two_mul_eq_sum_partitions m (p := 1) le_rfl
  simp only [mul_one] at h52
  exact ⟨h52, h52.symm.trans (multipleZeta_replicate_two m)⟩

/-- Counterexample at `m = 1` showing that omitting the leading `(-1)^m` factor in the partition
sum for $\zeta(\{2\}^m)$ fails. -/
theorem theorem_5_3_missing_sign_counterexample :
    MultipleZeta.multipleZeta (List.replicate 1 2) ≠
      ∑ q : (1 : ℕ).Partition,
        ∏ i ∈ Finset.Icc 1 1,
          ((-1 : ℝ) ^ q.parts.count i /
            (((q.parts.count i)! : ℝ) * (i : ℝ) ^ q.parts.count i)) *
            (riemannZeta ((2 * i : ℕ) : ℂ)).re ^ q.parts.count i := by
  rw [multipleZeta_replicate_two 1, Fintype.sum_unique, Finset.Icc_self, Finset.prod_singleton,
    Nat.Partition.partition_one_parts]
  norm_num [riemannZeta_two_re]
  intro h
  have hpi : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  linarith

/-- Bernoulli partition identity for blocks of twos: for all `m : ℕ`,
$\sum_{q \vdash m} \prod_{i=1}^m \frac{1}{c_i(q)!} \left(\frac{B_{2i}}{2i(2i)!}\right)^{c_i(q)}
= \frac{1}{2^{2m}(2m+1)!}$. -/
theorem theorem_5_3_bernoulli (m : ℕ) :
    ∑ q : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          (1 / ((q.parts.count i)! : ℝ)) *
            ((bernoulli (2 * i) : ℝ) / ((2 * i : ℝ) * ((2 * i)! : ℝ))) ^ q.parts.count i =
      1 / ((2 : ℝ) ^ (2 * m) * ((2 * m + 1)! : ℝ)) := by
  have h52 := multipleZeta_replicate_two_mul_eq_sum_bernoulli m (p := 1) le_rfl
  simp only [mul_one, one_mul, show (1 : ℕ) + 1 = 2 from rfl,
    show (-1 : ℝ) ^ (2 * m) = 1 from by rw [pow_mul]; norm_num] at h52
  rw [multipleZeta_replicate_two m, mul_pow] at h52
  have h2pi_ne : (2 : ℝ) ^ (2 * m) * Real.pi ^ (2 * m) ≠ 0 := by positivity
  apply mul_left_cancel₀ h2pi_ne
  rw [← h52]
  have hfac_ne : ((2 * m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfac_ne]

/-- Expanded depth-four evaluation of $\zeta(\{2\}^4)$:
$\zeta(\{2\}^4) = \frac{1}{24}\zeta(2)^4 - \frac{1}{4}\zeta(2)^2\zeta(4) +
\frac{1}{3}\zeta(2)\zeta(6) + \frac{1}{8}\zeta(4)^2 - \frac{1}{4}\zeta(8) = \frac{\pi^8}{9!}$. -/
theorem example_5_3_four :
    MultipleZeta.multipleZeta (List.replicate 4 2) =
        (1 / 24 : ℝ) * (riemannZeta 2).re ^ 4 -
          (1 / 4 : ℝ) * (riemannZeta 2).re ^ 2 * (riemannZeta 4).re +
          (1 / 3 : ℝ) * (riemannZeta 2).re * (riemannZeta 6).re +
          (1 / 8 : ℝ) * (riemannZeta 4).re ^ 2 -
          (1 / 4 : ℝ) * (riemannZeta 8).re ∧
      (1 / 24 : ℝ) * (riemannZeta 2).re ^ 4 -
          (1 / 4 : ℝ) * (riemannZeta 2).re ^ 2 * (riemannZeta 4).re +
          (1 / 3 : ℝ) * (riemannZeta 2).re * (riemannZeta 6).re +
          (1 / 8 : ℝ) * (riemannZeta 4).re ^ 2 -
          (1 / 4 : ℝ) * (riemannZeta 8).re =
        Real.pi ^ 8 / ((9)! : ℝ) := by
  have h1 :
      MultipleZeta.multipleZeta (List.replicate 4 2) =
        (1 / 24 : ℝ) * (riemannZeta 2).re ^ 4 -
          (1 / 4 : ℝ) * (riemannZeta 2).re ^ 2 * (riemannZeta 4).re +
          (1 / 3 : ℝ) * (riemannZeta 2).re * (riemannZeta 6).re +
          (1 / 8 : ℝ) * (riemannZeta 4).re ^ 2 -
          (1 / 4 : ℝ) * (riemannZeta 8).re := by
    have hlim1 := tendsto_intervalMultipleHarmonicSum_replicate 4 le_rfl
    have hlim1' := hlim1.congr fun n ↦
      intervalMultipleHarmonicSum_replicate_eq_symmMultipleSum n 4 2
    have hpow_lim : ∀ k : ℕ, 1 ≤ k →
        Tendsto (fun n : ℕ ↦ ∑ N ∈ Finset.Icc 1 n, ((1 : ℝ) / (N : ℝ) ^ 2) ^ k)
          atTop (𝓝 (riemannZeta ((2 * k : ℕ) : ℂ)).re) := fun k hk ↦ by
      refine (tendsto_sum_Icc_one_div_pow (by omega : 2 ≤ 2 * k)).congr fun n ↦ ?_
      refine Finset.sum_congr rfl fun N _ ↦ ?_
      rw [one_div_pow, ← pow_mul]
    have hlim2 : Tendsto
        (fun n : ℕ ↦ symmMultipleSum 4 1 n (fun N ↦ (1 : ℝ) / (N : ℝ) ^ 2))
        atTop (𝓝 ((1 / 24 : ℝ) * (riemannZeta 2).re ^ 4 -
          (1 / 4 : ℝ) * (riemannZeta 2).re ^ 2 * (riemannZeta 4).re +
          (1 / 3 : ℝ) * (riemannZeta 2).re * (riemannZeta 6).re +
          (1 / 8 : ℝ) * (riemannZeta 4).re ^ 2 -
          (1 / 4 : ℝ) * (riemannZeta 8).re)) := by
      simp_rw [symmMultipleSum_four_one]
      have hz2 := (((hpow_lim 1 le_rfl).pow 4).const_mul (1 / 24 : ℝ))
      have hz24 := ((((hpow_lim 1 le_rfl).pow 2).const_mul (1 / 4 : ℝ)).mul
        (hpow_lim 2 (by decide)))
      have hz26 := (((hpow_lim 1 le_rfl).const_mul (1 / 3 : ℝ)).mul (hpow_lim 3 (by decide)))
      have hz44 := (((hpow_lim 2 (by decide)).pow 2).const_mul (1 / 8 : ℝ))
      have hz8 := ((hpow_lim 4 (by decide)).const_mul (1 / 4 : ℝ))
      simpa [Nat.cast_ofNat] using (((hz2.sub hz24).add hz26).add hz44).sub hz8
    exact tendsto_nhds_unique hlim1' hlim2
  refine ⟨h1, ?_⟩
  rw [riemannZeta_two_re, riemannZeta_four_re, riemannZeta_six_re, riemannZeta_eight_re]
  norm_num [Nat.factorial]; ring

/-- Decay of constant-weight MZVs in depth: for any `p ≥ 2`, $\lim_{m \to \infty} \zeta(\{p\}^m)
= 0$. -/
theorem tendsto_multipleZeta_replicate_atTop {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (fun m : ℕ ↦ MultipleZeta.multipleZeta (List.replicate m p)) atTop (𝓝 0) :=
  (zeta_sum_infinite hp).1.tendsto_atTop_zero

/-! ### Blocks of fours and sixes (`{4}^m` and `{6}^m`) -/

/-- Zeta-partition and closed-form evaluation for $\zeta(\{4\}^m)$ (including the leading
`(-1)^m` factor in the partition sum): for all `m : ℕ`,
$\zeta(\{4\}^m) = (-1)^m \sum_{q \vdash m} \prod_{i=1}^m
\frac{(-1)^{c_i(q)}}{c_i(q)!\, i^{c_i(q)}} \zeta(4i)^{c_i(q)}
= \frac{2\cdot 2^{2m} \pi^{4m}}{(4m+2)!} = \frac{2(\sqrt{2}\pi)^{4m}}{(4m+2)!}$. -/
theorem conjecture_5_1_zeta (m : ℕ) :
    MultipleZeta.multipleZeta (List.replicate m 4) =
        (-1 : ℝ) ^ m * ∑ q : m.Partition,
          ∏ i ∈ Finset.Icc 1 m,
            ((-1 : ℝ) ^ q.parts.count i /
              (((q.parts.count i)! : ℝ) * (i : ℝ) ^ q.parts.count i)) *
              (riemannZeta ((4 * i : ℕ) : ℂ)).re ^ q.parts.count i ∧
      MultipleZeta.multipleZeta (List.replicate m 4) =
        2 * (2 : ℝ) ^ (2 * m) * Real.pi ^ (4 * m) / ((4 * m + 2)! : ℝ) ∧
      MultipleZeta.multipleZeta (List.replicate m 4) =
        2 * (Real.sqrt 2 * Real.pi) ^ (4 * m) / ((4 * m + 2)! : ℝ) := by
  have h52 := multipleZeta_replicate_two_mul_eq_sum_partitions m (p := 2) (by decide)
  have h4i : ∀ i : ℕ, 2 * i * 2 = 4 * i := fun i ↦ by ring
  simp only [show 2 * 2 = 4 from rfl, h4i] at h52
  exact ⟨h52, multipleZeta_replicate_four m, multipleZeta_replicate_four_sqrt m⟩

/-- Counterexample at `m = 1` showing that omitting `(-1)^m` in the partition sum for
$\zeta(\{4\}^m)$ fails. -/
theorem conjecture_5_1_missing_sign_counterexample :
    MultipleZeta.multipleZeta (List.replicate 1 4) ≠
      ∑ q : (1 : ℕ).Partition,
        ∏ i ∈ Finset.Icc 1 1,
          ((-1 : ℝ) ^ q.parts.count i /
            (((q.parts.count i)! : ℝ) * (i : ℝ) ^ q.parts.count i)) *
            (riemannZeta ((4 * i : ℕ) : ℂ)).re ^ q.parts.count i := by
  rw [multipleZeta_replicate_four 1, Fintype.sum_unique, Finset.Icc_self, Finset.prod_singleton,
    Nat.Partition.partition_one_parts]
  norm_num [Nat.factorial, riemannZeta_four_re]
  intro h
  have hpi : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
  linarith

/-- Bernoulli partition identity for blocks of fours: for all `m : ℕ`,
$\sum_{q \vdash m} \prod_{i=1}^m \frac{1}{c_i(q)!} \left(\frac{B_{4i}}{2i(4i)!}\right)^{c_i(q)}
= \frac{2(-1)^m}{2^{2m}(4m+2)!}$. -/
theorem conjecture_5_1_bernoulli (m : ℕ) :
    ∑ q : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          (1 / ((q.parts.count i)! : ℝ)) *
            ((bernoulli (4 * i) : ℝ) / ((2 * i : ℝ) * ((4 * i)! : ℝ))) ^ q.parts.count i =
      2 * (-1 : ℝ) ^ m / ((2 : ℝ) ^ (2 * m) * ((4 * m + 2)! : ℝ)) := by
  have h52 := multipleZeta_replicate_two_mul_eq_sum_bernoulli m (p := 2) (by decide)
  have hsign : (-1 : ℝ) ^ ((2 + 1) * m) = (-1 : ℝ) ^ m := by
    rw [show (2 + 1) * m = 2 * m + m from by ring, pow_add, pow_mul]; norm_num
  have h4i : ∀ i : ℕ, 2 * i * 2 = 4 * i := fun i ↦ by ring
  simp only [show 2 * 2 = 4 from rfl, h4i, hsign] at h52
  rw [multipleZeta_replicate_four m, mul_pow] at h52
  have h2pi_ne : (2 : ℝ) ^ (4 * m) * Real.pi ^ (4 * m) ≠ 0 := by positivity
  apply mul_left_cancel₀ h2pi_ne
  have hneg_sq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have h2split : (2 : ℝ) ^ (4 * m) = (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (2 * m) := by
    rw [← pow_add, show 2 * m + 2 * m = 4 * m by ring]
  have hfac_ne : ((4 * m + 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc (2 : ℝ) ^ (4 * m) * Real.pi ^ (4 * m) *
        ∑ q : m.Partition,
          ∏ i ∈ Finset.Icc 1 m,
            (1 / ((q.parts.count i)! : ℝ)) *
              ((bernoulli (4 * i) : ℝ) / ((2 * i : ℝ) * ((4 * i)! : ℝ))) ^ q.parts.count i
      = (-1 : ℝ) ^ m *
          ((-1 : ℝ) ^ m * ((2 : ℝ) ^ (4 * m) * Real.pi ^ (4 * m)) *
            ∑ q : m.Partition,
              ∏ i ∈ Finset.Icc 1 m,
                (1 / ((q.parts.count i)! : ℝ)) *
                  ((bernoulli (4 * i) : ℝ) / ((2 * i : ℝ) * ((4 * i)! : ℝ))) ^ q.parts.count i)
          := by rw [← mul_assoc, ← mul_assoc, hneg_sq, one_mul]
    _ = (-1 : ℝ) ^ m * (2 * (2 : ℝ) ^ (2 * m) * Real.pi ^ (4 * m) / ((4 * m + 2)! : ℝ)) := by
          rw [← h52]
    _ = (2 : ℝ) ^ (4 * m) * Real.pi ^ (4 * m) *
          (2 * (-1 : ℝ) ^ m / ((2 : ℝ) ^ (2 * m) * ((4 * m + 2)! : ℝ))) := by
          rw [h2split]
          field_simp [hfac_ne]

/-- Expanded depth-three evaluation of $\zeta(\{4\}^3)$:
$\zeta(\{4\}^3) = \frac{1}{6}\zeta(4)^3 - \frac{1}{2}\zeta(4)\zeta(8) + \frac{1}{3}\zeta(12)
= \frac{\pi^{12}}{681080400} = \frac{2\cdot 2^6 \pi^{12}}{14!}$. -/
theorem conjecture_5_1_example_three :
    MultipleZeta.multipleZeta (List.replicate 3 4) =
        (1 / 6 : ℝ) * (riemannZeta 4).re ^ 3 -
          (1 / 2 : ℝ) * (riemannZeta 4).re * (riemannZeta 8).re +
          (1 / 3 : ℝ) * (riemannZeta 12).re ∧
      (1 / 6 : ℝ) * (riemannZeta 4).re ^ 3 -
          (1 / 2 : ℝ) * (riemannZeta 4).re * (riemannZeta 8).re +
          (1 / 3 : ℝ) * (riemannZeta 12).re =
        Real.pi ^ 12 / 681080400 ∧
      Real.pi ^ 12 / 681080400 =
        2 * (2 : ℝ) ^ (2 * 3) * Real.pi ^ (4 * 3) / ((4 * 3 + 2)! : ℝ) := by
  have h1 :
      MultipleZeta.multipleZeta (List.replicate 3 4) =
        (1 / 6 : ℝ) * (riemannZeta 4).re ^ 3 -
          (1 / 2 : ℝ) * (riemannZeta 4).re * (riemannZeta 8).re +
          (1 / 3 : ℝ) * (riemannZeta 12).re := by
    have hlim1 := tendsto_intervalMultipleHarmonicSum_replicate 3 (by decide : 2 ≤ 4)
    have hlim1' := hlim1.congr fun n ↦
      intervalMultipleHarmonicSum_replicate_eq_symmMultipleSum n 3 4
    have hpow_lim : ∀ k : ℕ, 1 ≤ k →
        Tendsto (fun n : ℕ ↦ ∑ N ∈ Finset.Icc 1 n, ((1 : ℝ) / (N : ℝ) ^ 4) ^ k)
          atTop (𝓝 (riemannZeta ((4 * k : ℕ) : ℂ)).re) := fun k hk ↦ by
      refine (tendsto_sum_Icc_one_div_pow (by omega : 2 ≤ 4 * k)).congr fun n ↦ ?_
      refine Finset.sum_congr rfl fun N _ ↦ ?_
      rw [one_div_pow, ← pow_mul]
    have hlim2 : Tendsto
        (fun n : ℕ ↦ symmMultipleSum 3 1 n (fun N ↦ (1 : ℝ) / (N : ℝ) ^ 4))
        atTop (𝓝 ((1 / 6 : ℝ) * (riemannZeta 4).re ^ 3 -
          (1 / 2 : ℝ) * (riemannZeta 4).re * (riemannZeta 8).re +
          (1 / 3 : ℝ) * (riemannZeta 12).re)) := by
      simp_rw [symmMultipleSum_three_one]
      have hz4 := (((hpow_lim 1 le_rfl).pow 3).const_mul (1 / 6 : ℝ))
      have hz48 := ((((hpow_lim 1 le_rfl).const_mul (1 / 2 : ℝ))).mul (hpow_lim 2 (by decide)))
      have hz12 := ((hpow_lim 3 (by decide)).const_mul (1 / 3 : ℝ))
      simpa [Nat.cast_ofNat] using (hz4.sub hz48).add hz12
    exact tendsto_nhds_unique hlim1' hlim2
  refine ⟨h1, ?_, ?_⟩
  · rw [riemannZeta_four_re, riemannZeta_eight_re, riemannZeta_twelve_re]
    ring
  · norm_num [Nat.factorial]; ring

/-- Counterexample showing that replacing the infinite series upper limit by finite `n` in the
depth-three $\zeta(\{4\}^3)$ identity fails already at `n = 1`. -/
theorem conjecture_5_1_example_three_finite_n_counterexample :
    (1 / 6 : ℝ) * (∑ N ∈ Finset.Icc (1 : ℕ) 1, (1 : ℝ) / (N : ℝ) ^ 4) ^ 3 -
        (1 / 2 : ℝ) * (∑ N ∈ Finset.Icc (1 : ℕ) 1, (1 : ℝ) / (N : ℝ) ^ 4) *
          (∑ N ∈ Finset.Icc (1 : ℕ) 1, (1 : ℝ) / (N : ℝ) ^ 8) +
        (1 / 3 : ℝ) * (∑ N ∈ Finset.Icc (1 : ℕ) 1, (1 : ℝ) / (N : ℝ) ^ 12) ≠
      Real.pi ^ 12 / 681080400 := by
  norm_num [Finset.Icc_self]
  positivity

/-- Zeta-partition and closed-form evaluation for $\zeta(\{6\}^m)$ (including the leading
`(-1)^m` factor in the partition sum): for all `m : ℕ`,
$\zeta(\{6\}^m) = (-1)^m \sum_{q \vdash m} \prod_{i=1}^m
\frac{(-1)^{c_i(q)}}{c_i(q)!\, i^{c_i(q)}} \zeta(6i)^{c_i(q)}
= \frac{6 (2\pi)^{6m}}{(6m+3)!}$. -/
theorem conjecture_5_2_zeta (m : ℕ) :
    MultipleZeta.multipleZeta (List.replicate m 6) =
        (-1 : ℝ) ^ m * ∑ q : m.Partition,
          ∏ i ∈ Finset.Icc 1 m,
            ((-1 : ℝ) ^ q.parts.count i /
              (((q.parts.count i)! : ℝ) * (i : ℝ) ^ q.parts.count i)) *
              (riemannZeta ((6 * i : ℕ) : ℂ)).re ^ q.parts.count i ∧
      MultipleZeta.multipleZeta (List.replicate m 6) =
        6 * (2 * Real.pi) ^ (6 * m) / ((6 * m + 3)! : ℝ) := by
  have h52 := multipleZeta_replicate_two_mul_eq_sum_partitions m (p := 3) (by decide)
  have h6i : ∀ i : ℕ, 2 * i * 3 = 6 * i := fun i ↦ by ring
  simp only [show 2 * 3 = 6 from rfl, h6i] at h52
  exact ⟨h52, multipleZeta_replicate_six m⟩

/-- Counterexample at `m = 1` showing that omitting `(-1)^m` in the partition sum for
$\zeta(\{6\}^m)$ fails. -/
theorem conjecture_5_2_missing_sign_counterexample :
    MultipleZeta.multipleZeta (List.replicate 1 6) ≠
      ∑ q : (1 : ℕ).Partition,
        ∏ i ∈ Finset.Icc 1 1,
          ((-1 : ℝ) ^ q.parts.count i /
            (((q.parts.count i)! : ℝ) * (i : ℝ) ^ q.parts.count i)) *
            (riemannZeta ((6 * i : ℕ) : ℂ)).re ^ q.parts.count i := by
  rw [multipleZeta_replicate_six 1, Fintype.sum_unique, Finset.Icc_self, Finset.prod_singleton,
    Nat.Partition.partition_one_parts]
  norm_num [Nat.factorial, riemannZeta_six_re]
  intro h
  have hpi : 0 < Real.pi ^ 6 := pow_pos Real.pi_pos 6
  linarith

/-- Bernoulli partition identity for blocks of sixes: for all `m : ℕ`,
$\sum_{q \vdash m} \prod_{i=1}^m \frac{1}{c_i(q)!} \left(\frac{B_{6i}}{2i(6i)!}\right)^{c_i(q)}
= \frac{6}{(6m+3)!}$. -/
theorem conjecture_5_2_bernoulli (m : ℕ) :
    ∑ q : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          (1 / ((q.parts.count i)! : ℝ)) *
            ((bernoulli (6 * i) : ℝ) / ((2 * i : ℝ) * ((6 * i)! : ℝ))) ^ q.parts.count i =
      6 / ((6 * m + 3)! : ℝ) := by
  have h52 := multipleZeta_replicate_two_mul_eq_sum_bernoulli m (p := 3) (by decide)
  have hsign : (-1 : ℝ) ^ ((3 + 1) * m) = 1 := by
    rw [show (3 + 1) * m = 2 * (2 * m) from by ring, pow_mul]; norm_num
  have h6i : ∀ i : ℕ, 2 * i * 3 = 6 * i := fun i ↦ by ring
  simp only [show 2 * 3 = 6 from rfl, h6i, hsign, one_mul] at h52
  rw [multipleZeta_replicate_six m] at h52
  have h2pi_ne : (2 * Real.pi) ^ (6 * m) ≠ 0 := by positivity
  apply mul_left_cancel₀ h2pi_ne
  rw [← h52]
  ring

/-- Expanded depth-three evaluation of $\zeta(\{6\}^3)$:
$\zeta(\{6\}^3) = \frac{1}{6}\zeta(6)^3 - \frac{1}{2}\zeta(6)\zeta(12) + \frac{1}{3}\zeta(18)
= \frac{2\pi^{18}}{64965492466875} = \frac{6(2\pi)^{18}}{21!}$. -/
theorem conjecture_5_2_example_three :
    MultipleZeta.multipleZeta (List.replicate 3 6) =
        (1 / 6 : ℝ) * (riemannZeta 6).re ^ 3 -
          (1 / 2 : ℝ) * (riemannZeta 6).re * (riemannZeta 12).re +
          (1 / 3 : ℝ) * (riemannZeta 18).re ∧
      (1 / 6 : ℝ) * (riemannZeta 6).re ^ 3 -
          (1 / 2 : ℝ) * (riemannZeta 6).re * (riemannZeta 12).re +
          (1 / 3 : ℝ) * (riemannZeta 18).re =
        2 * Real.pi ^ 18 / 64965492466875 ∧
      2 * Real.pi ^ 18 / 64965492466875 =
        6 * (2 * Real.pi) ^ (6 * 3) / ((6 * 3 + 3)! : ℝ) := by
  have h1 :
      MultipleZeta.multipleZeta (List.replicate 3 6) =
        (1 / 6 : ℝ) * (riemannZeta 6).re ^ 3 -
          (1 / 2 : ℝ) * (riemannZeta 6).re * (riemannZeta 12).re +
          (1 / 3 : ℝ) * (riemannZeta 18).re := by
    have hlim1 := tendsto_intervalMultipleHarmonicSum_replicate 3 (by decide : 2 ≤ 6)
    have hlim1' := hlim1.congr fun n ↦
      intervalMultipleHarmonicSum_replicate_eq_symmMultipleSum n 3 6
    have hpow_lim : ∀ k : ℕ, 1 ≤ k →
        Tendsto (fun n : ℕ ↦ ∑ N ∈ Finset.Icc 1 n, ((1 : ℝ) / (N : ℝ) ^ 6) ^ k)
          atTop (𝓝 (riemannZeta ((6 * k : ℕ) : ℂ)).re) := fun k hk ↦ by
      refine (tendsto_sum_Icc_one_div_pow (by omega : 2 ≤ 6 * k)).congr fun n ↦ ?_
      refine Finset.sum_congr rfl fun N _ ↦ ?_
      rw [one_div_pow, ← pow_mul]
    have hlim2 : Tendsto
        (fun n : ℕ ↦ symmMultipleSum 3 1 n (fun N ↦ (1 : ℝ) / (N : ℝ) ^ 6))
        atTop (𝓝 ((1 / 6 : ℝ) * (riemannZeta 6).re ^ 3 -
          (1 / 2 : ℝ) * (riemannZeta 6).re * (riemannZeta 12).re +
          (1 / 3 : ℝ) * (riemannZeta 18).re)) := by
      simp_rw [symmMultipleSum_three_one]
      have hz6 := (((hpow_lim 1 le_rfl).pow 3).const_mul (1 / 6 : ℝ))
      have hz612 := ((((hpow_lim 1 le_rfl).const_mul (1 / 2 : ℝ))).mul (hpow_lim 2 (by decide)))
      have hz18 := ((hpow_lim 3 (by decide)).const_mul (1 / 3 : ℝ))
      simpa [Nat.cast_ofNat] using (hz6.sub hz612).add hz18
    exact tendsto_nhds_unique hlim1' hlim2
  refine ⟨h1, ?_, ?_⟩
  · rw [riemannZeta_six_re, riemannZeta_twelve_re, riemannZeta_eighteen_re]
    ring
  · have hfac21 : ((6 * 3 + 3)! : ℝ) = 51090942171709440000 := by
      norm_num [Nat.factorial]
    rw [hfac21]
    ring

/-- Counterexample showing that replacing the infinite series upper limit by finite `n` in the
depth-three $\zeta(\{6\}^3)$ identity fails already at `n = 1`. -/
theorem conjecture_5_2_example_three_finite_n_counterexample :
    (1 / 6 : ℝ) * (∑ N ∈ Finset.Icc (1 : ℕ) 1, (1 : ℝ) / (N : ℝ) ^ 6) ^ 3 -
        (1 / 2 : ℝ) * (∑ N ∈ Finset.Icc (1 : ℕ) 1, (1 : ℝ) / (N : ℝ) ^ 6) *
          (∑ N ∈ Finset.Icc (1 : ℕ) 1, (1 : ℝ) / (N : ℝ) ^ 12) +
        (1 / 3 : ℝ) * (∑ N ∈ Finset.Icc (1 : ℕ) 1, (1 : ℝ) / (N : ℝ) ^ 18) ≠
      2 * Real.pi ^ 18 / 64965492466875 := by
  norm_num [Finset.Icc_self]
  positivity

end Papers.arxiv_2102_00821

end
