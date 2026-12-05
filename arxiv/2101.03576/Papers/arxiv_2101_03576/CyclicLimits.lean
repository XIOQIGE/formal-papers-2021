module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khodabakhsh Hessami Pilehrood, Tatiana
   Hessami Pilehrood, Roberto Tauraso, "On $3-2-1$ values of finite multiple harmonic $q$-series
   at roots of unity", arXiv:2101.03576, https://arxiv.org/abs/2101.03576. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.QHarmonicLimit

import PaperLib.NumberTheory.MultipleZeta.CubicQHarmonic
import PaperLib.NumberTheory.MultipleZeta.CyclotomicMzvLimit
import PaperLib.NumberTheory.MultipleZeta.HomogeneousQHarmonic
import PaperLib.NumberTheory.MultipleZeta.SingleTwoLimit
import Papers.arxiv_2101_03576.Duality
import Papers.arxiv_2101_03576.Reflection

/-!
# Cyclotomic Limit Values and Cyclic-Sum Conjectures

This module formalizes the limiting symmetric evaluations of cyclotomic multiple $q$-harmonic sums
on $(\{1\}^a, 2, \{1\}^b)$ and $(\{2\}^a, 3, \{2\}^b)$ as $n \to \infty$, together with the cyclic
sum conjectures and their proved special cases, from Section 1 of Khodabakhsh Hessami Pilehrood,
Tatiana Hessami Pilehrood, and Roberto Tauraso, *On $3$-$2$-$1$ values of finite multiple harmonic
$q$-series at roots of unity* (`arXiv:2101.03576`, https://arxiv.org/abs/2101.03576).

## Main declarations

* **Limiting $3$-$2$-$1$ symmetry evaluations**:
  - `Papers.arxiv_2101_03576.tendsto_cyclotomicQHarmonic_one_two_one_add_symm`,
    `Papers.arxiv_2101_03576.cyclotomicQHarmonicLimit_one_two_one_add_symm`: asymptotic
    convergence and exact evaluation $\xi(\{1\}^a, 2, \{1\}^b) + \xi(\{1\}^b, 2, \{1\}^a) =
      -\frac{(-2\pi i)^{a + b + 2}}{(a + b + 3)!}$.
  - `Papers.arxiv_2101_03576.tendsto_cyclotomicQHarmonic_two_three_two_add_symm`,
    `Papers.arxiv_2101_03576.cyclotomicQHarmonicLimit_two_three_two_add_symm`: asymptotic
    convergence and vanishing $\xi(\{2\}^a, 3, \{2\}^b) + \xi(\{2\}^b, 3, \{2\}^a) = 0$.
* **Cyclic interleaving and cyclic-sum conjectures**:
  - `Papers.arxiv_2101_03576.cyclicInterleave`: cyclic interleaved index tuple
    $(\{c\}^{d_j}, c + 1, \{c\}^{d_{j+1}}, c + 1, \dots, c + 1, \{c\}^{d_{j+m}})$ with indices read
    modulo $t + 1$.
  - `Papers.arxiv_2101_03576.CyclicSumConjecturePartOne`,
    `Papers.arxiv_2101_03576.CyclicSumConjecturePartTwo`,
    `Papers.arxiv_2101_03576.CyclicSumConjecture`: formal `Prop` statements of the cyclic-sum
    conjectures for $\{1, 2\}$-tuples and $\{2, 3\}$-tuples at primitive $n$-th roots of unity.
* **Proved special cases of the cyclic-sum conjectures**:
  - `Papers.arxiv_2101_03576.cyclicSumConjecturePartOne_one`,
    `Papers.arxiv_2101_03576.cyclicSumConjecturePartTwo_one`: proved $t = 1$ cases for
    arbitrary $d : \mathrm{Fin}\,2 \to \mathbb{N}$.
  - `Papers.arxiv_2101_03576.cyclicSumConjecturePartOne_const_zero`,
    `Papers.arxiv_2101_03576.cyclicSumConjecturePartTwo_const_zero`: proved $d \equiv 0$ cases
    for arbitrary $t \in \mathbb{N}$.
  - `Papers.arxiv_2101_03576.cyclicSumConjecturePartOne_zero`,
    `Papers.arxiv_2101_03576.cyclicSumConjecturePartTwo_zero`: proved $t = 0$ homogeneous base
    cases for arbitrary $d : \mathrm{Fin}\,1 \to \mathbb{N}$.
* **Concrete non-vacuous witnesses over $\mathbb{C}$**:
  - `Papers.arxiv_2101_03576.cyclotomicQHarmonicLimit_one_two_one_witness`,
    `Papers.arxiv_2101_03576.cyclotomicQHarmonicLimit_two_three_two_witness`: depth-$2$ limit
    witnesses $\xi([1, 2]) + \xi([2, 1]) = -\frac{1}{3}\pi^3 i$ and $\xi([2, 3]) + \xi([3, 2]) = 0$.
  - `Papers.arxiv_2101_03576.cyclicSumConjecture_witness_t1_n6`,
    `Papers.arxiv_2101_03576.cyclicSumConjecture_witness_t2_n7`: nonvanishing cyclotomic
    cyclic-sum witnesses at $(t, n) = (1, 6)$ with $d = (1, 0)$ and $(t, n) = (2, 7)$ with
    $d = (0, 0, 0)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.03576`, Section 1):
- Corollary 1.1 (``):
  `Papers.arxiv_2101_03576.tendsto_cyclotomicQHarmonic_one_two_one_add_symm`,
  `Papers.arxiv_2101_03576.cyclotomicQHarmonicLimit_one_two_one_add_symm`,
  `Papers.arxiv_2101_03576.tendsto_cyclotomicQHarmonic_two_three_two_add_symm`,
  `Papers.arxiv_2101_03576.cyclotomicQHarmonicLimit_two_three_two_add_symm`.
- Conjecture 1.1 (`Cyclic-sum`):
  `Papers.arxiv_2101_03576.cyclicInterleave`,
  `Papers.arxiv_2101_03576.cyclicInterleave_def`,
  `Papers.arxiv_2101_03576.cyclicInterleave_zero`,
  `Papers.arxiv_2101_03576.cyclicInterleave_succ`,
  `Papers.arxiv_2101_03576.cyclicInterleave_one_zero`,
  `Papers.arxiv_2101_03576.cyclicInterleave_one_one`,
  `Papers.arxiv_2101_03576.cyclicInterleave_const_zero`,
  `Papers.arxiv_2101_03576.length_cyclicInterleave_self`,
  `Papers.arxiv_2101_03576.sum_cyclicInterleave_self`,
  `Papers.arxiv_2101_03576.CyclicSumConjecturePartOne`,
  `Papers.arxiv_2101_03576.cyclicSumConjecturePartOne_def`,
  `Papers.arxiv_2101_03576.CyclicSumConjecturePartTwo`,
  `Papers.arxiv_2101_03576.cyclicSumConjecturePartTwo_def`,
  `Papers.arxiv_2101_03576.CyclicSumConjecture`,
  `Papers.arxiv_2101_03576.cyclicSumConjecture_def`.
- Remarks following Conjecture 1.1 (lines 169–170):
  `Papers.arxiv_2101_03576.cyclicSumConjecturePartOne_one`,
  `Papers.arxiv_2101_03576.cyclicSumConjecturePartTwo_one`,
  `Papers.arxiv_2101_03576.cyclicSumConjecturePartOne_const_zero`,
  `Papers.arxiv_2101_03576.cyclicSumConjecturePartTwo_const_zero`,
  `Papers.arxiv_2101_03576.cyclicSumConjecturePartOne_zero`,
  `Papers.arxiv_2101_03576.cyclicSumConjecturePartTwo_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_03576

open MultipleZeta Filter Finset
open scoped Fin.NatCast Topology

section SymmetricCyclotomicLimits

private lemma tendsto_complex_choose_add_mul_factorial_div_pow (j k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦
        (((n + j).choose k : ℕ) : ℂ) * (k.factorial : ℂ) / (n : ℂ) ^ k)
      Filter.atTop (nhds 1) := by
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_choose_add_mul_factorial_div_pow j k)
  rw [Complex.ofReal_one] at h
  exact h.congr fun n ↦ by simp only [Function.comp_apply]; push_cast; rfl

private lemma tendsto_complex_one_div_natCast :
    Filter.Tendsto (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ)) Filter.atTop (nhds 0) := by
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [Complex.ofReal_zero] at h
  exact h.congr fun n ↦ by simp only [Function.comp_apply]; push_cast; rfl

private lemma two_le_of_mem_replicate_two_three_two (a b : ℕ) :
    ∀ c ∈ List.replicate a 2 ++ [3] ++ List.replicate b 2, 2 ≤ c := by
  intro c hc
  simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hc
  rcases hc with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega

/-- Asymptotic convergence of the symmetric $(1^a, 2, 1^b)$ cyclotomic $q$-harmonic pair at
$e^{2\pi i / n}$: for all $a, b \in \mathbb{N}$,
$z_n(\{1\}^a, 2, \{1\}^b; e^{2\pi i / n}) + z_n(\{1\}^b, 2, \{1\}^a; e^{2\pi i / n}) \to
  -\frac{(-2\pi i)^{a + b + 2}}{(a + b + 3)!}$ as $n \to \infty$. -/
theorem tendsto_cyclotomicQHarmonic_one_two_one_add_symm (a b : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦
        cyclotomicQHarmonic n (List.replicate a 1 ++ [2] ++ List.replicate b 1)
          (Complex.exp (2 * Real.pi * Complex.I / n)) +
        cyclotomicQHarmonic n (List.replicate b 1 ++ [2] ++ List.replicate a 1)
          (Complex.exp (2 * Real.pi * Complex.I / n)))
      Filter.atTop
      (nhds (-((-(2 * Real.pi * Complex.I)) ^ (a + b + 2) / ((a + b + 3).factorial : ℂ)))) := by
  have hlim := ((tendsto_const_nhds (x := -(1 / ((a + b + 3).factorial : ℂ)))).mul
      (tendsto_complex_choose_add_mul_factorial_div_pow 1 (a + b + 3))).mul
    (tendsto_natCast_mul_one_sub_exp_root.pow (a + b + 2))
  have hval : (-(1 / ((a + b + 3).factorial : ℂ)) * 1) *
      (-(2 * Real.pi * Complex.I)) ^ (a + b + 2) =
      -((-(2 * Real.pi * Complex.I)) ^ (a + b + 2) / ((a + b + 3).factorial : ℂ)) := by ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n (by omega)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac0 : ((a + b + 3).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [cyclotomicQHarmonic_one_two_one_add_symm_of_pos (by omega) hζ a b, mul_pow,
    show a + b + 3 = (a + b + 2) + 1 by rfl, pow_succ]
  field_simp [hn0, hfac0]

/-- Exact evaluation of the symmetric $(1^a, 2, 1^b)$ cyclotomic $q$-harmonic limit sum: for all
$a, b \in \mathbb{N}$,
$\xi(\{1\}^a, 2, \{1\}^b) + \xi(\{1\}^b, 2, \{1\}^a) =
  -\frac{(-2\pi i)^{a + b + 2}}{(a + b + 3)!}$. -/
theorem cyclotomicQHarmonicLimit_one_two_one_add_symm (a b : ℕ) :
    cyclotomicQHarmonicLimit (List.replicate a 1 ++ [2] ++ List.replicate b 1) +
        cyclotomicQHarmonicLimit (List.replicate b 1 ++ [2] ++ List.replicate a 1) =
      -((-(2 * Real.pi * Complex.I)) ^ (a + b + 2) / ((a + b + 3).factorial : ℂ)) :=
  tendsto_nhds_unique
    ((PaperLib.MultipleZeta.tendsto_cyclotomicQHarmonic_replicate_one_two_replicate_one
        a b).add
      (PaperLib.MultipleZeta.tendsto_cyclotomicQHarmonic_replicate_one_two_replicate_one
        b a))
    (tendsto_cyclotomicQHarmonic_one_two_one_add_symm a b)

/-- Asymptotic vanishing of the symmetric $(2^a, 3, 2^b)$ cyclotomic $q$-harmonic pair at
$e^{2\pi i / n}$: for all $a, b \in \mathbb{N}$,
$z_n(\{2\}^a, 3, \{2\}^b; e^{2\pi i / n}) + z_n(\{2\}^b, 3, \{2\}^a; e^{2\pi i / n}) \to 0$
as $n \to \infty$. -/
theorem tendsto_cyclotomicQHarmonic_two_three_two_add_symm (a b : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦
        cyclotomicQHarmonic n (List.replicate a 2 ++ [3] ++ List.replicate b 2)
          (Complex.exp (2 * Real.pi * Complex.I / n)) +
        cyclotomicQHarmonic n (List.replicate b 2 ++ [3] ++ List.replicate a 2)
          (Complex.exp (2 * Real.pi * Complex.I / n)))
      Filter.atTop (nhds 0) := by
  let k := 2 * (a + b) + 3
  have hlim := (((tendsto_const_nhds (x := (-1 : ℂ) ^ (a + b) /
      (((a + b + 2 : ℕ) : ℂ) * (k.factorial : ℂ)))).mul tendsto_complex_one_div_natCast).mul
      (tendsto_complex_choose_add_mul_factorial_div_pow (a + b + 1) k)).mul
    (tendsto_natCast_mul_one_sub_exp_root.pow k)
  rw [mul_zero, zero_mul, zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n (by omega)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hab2 : ((a + b + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [cyclotomicQHarmonic_two_three_two_add_symm (by omega) hζ a b,
    show n + a + b + 1 = n + (a + b + 1) by omega,
    show 2 * (a + b) + 3 = k by rfl, mul_pow]
  field_simp [hn0, hab2, hfac0]

/-- Vanishing of the symmetric $(2^a, 3, 2^b)$ cyclotomic $q$-harmonic limit sum: for all
$a, b \in \mathbb{N}$, $\xi(\{2\}^a, 3, \{2\}^b) + \xi(\{2\}^b, 3, \{2\}^a) = 0$. -/
theorem cyclotomicQHarmonicLimit_two_three_two_add_symm (a b : ℕ) :
    cyclotomicQHarmonicLimit (List.replicate a 2 ++ [3] ++ List.replicate b 2) +
        cyclotomicQHarmonicLimit (List.replicate b 2 ++ [3] ++ List.replicate a 2) =
      0 := by
  have h₁ := PaperLib.MultipleZeta.tendsto_cyclotomicQHarmonic_of_two_le
    (two_le_of_mem_replicate_two_three_two a b)
  have h₂ := PaperLib.MultipleZeta.tendsto_cyclotomicQHarmonic_of_two_le
    (two_le_of_mem_replicate_two_three_two b a)
  rw [← cyclotomicQHarmonicLimit_eq_of_tendsto h₁] at h₁
  rw [← cyclotomicQHarmonicLimit_eq_of_tendsto h₂] at h₂
  exact tendsto_nhds_unique (h₁.add h₂) (tendsto_cyclotomicQHarmonic_two_three_two_add_symm a b)

end SymmetricCyclotomicLimits

section CyclicSumConjectures

/-- Cyclic interleaved tuple
$(\{c\}^{d_j}, c + 1, \{c\}^{d_{j+1}}, c + 1, \dots, c + 1, \{c\}^{d_{j+m}})$
associated to base entry `c`, block-length profile `d : Fin (t + 1) → ℕ`, starting index
`j : Fin (t + 1)` (with shifts read modulo `t + 1`), and `m` occurrences of `c + 1`. -/
def cyclicInterleave (c : ℕ) {t : ℕ} (d : Fin (t + 1) → ℕ) (j : Fin (t + 1)) : ℕ → List ℕ
  | 0 => List.replicate (d j) c
  | m + 1 =>
      cyclicInterleave c d j m ++
        ((c + 1) :: List.replicate (d (j + ((m + 1 : ℕ) : Fin (t + 1)))) c)

/-- Explicit recursive definition of `Papers.arxiv_2101_03576.cyclicInterleave`. -/
theorem cyclicInterleave_def (c : ℕ) {t : ℕ} (d : Fin (t + 1) → ℕ) (j : Fin (t + 1)) (m : ℕ) :
    cyclicInterleave c d j m = match m with
      | 0 => List.replicate (d j) c
      | m' + 1 =>
          cyclicInterleave c d j m' ++
            ((c + 1) :: List.replicate (d (j + ((m' + 1 : ℕ) : Fin (t + 1)))) c) := by
  cases m <;> rfl

/-- Base step `m = 0` of `Papers.arxiv_2101_03576.cyclicInterleave`. -/
@[simp, grind =]
theorem cyclicInterleave_zero (c : ℕ) {t : ℕ} (d : Fin (t + 1) → ℕ) (j : Fin (t + 1)) :
    cyclicInterleave c d j 0 = List.replicate (d j) c := by
  rw [cyclicInterleave_def]

/-- Successor step `m + 1` of `Papers.arxiv_2101_03576.cyclicInterleave`. -/
@[simp, grind =]
theorem cyclicInterleave_succ (c : ℕ) {t : ℕ} (d : Fin (t + 1) → ℕ) (j : Fin (t + 1)) (m : ℕ) :
    cyclicInterleave c d j (m + 1) =
      cyclicInterleave c d j m ++
        ((c + 1) :: List.replicate (d (j + ((m + 1 : ℕ) : Fin (t + 1)))) c) := by
  rw [cyclicInterleave_def]

/-- Evaluation of `cyclicInterleave c d 0 1` for `d : Fin 2 → ℕ` as
`List.replicate (d 0) c ++ [c + 1] ++ List.replicate (d 1) c`. -/
theorem cyclicInterleave_one_zero (c : ℕ) (d : Fin 2 → ℕ) :
    cyclicInterleave c d 0 1 = List.replicate (d 0) c ++ [c + 1] ++ List.replicate (d 1) c := by
  have hidx : (0 : Fin 2) + ((1 : ℕ) : Fin 2) = 1 := by decide
  rw [cyclicInterleave_succ, cyclicInterleave_zero, hidx, List.append_assoc, List.singleton_append]

/-- Evaluation of `cyclicInterleave c d 1 1` for `d : Fin 2 → ℕ` as
`List.replicate (d 1) c ++ [c + 1] ++ List.replicate (d 0) c`. -/
theorem cyclicInterleave_one_one (c : ℕ) (d : Fin 2 → ℕ) :
    cyclicInterleave c d 1 1 = List.replicate (d 1) c ++ [c + 1] ++ List.replicate (d 0) c := by
  have hidx : (1 : Fin 2) + ((1 : ℕ) : Fin 2) = 0 := by decide
  rw [cyclicInterleave_succ, cyclicInterleave_zero, hidx, List.append_assoc, List.singleton_append]

/-- When all block lengths vanish, `cyclicInterleave c (fun _ ↦ 0) j m` reduces to
`List.replicate m (c + 1)`. -/
@[simp, grind =]
theorem cyclicInterleave_const_zero (c : ℕ) {t : ℕ} (j : Fin (t + 1)) (m : ℕ) :
    cyclicInterleave c (fun _ ↦ 0) j m = List.replicate m (c + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [cyclicInterleave_succ, ih, List.replicate_zero, ← List.replicate_succ']

private lemma fin_natCast_val {t : ℕ} (k : Fin (t + 1)) :
    ((k : ℕ) : Fin (t + 1)) = k :=
  Fin.ext (Nat.mod_eq_of_lt k.2)

/-- Full-period length of `Papers.arxiv_2101_03576.cyclicInterleave` at `m = t`:
$|\mathrm{cyclicInterleave}(c, d, j, t)| = \sum_{k=0}^t d_k + t$. -/
theorem length_cyclicInterleave_self (c : ℕ) {t : ℕ} (d : Fin (t + 1) → ℕ) (j : Fin (t + 1)) :
    (cyclicInterleave c d j t).length = (∑ k : Fin (t + 1), d k) + t := by
  have hgen : ∀ m : ℕ, (cyclicInterleave c d j m).length =
      (∑ k ∈ Finset.range (m + 1), d (j + ((k : ℕ) : Fin (t + 1)))) + m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [cyclicInterleave_succ, List.length_append, List.length_cons, List.length_replicate,
        ih, Finset.sum_range_succ _ (m + 1)]
      omega
  rw [hgen t]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ d (j + ((k : ℕ) : Fin (t + 1)))) (t + 1)]
  simp only [fin_natCast_val]
  exact Fintype.sum_equiv (Equiv.addLeft j) _ _ fun _ ↦ rfl

/-- Full-period weight of `Papers.arxiv_2101_03576.cyclicInterleave` at `m = t`:
$w(\mathrm{cyclicInterleave}(c, d, j, t)) = \sum_{k=0}^t c d_k + (c + 1) t$. -/
theorem sum_cyclicInterleave_self (c : ℕ) {t : ℕ} (d : Fin (t + 1) → ℕ) (j : Fin (t + 1)) :
    (cyclicInterleave c d j t).sum = (∑ k : Fin (t + 1), c * d k) + (c + 1) * t := by
  have hgen : ∀ m : ℕ, (cyclicInterleave c d j m).sum =
      (∑ k ∈ Finset.range (m + 1), c * d (j + ((k : ℕ) : Fin (t + 1)))) + (c + 1) * m := by
    intro m
    induction m with
    | zero =>
      rw [cyclicInterleave_zero, List.sum_replicate, smul_eq_mul, Finset.sum_range_one]
      simp only [Nat.cast_zero, add_zero, mul_zero]
      ring
    | succ m ih =>
      rw [cyclicInterleave_succ, List.sum_append, List.sum_cons, List.sum_replicate, smul_eq_mul,
        ih, Finset.sum_range_succ _ (m + 1)]
      ring
  rw [hgen t]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ c * d (j + ((k : ℕ) : Fin (t + 1)))) (t + 1)]
  simp only [fin_natCast_val]
  exact Fintype.sum_equiv (Equiv.addLeft j) _ _ fun _ ↦ rfl

/-- First cyclic-sum conjecture at parameters `(t, d)`: for $r = \sum_{j=0}^t d_j + 2t$, every
$n > r$, and every primitive $n$-th root of unity $\zeta \in \mathbb{C}$,
$\sum_{j=0}^t z_n(\{1\}^{d_j}, 2, \{1\}^{d_{j+1}}, 2, \dots, 2, \{1\}^{d_{j+t}}; \zeta) =
  \frac{(-1)^t}{n} \binom{n + t}{r + 1} (1 - \zeta)^r$. -/
def CyclicSumConjecturePartOne (t : ℕ) (d : Fin (t + 1) → ℕ) : Prop :=
  let r := (∑ j : Fin (t + 1), d j) + 2 * t
  ∀ n : ℕ, r < n → ∀ ζ : ℂ, IsPrimitiveRoot ζ n →
    (∑ j : Fin (t + 1), cyclotomicQHarmonic n (cyclicInterleave 1 d j t) ζ) =
      ((-1 : ℂ) ^ t / (n : ℂ)) * (((n + t).choose (r + 1) : ℕ) : ℂ) * (1 - ζ) ^ r

/-- Explicit definition of `Papers.arxiv_2101_03576.CyclicSumConjecturePartOne`. -/
theorem cyclicSumConjecturePartOne_def (t : ℕ) (d : Fin (t + 1) → ℕ) :
    CyclicSumConjecturePartOne t d ↔
      let r := (∑ j : Fin (t + 1), d j) + 2 * t
      ∀ n : ℕ, r < n → ∀ ζ : ℂ, IsPrimitiveRoot ζ n →
        (∑ j : Fin (t + 1), cyclotomicQHarmonic n (cyclicInterleave 1 d j t) ζ) =
          ((-1 : ℂ) ^ t / (n : ℂ)) * (((n + t).choose (r + 1) : ℕ) : ℂ) * (1 - ζ) ^ r :=
  Iff.rfl

/-- Second cyclic-sum conjecture at parameters `(t, d)`: for $r = \sum_{j=0}^t 2 d_j + 3t$, every
$n > r$, and every primitive $n$-th root of unity $\zeta \in \mathbb{C}$, the cyclic sum
$\sum_{j=0}^t z_n(\{2\}^{d_j}, 3, \{2\}^{d_{j+1}}, 3, \dots, 3, \{2\}^{d_{j+t}}; \zeta)$ belongs
to $(1 - \zeta)^r \mathbb{Q}$. -/
def CyclicSumConjecturePartTwo (t : ℕ) (d : Fin (t + 1) → ℕ) : Prop :=
  let r := (∑ j : Fin (t + 1), 2 * d j) + 3 * t
  ∀ n : ℕ, r < n → ∀ ζ : ℂ, IsPrimitiveRoot ζ n →
    ∃ q : ℚ,
      (∑ j : Fin (t + 1), cyclotomicQHarmonic n (cyclicInterleave 2 d j t) ζ) =
        (1 - ζ) ^ r * (q : ℂ)

/-- Explicit definition of `Papers.arxiv_2101_03576.CyclicSumConjecturePartTwo`. -/
theorem cyclicSumConjecturePartTwo_def (t : ℕ) (d : Fin (t + 1) → ℕ) :
    CyclicSumConjecturePartTwo t d ↔
      let r := (∑ j : Fin (t + 1), 2 * d j) + 3 * t
      ∀ n : ℕ, r < n → ∀ ζ : ℂ, IsPrimitiveRoot ζ n →
        ∃ q : ℚ,
          (∑ j : Fin (t + 1), cyclotomicQHarmonic n (cyclicInterleave 2 d j t) ζ) =
            (1 - ζ) ^ r * (q : ℂ) :=
  Iff.rfl

/-- Combined cyclic-sum conjecture asserting both `CyclicSumConjecturePartOne t d` and
`CyclicSumConjecturePartTwo t d` for all $t \in \mathbb{N}$ and $d : \mathrm{Fin}(t + 1) \to
\mathbb{N}$. -/
def CyclicSumConjecture : Prop :=
  (∀ t d, CyclicSumConjecturePartOne t d) ∧ (∀ t d, CyclicSumConjecturePartTwo t d)

/-- Explicit definition of `Papers.arxiv_2101_03576.CyclicSumConjecture`. -/
theorem cyclicSumConjecture_def :
    CyclicSumConjecture ↔
      (∀ t d, CyclicSumConjecturePartOne t d) ∧ (∀ t d, CyclicSumConjecturePartTwo t d) :=
  Iff.rfl

end CyclicSumConjectures

section ProvedCyclicSumSpecialCases

/-- Unconditional proof of `CyclicSumConjecturePartOne 1 d` for every pair
`d : Fin 2 → ℕ`. -/
theorem cyclicSumConjecturePartOne_one (d : Fin 2 → ℕ) : CyclicSumConjecturePartOne 1 d := by
  rw [cyclicSumConjecturePartOne_def]
  dsimp only
  intro n hn ζ hζ
  rw [Fin.sum_univ_two, Fin.sum_univ_two, cyclicInterleave_one_zero, cyclicInterleave_one_one]
  simp only [show 1 + 1 = 2 from rfl, mul_one, pow_one]
  rw [cyclotomicQHarmonic_one_two_one_add_symm_of_pos (by omega : 0 < n) hζ (d 0) (d 1)]
  ring

/-- Unconditional proof of `CyclicSumConjecturePartTwo 1 d` for every pair
`d : Fin 2 → ℕ`. -/
theorem cyclicSumConjecturePartTwo_one (d : Fin 2 → ℕ) : CyclicSumConjecturePartTwo 1 d := by
  rw [cyclicSumConjecturePartTwo_def]
  dsimp only
  intro n hn ζ hζ
  refine ⟨((-1 : ℚ) ^ (d 0 + d 1) / ((n : ℚ) * ((d 0 + d 1 + 2 : ℕ) : ℚ))) *
      (((n + d 0 + d 1 + 1).choose (2 * (d 0 + d 1) + 3) : ℕ) : ℚ), ?_⟩
  rw [Fin.sum_univ_two, cyclicInterleave_one_zero, cyclicInterleave_one_one]
  simp only [show 2 + 1 = 3 from rfl]
  rw [cyclotomicQHarmonic_two_three_two_add_symm (by omega : 0 < n) hζ (d 0) (d 1)]
  have hr : (∑ j : Fin 2, 2 * d j) + 3 * 1 = 2 * (d 0 + d 1) + 3 := by
    rw [Fin.sum_univ_two]; omega
  rw [hr]
  push_cast
  ring

/-- Unconditional proof of `CyclicSumConjecturePartOne t (fun _ ↦ 0)` for every
`t : ℕ`. -/
theorem cyclicSumConjecturePartOne_const_zero (t : ℕ) :
    CyclicSumConjecturePartOne t (fun _ ↦ 0) := by
  rw [cyclicSumConjecturePartOne_def]
  dsimp only
  intro n hn ζ hζ
  simp only [Finset.sum_const_zero, zero_add] at hn ⊢
  simp only [cyclicInterleave_const_zero, show 1 + 1 = 2 from rfl, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [cyclotomicQHarmonic_replicate_two (by omega : 0 < n) hζ t]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht1 : ((t + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
  field_simp [hn0, ht1]

/-- Unconditional proof of `CyclicSumConjecturePartTwo t (fun _ ↦ 0)` for every
`t : ℕ`. -/
theorem cyclicSumConjecturePartTwo_const_zero (t : ℕ) :
    CyclicSumConjecturePartTwo t (fun _ ↦ 0) := by
  rw [cyclicSumConjecturePartTwo_def]
  dsimp only
  intro n hn ζ hζ
  simp only [mul_zero, Finset.sum_const_zero, zero_add] at hn ⊢
  refine ⟨(1 / (n : ℚ) ^ 2) * ((((n + 2 * t + 1).choose (3 * t + 2) : ℕ) : ℚ) +
      (-1 : ℚ) ^ t * (((n + t).choose (3 * t + 2) : ℕ) : ℚ)), ?_⟩
  simp only [cyclicInterleave_const_zero, show 2 + 1 = 3 from rfl, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [cyclotomicQHarmonic_replicate_three (by omega : 0 < n) hζ t]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht1 : ((t + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
  push_cast
  field_simp [hn0, ht1]

/-- Unconditional proof of `CyclicSumConjecturePartOne 0 d` for every
`d : Fin 1 → ℕ`. -/
theorem cyclicSumConjecturePartOne_zero (d : Fin 1 → ℕ) : CyclicSumConjecturePartOne 0 d := by
  rw [cyclicSumConjecturePartOne_def]
  dsimp only
  intro n hn ζ hζ
  rw [Fin.sum_univ_one] at hn
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [mul_zero, add_zero, cyclicInterleave_zero, pow_zero] at hn ⊢
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact cyclotomicQHarmonic_replicate_one hn0 hζ (d 0)

/-- Unconditional proof of `CyclicSumConjecturePartTwo 0 d` for every
`d : Fin 1 → ℕ`. -/
theorem cyclicSumConjecturePartTwo_zero (d : Fin 1 → ℕ) : CyclicSumConjecturePartTwo 0 d := by
  rw [cyclicSumConjecturePartTwo_def]
  dsimp only
  intro n hn ζ hζ
  rw [Fin.sum_univ_one] at hn
  refine ⟨((-1 : ℚ) ^ d 0 / ((n : ℚ) * ((d 0 + 1 : ℕ) : ℚ))) *
      (((n + d 0).choose (2 * d 0 + 1) : ℕ) : ℚ), ?_⟩
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [mul_zero, add_zero, cyclicInterleave_zero] at hn ⊢
  rw [cyclotomicQHarmonic_replicate_two (by omega : 0 < n) hζ (d 0)]
  push_cast
  ring

end ProvedCyclicSumSpecialCases

section Witnesses

/-- Concrete depth-$2$ cyclotomic limit witness for $(a, b) = (1, 0)$:
$\xi([1, 2]) + \xi([2, 1]) = -\frac{1}{3} \pi^3 i$. -/
theorem cyclotomicQHarmonicLimit_one_two_one_witness :
    cyclotomicQHarmonicLimit [1, 2] + cyclotomicQHarmonicLimit [2, 1] =
      -(1 / 3 : ℂ) * Real.pi ^ 3 * Complex.I := by
  have h := cyclotomicQHarmonicLimit_one_two_one_add_symm 1 0
  simp only [List.replicate_one, List.replicate_zero, List.singleton_append, List.nil_append,
    List.append_nil, Nat.add_zero] at h
  have hpow : (-(2 * Real.pi * Complex.I)) ^ (1 + 2) = 8 * (Real.pi : ℂ) ^ 3 * Complex.I := by
    calc (-(2 * Real.pi * Complex.I)) ^ 3
      _ = -8 * (Real.pi : ℂ) ^ 3 * (Complex.I ^ 2 * Complex.I) := by ring
      _ = 8 * (Real.pi : ℂ) ^ 3 * Complex.I := by rw [Complex.I_sq]; ring
  rw [h, hpow, show ((1 : ℕ) + 3).factorial = 24 by decide]
  push_cast
  ring

/-- Concrete depth-$2$ cyclotomic limit witness for $(a, b) = (1, 0)$:
$\xi([2, 3]) + \xi([3, 2]) = 0$. -/
theorem cyclotomicQHarmonicLimit_two_three_two_witness :
    cyclotomicQHarmonicLimit [2, 3] + cyclotomicQHarmonicLimit [3, 2] = 0 :=
  cyclotomicQHarmonicLimit_two_three_two_add_symm 1 0

/-- Concrete nonvanishing cyclic-sum witness at $t = 1$, $d = (1, 0)$, $n = 6$, and
$\zeta = e^{2\pi i / 6}$ (satisfying $0 < r < n$ for both $r = 3$ and $r = 5$). -/
theorem cyclicSumConjecture_witness_t1_n6 :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 6)
    (∑ j : Fin 2, cyclotomicQHarmonic 6 (cyclicInterleave 1 ![1, 0] j 1) ζ) =
        -(35 / 6 : ℂ) * (1 - ζ) ^ 3 ∧
      (∑ j : Fin 2, cyclotomicQHarmonic 6 (cyclicInterleave 1 ![1, 0] j 1) ζ) ≠ 0 ∧
      (∑ j : Fin 2, cyclotomicQHarmonic 6 (cyclicInterleave 2 ![1, 0] j 1) ζ) =
        (1 - ζ) ^ 5 * ((-28 / 9 : ℚ) : ℂ) ∧
      (∑ j : Fin 2, cyclotomicQHarmonic 6 (cyclicInterleave 2 ![1, 0] j 1) ζ) ≠ 0 := by
  intro ζ
  have hζ : IsPrimitiveRoot ζ 6 := Complex.isPrimitiveRoot_exp 6 (by decide)
  have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr (hζ.ne_one (by decide)).symm
  have h₁ : (∑ j : Fin 2, cyclotomicQHarmonic 6 (cyclicInterleave 1 ![1, 0] j 1) ζ) =
      -(35 / 6 : ℂ) * (1 - ζ) ^ 3 := by
    have hp := cyclicSumConjecturePartOne_one ![1, 0] 6
      (by simp [Fin.sum_univ_two]) ζ hζ
    rw [hp, Fin.sum_univ_two]
    norm_num [Nat.choose]
  have h₂ : (∑ j : Fin 2, cyclotomicQHarmonic 6 (cyclicInterleave 2 ![1, 0] j 1) ζ) =
      (1 - ζ) ^ 5 * ((-28 / 9 : ℚ) : ℂ) := by
    rw [Fin.sum_univ_two, cyclicInterleave_one_zero, cyclicInterleave_one_one]
    simp only [show 2 + 1 = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [cyclotomicQHarmonic_two_three_two_add_symm (by decide : 0 < 6) hζ 1 0]
    norm_num [Nat.choose]
    ring
  refine ⟨h₁, ?_, h₂, ?_⟩
  · rw [h₁]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 h1ζ)
  · rw [h₂]
    exact mul_ne_zero (pow_ne_zero 5 h1ζ) (by norm_num)

/-- Concrete nonvanishing cyclic-sum witness at $t = 2$, $d = (0, 0, 0)$, $n = 7$, and
$\zeta = e^{2\pi i / 7}$ (satisfying $0 < r < n$ for both $r = 4$ and $r = 6$). -/
theorem cyclicSumConjecture_witness_t2_n7 :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)
    (∑ j : Fin 3, cyclotomicQHarmonic 7 (cyclicInterleave 1 (fun _ ↦ 0) j 2) ζ) =
        18 * (1 - ζ) ^ 4 ∧
      (∑ j : Fin 3, cyclotomicQHarmonic 7 (cyclicInterleave 1 (fun _ ↦ 0) j 2) ζ) ≠ 0 ∧
      (∑ j : Fin 3, cyclotomicQHarmonic 7 (cyclicInterleave 2 (fun _ ↦ 0) j 2) ζ) =
        (1 - ζ) ^ 6 * ((72 / 7 : ℚ) : ℂ) ∧
      (∑ j : Fin 3, cyclotomicQHarmonic 7 (cyclicInterleave 2 (fun _ ↦ 0) j 2) ζ) ≠ 0 := by
  intro ζ
  have hζ : IsPrimitiveRoot ζ 7 := Complex.isPrimitiveRoot_exp 7 (by decide)
  have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr (hζ.ne_one (by decide)).symm
  have h₁ : (∑ j : Fin 3, cyclotomicQHarmonic 7 (cyclicInterleave 1 (fun _ ↦ 0) j 2) ζ) =
      18 * (1 - ζ) ^ 4 := by
    have hp := cyclicSumConjecturePartOne_const_zero 2 7 (by simp) ζ hζ
    rw [hp]
    dsimp only
    simp only [Finset.sum_const_zero, zero_add]
    norm_num [Nat.choose]
  have h₂ : (∑ j : Fin 3, cyclotomicQHarmonic 7 (cyclicInterleave 2 (fun _ ↦ 0) j 2) ζ) =
      (1 - ζ) ^ 6 * ((72 / 7 : ℚ) : ℂ) := by
    simp only [cyclicInterleave_const_zero, show 2 + 1 = 3 from rfl, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [cyclotomicQHarmonic_replicate_three (by decide : 0 < 7) hζ 2]
    norm_num [Nat.choose]
    ring
  refine ⟨h₁, ?_, h₂, ?_⟩
  · rw [h₁]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 h1ζ)
  · rw [h₂]
    exact mul_ne_zero (pow_ne_zero 6 h1ζ) (by norm_num)

end Witnesses

end Papers.arxiv_2101_03576
