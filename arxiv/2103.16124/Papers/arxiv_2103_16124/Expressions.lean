module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Takao Komatsu,
   "Generalized hypergeometric Bernoulli numbers", arXiv:2103.16124,
   https://arxiv.org/abs/2103.16124, DOI: https://doi.org/10.1007/s13398-021-01042-2. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import Papers.arxiv_2103_16124.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Composition Expressions for Generalized Hypergeometric Bernoulli Numbers and Polynomials

This module formalizes Section 5 of Chakraborty and Komatsu, *Generalized hypergeometric Bernoulli
numbers* (`main.tex`, `arXiv:2103.16124`, lines 419–509) under
standard Lean axioms:

1. **Positive- and weak-composition coefficient sums**: `hypergeomPosCompSum` ($T_r(k)$ over
   positive compositions of length $r$ of $k$) and `hypergeomWeakCompSum` ($\widetilde{T}_r(k)$
   over weak compositions of length $r$ of $k$), their boundary evaluations, the hockey-stick
   bridge $\sum_{r=0}^k \binom{k + 1}{r + 1} \widetilde{T}_r(k) = \sum_{r=0}^k T_r(k)$, and the
   closed composition formulas for Howard's hypergeometric Bernoulli numbers $B_{N, n}$.
2. **Explicit expansions of $B_{N, n, \chi}(x)$ and $B_{N, n, \chi}$**: expressions in terms of
   $T_r(k)$ and character power sums $S_{n - k}(x), S_{n - k}$, and alternative expressions with
   binomial factors $\binom{k + 1}{r + 1} \widetilde{T}_r(k)$.
3. **Modulus-one trivial-character specializations and counterexamples**: exact $f = 1$ expansions
   for $B_{N, n, \mathbf{1}}$ together with rational counterexamples at $N = 1, n = 1$ separating
   $B_{1, 1, \mathbf{1}} = 1 / 2$ from Howard's $B_{1, 1} = -1 / 2$.

## Main declarations

- `Papers.arxiv_2103_16124.hypergeomPosCompSum`, `Papers.arxiv_2103_16124.hypergeomWeakCompSum`,
  `Papers.arxiv_2103_16124.sum_range_hypergeomPosCompSum_eq`,
  `Papers.arxiv_2103_16124.bernoulliHypergeom_eq_factorial_mul_sum_posCompSum`,
  `Papers.arxiv_2103_16124.sum_range_choose_mul_hypergeomWeakCompSum_eq`,
  `Papers.arxiv_2103_16124.bernoulliHypergeom_eq_factorial_mul_sum_weakCompSum`
- `Papers.arxiv_2103_16124.eval_hypergeomBernoulliPoly_eq_sum_hypergeomPosCompSum`,
  `Papers.arxiv_2103_16124.hypergeomBernoulliPoly_eq_sum_hypergeomPosCompSum`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_eq_sum_hypergeomPosCompSum`
- `Papers.arxiv_2103_16124.eval_hypergeomBernoulliPoly_eq_sum_hypergeomWeakCompSum`,
  `Papers.arxiv_2103_16124.hypergeomBernoulliPoly_eq_sum_hypergeomWeakCompSum`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_eq_sum_hypergeomWeakCompSum`
- `Papers.arxiv_2103_16124.hypergeomBernoulli_one_modOne_eq_sum_posCompSum`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_one_modOne_ne_sum_posCompSum`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_one_modOne_eq_sum_weakCompSum`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_one_modOne_ne_sum_weakCompSum`

## Source correspondence

- `main.tex` (`arXiv:2103.16124`):
  - Section 5, definition of $T_r(k)$ (`main.tex:432–435`):
    `hypergeomPosCompSum`, `hypergeomPosCompSum_zero_left`, `hypergeomPosCompSum_zero_zero`,
    `hypergeomPosCompSum_zero_succ`, `hypergeomPosCompSum_succ_zero`,
    `hypergeomPosCompSum_zero_right`
  - Section 5, Theorem 1 (Eqs. (5.1)–(5.2), `main.tex:423–459`):
    `eval_hypergeomBernoulliPoly_eq_sum_hypergeomPosCompSum`,
    `hypergeomBernoulliPoly_eq_sum_hypergeomPosCompSum`,
    `hypergeomBernoulli_eq_sum_hypergeomPosCompSum`
  - Section 5, Remark following Theorem 1 (`main.tex:440–445`, citing `[AK1, Proposition 1 (4)]`):
    `sum_range_hypergeomPosCompSum_eq`, `bernoulliHypergeom_eq_factorial_mul_sum_posCompSum`,
    `hypergeomBernoulli_one_modOne_eq_sum_posCompSum`,
    `hypergeomBernoulli_one_modOne_ne_sum_posCompSum`
  - Section 5, definition of $\widetilde{T}_r(k)$ (`main.tex:472–475`):
    `hypergeomWeakCompSum`, `hypergeomWeakCompSum_zero_left`, `hypergeomWeakCompSum_zero_zero`,
    `hypergeomWeakCompSum_zero_succ`, `hypergeomWeakCompSum_zero_right`
  - Section 5, Theorem 2 (Eqs. (5.3)–(5.4), `main.tex:463–508`):
    `sum_range_choose_mul_hypergeomWeakCompSum_eq`,
    `eval_hypergeomBernoulliPoly_eq_sum_hypergeomWeakCompSum`,
    `hypergeomBernoulliPoly_eq_sum_hypergeomWeakCompSum`,
    `hypergeomBernoulli_eq_sum_hypergeomWeakCompSum`
  - Section 5, Remark following Theorem 2 (`main.tex:480–485`, citing `[AK1, Proposition 1 (5)]`):
    `bernoulliHypergeom_eq_factorial_mul_sum_weakCompSum`,
    `hypergeomBernoulli_one_modOne_eq_sum_weakCompSum`,
    `hypergeomBernoulli_one_modOne_ne_sum_weakCompSum`

## Formalization notes

In the remarks at `main.tex:440–445` and `main.tex:480–485`, specializing Eq. (5.1) and
Eq. (5.3) to the trivial character $\chi = \mathbf{1}$ of modulus $f = 1$ keeps every
$S_{n - k} = 1$ summand ($0 \le k \le n$), yielding $B_{N, n, \mathbf{1}} = B_{N, n}(1)$, whereas
the single $k = n$ formulas of `[AK1, Proposition 1 (4)–(5)]` evaluate Howard's $B_{N, n}$; at
$N = 1, n = 1$, $B_{1, 1, \mathbf{1}} = 1 / 2 \ne -1 / 2 = B_{1, 1}$. Both the valid formulas for
`Bernoulli.bernoulliHypergeom`, the exact $f = 1$ reductions for `hypergeomBernoulli`, and the
rational counterexamples are formalized below; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_16124

open Finset

section CompositionSums

/-- Positive-composition coefficient sum $T_r(k)$:
`(-N!)^r * ∑ K ∈ posCompositionsOfLength r k, ∏ i ∈ K, ((N + i)!)⁻¹`. -/
noncomputable def hypergeomPosCompSum (N r k : ℕ) : ℚ :=
  (-(N.factorial : ℚ)) ^ r *
    ∑ K ∈ Combinatorics.posCompositionsOfLength r k,
      (K.map fun i ↦ ((N + i).factorial : ℚ)⁻¹).prod

/-- Definitional formula for `hypergeomPosCompSum`. -/
theorem hypergeomPosCompSum_def (N r k : ℕ) :
    hypergeomPosCompSum N r k =
      (-(N.factorial : ℚ)) ^ r *
        ∑ K ∈ Combinatorics.posCompositionsOfLength r k,
          (K.map fun i ↦ ((N + i).factorial : ℚ)⁻¹).prod := by
  rfl

/-- Zero-length positive-composition sum: $T_0(0) = 1$ and $T_0(k) = 0$ for $k \ge 1$. -/
theorem hypergeomPosCompSum_zero_left (N k : ℕ) :
    hypergeomPosCompSum N 0 k = if k = 0 then 1 else 0 := by
  rw [hypergeomPosCompSum_def, pow_zero, one_mul, Combinatorics.posCompositionsOfLength_zero_left]
  split_ifs <;> simp

/-- Value of `hypergeomPosCompSum` at $r = 0$ and $k = 0$: $T_0(0) = 1$. -/
@[simp]
theorem hypergeomPosCompSum_zero_zero (N : ℕ) :
    hypergeomPosCompSum N 0 0 = 1 := by
  simp [hypergeomPosCompSum_zero_left]

/-- Vanishing of `hypergeomPosCompSum` at $r = 0$ and positive weight $k + 1$:
$T_0(k + 1) = 0$. -/
@[simp]
theorem hypergeomPosCompSum_zero_succ (N k : ℕ) :
    hypergeomPosCompSum N 0 (k + 1) = 0 := by
  simp [hypergeomPosCompSum_zero_left]

/-- Vanishing of `hypergeomPosCompSum` at positive length $r + 1$ and weight $0$:
$T_{r + 1}(0) = 0$. -/
@[simp]
theorem hypergeomPosCompSum_succ_zero (N r : ℕ) :
    hypergeomPosCompSum N (r + 1) 0 = 0 := by
  rw [hypergeomPosCompSum_def, Combinatorics.posCompositionsOfLength_zero_right]
  simp

/-- Weight-zero evaluation of `hypergeomPosCompSum`: $T_r(0) = 1$ if $r = 0$ and $0$ otherwise. -/
theorem hypergeomPosCompSum_zero_right (N r : ℕ) :
    hypergeomPosCompSum N r 0 = if r = 0 then 1 else 0 := by
  cases r <;> simp

/-- Weak-composition coefficient sum $\widetilde{T}_r(k)$:
`(-N!)^r * ∑ K ∈ weakCompositions r k, ∏ i ∈ K, ((N + i)!)⁻¹`. -/
noncomputable def hypergeomWeakCompSum (N r k : ℕ) : ℚ :=
  (-(N.factorial : ℚ)) ^ r *
    ∑ K ∈ Combinatorics.weakCompositions r k,
      (K.map fun i ↦ ((N + i).factorial : ℚ)⁻¹).prod

/-- Definitional formula for `hypergeomWeakCompSum`. -/
theorem hypergeomWeakCompSum_def (N r k : ℕ) :
    hypergeomWeakCompSum N r k =
      (-(N.factorial : ℚ)) ^ r *
        ∑ K ∈ Combinatorics.weakCompositions r k,
          (K.map fun i ↦ ((N + i).factorial : ℚ)⁻¹).prod := by
  rfl

/-- Zero-length weak-composition sum: $\widetilde{T}_0(0) = 1$ and $\widetilde{T}_0(k) = 0$ for
$k \ge 1$. -/
theorem hypergeomWeakCompSum_zero_left (N k : ℕ) :
    hypergeomWeakCompSum N 0 k = if k = 0 then 1 else 0 := by
  rw [hypergeomWeakCompSum_def, pow_zero, one_mul, Combinatorics.weakCompositions_zero_left]
  split_ifs <;> simp

/-- Value of `hypergeomWeakCompSum` at $r = 0$ and $k = 0$: $\widetilde{T}_0(0) = 1$. -/
@[simp]
theorem hypergeomWeakCompSum_zero_zero (N : ℕ) :
    hypergeomWeakCompSum N 0 0 = 1 := by
  simp [hypergeomWeakCompSum_zero_left]

/-- Vanishing of `hypergeomWeakCompSum` at $r = 0$ and positive weight $k + 1$:
$\widetilde{T}_0(k + 1) = 0$. -/
@[simp]
theorem hypergeomWeakCompSum_zero_succ (N k : ℕ) :
    hypergeomWeakCompSum N 0 (k + 1) = 0 := by
  simp [hypergeomWeakCompSum_zero_left]

/-- Weight-zero evaluation of `hypergeomWeakCompSum`: $\widetilde{T}_r(0) = (-1)^r$. -/
theorem hypergeomWeakCompSum_zero_right (N r : ℕ) :
    hypergeomWeakCompSum N r 0 = (-1 : ℚ) ^ r := by
  rw [hypergeomWeakCompSum_def, Combinatorics.weakCompositions_zero_right, Finset.sum_singleton,
    List.map_replicate, List.prod_replicate, add_zero, ← mul_pow,
    neg_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr N.factorial_ne_zero)]

private lemma list_map_div_factorial_prod (N : ℕ) (K : List ℕ) :
    (K.map fun i ↦ (N.factorial : ℚ) / ((N + i).factorial : ℚ)).prod =
      (N.factorial : ℚ) ^ K.length * (K.map fun i ↦ ((N + i).factorial : ℚ)⁻¹).prod := by
  induction K with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    rw [ih, div_eq_mul_inv]
    ring

/-- Cleared-factorial identity expressing Howard's hypergeometric Bernoulli number $B_{N, k}$ as
$k! \sum_{r=0}^k T_r(k)$. -/
theorem sum_range_hypergeomPosCompSum_eq (N k : ℕ) :
    (k.factorial : ℚ) * ∑ r ∈ Finset.range (k + 1), hypergeomPosCompSum N r k =
      Bernoulli.bernoulliHypergeom N k := by
  rw [Bernoulli.bernoulliHypergeom_def,
    Combinatorics.coeff_invOfUnit_eq_posCompositionSignedSum
      (PowerSeries.constantCoeff_hypergeomExpTail (R := ℚ) N) k,
    Combinatorics.posCompositionSignedSum_def,
    Combinatorics.sum_posCompositions_eq_sum_posCompositionsOfLength]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hypergeomPosCompSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  have hlen : K.length = r := (Combinatorics.mem_posCompositionsOfLength_iff.mp hK).1
  simp_rw [PowerSeries.coeff_hypergeomExpTail, Algebra.algebraMap_self, RingHom.id_apply]
  rw [list_map_div_factorial_prod, hlen, ← mul_assoc, ← mul_pow, neg_one_mul]

/-- Closed positive-composition formula for Howard's hypergeometric Bernoulli numbers (`1 ≤ n`):
$B_{N, n} = n! \sum_{r=1}^n T_r(n)$. -/
theorem bernoulliHypergeom_eq_factorial_mul_sum_posCompSum (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Bernoulli.bernoulliHypergeom N n =
      (n.factorial : ℚ) * ∑ r ∈ Finset.Icc 1 n, hypergeomPosCompSum N r n := by
  rw [← sum_range_hypergeomPosCompSum_eq N n,
    Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ n + 1),
    hypergeomPosCompSum_zero_left, ite_eq_right_iff.mpr (by omega), zero_add]
  rfl

private lemma hypergeomPosCompSum_eq_sum_choose_weakCompSum (N l k : ℕ) :
    hypergeomPosCompSum N l k =
      ∑ r ∈ Finset.range (l + 1), (l.choose r : ℚ) * hypergeomWeakCompSum N r k := by
  let F : PowerSeries ℚ := PowerSeries.hypergeomExpTail ℚ N
  let w : PowerSeries ℚ := F - 1
  have hw0 : PowerSeries.constantCoeff w = 0 := by
    simp [w, F]
  have hpow : (-w) ^ l = (-F + 1 : PowerSeries ℚ) ^ l := by
    congr 1
    simp [w, sub_eq_add_neg, add_comm]
  have hexp :
      ((-w) ^ l : PowerSeries ℚ) =
        ∑ r ∈ Finset.range (l + 1), (l.choose r : ℚ) • ((-1 : ℚ) ^ r • F ^ r) := by
    rw [hpow, (Commute.all (-F) (1 : PowerSeries ℚ)).add_pow l]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul F, mul_pow, PowerSeries.smul_eq_C_mul,
      PowerSeries.smul_eq_C_mul, map_natCast]
    have hc1 : ((-1 : PowerSeries ℚ) ^ r) = PowerSeries.C ((-1 : ℚ) ^ r) := by
      simp
    rw [hc1]
    ring
  have hc := congr_arg (PowerSeries.coeff k) hexp
  have hcoeff_lhs : PowerSeries.coeff k ((-w) ^ l) = hypergeomPosCompSum N l k := by
    have hnw : (-w) ^ l = (-1 : ℚ) ^ l • w ^ l := by
      rw [PowerSeries.smul_eq_C_mul, neg_eq_neg_one_mul w, mul_pow, map_pow, map_neg, map_one]
    rw [hnw, PowerSeries.coeff_smul, smul_eq_mul,
      Combinatorics.coeff_pow_powerSeries_eq_sum_posCompositionsOfLength hw0 l k,
      hypergeomPosCompSum_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hlen : K.length = l := (Combinatorics.mem_posCompositionsOfLength_iff.mp hK).1
    have hpos : ∀ i ∈ K, 1 ≤ i := (Combinatorics.mem_posCompositionsOfLength_iff.mp hK).2.1
    have hmap : K.map (fun i ↦ PowerSeries.coeff i w) =
        K.map (fun i ↦ (N.factorial : ℚ) / ((N + i).factorial : ℚ)) := by
      refine List.map_congr_left fun i hi ↦ ?_
      have hi0 : i ≠ 0 := by have := hpos i hi; omega
      simp [w, F, hi0]
    rw [hmap, list_map_div_factorial_prod, hlen, ← mul_assoc, ← mul_pow, neg_one_mul]
  have hcoeff_rhs :
      PowerSeries.coeff k
          (∑ r ∈ Finset.range (l + 1), (l.choose r : ℚ) • ((-1 : ℚ) ^ r • F ^ r)) =
        ∑ r ∈ Finset.range (l + 1), (l.choose r : ℚ) * hypergeomWeakCompSum N r k := by
    simp only [map_sum, PowerSeries.coeff_smul, smul_eq_mul,
      Combinatorics.coeff_pow_powerSeries_eq_sum_weakCompositions]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    rw [hypergeomWeakCompSum_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hlen : K.length = r := (Combinatorics.mem_weakCompositions_iff.mp hK).1
    have hmap : K.map (fun i ↦ PowerSeries.coeff i F) =
        K.map (fun i ↦ (N.factorial : ℚ) / ((N + i).factorial : ℚ)) := by
      refine List.map_congr_left fun i _ ↦ ?_
      simp [F]
    rw [hmap, list_map_div_factorial_prod, hlen, ← mul_assoc, ← mul_pow, neg_one_mul]
  rw [hcoeff_lhs, hcoeff_rhs] at hc
  exact hc

/-- Hockey-stick identity relating weak- and positive-composition coefficient sums:
$\sum_{r=0}^k \binom{k + 1}{r + 1} \widetilde{T}_r(k) = \sum_{l=0}^k T_l(k)$. -/
theorem sum_range_choose_mul_hypergeomWeakCompSum_eq (N k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), ((k + 1).choose (r + 1) : ℚ) * hypergeomWeakCompSum N r k =
      ∑ l ∈ Finset.range (k + 1), hypergeomPosCompSum N l k := by
  symm
  calc
    ∑ l ∈ Finset.range (k + 1), hypergeomPosCompSum N l k
        = ∑ l ∈ Finset.range (k + 1),
            ∑ r ∈ Finset.range (l + 1), (l.choose r : ℚ) * hypergeomWeakCompSum N r k := by
          refine Finset.sum_congr rfl fun l _ ↦
            hypergeomPosCompSum_eq_sum_choose_weakCompSum N l k
    _ = ∑ l ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (k + 1),
            if r ≤ l then (l.choose r : ℚ) * hypergeomWeakCompSum N r k else 0 := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          rw [← Finset.sum_filter,
            show (Finset.range (k + 1)).filter (fun r ↦ r ≤ l) = Finset.range (l + 1) by
              ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    _ = ∑ r ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k + 1),
            if r ≤ l then (l.choose r : ℚ) * hypergeomWeakCompSum N r k else 0 :=
          Finset.sum_comm
    _ = ∑ r ∈ Finset.range (k + 1), ((k + 1).choose (r + 1) : ℚ) * hypergeomWeakCompSum N r k := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.sum_filter,
            show (Finset.range (k + 1)).filter (fun l ↦ r ≤ l) = Finset.Icc r k by
              ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega,
            ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_Icc_choose k r]

/-- Closed weak-composition formula for Howard's hypergeometric Bernoulli numbers (`1 ≤ n`):
$B_{N, n} = n! \sum_{r=1}^n \binom{n + 1}{r + 1} \widetilde{T}_r(n)$. -/
theorem bernoulliHypergeom_eq_factorial_mul_sum_weakCompSum (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Bernoulli.bernoulliHypergeom N n =
      (n.factorial : ℚ) *
        ∑ r ∈ Finset.Icc 1 n, ((n + 1).choose (r + 1) : ℚ) * hypergeomWeakCompSum N r n := by
  rw [← sum_range_hypergeomPosCompSum_eq N n, ← sum_range_choose_mul_hypergeomWeakCompSum_eq N n,
    Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ n + 1), hypergeomWeakCompSum_zero_left,
    ite_eq_right_iff.mpr (by omega), mul_zero, zero_add]
  rfl

end CompositionSums

section Section5Expressions

variable {f : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Positive-composition expression for evaluations of `hypergeomBernoulliPoly`:
$B_{N, n, \chi}(x) = \sum_{k=0}^n \frac{k!}{f^{N - k}} \binom{n}{k}
\left(\sum_{r=0}^k T_r(k)\right) S_{n - k}(x)$. -/
theorem eval_hypergeomBernoulliPoly_eq_sum_hypergeomPosCompSum [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) (x : R) :
    (hypergeomBernoulliPoly χ N n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R ((k.factorial : ℚ) / (f : ℚ) ^ ((N : ℤ) - k)) * (n.choose k : R) *
          (∑ r ∈ Finset.range (k + 1), algebraMap ℚ R (hypergeomPosCompSum N r k)) *
            (powerSumPoly χ (n - k)).eval x := by
  rw [eval_hypergeomBernoulliPoly_eq_sum_aeval_bernoulliHypergeom]
  have hterm :
      (algebraMap ℚ R ((f : ℚ) ^ ((n : ℤ) - N)) *
          ∑ a ∈ Finset.Icc 1 f,
            χ (a : ZMod f) * Polynomial.aeval (algebraMap ℚ R (f : ℚ)⁻¹ * (x + (a : R)))
              (Polynomial.bernoulliHypergeom N n)) =
        ∑ a ∈ Finset.Icc 1 f, ∑ k ∈ Finset.range (n + 1),
          algebraMap ℚ R ((k.factorial : ℚ) / (f : ℚ) ^ ((N : ℤ) - k)) * (n.choose k : R) *
            (∑ r ∈ Finset.range (k + 1), algebraMap ℚ R (hypergeomPosCompSum N r k)) *
              (χ (a : ZMod f) * (x + (a : R)) ^ (n - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Polynomial.aeval_bernoulliHypergeom_eq_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hf0 : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
    have hfpow :
        algebraMap ℚ R ((f : ℚ) ^ ((n : ℤ) - N)) *
            algebraMap ℚ R (f : ℚ)⁻¹ ^ (n - k) =
          algebraMap ℚ R (((f : ℚ) ^ ((N : ℤ) - k))⁻¹) := by
      rw [← map_pow, ← map_mul, inv_pow, ← zpow_natCast (f : ℚ) (n - k), ← zpow_neg,
        ← zpow_add₀ hf0, ← zpow_neg]
      congr 2
      omega
    have hBk := congr_arg (algebraMap ℚ R) (sum_range_hypergeomPosCompSum_eq N k)
    simp only [map_mul, map_sum, map_natCast] at hBk
    rw [mul_pow, ← hBk, ← map_sum]
    calc
      algebraMap ℚ R ((f : ℚ) ^ ((n : ℤ) - N)) *
            (χ (a : ZMod f) * ((n.choose k : R) *
              ((k.factorial : R) *
                algebraMap ℚ R (∑ r ∈ Finset.range (k + 1), hypergeomPosCompSum N r k)) *
              (algebraMap ℚ R (f : ℚ)⁻¹ ^ (n - k) * (x + (a : R)) ^ (n - k))))
          = ((k.factorial : R) *
              (algebraMap ℚ R ((f : ℚ) ^ ((n : ℤ) - N)) *
                algebraMap ℚ R (f : ℚ)⁻¹ ^ (n - k))) * (n.choose k : R) *
              algebraMap ℚ R (∑ r ∈ Finset.range (k + 1), hypergeomPosCompSum N r k) *
              (χ (a : ZMod f) * (x + (a : R)) ^ (n - k)) := by ring
      _ = _ := by
            rw [hfpow, ← map_natCast (algebraMap ℚ R) k.factorial, ← map_mul, ← div_eq_mul_inv,
              map_sum]
  rw [hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, eval_powerSumPoly]

/-- Positive-composition expression in `Polynomial R` for `hypergeomBernoulliPoly`:
$B_{N, n, \chi}(X) = \sum_{k=0}^n \frac{k!}{f^{N - k}} \binom{n}{k}
\left(\sum_{r=0}^k T_r(k)\right) S_{n - k}(X)$. -/
theorem hypergeomBernoulliPoly_eq_sum_hypergeomPosCompSum [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) :
    hypergeomBernoulliPoly χ N n =
      ∑ k ∈ Finset.range (n + 1),
        (algebraMap ℚ R ((k.factorial : ℚ) / (f : ℚ) ^ ((N : ℤ) - k)) * (n.choose k : R) *
          ∑ r ∈ Finset.range (k + 1), algebraMap ℚ R (hypergeomPosCompSum N r k)) •
            powerSumPoly χ (n - k) := by
  have h := eval_hypergeomBernoulliPoly_eq_sum_hypergeomPosCompSum
    (χ.ringHomComp Polynomial.C) N n Polynomial.X
  simp_rw [← map_hypergeomBernoulliPoly χ Polynomial.C, ← map_powerSumPoly χ Polynomial.C,
    Polynomial.eval_map, Polynomial.eval₂_C_X] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.smul_eq_C_mul, map_mul, map_mul, map_sum, Polynomial.C_eq_natCast]
  simp_rw [RingHom.map_rat_algebraMap]

/-- Positive-composition expression for `hypergeomBernoulli`:
$B_{N, n, \chi} = \sum_{k=0}^n \frac{k!}{f^{N - k}} \binom{n}{k}
\left(\sum_{r=0}^k T_r(k)\right) S_{n - k}$. -/
theorem hypergeomBernoulli_eq_sum_hypergeomPosCompSum [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) :
    hypergeomBernoulli χ N n =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R ((k.factorial : ℚ) / (f : ℚ) ^ ((N : ℤ) - k)) * (n.choose k : R) *
          (∑ r ∈ Finset.range (k + 1), algebraMap ℚ R (hypergeomPosCompSum N r k)) *
            powerSum χ (n - k) := by
  simpa only [eval_zero_hypergeomBernoulliPoly, eval_zero_powerSumPoly] using
    eval_hypergeomBernoulliPoly_eq_sum_hypergeomPosCompSum χ N n 0

/-- Weak-composition expression for evaluations of `hypergeomBernoulliPoly`:
$B_{N, n, \chi}(x) = \sum_{k=0}^n \frac{k!}{f^{N - k}} \binom{n}{k}
\left(\sum_{r=0}^k \binom{k + 1}{r + 1} \widetilde{T}_r(k)\right) S_{n - k}(x)$. -/
theorem eval_hypergeomBernoulliPoly_eq_sum_hypergeomWeakCompSum [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) (x : R) :
    (hypergeomBernoulliPoly χ N n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R ((k.factorial : ℚ) / (f : ℚ) ^ ((N : ℤ) - k)) * (n.choose k : R) *
          (∑ r ∈ Finset.range (k + 1),
            ((k + 1).choose (r + 1) : R) *
              algebraMap ℚ R (hypergeomWeakCompSum N r k)) *
            (powerSumPoly χ (n - k)).eval x := by
  rw [eval_hypergeomBernoulliPoly_eq_sum_hypergeomPosCompSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h := congr_arg (algebraMap ℚ R) (sum_range_choose_mul_hypergeomWeakCompSum_eq N k)
  simp only [map_sum, map_mul, map_natCast] at h
  rw [h]

/-- Weak-composition expression in `Polynomial R` for `hypergeomBernoulliPoly`:
$B_{N, n, \chi}(X) = \sum_{k=0}^n \frac{k!}{f^{N - k}} \binom{n}{k}
\left(\sum_{r=0}^k \binom{k + 1}{r + 1} \widetilde{T}_r(k)\right) S_{n - k}(X)$. -/
theorem hypergeomBernoulliPoly_eq_sum_hypergeomWeakCompSum [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) :
    hypergeomBernoulliPoly χ N n =
      ∑ k ∈ Finset.range (n + 1),
        (algebraMap ℚ R ((k.factorial : ℚ) / (f : ℚ) ^ ((N : ℤ) - k)) * (n.choose k : R) *
          ∑ r ∈ Finset.range (k + 1),
            ((k + 1).choose (r + 1) : R) *
              algebraMap ℚ R (hypergeomWeakCompSum N r k)) •
            powerSumPoly χ (n - k) := by
  rw [hypergeomBernoulliPoly_eq_sum_hypergeomPosCompSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h := congr_arg (algebraMap ℚ R) (sum_range_choose_mul_hypergeomWeakCompSum_eq N k)
  simp only [map_sum, map_mul, map_natCast] at h
  rw [h]

/-- Weak-composition expression for `hypergeomBernoulli`:
$B_{N, n, \chi} = \sum_{k=0}^n \frac{k!}{f^{N - k}} \binom{n}{k}
\left(\sum_{r=0}^k \binom{k + 1}{r + 1} \widetilde{T}_r(k)\right) S_{n - k}$. -/
theorem hypergeomBernoulli_eq_sum_hypergeomWeakCompSum [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) :
    hypergeomBernoulli χ N n =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R ((k.factorial : ℚ) / (f : ℚ) ^ ((N : ℤ) - k)) * (n.choose k : R) *
          (∑ r ∈ Finset.range (k + 1),
            ((k + 1).choose (r + 1) : R) *
              algebraMap ℚ R (hypergeomWeakCompSum N r k)) *
            powerSum χ (n - k) := by
  simpa only [eval_zero_hypergeomBernoulliPoly, eval_zero_powerSumPoly] using
    eval_hypergeomBernoulliPoly_eq_sum_hypergeomWeakCompSum χ N n 0

end Section5Expressions

section Section5ModOneRepairs

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Modulus-one specialization of the positive-composition expansion for
`hypergeomBernoulli (1 : DirichletCharacter R 1) N n`:
$B_{N, n, \mathbf{1}} = \sum_{k=0}^n k! \binom{n}{k} \sum_{r=0}^k T_r(k)$. -/
theorem hypergeomBernoulli_one_modOne_eq_sum_posCompSum (N n : ℕ) :
    hypergeomBernoulli (1 : DirichletCharacter R 1) N n =
      ∑ k ∈ Finset.range (n + 1),
        (k.factorial : R) * (n.choose k : R) *
          ∑ r ∈ Finset.range (k + 1), algebraMap ℚ R (hypergeomPosCompSum N r k) := by
  have h := hypergeomBernoulli_eq_sum_hypergeomPosCompSum (1 : DirichletCharacter R 1) N n
  simp only [Nat.cast_one, one_zpow, div_one, map_natCast, powerSum_modOne, mul_one] at h
  exact h

/-- Counterexample in `ℚ` at $N = 1, n = 1$ separating $B_{1, 1, \mathbf{1}} = 1 / 2$ from
Howard's positive-composition sum $1! \sum_{r=1}^1 T_r(1) = -1 / 2$. -/
theorem hypergeomBernoulli_one_modOne_ne_sum_posCompSum :
    hypergeomBernoulli (1 : DirichletCharacter ℚ 1) 1 1 ≠
      ((1 : ℕ).factorial : ℚ) * ∑ r ∈ Finset.Icc 1 1, hypergeomPosCompSum 1 r 1 := by
  rw [← bernoulliHypergeom_eq_factorial_mul_sum_posCompSum 1 le_rfl]
  norm_num [hypergeomBernoulli_one_one_modOne, Bernoulli.bernoulliHypergeom_one_right]

/-- Modulus-one specialization of the weak-composition expansion for
`hypergeomBernoulli (1 : DirichletCharacter R 1) N n`:
$B_{N, n, \mathbf{1}} = \sum_{k=0}^n k! \binom{n}{k}
\sum_{r=0}^k \binom{k + 1}{r + 1} \widetilde{T}_r(k)$. -/
theorem hypergeomBernoulli_one_modOne_eq_sum_weakCompSum (N n : ℕ) :
    hypergeomBernoulli (1 : DirichletCharacter R 1) N n =
      ∑ k ∈ Finset.range (n + 1),
        (k.factorial : R) * (n.choose k : R) *
          ∑ r ∈ Finset.range (k + 1),
            ((k + 1).choose (r + 1) : R) *
              algebraMap ℚ R (hypergeomWeakCompSum N r k) := by
  simpa only [Nat.cast_one, one_zpow, div_one, map_natCast, powerSum_modOne, mul_one] using
    hypergeomBernoulli_eq_sum_hypergeomWeakCompSum (1 : DirichletCharacter R 1) N n

/-- Counterexample in `ℚ` at $N = 1, n = 1$ separating $B_{1, 1, \mathbf{1}} = 1 / 2$ from
Howard's weak-composition sum $1! \sum_{r=1}^1 \binom{2}{r + 1} \widetilde{T}_r(1) = -1 / 2$. -/
theorem hypergeomBernoulli_one_modOne_ne_sum_weakCompSum :
    hypergeomBernoulli (1 : DirichletCharacter ℚ 1) 1 1 ≠
      ((1 : ℕ).factorial : ℚ) *
        ∑ r ∈ Finset.Icc 1 1,
          ((1 + 1).choose (r + 1) : ℚ) * hypergeomWeakCompSum 1 r 1 := by
  rw [← bernoulliHypergeom_eq_factorial_mul_sum_weakCompSum 1 le_rfl]
  norm_num [hypergeomBernoulli_one_one_modOne, Bernoulli.bernoulliHypergeom_one_right]

end Section5ModOneRepairs

end Papers.arxiv_2103_16124
