module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manik Dhar, "The Kakeya Set Conjecture for
   $\mathbb{Z}/N\mathbb{Z}$ for general $N$", arXiv:2110.14889 (v3),
   https://arxiv.org/abs/2110.14889, DOI: https://doi.org/10.19086/aic.2024.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Papers.arxiv_2110_14889.CrankKronecker
public import Papers.arxiv_2110_14889.CyclotomicReduction
public import Papers.arxiv_2110_14889.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.PadicValNat
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Torus Vandermonde LU Factorization, Rank Bounds, and Projective Row Restriction

Formalizes Lemma 3.6, Lemma 3.7, and Appendix A (Lemma A.1, Theorem A.2, and the proof of
Lemma 3.6) of Manik Dhar, *"The Kakeya Set Conjecture for $\mathbb{Z}/N\mathbb{Z}$ for general
$N$"* (`arXiv:2110.14889v3`), under standard Lean axioms:

- Explicit integral polynomial LU factorization $V_m = L_m D_m$ over $\mathbb{Z}[z]$ for the
  Vandermonde power matrix $V_m(i, j) = z^{ij}$, with unit lower-triangular $L_m, L_m^{-1}$ over
  $\mathbb{Z}[z]$ and upper-triangular $D_m$ having diagonal $\prod_{i=0}^{j-1} (z^j - z^i)$
  (`vandermondePolyMat`, `vandermondeLowerMat`, `vandermondeLowerInvMat`, `vandermondeUpperMat`,
  `vandermondePolyMat_eq_mul`, `exists_vandermondePolyMat_lu_decomp`, Lemma A.1).
- Lucas's theorem modulo $p$ and its base-$p$ digit dominance criterion (`lucas_choose_modEq`,
  `lucas_choose_digit_expansion_modEq`, `lucas_choose_ne_zero_iff`, Theorem A.2).
- Lower bounds on the $\mathbb{F}_p$-rank of the torus Vandermonde matrix $M_{p^\ell, n}$ over
  $\overline{T}_\ell = \mathbb{F}_p[z]/\langle z^{p^\ell} - 1 \rangle$ for all $\ell \ge 2$
  (`polyRank_vandermondeZModMat_ge`, `polyRank_vandermondeZModMat_ge_realBinom`, Lemma 3.6) and
  at $\ell = 1$ (`polyRank_vandermondeZModMat_ell_one_ge`), together with a counterexample at
  $\ell = 1, n = 1$ (`vandermondeZModMat_ell_one_counterexample`).
- Equality of $\mathbb{F}_p$-rank when restricting rows of $M_{p^\ell, n}$ to projective
  representatives $\mathbb{P}(\mathbb{Z}/p^\ell\mathbb{Z})^{n-1}$
  (`polyRank_vandermondeZMod_projective`, Lemma 3.7).

## Main declarations

- `vandermondePolyMat`, `vandermondeLowerMat`, `vandermondeLowerInvMat`, `vandermondeUpperMat`,
  `vandermondePolyMat_eq_mul`, `exists_vandermondePolyMat_lu_decomp`
- `lucas_choose_modEq`, `lucas_choose_digit_expansion_modEq`, `lucas_choose_ne_zero_iff`
- `vandermondeZModMat_ell_one_counterexample`, `appendix_intermediate_ineq_counterexample`,
  `polyRank_vandermondeZModMat_ell_one_ge`, `polyRank_vandermondeZModMat_ge`,
  `polyRank_vandermondeZModMat_ge_realBinom`
- `substPow`, `substPow_vandermondeZModMat`, `polyRank_vandermondeZMod_projective`

## Source correspondence

- Lemma A.1 (`appendix.tex:13-22`): `vandermondePolyMat_eq_mul`,
  `exists_vandermondePolyMat_lu_decomp`
- Theorem A.2 (`appendix.tex:36-41`): `lucas_choose_modEq`,
  `lucas_choose_digit_expansion_modEq`, `lucas_choose_ne_zero_iff`
- Lemma 3.6 (`body.tex:301-304`, `appendix.tex:43-72`):
  `polyRank_vandermondeZModMat_ge`, `polyRank_vandermondeZModMat_ge_realBinom`,
  `polyRank_vandermondeZModMat_ell_one_ge`, `vandermondeZModMat_ell_one_counterexample`,
  `appendix_intermediate_ineq_counterexample`
- Lemma 3.7 (`body.tex:309-317`): `substPow`,
  `substPow_vandermondeZModMat`, `polyRank_vandermondeZMod_projective`

## Formalization Notes

In `arXiv:2110.14889v3`, Lemma 3.6 (`body.tex:301-304`, `appendix.tex:43-72`) states
$\mathrm{rank}_{\mathbb{F}_p} M_{p^\ell, n} \ge \lceil \binom{p^\ell \ell^{-1} + n}{n} \rceil$
without restricting to $\ell \ge 2$. At $\ell = 1, n = 1$, $M_{p, 1}$ has $p$ columns, so
$\mathrm{rank}_{\mathbb{F}_p} M_{p, 1} = p < p + 1 = \lceil \binom{p + 1}{1} \rceil$ for every
prime $p$ (`vandermondeZModMat_ell_one_counterexample`). Moreover, in `appendix.tex:69`, the
intermediate inequality $\lceil p^\ell / \ell \rceil (\ell - (\ell - 1)/p) \le p^\ell - 1$ does
not hold at $(\ell, p) = (2, 3)$ ($25/3 > 8$), although the exact $3$-adic valuation sum satisfies
$\sum_r E(j_r) \le 7 < 9$ (`appendix_intermediate_ineq_counterexample`). Consequently, Lemma 3.6
holds verbatim for all $\ell \ge 2$ and all primes $p$ (`polyRank_vandermondeZModMat_ge`,
`polyRank_vandermondeZModMat_ge_realBinom`), while for $\ell = 1$ the sharp bound is
$\binom{p - 1 + n}{n}$ (`polyRank_vandermondeZModMat_ell_one_ge`).
-/

public section

namespace Papers.arxiv_2110_14889

open Finset Matrix Polynomial

section VandermondeLU

/-- The $m \times m$ polynomial Vandermonde power matrix $V_m(i, j) = X^{ij}$ over
$\mathbb{Z}[X]$. -/
@[nolint defsWithUnderscore]
noncomputable def vandermondePolyMat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ[X] :=
  Matrix.of fun i j ↦ Polynomial.X ^ (i.1 * j.1)

/-- The $(i, j)$ entry of `vandermondePolyMat m` is $X^{ij}$. -/
@[simp]
theorem vandermondePolyMat_apply (m : ℕ) (i j : Fin m) :
    vandermondePolyMat m i j = Polynomial.X ^ (i.1 * j.1) := by
  rfl

private def homSym {R : Type*} [CommRing R] (y : ℕ → R) : ℕ → ℕ → R
  | 0, _ => 1
  | d + 1, 0 => y 0 * homSym y d 0
  | d + 1, k + 1 => homSym y (d + 1) k + y (k + 1) * homSym y d (k + 1)

private lemma pow_eq_sum_homSym_mul_prod {R : Type*} [CommRing R] (y : ℕ → R) (Y : R) :
    ∀ i : ℕ, Y ^ i =
      ∑ k ∈ Finset.range (i + 1), homSym y (i - k) k * ∏ r ∈ Finset.range k, (Y - y r) := by
  intro i
  induction i with
  | zero => simp [homSym]
  | succ i ih =>
    let P : ℕ → R := fun k ↦ ∏ r ∈ Finset.range k, (Y - y r)
    have hPY : ∀ k : ℕ, P k * Y = P (k + 1) + y k * P k := by
      intro k
      simp only [P, Finset.prod_range_succ]
      ring
    have hmul : Y ^ (i + 1) =
        (∑ k ∈ Finset.range (i + 1), homSym y (i - k) k * P (k + 1)) +
          ∑ k ∈ Finset.range (i + 1), (y k * homSym y (i - k) k) * P k := by
      rw [pow_succ, ih, Finset.sum_mul]
      have hsplit : ∀ k ∈ Finset.range (i + 1),
          homSym y (i - k) k * P k * Y =
            homSym y (i - k) k * P (k + 1) + (y k * homSym y (i - k) k) * P k := by
        intro k _
        rw [mul_assoc, hPY k]
        ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    change Y ^ (i + 1) = ∑ k ∈ Finset.range (i + 2), homSym y (i + 1 - k) k * P k
    rw [hmul, Finset.sum_range_succ _ i, Finset.sum_range_succ' _ i]
    rw [Finset.sum_range_succ' (fun k ↦ homSym y (i + 1 - k) k * P k) (i + 1)]
    rw [Finset.sum_range_succ (fun k ↦ homSym y (i + 1 - (k + 1)) (k + 1) * P (k + 1)) i]
    have hmid : (∑ k ∈ Finset.range i, homSym y (i + 1 - (k + 1)) (k + 1) * P (k + 1)) =
        (∑ k ∈ Finset.range i, homSym y (i - k) k * P (k + 1)) +
          ∑ k ∈ Finset.range i, (y (k + 1) * homSym y (i - (k + 1)) (k + 1)) * P (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlt : k < i := Finset.mem_range.mp hk
      have hsub1 : i + 1 - (k + 1) = (i - (k + 1)) + 1 := by omega
      have hsub2 : i - k = (i - (k + 1)) + 1 := by omega
      rw [hsub1, hsub2, homSym]
      ring
    have hbot : homSym y (i + 1 - 0) 0 = y 0 * homSym y (i - 0) 0 := by
      rw [Nat.sub_zero, Nat.sub_zero, homSym]
    rw [hmid, hbot]
    simp only [Nat.sub_self, homSym]
    ring

/-- The unit lower-triangular factor $L_m$ over $\mathbb{Z}[X]$ in the LU factorization of
`vandermondePolyMat m`. -/
@[nolint defsWithUnderscore]
noncomputable def vandermondeLowerMat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ[X] :=
  Matrix.of fun i k ↦
    if k.1 ≤ i.1 then homSym (fun r ↦ (Polynomial.X : ℤ[X]) ^ r) (i.1 - k.1) k.1 else 0

/-- Diagonal entries of `vandermondeLowerMat m` are equal to $1$. -/
@[simp]
theorem vandermondeLowerMat_diag (m : ℕ) (i : Fin m) :
    vandermondeLowerMat m i i = 1 := by
  simp [vandermondeLowerMat, homSym]

/-- Entries of `vandermondeLowerMat m` strictly above the diagonal vanish. -/
theorem vandermondeLowerMat_eq_zero_of_lt {m : ℕ} {i j : Fin m} (hij : i < j) :
    vandermondeLowerMat m i j = 0 := by
  simp [vandermondeLowerMat, not_le.mpr hij]

/-- The unit lower-triangular inverse $L_m^{-1}$ of `vandermondeLowerMat m` over $\mathbb{Z}[X]$,
defined by the truncated Neumann series $\sum_{t=0}^{m-1} (I - L_m)^t$. -/
@[nolint defsWithUnderscore]
noncomputable def vandermondeLowerInvMat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ[X] :=
  ∑ t ∈ Finset.range m, (1 - vandermondeLowerMat m) ^ t

private lemma strictLower_pow_eq_zero {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ[X]}
    (hM : ∀ i j : Fin m, i.1 ≤ j.1 → M i j = 0) :
    ∀ (t : ℕ) (i j : Fin m), i.1 < j.1 + t → (M ^ t) i j = 0 := by
  intro t
  induction t with
  | zero =>
    intro i j hij
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [hne]
  | succ t ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkj : k.1 ≤ j.1
    · rw [hM k j hkj, mul_zero]
    · rw [ih i k (by omega), zero_mul]

private lemma one_sub_vandermondeLowerMat_eq_zero {m : ℕ} (i j : Fin m) (hij : i.1 ≤ j.1) :
    (1 - vandermondeLowerMat m) i j = 0 := by
  rcases eq_or_lt_of_le hij with heq | hlt
  · have hij_eq : i = j := Fin.ext heq
    subst hij_eq
    simp
  · have hne : i ≠ j := Fin.ne_of_lt hlt
    simp [hne, vandermondeLowerMat_eq_zero_of_lt hlt]

private lemma one_sub_vandermondeLowerMat_pow_self (m : ℕ) :
    (1 - vandermondeLowerMat m) ^ m = 0 :=
  Matrix.ext fun i j ↦
    strictLower_pow_eq_zero one_sub_vandermondeLowerMat_eq_zero m i j (by omega)

/-- Diagonal entries of `vandermondeLowerInvMat m` are equal to $1$. -/
@[simp]
theorem vandermondeLowerInvMat_diag (m : ℕ) (i : Fin m) :
    vandermondeLowerInvMat m i i = 1 := by
  rw [vandermondeLowerInvMat, Matrix.sum_apply]
  have hm : 0 < m := Nat.zero_lt_of_lt i.2
  rw [Finset.sum_eq_single 0]
  · simp
  · intro t _ ht0
    exact strictLower_pow_eq_zero one_sub_vandermondeLowerMat_eq_zero t i i (by omega)
  · intro h0
    exact absurd (Finset.mem_range.mpr hm) h0

/-- Entries of `vandermondeLowerInvMat m` strictly above the diagonal vanish. -/
theorem vandermondeLowerInvMat_eq_zero_of_lt {m : ℕ} {i j : Fin m} (hij : i < j) :
    vandermondeLowerInvMat m i j = 0 := by
  rw [vandermondeLowerInvMat, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  exact strictLower_pow_eq_zero one_sub_vandermondeLowerMat_eq_zero t i j
    (lt_of_lt_of_le hij (Nat.le_add_right j.1 t))

/-- Left inverse identity $L_m^{-1} L_m = I_m$ over $\mathbb{Z}[X]$. -/
@[simp]
theorem vandermondeLowerInvMat_mul (m : ℕ) :
    vandermondeLowerInvMat m * vandermondeLowerMat m = 1 := by
  let M := 1 - vandermondeLowerMat m
  have hL : vandermondeLowerMat m = 1 - M := by simp [M]
  change (∑ t ∈ Finset.range m, M ^ t) * vandermondeLowerMat m = 1
  rw [hL, geom_sum_mul_neg M m, one_sub_vandermondeLowerMat_pow_self m, sub_zero]

/-- Right inverse identity $L_m L_m^{-1} = I_m$ over $\mathbb{Z}[X]$. -/
@[simp]
theorem vandermondeLowerMat_mul_inv (m : ℕ) :
    vandermondeLowerMat m * vandermondeLowerInvMat m = 1 := by
  let M := 1 - vandermondeLowerMat m
  have hL : vandermondeLowerMat m = 1 - M := by simp [M]
  have hcomm : Commute (1 - M) (∑ t ∈ Finset.range m, M ^ t) := by
    refine Commute.sum_right _ _ _ fun t _ ↦ ?_
    exact (Commute.one_left M).sub_left (Commute.refl M) |>.pow_right t
  change vandermondeLowerMat m * (∑ t ∈ Finset.range m, M ^ t) = 1
  rw [hL, hcomm.eq, geom_sum_mul_neg M m, one_sub_vandermondeLowerMat_pow_self m, sub_zero]

/-- The upper-triangular factor $D_m$ over $\mathbb{Z}[X]$ in the LU factorization of
`vandermondePolyMat m`, with $(k, j)$ entry $\prod_{r=0}^{k-1} (X^j - X^r)$. -/
@[nolint defsWithUnderscore]
noncomputable def vandermondeUpperMat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ[X] :=
  Matrix.of fun k j ↦ ∏ r ∈ Finset.range k.1, (Polynomial.X ^ j.1 - Polynomial.X ^ r)

/-- Explicit formula for the $(i, j)$ entry of `vandermondeUpperMat m`. -/
theorem vandermondeUpperMat_apply (m : ℕ) (i j : Fin m) :
    vandermondeUpperMat m i j =
      ∏ r ∈ Finset.range i.1, (Polynomial.X ^ j.1 - Polynomial.X ^ r) := by
  rfl

/-- Entries of `vandermondeUpperMat m` strictly below the diagonal vanish. -/
theorem vandermondeUpperMat_eq_zero_of_lt {m : ℕ} {i j : Fin m} (hji : j < i) :
    vandermondeUpperMat m i j = 0 := by
  rw [vandermondeUpperMat_apply]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hji) (sub_self _)

/-- The $j$-th diagonal entry of `vandermondeUpperMat m` is $\prod_{i=0}^{j-1} (X^j - X^i)$. -/
@[simp]
theorem vandermondeUpperMat_diag (m : ℕ) (j : Fin m) :
    vandermondeUpperMat m j j =
      ∏ i ∈ Finset.range j.1, (Polynomial.X ^ j.1 - Polynomial.X ^ i) := by
  rfl

/-- Explicit LU factorization $V_m = L_m D_m$ of `vandermondePolyMat m` over $\mathbb{Z}[X]$. -/
theorem vandermondePolyMat_eq_mul (m : ℕ) :
    vandermondePolyMat m = vandermondeLowerMat m * vandermondeUpperMat m := by
  refine Matrix.ext fun i j ↦ ?_
  rw [vandermondePolyMat_apply, Matrix.mul_apply]
  let y : ℕ → ℤ[X] := fun r ↦ Polynomial.X ^ r
  have hpow := pow_eq_sum_homSym_mul_prod y (Polynomial.X ^ j.1) i.1
  rw [mul_comm i.1 j.1, pow_mul, hpow]
  symm
  simp only [vandermondeLowerMat, vandermondeUpperMat, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ (if k ≤ i.1 then homSym y (i.1 - k) k else 0) *
      ∏ r ∈ Finset.range k, (Polynomial.X ^ j.1 - Polynomial.X ^ r)) m]
  have hsub : Finset.range (i.1 + 1) ⊆ Finset.range m :=
    Finset.range_mono (Nat.succ_le_of_lt i.2)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [hki, y]
  · intro k _ hk
    have hnot : ¬ k ≤ i.1 := fun hle ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    simp [hnot]

/-- Existence of a unit lower-triangular matrix $L_m$ over $\mathbb{Z}[X]$ with unit
lower-triangular inverse $L_m^{-1}$ over $\mathbb{Z}[X]$ and an upper-triangular matrix $D_m$
over $\mathbb{Z}[X]$ with diagonal entries $\prod_{i=0}^{j-1} (X^j - X^i)$ satisfying
$V_m = L_m D_m$. -/
theorem exists_vandermondePolyMat_lu_decomp (m : ℕ) :
    ∃ L L_inv D : Matrix (Fin m) (Fin m) ℤ[X],
      (∀ i : Fin m, L i i = 1) ∧
      (∀ i j : Fin m, i < j → L i j = 0) ∧
      (∀ i : Fin m, L_inv i i = 1) ∧
      (∀ i j : Fin m, i < j → L_inv i j = 0) ∧
      L * L_inv = 1 ∧
      L_inv * L = 1 ∧
      (∀ i j : Fin m, j < i → D i j = 0) ∧
      (∀ j : Fin m, D j j = ∏ i ∈ Finset.range j.1, (Polynomial.X ^ j.1 - Polynomial.X ^ i)) ∧
      vandermondePolyMat m = L * D := by
  exact ⟨vandermondeLowerMat m, vandermondeLowerInvMat m, vandermondeUpperMat m,
    vandermondeLowerMat_diag m, fun _ _ ↦ vandermondeLowerMat_eq_zero_of_lt,
    vandermondeLowerInvMat_diag m, fun _ _ ↦ vandermondeLowerInvMat_eq_zero_of_lt,
    vandermondeLowerMat_mul_inv m, vandermondeLowerInvMat_mul m,
    fun _ _ ↦ vandermondeUpperMat_eq_zero_of_lt, vandermondeUpperMat_diag m,
    vandermondePolyMat_eq_mul m⟩

end VandermondeLU

section LucasTheorem

/-- Lucas's theorem modulo a prime $p$ for natural numbers $a, b < p^m$:
$\binom{a}{b} \equiv \prod_{i=0}^{m-1} \binom{\lfloor a / p^i \rfloor \bmod p}
{\lfloor b / p^i \rfloor \bmod p} \pmod p$. -/
theorem lucas_choose_modEq (p : ℕ) [Fact p.Prime] {a b m : ℕ} (ha : a < p ^ m) (hb : b < p ^ m) :
    a.choose b ≡ (∏ i ∈ Finset.range m, (a / p ^ i % p).choose (b / p ^ i % p)) [MOD p] := by
  exact Choose.choose_modEq_prod_range_choose_nat ha hb

private lemma digit_sum_lt_pow {p : ℕ} :
    ∀ (m : ℕ) (d : ℕ → ℕ), (∀ i ∈ Finset.range m, d i < p) →
      (∑ i ∈ Finset.range m, d i * p ^ i) < p ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro d hd
    rw [Finset.sum_range_succ]
    have hlow : (∑ i ∈ Finset.range m, d i * p ^ i) < p ^ m :=
      ih d fun i hi ↦
        hd i (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hi) m.lt_succ_self))
    have hdm : d m + 1 ≤ p := hd m (Finset.mem_range.mpr m.lt_succ_self)
    calc
      (∑ i ∈ Finset.range m, d i * p ^ i) + d m * p ^ m
        < p ^ m + d m * p ^ m := Nat.add_lt_add_right hlow _
      _ = (d m + 1) * p ^ m := by ring
      _ ≤ p * p ^ m := Nat.mul_le_mul_right (p ^ m) hdm
      _ = p ^ (m + 1) := (pow_succ' p m).symm

private lemma digit_sum_div_mod {p m : ℕ} (hp : 1 < p) (d : ℕ → ℕ)
    (hd : ∀ i ∈ Finset.range m, d i < p) {j : ℕ} (hj : j < m) :
    (∑ i ∈ Finset.range m, d i * p ^ i) / p ^ j % p = d j := by
  have hp_pos : 0 < p := by omega
  have hpj_pos : 0 < p ^ j := Nat.pow_pos hp_pos
  have hsplit : (∑ i ∈ Finset.range m, d i * p ^ i) =
      (∑ i ∈ Finset.range j, d i * p ^ i) +
        p ^ j * (d j + p * ∑ t ∈ Finset.range (m - (j + 1)), d (j + 1 + t) * p ^ t) := by
    have hm_eq : m = j + 1 + (m - (j + 1)) := by omega
    conv_lhs => rw [hm_eq, Finset.sum_range_add, Finset.sum_range_succ]
    have hhigh : (∑ t ∈ Finset.range (m - (j + 1)), d (j + 1 + t) * p ^ (j + 1 + t)) =
        p ^ j * (p * ∑ t ∈ Finset.range (m - (j + 1)), d (j + 1 + t) * p ^ t) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [pow_add, pow_succ]
      ring
    rw [hhigh]
    ring
  have hlow : (∑ i ∈ Finset.range j, d i * p ^ i) < p ^ j :=
    digit_sum_lt_pow j d fun i hi ↦
      hd i (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hi) hj))
  rw [hsplit, Nat.add_mul_div_left _ _ hpj_pos, Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd j (Finset.mem_range.mpr hj))]

/-- Base-$p$ digit expansion form of Lucas's theorem modulo a prime $p$: if $0 \le a_i, b_i < p$
for $0 \le i \le k$, then $\binom{\sum_{i=0}^k a_i p^i}{\sum_{i=0}^k b_i p^i} \equiv
\prod_{i=0}^k \binom{a_i}{b_i} \pmod p$. -/
theorem lucas_choose_digit_expansion_modEq (p k : ℕ) [hp : Fact p.Prime] (a b : ℕ → ℕ)
    (ha : ∀ i ∈ Finset.range (k + 1), a i < p) (hb : ∀ i ∈ Finset.range (k + 1), b i < p) :
    (∑ i ∈ Finset.range (k + 1), a i * p ^ i).choose
        (∑ i ∈ Finset.range (k + 1), b i * p ^ i) ≡
      (∏ i ∈ Finset.range (k + 1), (a i).choose (b i)) [MOD p] := by
  have hA := digit_sum_lt_pow (k + 1) a ha
  have hB := digit_sum_lt_pow (k + 1) b hb
  refine (lucas_choose_modEq p hA hB).trans ?_
  have heq : (∏ i ∈ Finset.range (k + 1),
      ((∑ r ∈ Finset.range (k + 1), a r * p ^ r) / p ^ i % p).choose
        ((∑ r ∈ Finset.range (k + 1), b r * p ^ r) / p ^ i % p)) =
      ∏ i ∈ Finset.range (k + 1), (a i).choose (b i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_lt : i < k + 1 := Finset.mem_range.mp hi
    rw [digit_sum_div_mod hp.out.one_lt a ha hi_lt, digit_sum_div_mod hp.out.one_lt b hb hi_lt]
  rw [heq]

/-- For a prime $p$, the binomial coefficient $\binom{a}{b}$ is nonzero modulo $p$ if and only if
every base-$p$ digit of $b$ is at most the corresponding base-$p$ digit of $a$. -/
theorem lucas_choose_ne_zero_iff (p a b : ℕ) [hp : Fact p.Prime] :
    ((a.choose b : ℕ) : ZMod p) ≠ 0 ↔ ∀ i : ℕ, b / p ^ i % p ≤ a / p ^ i % p := by
  let m := a + b + 1
  have ha : a < p ^ m :=
    lt_of_lt_of_le (by omega : a < m) ((Nat.lt_pow_self hp.out.one_lt).le)
  have hb : b < p ^ m :=
    lt_of_lt_of_le (by omega : b < m) ((Nat.lt_pow_self hp.out.one_lt).le)
  have hmod := lucas_choose_modEq p ha hb
  have hzmod : ((a.choose b : ℕ) : ZMod p) =
      ∏ i ∈ Finset.range m, (((a / p ^ i % p).choose (b / p ^ i % p) : ℕ) : ZMod p) := by
    rw [← Nat.cast_prod, ZMod.natCast_eq_natCast_iff]
    exact hmod
  rw [hzmod, Finset.prod_ne_zero_iff]
  have hdigit_iff : ∀ {u v : ℕ}, u < p → (((u.choose v : ℕ) : ZMod p) ≠ 0 ↔ v ≤ u) := by
    intro u v hu
    constructor
    · intro hne
      by_contra hgt
      rw [Nat.choose_eq_zero_of_lt (not_le.mp hgt), Nat.cast_zero] at hne
      exact hne rfl
    · intro hvu hzero
      rw [ZMod.natCast_eq_zero_iff] at hzero
      have hfac : p ∣ u.factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial hvu, mul_assoc]
        exact dvd_mul_of_dvd_left hzero _
      have hdvd_le : ∀ w : ℕ, p ∣ w.factorial → p ≤ w := by
        intro w
        induction w with
        | zero =>
          exact fun h ↦ absurd (Nat.le_of_dvd Nat.one_pos h)
            (by have := hp.out.two_le; omega)
        | succ w ih =>
          rw [Nat.factorial_succ, hp.out.dvd_mul]
          rintro (hpw | hpf)
          · exact Nat.le_of_dvd (Nat.succ_pos w) hpw
          · exact (ih hpf).trans w.le_succ
      exact (hdvd_le u hfac).not_gt hu
  constructor
  · intro hall i
    by_cases hi : i < m
    · exact (hdigit_iff (Nat.mod_lt _ hp.out.pos)).mp (hall i (Finset.mem_range.mpr hi))
    · have hpow_b : b < p ^ i := hb.trans_le (Nat.pow_le_pow_right hp.out.pos (not_lt.mp hi))
      simp [Nat.div_eq_of_lt hpow_b]
  · intro hall i _
    exact (hdigit_iff (Nat.mod_lt _ hp.out.pos)).mpr (hall i)

end LucasTheorem

section VandermondeRankBound

private lemma zPowSubOne_zmod_eq (p ℓ : ℕ) [hp : Fact p.Prime] :
    zPowSubOne (ZMod p) p ℓ = Polynomial.X ^ (p ^ ℓ) - 1 := by
  let f := zPowSubOne (ZMod p) p ℓ
  let g : (ZMod p)[X] := Polynomial.X ^ (p ^ ℓ) - 1
  have hm_pos : 0 < p ^ ℓ := Nat.pow_pos hp.out.pos
  have : NeZero (p ^ ℓ) := ⟨Nat.ne_of_gt hm_pos⟩
  have hf : f.Monic := zPowSubOne_monic (ZMod p) hp.out.pos ℓ
  have hg : g.Monic := Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt hm_pos)
  have hmk1 : (Ideal.Quotient.mk (Ideal.span ({f} : Set (ZMod p)[X]))
      (Polynomial.X ^ (p ^ ℓ)) : TBar p ℓ) = 1 := by
    have ht := tBarZPow_nat p ℓ (p ^ ℓ)
    simpa [f] using ht
  have hdvd : f ∣ g := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mk (Ideal.span ({f} : Set (ZMod p)[X])) (Polynomial.X ^ (p ^ ℓ) - 1) = 0
    rw [map_sub, map_one, hmk1, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := fun h0 ↦ hg.ne_zero (by rw [hq, h0, mul_zero])
  have hdeg_f : f.natDegree = p ^ ℓ := natDegree_zPowSubOne (ZMod p) hp.out.pos ℓ
  have hdeg_g : g.natDegree = p ^ ℓ :=
    Polynomial.natDegree_X_pow_sub_C (n := p ^ ℓ) (a := (1 : ZMod p))
  have hdeg_mul : g.natDegree = f.natDegree + q.natDegree := by
    rw [hq, Polynomial.natDegree_mul hf.ne_zero hq0]
  have hdeg_q : q.natDegree = 0 := by omega
  have hq_C : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_q
  have hlc : q.coeff 0 = 1 := by
    have h1 : g.leadingCoeff = 1 := hg.leadingCoeff
    rw [hq, hq_C, Polynomial.leadingCoeff_mul, hf.leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C] at h1
    exact h1
  rw [hq_C, hlc, Polynomial.C_1, mul_one] at hq
  exact hq.symm

private def tensorPowMat {m : ℕ} {R : Type*} [CommRing R] (n : ℕ) (A : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin n → Fin m) (Fin n → Fin m) R :=
  Matrix.of fun i j ↦ ∏ r : Fin n, A (i r) (j r)

private lemma tensorPowMat_mul {m : ℕ} {R : Type*} [CommRing R] (n : ℕ)
    (A B : Matrix (Fin m) (Fin m) R) :
    tensorPowMat n (A * B) = tensorPowMat n A * tensorPowMat n B := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [tensorPowMat, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_mul_distrib]

private lemma tensorPowMat_one {m : ℕ} {R : Type*} [CommRing R] (n : ℕ) :
    tensorPowMat n (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [tensorPowMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · obtain ⟨r, hr⟩ := Function.ne_iff.mp hij
    simp only [Matrix.one_apply, hij, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

private lemma polyRank_reindex {F : Type*} [Field F] (f : F[X]) {m₁ k₁ m₂ k₂ : Type*}
    [Fintype k₁] [Fintype k₂] (eR : m₁ ≃ m₂) (eC : k₁ ≃ k₂) (M : Matrix m₁ k₁ (PolyQuot F f)) :
    polyRank f (Matrix.reindex eR eC M) = polyRank f M := by
  have hmat : coeffMatrix f (Matrix.reindex eR eC M) =
      Matrix.reindex (Equiv.prodCongr (Equiv.refl (Fin f.natDegree)) eR) eC
        (coeffMatrix f M) := by
    ext ⟨d, i⟩ j
    simp
  rw [polyRank_coeffMatrix, hmat, Matrix.rank_reindex, polyRank_coeffMatrix]

private lemma crank_unit_eq_polyRank {F : Type*} [Field F] (f : F[X]) {m k : Type*} [Fintype k]
    (M : Matrix m k (PolyQuot F f)) :
    crank f (fun _ : Unit ↦ M) = polyRank f M := by
  have hmat : concatCols (fun _ : Unit ↦ M) =
      Matrix.reindex (Equiv.punitProd m).symm (Equiv.refl k) M := by
    ext ⟨_, i⟩ j
    simp
  rw [crank_def, hmat, polyRank_reindex]

private noncomputable def intPolyToTBar (p ℓ : ℕ) : ℤ[X] →+* TBar p ℓ :=
  (Ideal.Quotient.mk (Ideal.span ({zPowSubOne (ZMod p) p ℓ} : Set (ZMod p)[X]))).comp
    (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))

private noncomputable def upperTorusTensorMat (p ℓ n : ℕ) :
    Matrix (Fin n → Fin (p ^ ℓ)) (Fin n → Fin (p ^ ℓ)) (TBar p ℓ) :=
  tensorPowMat n ((vandermondeUpperMat (p ^ ℓ)).map (intPolyToTBar p ℓ))

private lemma polyRank_upperTorusTensorMat_le (p ℓ n : ℕ) [hp : Fact p.Prime] :
    polyRank (zPowSubOne (ZMod p) p ℓ) (upperTorusTensorMat p ℓ n) ≤
      polyRank (zPowSubOne (ZMod p) p ℓ) (vandermondeZModMat p ℓ n) := by
  let m := p ^ ℓ
  have hm_pos : 0 < m := Nat.pow_pos hp.out.pos
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  have hd : 0 < (zPowSubOne (ZMod p) p ℓ).natDegree := by
    rw [natDegree_zPowSubOne (ZMod p) hp.out.pos ℓ]
    exact hm_pos
  let φ := intPolyToTBar p ℓ
  let Vbar := (vandermondePolyMat m).map φ
  let Lbar := (vandermondeLowerMat m).map φ
  let LinvBar := (vandermondeLowerInvMat m).map φ
  let Dbar := (vandermondeUpperMat m).map φ
  have hVL : Vbar = Lbar * Dbar := by
    dsimp only [Vbar, Lbar, Dbar]
    rw [vandermondePolyMat_eq_mul m, ← Matrix.map_mul]
  have hLinvL : LinvBar * Lbar = 1 := by
    dsimp only [LinvBar, Lbar]
    rw [← Matrix.map_mul, vandermondeLowerInvMat_mul m]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  let Vn := tensorPowMat n Vbar
  let Ln := tensorPowMat n Lbar
  let Ln_inv := tensorPowMat n LinvBar
  have hDn : upperTorusTensorMat p ℓ n = Ln_inv * Vn := by
    change tensorPowMat n Dbar = Ln_inv * Vn
    dsimp only [Ln_inv, Vn]
    rw [hVL, tensorPowMat_mul, ← Matrix.mul_assoc, ← tensorPowMat_mul, hLinvL, tensorPowMat_one,
      Matrix.one_mul]
  let eFin : Fin m ≃ ZMod m :=
    { toFun := fun a ↦ (a.1 : ZMod m)
      invFun := fun x ↦ ⟨x.val, x.val_lt⟩
      left_inv := fun a ↦ Fin.ext (by dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt a.2])
      right_inv := fun x ↦ ZMod.natCast_zmod_val x }
  let eVec : (Fin n → Fin m) ≃ (Fin n → ZMod m) := Equiv.piCongrRight fun _ ↦ eFin
  have hVn_re : Matrix.reindex eVec eVec Vn = vandermondeZModMat p ℓ n := by
    refine Matrix.ext fun u v ↦ ?_
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Vn, tensorPowMat, Matrix.of_apply,
      Vbar, Matrix.map_apply, vandermondePolyMat_apply, vandermondeZModMat_apply]
    have hentry : ∀ r : Fin n,
        φ (Polynomial.X ^ ((eVec.symm u r).1 * (eVec.symm v r).1)) =
          Ideal.Quotient.mk _ (Polynomial.X ^ ((u r).val * (v r).val)) := by
      intro r
      simp [φ, intPolyToTBar, eVec, eFin]
    simp only [hentry, ← map_prod]
    rw [Finset.prod_pow_eq_pow_sum, tBarZPow_nat p ℓ (∑ r : Fin n, (u r).val * (v r).val)]
    have hcast : ((∑ r : Fin n, (u r).val * (v r).val : ℕ) : ZMod m) = dotProduct u v := by
      simp [dotProduct]
    rw [hcast]
  calc
    polyRank (zPowSubOne (ZMod p) p ℓ) (upperTorusTensorMat p ℓ n)
      = crank (zPowSubOne (ZMod p) p ℓ) (fun _ : Unit ↦ Ln_inv * Vn) := by
          rw [← hDn, crank_unit_eq_polyRank]
    _ ≤ crank (zPowSubOne (ZMod p) p ℓ) (fun _ : Unit ↦ Vn) :=
          crank_left_mul_le hd (fun _ ↦ Ln_inv) (fun _ ↦ Vn)
    _ = polyRank (zPowSubOne (ZMod p) p ℓ) Vn := crank_unit_eq_polyRank _ Vn
    _ = polyRank (zPowSubOne (ZMod p) p ℓ) (vandermondeZModMat p ℓ n) := by
          rw [← hVn_re, polyRank_reindex]

private lemma card_le_polyRank_upperTorusTensorMat {p ℓ n : ℕ} [hp : Fact p.Prime]
    (S : Finset (Fin n → Fin (p ^ ℓ)))
    (hS : ∀ j ∈ S, upperTorusTensorMat p ℓ n j j ≠ 0) :
    S.card ≤ polyRank (zPowSubOne (ZMod p) p ℓ) (upperTorusTensorMat p ℓ n) := by
  classical
  let f := zPowSubOne (ZMod p) p ℓ
  let Dn := upperTorusTensorMat p ℓ n
  have hd : 0 < f.natDegree := by
    rw [natDegree_zPowSubOne (ZMod p) hp.out.pos ℓ]
    exact Nat.pow_pos hp.out.pos
  have hli : LinearIndependent (ZMod p) (fun j : S ↦ Dn.col j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnotall
    push Not at hnotall
    obtain ⟨x₀, hx₀⟩ := hnotall
    let supp : Finset S := Finset.univ.filter fun j : S ↦ c j ≠ 0
    have hsupp : supp.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
    obtain ⟨j₀, hj₀_mem, hj₀_max⟩ :=
      Finset.exists_max_image supp (fun j : S ↦ ∑ r : Fin n, (j.1 r).1) hsupp
    have hcj₀ : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
    have hrow0 : ∑ j : S, c j • Dn j₀.1 j.1 = 0 := by
      simpa [Matrix.col_apply] using congrFun hc j₀.1
    have hsingle : (∑ j : S, c j • Dn j₀.1 j.1) = c j₀ • Dn j₀.1 j₀.1 := by
      refine Finset.sum_eq_single j₀ ?_ (fun habs ↦ absurd (Finset.mem_univ j₀) habs)
      intro j _ hjne
      by_cases hcj : c j = 0
      · simp [hcj]
      · have hj_le : (∑ r : Fin n, (j.1 r).1) ≤ ∑ r : Fin n, (j₀.1 r).1 :=
          hj₀_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩)
        have hex_lt : ∃ r : Fin n, (j.1 r).1 < (j₀.1 r).1 := by
          by_contra hall_ge
          push Not at hall_ge
          have heq_sum : (∑ r : Fin n, (j₀.1 r).1) = ∑ r : Fin n, (j.1 r).1 :=
            le_antisymm (Finset.sum_le_sum fun r _ ↦ hall_ge r) hj_le
          have hall_eq := (Finset.sum_eq_sum_iff_of_le (fun r _ ↦ hall_ge r)).mp heq_sum
          have hj_eq : j = j₀ :=
            Subtype.ext (funext fun r ↦ Fin.ext (hall_eq r (Finset.mem_univ r)).symm)
          exact hjne hj_eq
        obtain ⟨r₀, hr₀⟩ := hex_lt
        have hD0 : Dn j₀.1 j.1 = 0 := by
          simp only [Dn, upperTorusTensorMat, tensorPowMat, Matrix.of_apply, Matrix.map_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
          rw [vandermondeUpperMat_eq_zero_of_lt hr₀, map_zero]
        simp [hD0]
    rw [hsingle] at hrow0
    have hdiag0 : Dn j₀.1 j₀.1 = 0 := by
      have := congrArg ((c j₀)⁻¹ • ·) hrow0
      simpa [inv_smul_smul₀ hcj₀] using this
    exact hS j₀.1 j₀.2 hdiag0
  have hsub : Submodule.span (ZMod p) (Set.range fun j : S ↦ Dn.col j.1) ≤
      Submodule.span (ZMod p) (Set.range Dn.col) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨j.1, rfl⟩
  have : Module.Finite (ZMod p) (Submodule.span (ZMod p) (Set.range Dn.col)) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range Dn.col))
  rw [polyRank_eq_finrank_colSpan hd Dn]
  calc
    S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ = Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range fun j : S ↦ Dn.col j.1)) :=
          (finrank_span_eq_card hli).symm
    _ ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range Dn.col)) :=
          Submodule.finrank_mono hsub

private def padicExpSum (p m : ℕ) : ℕ :=
  ∑ s ∈ Finset.Icc 1 m, p ^ padicValNat p s

private lemma shifted_pow_sub_one_factor {p s : ℕ} [hp : Fact p.Prime] (hs : 1 ≤ s) :
    ∃ G : (ZMod p)[X],
      ((Polynomial.X + 1 : (ZMod p)[X]) ^ s - 1) = Polynomial.X ^ (p ^ padicValNat p s) * G ∧
        G.coeff 0 ≠ 0 := by
  let e := padicValNat p s
  let q := Nat.divMaxPow s p
  have hsq : s = p ^ e * q := by
    rw [mul_comm]
    exact (Nat.divMaxPow_mul_pow_padicValNat p s).symm
  have hs0 : s ≠ 0 := by omega
  have hq_ndvd : ¬ p ∣ q := by
    intro hdvd
    obtain ⟨c, hc⟩ := hdvd
    have hdvd_succ : p ^ (multiplicity p s + 1) ∣ s := by
      rw [← Nat.padicValNat_def]
      refine ⟨c, ?_⟩
      calc
        s = p ^ e * q := hsq
        _ = p ^ e * (p * c) := by rw [hc]
        _ = p ^ (e + 1) * c := by rw [pow_succ, mul_assoc]
    exact pow_succ_multiplicity_not_dvd hs0 hdvd_succ
  let Y : (ZMod p)[X] := Polynomial.X ^ (p ^ e)
  let G : (ZMod p)[X] := ∑ t ∈ Finset.range q, (Y + 1) ^ t
  have hpoly : ((Polynomial.X + 1 : (ZMod p)[X]) ^ s - 1) = Y * G := by
    calc
      ((Polynomial.X + 1 : (ZMod p)[X]) ^ s - 1)
        = ((Polynomial.X + 1 : (ZMod p)[X]) ^ (p ^ e)) ^ q - 1 := by rw [hsq, pow_mul]
      _ = (Y + 1) ^ q - 1 := by simp [Y, add_pow_char_pow]
      _ = G * Y := by
            have hg := geom_sum_mul_add Y q
            dsimp only [G]
            linear_combination -hg
      _ = Y * G := mul_comm G Y
  refine ⟨G, hpoly, ?_⟩
  have hcoeff_pe : ((Polynomial.X + 1 : (ZMod p)[X]) ^ s - 1).coeff (p ^ e) = G.coeff 0 := by
    rw [hpoly]
    simpa [Y] using Polynomial.coeff_X_pow_mul G (p ^ e) 0
  have hpe_ne0 : p ^ e ≠ 0 := Nat.ne_of_gt (Nat.pow_pos hp.out.pos)
  rw [← hcoeff_pe, Polynomial.coeff_sub, Polynomial.coeff_X_add_one_pow, Polynomial.coeff_one]
  simp only [hpe_ne0, ↓reduceIte, sub_zero]
  have hmod : s.choose (p ^ e) ≡ q [MOD p] := by
    have h1 := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := p) (k := e) (a := q) (b := 1)
    simpa [← hsq] using h1
  have hcast : ((s.choose (p ^ e) : ℕ) : ZMod p) = (q : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod
  rw [hcast]
  exact fun h0 ↦ hq_ndvd ((ZMod.natCast_eq_zero_iff q p).mp h0)

private lemma prod_lowest_term {p : ℕ} [Fact p.Prime] {α : Type*} (s : Finset α)
    (F : α → (ZMod p)[X]) (d : α → ℕ)
    (hF : ∀ a ∈ s, ∃ G : (ZMod p)[X], F a = Polynomial.X ^ (d a) * G ∧ G.coeff 0 ≠ 0) :
    ∃ G : (ZMod p)[X], (∏ a ∈ s, F a) = Polynomial.X ^ (∑ a ∈ s, d a) * G ∧ G.coeff 0 ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨G₁, hG₁_eq, hG₁_0⟩ := hF a (Finset.mem_insert_self a s)
    obtain ⟨G₂, hG₂_eq, hG₂_0⟩ :=
      ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)
    refine ⟨G₁ * G₂, ?_, ?_⟩
    · rw [Finset.prod_insert ha, Finset.sum_insert ha, hG₁_eq, hG₂_eq, pow_add]
      ring
    · rw [Polynomial.mul_coeff_zero]
      exact mul_ne_zero hG₁_0 hG₂_0

private lemma upperTorusTensorMat_diag_ne_zero {p ℓ n : ℕ} [hp : Fact p.Prime]
    (j : Fin n → Fin (p ^ ℓ))
    (hsum : (∑ r : Fin n, padicExpSum p (j r).1) < p ^ ℓ) :
    upperTorusTensorMat p ℓ n j j ≠ 0 := by
  let P : (ZMod p)[X] :=
    ∏ r : Fin n, ∏ i ∈ Finset.range (j r).1, (Polynomial.X ^ (j r).1 - Polynomial.X ^ i)
  let π : (ZMod p)[X] →+* TBar p ℓ :=
    Ideal.Quotient.mk (Ideal.span ({zPowSubOne (ZMod p) p ℓ} : Set (ZMod p)[X]))
  have hdiag_mk : upperTorusTensorMat p ℓ n j j = π P := by
    simp only [upperTorusTensorMat, tensorPowMat, Matrix.of_apply, Matrix.map_apply,
      vandermondeUpperMat_diag, P]
    rw [map_prod π]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp [intPolyToTBar, π]
  let shiftEval : (ZMod p)[X] →+* (ZMod p)[X] :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + 1)
  have hshift_mod : shiftEval (zPowSubOne (ZMod p) p ℓ) = Polynomial.X ^ (p ^ ℓ) := by
    rw [zPowSubOne_zmod_eq p ℓ]
    simp [shiftEval, add_pow_char_pow]
  have hfactor_one : ∀ k : ℕ, ∃ G : (ZMod p)[X],
      (∏ i ∈ Finset.range k, ((Polynomial.X + 1 : (ZMod p)[X]) ^ k - (Polynomial.X + 1) ^ i)) =
        Polynomial.X ^ (padicExpSum p k) * G ∧ G.coeff 0 ≠ 0 := by
    intro k
    obtain ⟨G, hG_eq, hG_0⟩ := prod_lowest_term (p := p) (Finset.range k)
      (fun i ↦ (Polynomial.X + 1 : (ZMod p)[X]) ^ k - (Polynomial.X + 1) ^ i)
      (fun i ↦ p ^ padicValNat p (k - i))
      (fun i hi ↦ by
        have hik : i < k := Finset.mem_range.mp hi
        obtain ⟨Gi, hGi_eq, hGi_0⟩ := shifted_pow_sub_one_factor (p := p) (s := k - i) (by omega)
        refine ⟨(Polynomial.X + 1) ^ i * Gi, ?_, ?_⟩
        · have hsub : (Polynomial.X + 1 : (ZMod p)[X]) ^ k - (Polynomial.X + 1) ^ i =
              (Polynomial.X + 1) ^ i * ((Polynomial.X + 1) ^ (k - i) - 1) := by
            conv_lhs => rw [show k = i + (k - i) by omega, pow_add]
            ring
          rw [hsub, hGi_eq]
          ring
        · rw [Polynomial.mul_coeff_zero]
          have hc0 : ((Polynomial.X + 1 : (ZMod p)[X]) ^ i).coeff 0 = 1 := by
            rw [Polynomial.coeff_X_add_one_pow, Nat.choose_zero_right, Nat.cast_one]
          rw [hc0, one_mul]
          exact hGi_0)
    have hsum_eq : (∑ i ∈ Finset.range k, p ^ padicValNat p (k - i)) = padicExpSum p k := by
      rw [padicExpSum]
      refine Finset.sum_bij (fun i _ ↦ k - i) ?_ ?_ ?_ ?_
      · intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : i₁ < k := Finset.mem_range.mp hi₁
        have h2 : i₂ < k := Finset.mem_range.mp hi₂
        omega
      · intro s hs
        obtain ⟨hs1, hsk⟩ := Finset.mem_Icc.mp hs
        exact ⟨k - s, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _
        rfl
    rw [hsum_eq] at hG_eq
    exact ⟨G, hG_eq, hG_0⟩
  obtain ⟨Gtot, hGtot_eq, hGtot_0⟩ := prod_lowest_term (p := p) Finset.univ
    (fun r : Fin n ↦ shiftEval (∏ i ∈ Finset.range (j r).1,
      (Polynomial.X ^ (j r).1 - Polynomial.X ^ i)))
    (fun r : Fin n ↦ padicExpSum p (j r).1)
    (fun r _ ↦ by simpa [shiftEval, map_prod] using hfactor_one (j r).1)
  intro hzero
  rw [hdiag_mk] at hzero
  change Ideal.Quotient.mk _ P = 0 at hzero
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hzero
  have hdvd : Polynomial.X ^ (p ^ ℓ) ∣ shiftEval P := by
    rw [← hshift_mod]
    exact map_dvd shiftEval hzero
  obtain ⟨C, hC⟩ := hdvd
  have hshiftP : shiftEval P =
      Polynomial.X ^ (∑ r : Fin n, padicExpSum p (j r).1) * Gtot := by
    simpa [P, map_prod] using hGtot_eq
  let D := ∑ r : Fin n, padicExpSum p (j r).1
  have hcoeff1 : (shiftEval P).coeff D = Gtot.coeff 0 := by
    rw [hshiftP]
    simpa [D] using Polynomial.coeff_X_pow_mul Gtot D 0
  have hcoeff2 : (shiftEval P).coeff D = 0 := by
    have hnot : ¬ p ^ ℓ ≤ D := not_le.mpr hsum
    rw [hC, Polynomial.coeff_X_pow_mul']
    simp [hnot]
  exact hGtot_0 (hcoeff1.symm.trans hcoeff2)

private lemma pow_eq_one_add_sum_Icc {p : ℕ} (hp : 1 ≤ p) :
    ∀ e : ℕ, p ^ e = 1 + ∑ t ∈ Finset.Icc 1 e, p ^ (t - 1) * (p - 1) := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    have hins : Finset.Icc 1 (e + 1) = insert (e + 1) (Finset.Icc 1 e) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : e + 1 ∉ Finset.Icc 1 e := by simp
    have hrearr : 1 + (p ^ e * (p - 1) + ∑ t ∈ Finset.Icc 1 e, p ^ (t - 1) * (p - 1)) =
        (1 + ∑ t ∈ Finset.Icc 1 e, p ^ (t - 1) * (p - 1)) + p ^ e * (p - 1) := by ring
    rw [hins, Finset.sum_insert hnotmem, Nat.add_sub_cancel, hrearr, ← ih]
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
    rw [pow_succ, Nat.add_sub_cancel]
    ring

private lemma padicExpSum_eq {p ℓ m : ℕ} (hp : p.Prime) (hℓ : 1 ≤ ℓ) (hm : m < p ^ ℓ) :
    padicExpSum p m =
      m + ∑ t ∈ Finset.Icc 1 (ℓ - 1), (m / p ^ t) * (p ^ (t - 1) * (p - 1)) := by
  have hp1 : 1 ≤ p := hp.pos
  have hterm : ∀ s ∈ Finset.Icc 1 m,
      p ^ padicValNat p s =
        1 + ∑ t ∈ Finset.Icc 1 (ℓ - 1),
          if p ^ t ∣ s then p ^ (t - 1) * (p - 1) else 0 := by
    intro s hs
    obtain ⟨hs1, hsm⟩ := Finset.mem_Icc.mp hs
    have hs0 : s ≠ 0 := by omega
    let e := padicValNat p s
    have hpe_le : p ^ e ≤ s := Nat.le_of_dvd (by omega)
      ⟨Nat.divMaxPow s p, by rw [mul_comm]; exact (Nat.divMaxPow_mul_pow_padicValNat p s).symm⟩
    have he_lt : e < ℓ := by
      by_contra hge
      exact absurd (lt_of_le_of_lt (Nat.pow_le_pow_right hp1 (not_lt.mp hge))
        (lt_of_le_of_lt hpe_le (lt_of_le_of_lt hsm hm))) (lt_irrefl _)
    have he_le : e ≤ ℓ - 1 := by omega
    rw [pow_eq_one_add_sum_Icc hp1 e]
    congr 1
    have hsub : Finset.Icc 1 e ⊆ Finset.Icc 1 (ℓ - 1) := Finset.Icc_subset_Icc_right he_le
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hte : t ≤ multiplicity p s := by
        rw [← Nat.padicValNat_def]
        exact (Finset.mem_Icc.mp ht).2
      have hdvd_t := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hs0).mpr hte
      simp [hdvd_t]
    · intro t ht hnot
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hnot_le : ¬ t ≤ multiplicity p s := by
        rw [← Nat.padicValNat_def]
        exact fun hle ↦ hnot (Finset.mem_Icc.mpr ⟨ht1, hle⟩)
      have hndvd_t := mt (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hs0).mp hnot_le
      simp [hndvd_t]
  rw [padicExpSum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have h1 : (∑ _ ∈ Finset.Icc 1 m, 1) = m := by simp [Nat.card_Icc]
  rw [h1, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  have hcard : ((Finset.Icc 1 m).filter (fun s ↦ p ^ t ∣ s)).card =
      (Finset.Icc 1 (m / p ^ t)).card := by
    refine Finset.card_bij (fun s _ ↦ s / p ^ t) ?_ ?_ ?_
    · intro s hs
      obtain ⟨hIcc, hdvd⟩ := Finset.mem_filter.mp hs
      obtain ⟨hs1, hsm⟩ := Finset.mem_Icc.mp hIcc
      obtain ⟨c, rfl⟩ := hdvd
      have hc1 : 1 ≤ c := by
        rcases eq_or_ne c 0 with rfl | hc0
        · simp at hs1
        · omega
      have hc_le : c ≤ m / p ^ t := by
        simpa [Nat.mul_div_cancel_left c (Nat.pow_pos hp1)] using
          Nat.div_le_div_right (c := p ^ t) hsm
      rw [Nat.mul_div_cancel_left c (Nat.pow_pos hp1)]
      exact Finset.mem_Icc.mpr ⟨hc1, hc_le⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      obtain ⟨_, hd₁⟩ := Finset.mem_filter.mp hs₁
      obtain ⟨_, hd₂⟩ := Finset.mem_filter.mp hs₂
      rw [← Nat.mul_div_cancel' hd₁, heq, Nat.mul_div_cancel' hd₂]
    · intro c hc
      obtain ⟨hc1, hcm⟩ := Finset.mem_Icc.mp hc
      refine ⟨p ^ t * c, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right _ _⟩,
        Nat.mul_div_cancel_left c (Nat.pow_pos hp1)⟩
      · exact Nat.mul_le_mul (Nat.one_le_pow t p hp1) hc1
      · calc
          p ^ t * c ≤ p ^ t * (m / p ^ t) := Nat.mul_le_mul_left _ hcm
          _ ≤ m := Nat.mul_div_le m (p ^ t)
  rw [hcard, Nat.card_Icc, Nat.add_sub_cancel]

private lemma mul_padicExpSum_le {p ℓ m : ℕ} (hp : p.Prime) (hℓ : 1 ≤ ℓ) (hm : m < p ^ ℓ) :
    p * padicExpSum p m ≤ m * (ℓ * p - ℓ + 1) := by
  rw [padicExpSum_eq hp hℓ hm, mul_add, Finset.mul_sum]
  have hbound : ∀ t ∈ Finset.Icc 1 (ℓ - 1),
      p * ((m / p ^ t) * (p ^ (t - 1) * (p - 1))) ≤ m * (p - 1) := by
    intro t ht
    obtain ⟨ht1, _⟩ := Finset.mem_Icc.mp ht
    have hpt : p * p ^ (t - 1) = p ^ t := by
      conv_rhs => rw [show t = t - 1 + 1 by omega, pow_succ']
    calc
      p * ((m / p ^ t) * (p ^ (t - 1) * (p - 1)))
        = (m / p ^ t * (p * p ^ (t - 1))) * (p - 1) := by ring
      _ = (m / p ^ t * p ^ t) * (p - 1) := by rw [hpt]
      _ ≤ m * (p - 1) := Nat.mul_le_mul_right (p - 1) (Nat.div_mul_le_self m (p ^ t))
  calc
    p * m + ∑ t ∈ Finset.Icc 1 (ℓ - 1), p * ((m / p ^ t) * (p ^ (t - 1) * (p - 1)))
      ≤ p * m + ∑ _ ∈ Finset.Icc 1 (ℓ - 1), m * (p - 1) :=
          Nat.add_le_add_left (Finset.sum_le_sum hbound) (p * m)
    _ = p * m + (ℓ - 1) * (m * (p - 1)) := by simp [Nat.card_Icc]
    _ = m * (ℓ * p - ℓ + 1) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp.two_le
          have hsub : (k + 1) * (q + 2) - (k + 1) + 1 = (q + 2) + k * (q + 1) := by
            have hge : k + 1 ≤ (k + 1) * (q + 2) := Nat.le_mul_of_pos_right _ (by omega)
            zify [hge]
            ring
          rw [Nat.add_sub_cancel, Nat.add_sub_cancel _ 1, hsub]
          ring

private lemma sq_le_two_pow (d : ℕ) : (d + 4) ^ 2 ≤ 2 ^ (d + 4) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Nat.add_right_comm d 1 4, pow_succ 2 (d + 4)]
    calc
      (d + 4 + 1) ^ 2 = d * d + 10 * d + 25 := by ring
      _ ≤ 2 * (d * d + 8 * d + 16) := by omega
      _ = (d + 4) ^ 2 * 2 := by ring
      _ ≤ 2 ^ (d + 4) * 2 := Nat.mul_le_mul_right 2 ih

private lemma mul_sq_le_pow {p : ℕ} (hp : 3 ≤ p) (a : ℕ) :
    (a + 3) * p ^ 2 ≤ p ^ (a + 3) := by
  induction a with
  | zero =>
    have hpow : p ^ 3 = p * p ^ 2 := pow_succ' p 2
    rw [Nat.zero_add, hpow]
    exact Nat.mul_le_mul_right (p ^ 2) hp
  | succ a ih =>
    have hpow : p ^ (a + 1 + 3) = p * p ^ (a + 3) := by
      rw [Nat.add_right_comm a 1 3, pow_succ' p (a + 3)]
    rw [hpow]
    calc
      (a + 1 + 3) * p ^ 2 ≤ 3 * ((a + 3) * p ^ 2) := by nlinarith
      _ ≤ p * ((a + 3) * p ^ 2) := Nat.mul_le_mul_right _ hp
      _ ≤ p * p ^ (a + 3) := Nat.mul_le_mul_left p ih

private lemma ceil_div_mul_factor_le {p ℓ : ℕ} (hp : p.Prime) (hℓ : 2 ≤ ℓ)
    (hne : ¬ (ℓ = 2 ∧ p = 3)) :
    ((p ^ ℓ + ℓ - 1) / ℓ) * (ℓ * p - ℓ + 1) ≤ p * (p ^ ℓ - 1) := by
  by_cases h22 : ℓ = 2 ∧ p = 2
  · rcases h22 with ⟨rfl, rfl⟩
    decide
  have hp2 : 2 ≤ p := hp.two_le
  have hdiv_le : ℓ * ((p ^ ℓ + ℓ - 1) / ℓ) ≤ p ^ ℓ + ℓ - 1 :=
    Nat.mul_div_le (p ^ ℓ + ℓ - 1) ℓ
  suffices hmul : (p ^ ℓ + ℓ - 1) * (ℓ * p - ℓ + 1) ≤ ℓ * (p * (p ^ ℓ - 1)) by
    have h1 : ℓ * (((p ^ ℓ + ℓ - 1) / ℓ) * (ℓ * p - ℓ + 1)) ≤ ℓ * (p * (p ^ ℓ - 1)) := by
      calc
        ℓ * (((p ^ ℓ + ℓ - 1) / ℓ) * (ℓ * p - ℓ + 1))
          = (ℓ * ((p ^ ℓ + ℓ - 1) / ℓ)) * (ℓ * p - ℓ + 1) := by ring
        _ ≤ (p ^ ℓ + ℓ - 1) * (ℓ * p - ℓ + 1) := Nat.mul_le_mul_right _ hdiv_le
        _ ≤ ℓ * (p * (p ^ ℓ - 1)) := hmul
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hpow1 : 1 ≤ p ^ ℓ := Nat.one_le_pow ℓ p hp.pos
  obtain ⟨Y, hY⟩ := Nat.exists_eq_add_of_le' hpow1
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp2
  have hsub1 : (q + 2) ^ ℓ - 1 = Y := by omega
  have hsub2 : (q + 2) ^ ℓ + ℓ - 1 = Y + ℓ := by omega
  have hsub3 : ℓ * (q + 2) - ℓ + 1 = ℓ * (q + 1) + 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    have hge : k + 2 ≤ (k + 2) * (q + 2) := Nat.le_mul_of_pos_right _ (by omega)
    zify [hge]
    ring
  rw [hsub1, hsub2, hsub3]
  suffices hcore : ℓ ^ 2 * (q + 1) + ℓ ≤ (ℓ - 1) * Y by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    have hk : k + 2 - 1 = k + 1 := by omega
    rw [hk] at hcore
    nlinarith
  by_cases hℓ2 : ℓ = 2
  · subst hℓ2
    have hq2 : 2 ≤ q := by
      by_contra hlt2
      rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
      · exact h22 ⟨rfl, rfl⟩
      · exact hne ⟨rfl, rfl⟩
    nlinarith
  · have hℓ3 : 3 ≤ ℓ := by omega
    by_cases hq0 : q = 0
    · subst hq0
      by_cases hℓ3_eq : ℓ = 3
      · subst hℓ3_eq
        omega
      · have hℓ4 : 4 ≤ ℓ := by omega
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hℓ4
        have hsq : (d + 4) ^ 2 ≤ Y + 1 := by
          rw [Nat.zero_add] at hY
          rw [← hY]
          exact sq_le_two_pow d
        have hd : d + 4 - 1 = d + 3 := by omega
        rw [hd]
        refine Nat.le_of_add_le_add_right (b := d + 3) ?_
        calc
          (d + 4) ^ 2 * (0 + 1) + (d + 4) + (d + 3)
            = d * d + 10 * d + 23 := by ring
          _ ≤ d * d * d + 11 * (d * d) + 40 * d + 48 := by omega
          _ = (d + 3) * (d + 4) ^ 2 := by ring
          _ ≤ (d + 3) * (Y + 1) := Nat.mul_le_mul_left (d + 3) hsq
          _ = (d + 3) * Y + (d + 3) := by ring
    · have hq1 : 1 ≤ q := by omega
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hℓ3
      have hlb := mul_sq_le_pow (p := q + 2) (by omega) a
      have ha : a + 3 - 1 = a + 2 := by omega
      rw [ha]
      nlinarith

private lemma sum_choose_hockey_stick (n : ℕ) :
    ∀ M : ℕ, (∑ s ∈ Finset.range (M + 1), (s + n).choose n) = (M + n + 1).choose (n + 1) := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : M + 1 + n = M + n + 1 := by omega
    rw [Finset.sum_range_succ, ih, h1, add_comm ((M + n + 1).choose (n + 1)),
      ← Nat.choose_succ_succ (M + n + 1) n]

private lemma card_simplex_fin (m : ℕ) :
    ∀ (n M : ℕ), M < m →
      (Finset.univ.filter (fun j : Fin n → Fin m ↦ (∑ r : Fin n, (j r).1) ≤ M)).card =
        (M + n).choose n := by
  intro n
  induction n with
  | zero =>
    intro M _
    have hall : (Finset.univ.filter (fun j : Fin 0 → Fin m ↦ (∑ r : Fin 0, (j r).1) ≤ M)) =
        Finset.univ := by
      ext j
      simp
    rw [hall, Finset.card_univ, Fintype.card_pi]
    simp
  | succ n ih =>
    intro M hM
    let S := Finset.univ.filter (fun j : Fin (n + 1) → Fin m ↦ (∑ r : Fin (n + 1), (j r).1) ≤ M)
    let T := (Finset.range (M + 1)).sigma fun k ↦
      Finset.univ.filter (fun tail : Fin n → Fin m ↦ (∑ r : Fin n, (tail r).1) ≤ M - k)
    have hbij : T.card = S.card := by
      refine Finset.card_bij
        (fun p hp ↦ Fin.cons ⟨p.1, lt_of_le_of_lt
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).1)) hM⟩ p.2)
        ?_ ?_ ?_
      · intro p hp
        obtain ⟨hk, htail⟩ := Finset.mem_sigma.mp hp
        have hk_le : p.1 ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have htail_le : (∑ r : Fin n, (p.2 r).1) ≤ M - p.1 := (Finset.mem_filter.mp htail).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · intro p₁ _ p₂ _ heq
        have h0 := congrArg (fun f : Fin (n + 1) → Fin m ↦ (f 0).1) heq
        simp only [Fin.cons_zero] at h0
        have htail_eq : p₁.2 = p₂.2 := by
          ext r
          simpa using congrArg Fin.val (congrFun heq r.succ)
        exact Sigma.ext h0 (heq_of_eq htail_eq)
      · intro j hj
        have hj_le : (∑ r : Fin (n + 1), (j r).1) ≤ M := (Finset.mem_filter.mp hj).2
        rw [Fin.sum_univ_succ] at hj_le
        have hj0_lt : (j 0).1 < M + 1 := by omega
        have htail_le : (∑ r : Fin n, (Fin.tail j r).1) ≤ M - (j 0).1 := by
          dsimp only [Fin.tail]
          omega
        refine ⟨⟨(j 0).1, Fin.tail j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hj0_lt,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, htail_le⟩⟩, ?_⟩
        ext r
        cases r using Fin.cases <;> simp [Fin.tail]
    rw [← hbij, Finset.card_sigma]
    have hfib : (∑ k ∈ Finset.range (M + 1),
        (Finset.univ.filter
          (fun tail : Fin n → Fin m ↦ (∑ r : Fin n, (tail r).1) ≤ M - k)).card) =
        ∑ k ∈ Finset.range (M + 1), (M - k + n).choose n := by
      refine Finset.sum_congr rfl fun k _ ↦ ih (M - k) (by omega)
    rw [hfib]
    have hrev : (∑ k ∈ Finset.range (M + 1), (M - k + n).choose n) =
        ∑ s ∈ Finset.range (M + 1), (s + n).choose n := by
      refine Finset.sum_bij (fun k _ ↦ M - k) ?_ ?_ ?_ ?_
      · intro k _
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 : k₁ ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
        have h2 : k₂ ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
        omega
      · intro s hs
        have hs_le : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        exact ⟨M - s, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _
        rfl
    rw [hrev, sum_choose_hockey_stick n M, Nat.add_assoc]

/-- Sharp $\ell = 1$ rank lower bound for $M_{p, n}$ over $\overline{T}_1 =
\mathbb{F}_p[z]/\langle z^p - 1 \rangle$:
$\mathrm{rank}_{\mathbb{F}_p} M_{p, n} \ge \binom{p - 1 + n}{n}$. -/
theorem polyRank_vandermondeZModMat_ell_one_ge (p n : ℕ) [hp : Fact p.Prime] :
    Nat.choose (p - 1 + n) n ≤
      polyRank (zPowSubOne (ZMod p) p 1) (vandermondeZModMat p 1 n) := by
  let S : Finset (Fin n → Fin (p ^ 1)) :=
    Finset.univ.filter fun j ↦ (∑ r : Fin n, (j r).1) ≤ p - 1
  have hS_card : S.card = Nat.choose (p - 1 + n) n :=
    card_simplex_fin (p ^ 1) n (p - 1) (by have := hp.out.two_le; simp; omega)
  have hS_diag : ∀ j ∈ S, upperTorusTensorMat p 1 n j j ≠ 0 := by
    intro j hj
    have hj_le : (∑ r : Fin n, (j r).1) ≤ p - 1 := (Finset.mem_filter.mp hj).2
    refine upperTorusTensorMat_diag_ne_zero j ?_
    have hE : ∀ r : Fin n, padicExpSum p (j r).1 = (j r).1 := by
      intro r
      rw [padicExpSum_eq hp.out (le_refl 1) (j r).2]
      simp
    simp only [hE, pow_one]
    have hp2 := hp.out.two_le
    omega
  rw [← hS_card]
  exact (card_le_polyRank_upperTorusTensorMat S hS_diag).trans
    (polyRank_upperTorusTensorMat_le p 1 n)

/-- At $\ell = 1, n = 1$, for every prime $p$, $\mathrm{rank}_{\mathbb{F}_p} M_{p, 1} = p$, which
is strictly less than $\lceil \binom{p^1 \cdot 1^{-1} + 1}{1} \rceil = p + 1$. -/
theorem vandermondeZModMat_ell_one_counterexample (p : ℕ) [hp : Fact p.Prime] :
    polyRank (zPowSubOne (ZMod p) p 1) (vandermondeZModMat p 1 1) = p ∧
      polyRank (zPowSubOne (ZMod p) p 1) (vandermondeZModMat p 1 1) <
        Nat.ceil (∏ i ∈ Finset.range 1,
          (((p : ℝ) ^ 1 * (1 : ℝ)⁻¹ + (i + 1 : ℝ)) / (i + 1 : ℝ))) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have : NeZero (p ^ 1) := ⟨by simp [hp.out.ne_zero]⟩
  have hge : p ≤ polyRank (zPowSubOne (ZMod p) p 1) (vandermondeZModMat p 1 1) := by
    have h1 := polyRank_vandermondeZModMat_ell_one_ge p 1
    have hch : Nat.choose (p - 1 + 1) 1 = p := by
      rw [Nat.sub_add_cancel (by omega), Nat.choose_one_right]
    rwa [hch] at h1
  have hle : polyRank (zPowSubOne (ZMod p) p 1) (vandermondeZModMat p 1 1) ≤ p := by
    rw [polyRank_coeffMatrix]
    refine (Matrix.rank_le_card_width _).trans_eq ?_
    simp
  have heq : polyRank (zPowSubOne (ZMod p) p 1) (vandermondeZModMat p 1 1) = p :=
    le_antisymm hle hge
  refine ⟨heq, ?_⟩
  have hceil : Nat.ceil (∏ i ∈ Finset.range 1,
      (((p : ℝ) ^ 1 * (1 : ℝ)⁻¹ + (i + 1 : ℝ)) / (i + 1 : ℝ))) = p + 1 := by
    have hprod : (∏ i ∈ Finset.range 1,
        (((p : ℝ) ^ 1 * (1 : ℝ)⁻¹ + (i + 1 : ℝ)) / (i + 1 : ℝ))) = ((p + 1 : ℕ) : ℝ) := by
      simp
    rw [hprod, Nat.ceil_natCast]
  rw [heq, hceil]
  omega

/-- Integer binomial lower bound on the $\mathbb{F}_p$-rank of the torus Vandermonde matrix
$M_{p^\ell, n}$: for every prime $p$, $\ell \ge 2$, and $n \in \mathbb{N}$,
$\mathrm{rank}_{\mathbb{F}_p} M_{p^\ell, n} \ge \binom{\lceil p^\ell / \ell \rceil + n}{n}$. -/
theorem polyRank_vandermondeZModMat_ge (p ℓ n : ℕ) [hp : Fact p.Prime] (hℓ : 2 ≤ ℓ) :
    Nat.choose ((p ^ ℓ + ℓ - 1) / ℓ + n) n ≤
      polyRank (zPowSubOne (ZMod p) p ℓ) (vandermondeZModMat p ℓ n) := by
  let M := (p ^ ℓ + ℓ - 1) / ℓ
  have hM_lt : M < p ^ ℓ := by
    dsimp only [M]
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have hpow_gt : ℓ < p ^ ℓ :=
      (Nat.lt_pow_self (n := ℓ) (by omega : 1 < 2)).trans_le (Nat.pow_le_pow_left hp.out.two_le ℓ)
    have hmul2 : p ^ ℓ * 2 ≤ p ^ ℓ * ℓ := Nat.mul_le_mul_left (p ^ ℓ) hℓ
    omega
  let S : Finset (Fin n → Fin (p ^ ℓ)) :=
    Finset.univ.filter fun j ↦ (∑ r : Fin n, (j r).1) ≤ M
  have hS_card : S.card = Nat.choose (M + n) n := card_simplex_fin (p ^ ℓ) n M hM_lt
  have hS_diag : ∀ j ∈ S, upperTorusTensorMat p ℓ n j j ≠ 0 := by
    intro j hj
    have hj_le : (∑ r : Fin n, (j r).1) ≤ M := (Finset.mem_filter.mp hj).2
    refine upperTorusTensorMat_diag_ne_zero j ?_
    by_cases h23 : ℓ = 2 ∧ p = 3
    · rcases h23 with ⟨rfl, rfl⟩
      have hM5 : M = 5 := by decide
      rw [hM5] at hj_le
      have hE3 : ∀ r : Fin n, padicExpSum 3 (j r).1 = (j r).1 + 2 * ((j r).1 / 3) := by
        intro r
        rw [padicExpSum_eq hp.out (by omega) (j r).2]
        simp
        ring
      simp only [hE3, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hdiv3 : 3 * (∑ r : Fin n, (j r).1 / 3) ≤ 5 := by
        rw [Finset.mul_sum]
        exact (Finset.sum_le_sum fun r _ ↦ Nat.mul_div_le (j r).1 3).trans hj_le
      omega
    · have hp_pos : 0 < p := hp.out.pos
      have hp_pow_pos : 1 ≤ p ^ ℓ := Nat.one_le_pow ℓ p hp_pos
      have hmul_lt : p * (∑ r : Fin n, padicExpSum p (j r).1) < p * p ^ ℓ := by
        calc
          p * (∑ r : Fin n, padicExpSum p (j r).1)
            = ∑ r : Fin n, p * padicExpSum p (j r).1 := Finset.mul_sum _ _ _
          _ ≤ ∑ r : Fin n, (j r).1 * (ℓ * p - ℓ + 1) :=
                Finset.sum_le_sum fun r _ ↦ mul_padicExpSum_le hp.out (by omega) (j r).2
          _ = (∑ r : Fin n, (j r).1) * (ℓ * p - ℓ + 1) := (Finset.sum_mul _ _ _).symm
          _ ≤ M * (ℓ * p - ℓ + 1) := Nat.mul_le_mul_right _ hj_le
          _ ≤ p * (p ^ ℓ - 1) := ceil_div_mul_factor_le hp.out hℓ h23
          _ < p * p ^ ℓ := Nat.mul_lt_mul_of_pos_left (by omega) hp_pos
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
  rw [← hS_card]
  exact (card_le_polyRank_upperTorusTensorMat S hS_diag).trans
    (polyRank_upperTorusTensorMat_le p ℓ n)

private lemma real_prod_eq_natCast_choose (M : ℕ) :
    ∀ n : ℕ, (∏ i ∈ Finset.range n, (((M : ℝ) + (i + 1 : ℝ)) / (i + 1 : ℝ))) =
      ((Nat.choose (M + n) n : ℕ) : ℝ) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hnat : (M + (n + 1)).choose (n + 1) * (n + 1) = (M + n + 1) * (M + n).choose n := by
      simpa [add_assoc] using (Nat.add_one_mul_choose_eq (M + n) n).symm
    have hreal : (((M + (n + 1)).choose (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) =
        ((M : ℝ) + (n : ℝ) + 1) * (((M + n).choose n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [mul_div_assoc', div_eq_iff hn_ne]
    linarith [hreal]

/-- Real generalized-binomial ceiling lower bound on the $\mathbb{F}_p$-rank of the torus
Vandermonde matrix $M_{p^\ell, n}$: for every prime $p$, $\ell \ge 2$, and $n \in \mathbb{N}$,
$\mathrm{rank}_{\mathbb{F}_p} M_{p^\ell, n} \ge \lceil \binom{p^\ell \ell^{-1} + n}{n} \rceil$. -/
theorem polyRank_vandermondeZModMat_ge_realBinom (p ℓ n : ℕ) [Fact p.Prime] (hℓ : 2 ≤ ℓ) :
    Nat.ceil (∏ i ∈ Finset.range n, (((p : ℝ) ^ ℓ * (ℓ : ℝ)⁻¹ + (i + 1 : ℝ)) / (i + 1 : ℝ))) ≤
      polyRank (zPowSubOne (ZMod p) p ℓ) (vandermondeZModMat p ℓ n) := by
  let M := (p ^ ℓ + ℓ - 1) / ℓ
  have hM_nat : p ^ ℓ ≤ ℓ * M := by
    have hmod := Nat.div_add_mod (p ^ ℓ + ℓ - 1) ℓ
    have hlt := Nat.mod_lt (p ^ ℓ + ℓ - 1) (by omega : 0 < ℓ)
    dsimp only [M]
    omega
  have hM_real : (p : ℝ) ^ ℓ * (ℓ : ℝ)⁻¹ ≤ (M : ℝ) := by
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    have hcast : (p : ℝ) ^ ℓ ≤ (ℓ : ℝ) * (M : ℝ) := by exact_mod_cast hM_nat
    rw [← div_eq_mul_inv, div_le_iff₀ hℓ_pos]
    linarith
  have hprod_le :
      (∏ i ∈ Finset.range n, (((p : ℝ) ^ ℓ * (ℓ : ℝ)⁻¹ + (i + 1 : ℝ)) / (i + 1 : ℝ))) ≤
        ((Nat.choose (M + n) n : ℕ) : ℝ) := by
    rw [← real_prod_eq_natCast_choose M n]
    have hmono : ∀ m : ℕ,
        (∏ i ∈ Finset.range m, (((p : ℝ) ^ ℓ * (ℓ : ℝ)⁻¹ + (i + 1 : ℝ)) / (i + 1 : ℝ))) ≤
          ∏ i ∈ Finset.range m, (((M : ℝ) + (i + 1 : ℝ)) / (i + 1 : ℝ)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        refine mul_le_mul ih (div_le_div_of_nonneg_right (by linarith) (by positivity)) ?_ ?_
        · positivity
        · refine Finset.prod_nonneg fun i _ ↦ by positivity
    exact hmono n
  exact (Nat.ceil_le.mpr hprod_le).trans (polyRank_vandermondeZModMat_ge p ℓ n hℓ)

/-- Counterexample to the intermediate inequality $\lceil p^\ell / \ell \rceil
(\ell - (\ell - 1)/p) \le p^\ell - 1$ in Appendix A (`appendix.tex:69`): at
$(\ell, p) = (2, 3)$, the left-hand side equals $25/3 > 8 = 3^2 - 1$, yet every tuple
$(j_1, \dots, j_n) \in \{0, \dots, 8\}^n$ with $\sum_r j_r \le \lceil 9/2 \rceil = 5$
still satisfies $\sum_r E(j_r) \le 7 < 9$. -/
theorem appendix_intermediate_ineq_counterexample :
    ¬ (((Nat.ceil ((3 : ℝ) ^ 2 / 2) : ℕ) : ℝ) * ((2 : ℝ) - ((2 : ℝ) - 1) / 3) ≤
        (3 : ℝ) ^ 2 - 1) ∧
      ∀ (n : ℕ) (j : Fin n → Fin (3 ^ 2)),
        (∑ r : Fin n, (j r).1) ≤ (3 ^ 2 + 2 - 1) / 2 →
        (∑ r : Fin n, ∑ s ∈ Finset.Icc 1 (j r).1, 3 ^ padicValNat 3 s) ≤ 7 ∧
          7 < 3 ^ 2 := by
  refine ⟨?_, fun n j hj_le ↦ ⟨?_, by decide⟩⟩
  · have hceil : Nat.ceil ((3 : ℝ) ^ 2 / 2) = 5 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      norm_num
    rw [hceil]
    norm_num
  · have hp3 : Nat.Prime 3 := by decide
    have hj5 : (∑ r : Fin n, (j r).1) ≤ 5 := hj_le.trans_eq (by decide)
    change (∑ r : Fin n, padicExpSum 3 (j r).1) ≤ 7
    have hE3 : ∀ r : Fin n, padicExpSum 3 (j r).1 = (j r).1 + 2 * ((j r).1 / 3) := by
      intro r
      rw [padicExpSum_eq hp3 (by decide : 1 ≤ 2) (j r).2]
      simp
      ring
    simp only [hE3, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdiv3 : 3 * (∑ r : Fin n, (j r).1 / 3) ≤ 5 := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun r _ ↦ Nat.mul_div_le (j r).1 3).trans hj5
    omega

end VandermondeRankBound

section ProjectiveRowRestriction

private lemma exists_smul_projective_rep {p ℓ n : ℕ} [hp : Fact p.Prime] (hℓ : 1 ≤ ℓ)
    (hn : 1 ≤ n) (u : Fin n → ZMod (p ^ ℓ)) :
    ∃ (s : ZMod (p ^ ℓ)) (d : ProjectiveSpaceZMod (p ^ ℓ) n), s • d.rep = u := by
  classical
  have hN1 : 1 ≤ p ^ ℓ := Nat.one_le_pow ℓ p hp.out.pos
  have : NeZero (p ^ ℓ) := ⟨Nat.ne_of_gt hN1⟩
  by_cases hu : u = 0
  · obtain ⟨d⟩ := ProjectiveSpaceZMod.nonempty_of_pos hN1 hn
    exact ⟨0, d, by simp [hu]⟩
  · obtain ⟨i_ne, hi_ne⟩ := Function.ne_iff.mp hu
    let supp : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ u i ≠ 0
    have hsupp : supp.Nonempty := ⟨i_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ i_ne, hi_ne⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
      Finset.exists_min_image supp (fun i : Fin n ↦ padicValNat p (u i).val) hsupp
    have hui₀ : u i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hval_ne0 : (u i₀).val ≠ 0 := by
      intro h0
      apply hui₀
      rw [← ZMod.natCast_zmod_val (u i₀), h0, Nat.cast_zero]
    let e := padicValNat p (u i₀).val
    have hdvd_all : ∀ i : Fin n, p ^ e ∣ (u i).val := by
      intro i
      by_cases hui : u i = 0
      · simp [hui]
      · have he_le : e ≤ multiplicity p (u i).val := by
          rw [← Nat.padicValNat_def]
          exact hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩)
        have hval_i_ne0 : (u i).val ≠ 0 := fun h0 ↦ hui
          (by rw [← ZMod.natCast_zmod_val (u i), h0, Nat.cast_zero])
        exact (Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one hval_i_ne0).mpr he_le
    let w : Fin n → ZMod (p ^ ℓ) := fun i ↦ (((u i).val / p ^ e : ℕ) : ZMod (p ^ ℓ))
    have hw_smul : ((p ^ e : ℕ) : ZMod (p ^ ℓ)) • w = u := by
      ext i
      simp only [w, Pi.smul_apply, smul_eq_mul, ← Nat.cast_mul,
        Nat.mul_div_cancel' (hdvd_all i), ZMod.natCast_zmod_val]
    have hw_unimod : IsUnimodular (p ^ ℓ) n w := by
      rw [isUnimodular_primePow_iff hp.out hℓ]
      refine ⟨i₀, ?_⟩
      change IsUnit ((((u i₀).val / p ^ e : ℕ) : ZMod (p ^ ℓ)))
      rw [ZMod.isUnit_iff_coprime]
      have hndvd : ¬ p ∣ (u i₀).val / p ^ e := by
        intro hdvd
        obtain ⟨c, hc⟩ := hdvd
        have hdvd_succ : p ^ (multiplicity p (u i₀).val + 1) ∣ (u i₀).val := by
          rw [← Nat.padicValNat_def]
          refine ⟨c, ?_⟩
          calc
            (u i₀).val = p ^ e * ((u i₀).val / p ^ e) := (Nat.mul_div_cancel' (hdvd_all i₀)).symm
            _ = p ^ e * (p * c) := by rw [hc]
            _ = p ^ (e + 1) * c := by rw [pow_succ, mul_assoc]
        exact pow_succ_multiplicity_not_dvd hval_ne0 hdvd_succ
      exact (hp.out.coprime_iff_not_dvd.mpr hndvd).symm.pow_right ℓ
    let d : ProjectiveSpaceZMod (p ^ ℓ) n := ProjectiveSpaceZMod.mk w hw_unimod
    obtain ⟨c, hc⟩ := ProjectiveSpaceZMod.exists_units_smul_rep hw_unimod rfl
    refine ⟨((p ^ e : ℕ) : ZMod (p ^ ℓ)) * (c : ZMod (p ^ ℓ)), d, ?_⟩
    rw [mul_smul, ← Units.smul_def, hc, hw_smul]

/-- The $\mathbb{F}_p$-linear endomorphism of
$\overline{T}_\ell = \mathbb{F}_p[z] / \langle z^{p^\ell} - 1 \rangle$ induced by the
substitution $z \mapsto z^s$ for $s \in \mathbb{Z}/p^\ell\mathbb{Z}$. -/
@[nolint defsWithUnderscore]
noncomputable def substPow (p ℓ : ℕ) [hp : Fact p.Prime] (s : ZMod (p ^ ℓ)) :
    TBar p ℓ →ₗ[ZMod p] TBar p ℓ :=
  ((Ideal.span ({zPowSubOne (ZMod p) p ℓ} : Set (ZMod p)[X])).restrictScalars (ZMod p)).liftQ
    (Polynomial.aeval
      (Ideal.Quotient.mk (Ideal.span ({zPowSubOne (ZMod p) p ℓ} : Set (ZMod p)[X]))
        (Polynomial.X ^ s.val) : TBar p ℓ)).toLinearMap
    (by
      intro Q hQ
      rw [LinearMap.mem_ker]
      change Q ∈ Ideal.span ({zPowSubOne (ZMod p) p ℓ} : Set (ZMod p)[X]) at hQ
      rw [Ideal.mem_span_singleton] at hQ
      obtain ⟨c, rfl⟩ := hQ
      let π : (ZMod p)[X] →+* TBar p ℓ :=
        Ideal.Quotient.mk (Ideal.span ({zPowSubOne (ZMod p) p ℓ} : Set (ZMod p)[X]))
      have : NeZero (p ^ ℓ) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.out.pos)⟩
      have hz1 : π (Polynomial.X ^ (p ^ ℓ)) = 1 := by
        simpa [π] using tBarZPow_nat p ℓ (p ^ ℓ)
      have heval_mod : (Polynomial.aeval (π (Polynomial.X ^ s.val)))
          (zPowSubOne (ZMod p) p ℓ) = 0 := by
        rw [congrArg (Polynomial.aeval (π (Polynomial.X ^ s.val))) (zPowSubOne_zmod_eq p ℓ),
          map_sub, map_pow, Polynomial.aeval_X (R := ZMod p), map_one, ← map_pow, ← pow_mul,
          mul_comm s.val (p ^ ℓ), pow_mul, map_pow, hz1, one_pow, sub_self]
      change (Polynomial.aeval (π (Polynomial.X ^ s.val)))
        (zPowSubOne (ZMod p) p ℓ * c) = 0
      rw [map_mul, heval_mod, zero_mul])

/-- Applying `substPow p ℓ s` entrywise to row $u$ of `vandermondeZModMat p ℓ n` yields
row $s \cdot u$. -/
theorem substPow_vandermondeZModMat {p ℓ n : ℕ} [hp : Fact p.Prime] (s : ZMod (p ^ ℓ))
    (u v : Fin n → ZMod (p ^ ℓ)) :
    substPow p ℓ s (vandermondeZModMat p ℓ n u v) =
      vandermondeZModMat p ℓ n (s • u) v := by
  have : NeZero (p ^ ℓ) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.out.pos)⟩
  let π : (ZMod p)[X] →+* TBar p ℓ :=
    Ideal.Quotient.mk (Ideal.span ({zPowSubOne (ZMod p) p ℓ} : Set (ZMod p)[X]))
  rw [vandermondeZModMat_apply, vandermondeZModMat_apply]
  change (Polynomial.aeval (π (Polynomial.X ^ s.val)))
      ((Polynomial.X : (ZMod p)[X]) ^ (dotProduct u v).val) =
    π (Polynomial.X ^ (dotProduct (s • u) v).val)
  rw [map_pow, Polynomial.aeval_X (R := ZMod p), ← map_pow, ← pow_mul,
    tBarZPow_nat p ℓ (s.val * (dotProduct u v).val)]
  have hcast : ((s.val * (dotProduct u v).val : ℕ) : ZMod (p ^ ℓ)) = dotProduct (s • u) v := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, smul_dotProduct, smul_eq_mul]
  rw [hcast]

/-- Restricting the torus Vandermonde matrix $M_{p^\ell, n}$ to rows indexed by projective
representatives $\mathbb{P}(\mathbb{Z}/p^\ell\mathbb{Z})^{n-1}$ preserves its $\mathbb{F}_p$-rank
whenever $\ell \ge 1$ and $n \ge 1$. -/
theorem polyRank_vandermondeZMod_projective (p ℓ n : ℕ) [hp : Fact p.Prime] (hℓ : 1 ≤ ℓ)
    (hn : 1 ≤ n) :
    polyRank (zPowSubOne (ZMod p) p ℓ)
      (vandermondeZModSubmat p ℓ n (ProjectiveSpaceZMod.rep (N := p ^ ℓ) (n := n))) =
      polyRank (zPowSubOne (ZMod p) p ℓ) (vandermondeZModMat p ℓ n) := by
  let f := zPowSubOne (ZMod p) p ℓ
  let Mproj := vandermondeZModSubmat p ℓ n (ProjectiveSpaceZMod.rep (N := p ^ ℓ) (n := n))
  let Mfull := vandermondeZModMat p ℓ n
  have hd : 0 < f.natDegree := by
    rw [natDegree_zPowSubOne (ZMod p) hp.out.pos ℓ]
    exact Nat.pow_pos hp.out.pos
  rw [polyRank_coeffMatrix, polyRank_coeffMatrix, Matrix.rank_eq_finrank_span_row,
    Matrix.rank_eq_finrank_span_row]
  have hspan : Submodule.span (ZMod p) (Set.range (coeffMatrix f Mproj).row) =
      Submodule.span (ZMod p) (Set.range (coeffMatrix f Mfull).row) := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨deg, d⟩, rfl⟩
      refine Submodule.subset_span ⟨(deg, d.rep), ?_⟩
      ext v
      simp [Mfull, Mproj]
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨deg, u⟩, rfl⟩
      obtain ⟨s, d, hsd⟩ := exists_smul_projective_rep hℓ hn u
      let L : (Fin f.natDegree → ZMod p) →ₗ[ZMod p] (Fin f.natDegree → ZMod p) :=
        (polyRem f).comp ((substPow p ℓ s).comp (polyOfVec f))
      have hrow : (coeffMatrix f Mfull).row (deg, u) =
          ∑ deg' : Fin f.natDegree, L (Pi.single deg' 1) deg •
            (coeffMatrix f Mproj).row (deg', d) := by
        ext v
        simp only [Matrix.row_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          coeffMatrix_apply, Mfull, Mproj, vandermondeZModSubmat_apply]
        rw [← hsd, ← substPow_vandermondeZModMat s d.rep v]
        let y := vandermondeZModMat p ℓ n d.rep v
        have hy : polyRem f (substPow p ℓ s y) = L (polyRem f y) := by
          simp [L, polyOfVec_polyRem hd]
        have hbasis : polyRem f y =
            ∑ deg' : Fin f.natDegree, polyRem f y deg' • Pi.single deg' 1 := by
          ext deg'
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single deg']
          · simp
          · intro k _ hk
            simp [Pi.single_eq_of_ne (Ne.symm hk)]
          · intro hmem
            exact absurd (Finset.mem_univ deg') hmem
        change polyRem f (substPow p ℓ s y) deg =
          ∑ deg' : Fin f.natDegree, L (Pi.single deg' 1) deg * polyRem f y deg'
        conv_lhs => rw [hy, hbasis, map_sum]
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun deg' _ ↦ mul_comm _ _
      rw [hrow]
      refine Submodule.sum_mem _ fun deg' _ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨(deg', d), rfl⟩
  rw [hspan]

end ProjectiveRowRestriction

end Papers.arxiv_2110_14889
