module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Wang, "Some estimates of the
   generalized beukers integral with techniques of partial fraction decomposition",
   arXiv:2101.11396, https://arxiv.org/abs/2101.11396. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Lagrange

/-!
# Partial Fraction Decompositions and Rational Denominator Divisibility

This module formalizes the homogeneous and inhomogeneous partial fraction decompositions over `ℂ`,
together with the rational specialization at distinct nonnegative integer poles and the local and
global denominator divisibility bounds used in the study of generalized Beukers integrals, proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.11396».homPfdWeight`: homogeneous partial fraction residue weights
  $\lambda_i = \prod_{j \ne i} (a_j - a_i)^{-1}$.
* `Papers.«arxiv-2101.11396».hom_pfd_eq`, `Papers.«arxiv-2101.11396».exists_hom_pfd`:
  homogeneous partial fraction decomposition for distinct complex shifts.
* `Papers.«arxiv-2101.11396».sum_homPfdWeight_eq_zero`,
  `Papers.«arxiv-2101.11396».sum_homPfdWeight_one`: vanishing of the residue sum for $n \ge 2$
  and boundary value $1$ at $n = 1$.
* `Papers.«arxiv-2101.11396».inhomPfdCoeff`: inhomogeneous partial fraction coefficients with the
  repaired sign $(-1)^{b_i - j}$.
* `Papers.«arxiv-2101.11396».paperInhomPfdCoeff`,
  `Papers.«arxiv-2101.11396».paperInhomPfdCoeff_counterexample`: literal printed coefficient
  formula with sign $(-1)^{j - 1}$ and concrete counterexample showing it violates both the
  decomposition identity and the zero residue-sum identity under all standing hypotheses.
* `Papers.«arxiv-2101.11396».inhom_pfd_eq`: inhomogeneous partial fraction decomposition for
  distinct complex poles with positive integer multiplicities.
* `Papers.«arxiv-2101.11396».inhomPfdCoeff_ones_eq_homPfdWeight`: consistency of the inhomogeneous
  coefficients with the homogeneous weights when all multiplicities equal $1$.
* `Papers.«arxiv-2101.11396».sum_inhomPfdCoeff_one_eq_zero`,
  `Papers.«arxiv-2101.11396».sum_inhomPfdCoeff_one_eq_zero_of_two_le`,
  `Papers.«arxiv-2101.11396».sum_inhomPfdCoeff_one_single`: vanishing of the leading residue sum
  whenever $\sum_i b_i \ge 2$ (in particular for $r \ge 2$) and boundary value $1$ when $r = 1$
  and $b_0 = 1$.
* `Papers.«arxiv-2101.11396».inhomPfdCoeffRat`,
  `Papers.«arxiv-2101.11396».cast_complex_inhomPfdCoeffRat`,
  `Papers.«arxiv-2101.11396».inhom_pfd_real_eq`,
  `Papers.«arxiv-2101.11396».sum_inhomPfdCoeffRat_one_eq_zero`: rational partial fraction
  coefficients for nonnegative integer poles, compatibility with `inhomPfdCoeff`, real partial
  fraction decomposition, and zero residue sum.
* `Papers.«arxiv-2101.11396».inhomPfdCoeffRat_den_dvd_local`,
  `Papers.«arxiv-2101.11396».inhomPfdCoeffRat_den_dvd_global`: local and global divisibility
  estimates for the reduced denominators of `inhomPfdCoeffRat`.

## Source correspondence

* `\label{lemma1}` (`\label{pfd1}`), `arXiv:2101.11396v1` Section 1: `homPfdWeight`, `hom_pfd_eq`,
  `exists_hom_pfd`, `sum_homPfdWeight_eq_zero`, `sum_homPfdWeight_one` (making explicit $n \ge 1$
  for the decomposition of $1$ and $n \ge 2$ for $\sum_i \lambda_i = 0$).
* `\label{lemma2}`, `arXiv:2101.11396v1` Section 1: `inhomPfdCoeff`, `inhom_pfd_eq`,
  `inhomPfdCoeff_ones_eq_homPfdWeight`, `sum_inhomPfdCoeff_one_eq_zero`,
  `sum_inhomPfdCoeff_one_eq_zero_of_two_le`, `sum_inhomPfdCoeff_one_single`.
* Rational denominator estimates (Steps 1 and 3 of the denominator bound in Section 3 of
  `arXiv:2101.11396v1`): `inhomPfdCoeffRat`, `cast_complex_inhomPfdCoeffRat`,
  `inhom_pfd_real_eq`, `sum_inhomPfdCoeffRat_one_eq_zero`, `inhomPfdCoeffRat_den_dvd_local`,
  `inhomPfdCoeffRat_den_dvd_global`.

## Formalization notes

* In `\label{lemma2}` of `arXiv:2101.11396v1`, the formula for $\mu_{ij}$ is printed with sign
  factor $(-1)^{j - 1}$ instead of $(-1)^{b_i - j}$: when cancelling $(b_i - 1)!$ against
  $(j - 1)! \binom{b_i - 1}{j - 1} = (b_i - 1)! / (b_i - j)!$ in the denominator
  $\prod_{\ell=1}^n (-1)^{b_\ell - 1} (b_\ell - 1)!$, the factor $(-1)^{b_i - 1}$ in the
  denominator was omitted. For $c = (0, 1)$, $b = (2, 1)$, and $x = 2$, the printed formula yields
  $\mu_{0,1} = 1$, $\mu_{0,2} = -1$, and $\mu_{1,1} = 1$, giving $7/12 \ne 1/12$ in the partial
  fraction sum and $\mu_{0,1} + \mu_{1,1} = 2 \ne 0$ (`paperInhomPfdCoeff_counterexample`).
  Restoring $(-1)^{b_i - j}$ yields `inhomPfdCoeff` and `inhom_pfd_eq`.
-/

public section

open Polynomial

namespace Papers.arxiv_2101_11396

/-! ### Homogeneous partial fraction decomposition -/

/-- Homogeneous partial fraction residue weight associated with node index `i` of `a`:
$$\lambda_i = \prod_{j \ne i} \frac{1}{a_j - a_i}.$$ -/
noncomputable def homPfdWeight {n : ℕ} (a : Fin n → ℂ) (i : Fin n) : ℂ :=
  ∏ j ∈ Finset.univ.erase i, (1 : ℂ) / (a j - a i)

theorem homPfdWeight_def {n : ℕ} (a : Fin n → ℂ) (i : Fin n) :
    homPfdWeight a i = ∏ j ∈ Finset.univ.erase i, (1 : ℂ) / (a j - a i) := by
  rfl

private lemma homPfdWeight_eq_nodalWeight {n : ℕ} (a : Fin n → ℂ) (i : Fin n) :
    homPfdWeight a i = Lagrange.nodalWeight Finset.univ (fun j ↦ -a j) i := by
  rw [homPfdWeight, Lagrange.nodalWeight]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [one_div, neg_sub_neg]

/-- Homogeneous partial fraction decomposition: for `1 ≤ n`, pairwise distinct complex parameters
`a i`, and any `x` avoiding all poles `-a i`, the reciprocal product `∏ i, 1 / (a i + x)` equals
`∑ i, homPfdWeight a i / (a i + x)`. -/
theorem hom_pfd_eq {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℂ} (ha : Function.Injective a)
    {x : ℂ} (hx : ∀ i : Fin n, x ≠ -a i) :
    (∏ i : Fin n, (1 : ℂ) / (a i + x)) = ∑ i : Fin n, homPfdWeight a i / (a i + x) := by
  let s : Finset (Fin n) := Finset.univ
  let v : Fin n → ℂ := fun j ↦ -a j
  have hvs : Set.InjOn v s := (neg_injective.comp ha).injOn
  have hs : s.Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hinterp := Lagrange.eval_interpolate_not_at_node (s := s) (v := v) 1 (fun i _ ↦ hx i)
  rw [Lagrange.interpolate_one hvs hs, eval_one, Lagrange.eval_nodal] at hinterp
  have hprod_eq : (∏ i ∈ s, (x - v i)) = ∏ i : Fin n, (a i + x) :=
    Finset.prod_congr rfl fun i _ ↦ by simp [v, sub_neg_eq_add, add_comm]
  have hprod_ne : (∏ i : Fin n, (a i + x)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _ h0
    exact hx i (eq_neg_of_add_eq_zero_right h0)
  have hsum_eq :
      (∑ i ∈ s, Lagrange.nodalWeight s v i * (x - v i)⁻¹ * (1 : Fin n → ℂ) i) =
        ∑ i : Fin n, homPfdWeight a i / (a i + x) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.one_apply, mul_one, ← homPfdWeight_eq_nodalWeight, div_eq_mul_inv]
    congr 2
    simp [v, sub_neg_eq_add, add_comm]
  rw [hprod_eq, hsum_eq] at hinterp
  calc
    (∏ i : Fin n, (1 : ℂ) / (a i + x))
      = (∏ i : Fin n, (a i + x))⁻¹ *
          ((∏ i : Fin n, (a i + x)) * ∑ i : Fin n, homPfdWeight a i / (a i + x)) := by
        rw [← hinterp, mul_one]
        simp [one_div, Finset.prod_inv_distrib]
    _ = ∑ i : Fin n, homPfdWeight a i / (a i + x) := by
        rw [← mul_assoc, inv_mul_cancel₀ hprod_ne, one_mul]

/-- Existence and explicit formula for the homogeneous partial fraction decomposition of
`∏ i, 1 / (a i + x)` when `1 ≤ n` and `a` is injective. -/
theorem exists_hom_pfd {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℂ} (ha : Function.Injective a) :
    ∃ lam : Fin n → ℂ,
      (∀ i, lam i = ∏ j ∈ Finset.univ.erase i, (1 : ℂ) / (a j - a i)) ∧
        ∀ x : ℂ, (∀ i, x ≠ -a i) →
          (∏ i : Fin n, (1 : ℂ) / (a i + x)) = ∑ i : Fin n, lam i / (a i + x) :=
  ⟨homPfdWeight a, fun i ↦ homPfdWeight_def a i, fun _ hx ↦ hom_pfd_eq hn ha hx⟩

/-- When `2 ≤ n` and `a : Fin n → ℂ` is injective, the homogeneous partial fraction weights sum to
zero. -/
theorem sum_homPfdWeight_eq_zero {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℂ}
    (ha : Function.Injective a) :
    (∑ i : Fin n, homPfdWeight a i) = 0 := by
  let s : Finset (Fin n) := Finset.univ
  let v : Fin n → ℂ := fun j ↦ -a j
  have hvs : Set.InjOn v s := (neg_injective.comp ha).injOn
  have hdeg : (1 : ℂ[X]).degree < s.card := by
    rw [degree_one, Finset.card_univ, Fintype.card_fin]
    exact Nat.cast_pos.mpr (by omega)
  have hcoeff := Lagrange.coeff_eq_sum hvs hdeg
  have hcard : s.card - 1 ≠ 0 := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  simp only [coeff_one, hcard, ↓reduceIte] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_one, homPfdWeight, one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [v]
  ring

/-- At the boundary `n = 1`, the sum of homogeneous partial fraction weights equals `1`. -/
theorem sum_homPfdWeight_one (a : Fin 1 → ℂ) :
    (∑ i : Fin 1, homPfdWeight a i) = 1 := by
  simp [homPfdWeight]

/-- At the boundary `n = 1`, the sum of homogeneous partial fraction weights is nonzero, showing
that `2 ≤ n` is sharp in `sum_homPfdWeight_eq_zero`. -/
theorem sum_homPfdWeight_one_ne_zero (a : Fin 1 → ℂ) :
    (∑ i : Fin 1, homPfdWeight a i) ≠ 0 := by
  rw [sum_homPfdWeight_one]
  exact one_ne_zero

/-! ### Inhomogeneous partial fraction decomposition and sign counterexample -/

/-- Inhomogeneous partial fraction coefficient associated with pole index `i`, multiplicity tuple
`b`, and pole order `j`:
$$\mu_{ij} = \frac{(-1)^{b_i - j}}{(b_i - j)!}
  \left.\frac{d^{b_i - j}}{dz^{b_i - j}}\right|_{z = c_i}
  \prod_{\ell \ne i} \frac{1}{(c_\ell - z)^{b_\ell}}.$$ -/
noncomputable def inhomPfdCoeff {r : ℕ} (c : Fin r → ℂ) (b : Fin r → ℕ)
    (i : Fin r) (j : ℕ) : ℂ :=
  ((-1 : ℂ) ^ (b i - j) / ((b i - j).factorial : ℂ)) *
    iteratedDeriv (b i - j)
      (fun z : ℂ ↦ ∏ l ∈ Finset.univ.erase i, (1 : ℂ) / (c l - z) ^ b l) (c i)

theorem inhomPfdCoeff_def {r : ℕ} (c : Fin r → ℂ) (b : Fin r → ℕ)
    (i : Fin r) (j : ℕ) :
    inhomPfdCoeff c b i j =
      ((-1 : ℂ) ^ (b i - j) / ((b i - j).factorial : ℂ)) *
        iteratedDeriv (b i - j)
          (fun z : ℂ ↦ ∏ l ∈ Finset.univ.erase i, (1 : ℂ) / (c l - z) ^ b l) (c i) := by
  rfl

/-- Unrepaired coefficient expression carrying the sign `(-1) ^ (j - 1)` in place of
`(-1) ^ (b i - j)`. -/
noncomputable def paperInhomPfdCoeff {r : ℕ} (c : Fin r → ℂ) (b : Fin r → ℕ)
    (i : Fin r) (j : ℕ) : ℂ :=
  ((-1 : ℂ) ^ (j - 1) / ((b i - j).factorial : ℂ)) *
    iteratedDeriv (b i - j)
      (fun z : ℂ ↦ ∏ l ∈ Finset.univ.erase i, (1 : ℂ) / (c l - z) ^ b l) (c i)

theorem paperInhomPfdCoeff_def {r : ℕ} (c : Fin r → ℂ) (b : Fin r → ℕ)
    (i : Fin r) (j : ℕ) :
    paperInhomPfdCoeff c b i j =
      ((-1 : ℂ) ^ (j - 1) / ((b i - j).factorial : ℂ)) *
        iteratedDeriv (b i - j)
          (fun z : ℂ ↦ ∏ l ∈ Finset.univ.erase i, (1 : ℂ) / (c l - z) ^ b l) (c i) := by
  rfl

private lemma erase_fin_two_zero :
    (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by
  decide

private lemma erase_fin_two_one :
    (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by
  decide

private lemma hasDerivAt_const_sub_id (a z₀ : ℂ) :
    HasDerivAt (fun z : ℂ ↦ a - z) (-1) z₀ := by
  convert (hasDerivAt_const z₀ a).fun_sub (hasDerivAt_id z₀) using 1
  · rfl
  · norm_num

private lemma deriv_one_sub_inv_at_zero :
    deriv (fun z : ℂ ↦ (1 : ℂ) / (1 - z)) 0 = 1 := by
  have hd : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) / (1 - z))
      (((0 : ℂ) * (1 - 0) - 1 * (-1)) / (1 - 0) ^ 2) 0 :=
    (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_div (hasDerivAt_const_sub_id 1 0) (by norm_num)
  simpa using hd.deriv

/-- Concrete counterexample with distinct poles `c = ![0, 1]`, positive multiplicities
`b = ![2, 1]`, and evaluation point `x = 2`, showing that `paperInhomPfdCoeff` satisfies all
standing hypotheses while violating both the partial fraction identity and the zero residue-sum
identity. -/
theorem paperInhomPfdCoeff_counterexample :
    let c : Fin 2 → ℂ := ![0, 1]
    let b : Fin 2 → ℕ := ![2, 1]
    let x : ℂ := 2
    Function.Injective c ∧ (∀ i, 1 ≤ b i) ∧ (∀ i, x ≠ -c i) ∧
      (∏ i : Fin 2, (1 : ℂ) / (c i + x) ^ b i) ≠
        ∑ i : Fin 2, ∑ j ∈ Finset.Icc 1 (b i),
          paperInhomPfdCoeff c b i j / (c i + x) ^ j ∧
      (∑ i : Fin 2, paperInhomPfdCoeff c b i 1) ≠ 0 := by
  dsimp only
  let c : Fin 2 → ℂ := ![0, 1]
  let b : Fin 2 → ℕ := ![2, 1]
  have hc : Function.Injective c := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢
  have hb : ∀ i : Fin 2, 1 ≤ b i := by
    intro i
    fin_cases i <;> simp [b]
  have hx : ∀ i : Fin 2, (2 : ℂ) ≠ -c i := by
    intro i
    fin_cases i <;> norm_num [c]
  have h01 : paperInhomPfdCoeff c b 0 1 = 1 := by
    rw [paperInhomPfdCoeff_def]
    simp only [c, b, Matrix.cons_val_zero, erase_fin_two_zero, Finset.prod_singleton,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.reduceSub, pow_zero, Nat.factorial_one,
      Nat.cast_one, div_one, one_mul, pow_one, iteratedDeriv_one]
    exact deriv_one_sub_inv_at_zero
  have h02 : paperInhomPfdCoeff c b 0 2 = -1 := by
    rw [paperInhomPfdCoeff_def]
    simp [c, b, erase_fin_two_zero]
  have h11 : paperInhomPfdCoeff c b 1 1 = 1 := by
    rw [paperInhomPfdCoeff_def]
    simp [c, b, erase_fin_two_one]
  have hpfd :
      (∏ i : Fin 2, (1 : ℂ) / (c i + 2) ^ b i) ≠
        ∑ i : Fin 2, ∑ j ∈ Finset.Icc 1 (b i),
          paperInhomPfdCoeff c b i j / (c i + 2) ^ j := by
    have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    have hIcc1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
    rw [Fin.prod_univ_two, Fin.sum_univ_two]
    simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hIcc2, hIcc1]
    rw [Finset.sum_pair (by decide), Finset.sum_singleton, h01, h02, h11]
    norm_num [c]
  have hres : (∑ i : Fin 2, paperInhomPfdCoeff c b i 1) ≠ 0 := by
    rw [Fin.sum_univ_two, h01, h11]
    norm_num
  exact ⟨hc, hb, hx, hpfd, hres⟩

/-! ### Algebraic existence and derivative identification for `inhom_pfd_eq` -/

private lemma isCoprime_X_add_C_of_ne {z w : ℂ} (hzw : z ≠ w) :
    IsCoprime (X + C z) (X + C w) := by
  refine ⟨C (z - w)⁻¹, -C (z - w)⁻¹, ?_⟩
  have hsub : z - w ≠ 0 := sub_ne_zero.mpr hzw
  calc
    C (z - w)⁻¹ * (X + C z) + -C (z - w)⁻¹ * (X + C w)
      = C (z - w)⁻¹ * ((X + C z) - (X + C w)) := by ring
    _ = C (z - w)⁻¹ * C (z - w) := by simp [C_sub]
    _ = C ((z - w)⁻¹ * (z - w)) := by rw [← C_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]

private lemma eq_C_of_degree_lt_X_add_C {p : ℂ[X]} {z : ℂ}
    (hp : p.degree < (X + C z).degree) : p = C (p.coeff 0) := by
  rw [degree_X_add_C] at hp
  by_cases hp0 : p = 0
  · subst hp0
    simp
  · refine eq_C_of_natDegree_eq_zero ?_
    have hlt : p.natDegree < 1 := by
      rw [degree_eq_natDegree hp0] at hp
      exact WithBot.coe_lt_coe.mp hp
    omega

private lemma monic_prod_X_add_C_pow {r : ℕ} (s : Finset (Fin r)) (c : Fin r → ℂ)
    (b : Fin r → ℕ) : (∏ l ∈ s, (X + C (c l)) ^ b l).Monic :=
  monic_prod_of_monic s _ fun l _ ↦ (monic_X_add_C (c l)).pow (b l)

private lemma natDegree_prod_X_add_C_pow {r : ℕ} (s : Finset (Fin r)) (c : Fin r → ℂ)
    (b : Fin r → ℕ) : (∏ l ∈ s, (X + C (c l)) ^ b l).natDegree = ∑ l ∈ s, b l := by
  rw [natDegree_prod_of_monic s _ fun l _ ↦ (monic_X_add_C (c l)).pow (b l)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [(monic_X_add_C (c l)).natDegree_pow, natDegree_X_add_C, mul_one]

/-- Cleared-denominator polynomial decomposition for `∏ i, (X + C (c i)) ^ b i`. -/
private lemma exists_cleared_inhom_poly {r : ℕ} (hr : 1 ≤ r) {c : Fin r → ℂ}
    (hc : Function.Injective c) {b : Fin r → ℕ} (hb : ∀ i, 1 ≤ b i) :
    ∃ μ : Fin r → ℕ → ℂ,
      (1 : ℂ[X]) =
        ∑ i : Fin r, ∑ j ∈ Finset.Icc 1 (b i),
          C (μ i j) * (X + C (c i)) ^ (b i - j) *
            ∏ l ∈ Finset.univ.erase i, (X + C (c l)) ^ b l := by
  let g : Fin r → ℂ[X] := fun i ↦ X + C (c i)
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin r)), (g i).Monic :=
    fun i _ ↦ monic_X_add_C (c i)
  have hcop : Set.Pairwise (Finset.univ : Finset (Fin r)) fun i l ↦ IsCoprime (g i) (g l) :=
    fun i _ l _ hil ↦ isCoprime_X_add_C_of_ne (hc.ne hil)
  obtain ⟨q, rem, hdeg, h1⟩ :=
    Polynomial.eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow (1 : ℂ[X]) hg hcop b
  let B : ℕ := ∑ i : Fin r, b i
  have hB_pos : 1 ≤ B := by
    have i0 : Fin r := ⟨0, hr⟩
    exact (hb i0).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0))
  have hP_monic : (∏ i : Fin r, g i ^ b i).Monic := monic_prod_X_add_C_pow Finset.univ c b
  have hP_deg : (∏ i : Fin r, g i ^ b i).degree = B := by
    rw [degree_eq_natDegree hP_monic.ne_zero, natDegree_prod_X_add_C_pow]
  have hbot_lt_B : (⊥ : WithBot ℕ) < (B : WithBot ℕ) :=
    bot_lt_iff_ne_bot.mpr (WithBot.natCast_ne_bot B)
  have hS_deg :
      (∑ i : Fin r, ∑ k : Fin (b i),
        rem i k * g i ^ k.1 * ∏ l ∈ Finset.univ.erase i, g l ^ b l).degree < B := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff hbot_lt_B).mpr fun i _ ↦ ?_)
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff hbot_lt_B).mpr fun k _ ↦ ?_)
    by_cases hrem0 : rem i k = 0
    · simp only [hrem0, zero_mul, degree_zero]
      exact hbot_lt_B
    · have hrem_eq := eq_C_of_degree_lt_X_add_C (hdeg i (Finset.mem_univ i) k)
      have hrem_nd : (rem i k).natDegree = 0 := by
        rw [hrem_eq]
        exact natDegree_C _
      have hgi_monic : (g i ^ k.1).Monic := (monic_X_add_C (c i)).pow k.1
      have hpr_monic : (∏ l ∈ Finset.univ.erase i, g l ^ b l).Monic :=
        monic_prod_X_add_C_pow (Finset.univ.erase i) c b
      have hmul_ne : rem i k * g i ^ k.1 * ∏ l ∈ Finset.univ.erase i, g l ^ b l ≠ 0 :=
        mul_ne_zero (mul_ne_zero hrem0 hgi_monic.ne_zero) hpr_monic.ne_zero
      rw [degree_eq_natDegree hmul_ne, Nat.cast_lt]
      rw [natDegree_mul (mul_ne_zero hrem0 hgi_monic.ne_zero) hpr_monic.ne_zero,
        natDegree_mul hrem0 hgi_monic.ne_zero, hrem_nd, zero_add,
        (monic_X_add_C (c i)).natDegree_pow, natDegree_X_add_C, mul_one,
        natDegree_prod_X_add_C_pow]
      have hsplit := Finset.add_sum_erase Finset.univ b (Finset.mem_univ i)
      have hklt : k.1 < b i := k.isLt
      change k.1 + ∑ l ∈ Finset.univ.erase i, b l < ∑ l : Fin r, b l
      omega
  have hq0 : q = 0 := by
    by_contra hq
    have hqp_eq : q * ∏ i : Fin r, g i ^ b i =
        1 - ∑ i : Fin r, ∑ k : Fin (b i),
          rem i k * g i ^ k.1 * ∏ l ∈ Finset.univ.erase i, g l ^ b l := by
      linear_combination -h1
    have hdeg_lhs : (B : WithBot ℕ) ≤ (q * ∏ i : Fin r, g i ^ b i).degree := by
      rw [degree_mul, hP_deg]
      exact le_add_of_nonneg_left (zero_le_degree_iff.mpr hq)
    have hdeg_rhs :
        (1 - ∑ i : Fin r, ∑ k : Fin (b i),
          rem i k * g i ^ k.1 * ∏ l ∈ Finset.univ.erase i, g l ^ b l).degree < B := by
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ hS_deg)
      rw [degree_one]
      exact Nat.cast_pos.mpr hB_pos
    rw [hqp_eq] at hdeg_lhs
    exact not_lt_of_ge hdeg_lhs hdeg_rhs
  rw [hq0, zero_mul, zero_add] at h1
  let μ : Fin r → ℕ → ℂ := fun i j ↦
    if hj : 1 ≤ j ∧ j ≤ b i then (rem i ⟨b i - j, by omega⟩).coeff 0 else 0
  refine ⟨μ, h1.trans ?_⟩
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi_pos : 0 < b i := hb i
  refine Finset.sum_nbij' (fun k : Fin (b i) ↦ b i - k.1)
    (fun j ↦ if h : 1 ≤ j ∧ j ≤ b i then ⟨b i - j, by omega⟩ else ⟨0, hbi_pos⟩)
    (fun k _ ↦ ?_) (fun _ _ ↦ Finset.mem_univ _) (fun k _ ↦ ?_) (fun j hj ↦ ?_) (fun k _ ↦ ?_)
  · rw [Finset.mem_Icc]
    have hk := k.isLt
    omega
  · have hk := k.isLt
    have hcond : 1 ≤ b i - k.1 ∧ b i - k.1 ≤ b i := ⟨by omega, by omega⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    ext
    dsimp only
    omega
  · rw [Finset.mem_Icc] at hj
    rw [dite_eq_left_of_eq_true (eq_true hj)]
    dsimp only
    omega
  · have hremC := eq_C_of_degree_lt_X_add_C (hdeg i (Finset.mem_univ i) k)
    have hk := k.isLt
    have hcond : 1 ≤ b i - k.1 ∧ b i - k.1 ≤ b i := ⟨by omega, by omega⟩
    have hsub : b i - (b i - k.1) = k.1 := by omega
    have hk_eq : (⟨b i - (b i - k.1), by omega⟩ : Fin (b i)) = k := Fin.ext hsub
    have hμ : μ i (b i - k.1) = (rem i k).coeff 0 := by
      dsimp only [μ]
      rw [dite_eq_left_of_eq_true (eq_true hcond), hk_eq]
    rw [hμ, ← hremC, hsub]

private lemma contDiffAt_shifted_inv_pow {a z₀ : ℂ} (ha : a ≠ z₀) (m k : ℕ) :
    ContDiffAt ℂ k (fun w : ℂ ↦ (1 : ℂ) / (a - (z₀ - w)) ^ m) 0 := by
  refine ContDiffAt.div contDiffAt_const ?_ (pow_ne_zero m (by simpa [sub_eq_zero] using ha))
  exact (contDiffAt_const.sub (contDiffAt_const.sub contDiffAt_id)).pow m

private lemma cleared_poly_shifted_eq {r : ℕ} {c : Fin r → ℂ} {b : Fin r → ℕ}
    {μ : Fin r → ℕ → ℂ}
    (hpoly : (1 : ℂ[X]) =
      ∑ i : Fin r, ∑ j ∈ Finset.Icc 1 (b i),
        C (μ i j) * (X + C (c i)) ^ (b i - j) *
          ∏ l ∈ Finset.univ.erase i, (X + C (c l)) ^ b l)
    (i : Fin r) {w : ℂ} (hw : ∀ l ∈ Finset.univ.erase i, c l - (c i - w) ≠ 0) :
    (∏ l ∈ Finset.univ.erase i, (1 : ℂ) / (c l - (c i - w)) ^ b l) =
      (∑ j' ∈ Finset.Icc 1 (b i), μ i j' * w ^ (b i - j')) +
        w ^ b i * ∑ m ∈ Finset.univ.erase i, ∑ j' ∈ Finset.Icc 1 (b m),
          μ m j' / (c m - (c i - w)) ^ j' := by
  let G : ℂ := ∑ m ∈ Finset.univ.erase i, ∑ j' ∈ Finset.Icc 1 (b m),
    μ m j' / (c m - (c i - w)) ^ j'
  let P : ℂ := ∑ j' ∈ Finset.Icc 1 (b i), μ i j' * w ^ (b i - j')
  have heval := congr_arg (Polynomial.eval (w - c i)) hpoly
  simp only [eval_one, eval_finsetSum, eval_mul, eval_pow, eval_add, eval_X, eval_C,
    eval_prod] at heval
  have hshift : ∀ l : Fin r, w - c i + c l = c l - (c i - w) := fun _ ↦ by ring
  simp_rw [hshift] at heval
  have hshift_i : c i - (c i - w) = w := by ring
  have hprod_ne : (∏ l ∈ Finset.univ.erase i, (c l - (c i - w)) ^ b l) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact fun l hl ↦ pow_ne_zero (b l) (hw l hl)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at heval
  have hterm_i :
      (∑ j' ∈ Finset.Icc 1 (b i),
        μ i j' * (c i - (c i - w)) ^ (b i - j') *
          ∏ l ∈ Finset.univ.erase i, (c l - (c i - w)) ^ b l) =
        P * ∏ l ∈ Finset.univ.erase i, (c l - (c i - w)) ^ b l := by
    simp_rw [hshift_i, ← Finset.sum_mul]
    rfl
  have hterm_rest :
      (∑ m ∈ Finset.univ.erase i, ∑ j' ∈ Finset.Icc 1 (b m),
        μ m j' * (c m - (c i - w)) ^ (b m - j') *
          ∏ l ∈ Finset.univ.erase m, (c l - (c i - w)) ^ b l) =
        (w ^ b i * G) * ∏ l ∈ Finset.univ.erase i, (c l - (c i - w)) ^ b l := by
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
    have him : i ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hmi.symm, Finset.mem_univ i⟩
    have herase_comm : (Finset.univ.erase m).erase i = (Finset.univ.erase i).erase m := by
      ext t
      simp [and_comm]
    refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    rw [Finset.mem_Icc] at hj'
    have hcm_ne : c m - (c i - w) ≠ 0 := hw m hm
    rw [← Finset.mul_prod_erase (Finset.univ.erase m) _ him, herase_comm, hshift_i]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hm]
    have hdiv_mul :
        μ m j' / (c m - (c i - w)) ^ j' * (c m - (c i - w)) ^ b m =
          μ m j' * (c m - (c i - w)) ^ (b m - j') := by
      rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero j' hcm_ne)]
      calc
        μ m j' * (c m - (c i - w)) ^ b m
          = μ m j' * ((c m - (c i - w)) ^ (b m - j') * (c m - (c i - w)) ^ j') := by
            rw [← pow_add, Nat.sub_add_cancel hj'.2]
        _ = μ m j' * (c m - (c i - w)) ^ (b m - j') * (c m - (c i - w)) ^ j' := by ring
    calc
      μ m j' * (c m - (c i - w)) ^ (b m - j') *
          (w ^ b i * ∏ x ∈ (Finset.univ.erase i).erase m, (c x - (c i - w)) ^ b x)
        = w ^ b i * (μ m j' * (c m - (c i - w)) ^ (b m - j')) *
            ∏ x ∈ (Finset.univ.erase i).erase m, (c x - (c i - w)) ^ b x := by ring
      _ = w ^ b i * (μ m j' / (c m - (c i - w)) ^ j' * (c m - (c i - w)) ^ b m) *
            ∏ x ∈ (Finset.univ.erase i).erase m, (c x - (c i - w)) ^ b x := by rw [← hdiv_mul]
      _ = w ^ b i *
            (μ m j' / (c m - (c i - w)) ^ j' *
              ((c m - (c i - w)) ^ b m *
                ∏ x ∈ (Finset.univ.erase i).erase m, (c x - (c i - w)) ^ b x)) := by ring
  rw [hterm_i, hterm_rest, ← add_mul] at heval
  change _ = P + w ^ b i * G
  calc
    (∏ l ∈ Finset.univ.erase i, (1 : ℂ) / (c l - (c i - w)) ^ b l)
      = 1 * (∏ l ∈ Finset.univ.erase i, (c l - (c i - w)) ^ b l)⁻¹ := by
        simp [one_div, Finset.prod_inv_distrib]
    _ = ((P + w ^ b i * G) *
          ∏ l ∈ Finset.univ.erase i, (c l - (c i - w)) ^ b l) *
          (∏ l ∈ Finset.univ.erase i, (c l - (c i - w)) ^ b l)⁻¹ := by rw [← heval]
    _ = P + w ^ b i * G := by rw [mul_assoc, mul_inv_cancel₀ hprod_ne, mul_one]

/-- Identification of the polynomial coefficients with `inhomPfdCoeff`. -/
private lemma eq_inhomPfdCoeff_of_cleared_poly {r : ℕ} {c : Fin r → ℂ} (hc : Function.Injective c)
    {b : Fin r → ℕ} {μ : Fin r → ℕ → ℂ}
    (hpoly : (1 : ℂ[X]) =
      ∑ i : Fin r, ∑ j ∈ Finset.Icc 1 (b i),
        C (μ i j) * (X + C (c i)) ^ (b i - j) *
          ∏ l ∈ Finset.univ.erase i, (X + C (c l)) ^ b l)
    (i : Fin r) {j : ℕ} (hj : j ∈ Finset.Icc 1 (b i)) :
    μ i j = inhomPfdCoeff c b i j := by
  rw [Finset.mem_Icc] at hj
  rcases hj with ⟨hj1, hj2⟩
  let k : ℕ := b i - j
  let H : ℂ → ℂ := fun z ↦ ∏ l ∈ Finset.univ.erase i, (1 : ℂ) / (c l - z) ^ b l
  let G : ℂ → ℂ := fun w ↦
    ∑ m ∈ Finset.univ.erase i, ∑ j' ∈ Finset.Icc 1 (b m),
      μ m j' / (c m - (c i - w)) ^ j'
  let P : ℂ → ℂ := fun w ↦ ∑ j' ∈ Finset.Icc 1 (b i), μ i j' * w ^ (b i - j')
  have hU_open : IsOpen {w : ℂ | ∀ l ∈ Finset.univ.erase i, c l - (c i - w) ≠ 0} := by
    have hset : {w : ℂ | ∀ l ∈ Finset.univ.erase i, c l - (c i - w) ≠ 0} =
        ⋂ l ∈ Finset.univ.erase i, {w : ℂ | c l - (c i - w) ≠ 0} := by
      ext w
      simp
    rw [hset]
    refine isOpen_biInter_finset fun l _ ↦ ?_
    exact isOpen_ne.preimage (continuous_const.sub (continuous_const.sub continuous_id))
  have h0_mem : (0 : ℂ) ∈ {w : ℂ | ∀ l ∈ Finset.univ.erase i, c l - (c i - w) ≠ 0} := by
    intro l hl
    rw [Finset.mem_erase] at hl
    rw [sub_zero, sub_ne_zero]
    exact hc.ne hl.1
  have hev : (fun w ↦ H (c i - w)) =ᶠ[nhds (0 : ℂ)] fun w ↦ P w + w ^ b i * G w :=
    Filter.eventually_of_mem (hU_open.mem_nhds h0_mem)
      fun _ hw ↦ cleared_poly_shifted_eq hpoly i hw
  have hder_eq := hev.iteratedDeriv_eq k
  have hder_lhs : iteratedDeriv k (fun w ↦ H (c i - w)) 0 =
      (-1 : ℂ) ^ k * iteratedDeriv k H (c i) := by
    have hcomp := congr_fun (iteratedDeriv_comp_const_sub k H (c i)) 0
    simpa [smul_eq_mul] using hcomp
  have hP_cd : ContDiffAt ℂ k P 0 :=
    ContDiffAt.sum fun _ _ ↦ contDiffAt_const.mul (contDiffAt_id.pow _)
  have hG_cd : ContDiffAt ℂ k G 0 := by
    refine ContDiffAt.sum fun m hm ↦ ContDiffAt.sum fun j' _ ↦ ?_
    have hmc : c m ≠ c i := hc.ne (Finset.mem_erase.mp hm).1
    simpa [div_eq_mul_inv] using contDiffAt_const.mul (contDiffAt_shifted_inv_pow hmc j' k)
  have hpow_cd : ContDiffAt ℂ k (fun w : ℂ ↦ w ^ b i) 0 := contDiffAt_id.pow (b i)
  have hrem_cd : ContDiffAt ℂ k (fun w : ℂ ↦ w ^ b i * G w) 0 := hpow_cd.mul hG_cd
  have hder_P : iteratedDeriv k P 0 = μ i j * (k.factorial : ℂ) := by
    have hsum := iteratedDeriv_fun_sum (x := (0 : ℂ)) (n := k)
      (I := Finset.Icc 1 (b i)) (f := fun j' (w : ℂ) ↦ μ i j' * w ^ (b i - j'))
      (fun _ _ ↦ contDiffAt_const.mul (contDiffAt_id.pow _))
    change iteratedDeriv k (fun w ↦ ∑ j' ∈ Finset.Icc 1 (b i), μ i j' * w ^ (b i - j')) 0 = _
    rw [hsum]
    have hterm : ∀ j' ∈ Finset.Icc 1 (b i),
        iteratedDeriv k (fun w : ℂ ↦ μ i j' * w ^ (b i - j')) 0 =
          if j' = j then μ i j * (k.factorial : ℂ) else 0 := by
      intro j' hj'
      rw [Finset.mem_Icc] at hj'
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      by_cases hjj : j' = j
      · subst hjj
        simp [k]
      · have hne : k ≠ b i - j' := by omega
        simp [hne, hjj]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.Icc 1 (b i)) j]
    simp [Finset.mem_Icc, hj1, hj2]
  have hder_rem : iteratedDeriv k (fun w : ℂ ↦ w ^ b i * G w) 0 = 0 := by
    rw [iteratedDeriv_fun_mul hpow_cd hG_cd]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_range] at hp
    have hp_ne : p ≠ b i := by omega
    rw [iteratedDeriv_fun_pow_zero]
    simp [hp_ne]
  have hder_rhs : iteratedDeriv k (fun w ↦ P w + w ^ b i * G w) 0 =
      μ i j * (k.factorial : ℂ) := by
    rw [iteratedDeriv_fun_add hP_cd hrem_cd, hder_P, hder_rem, add_zero]
  rw [hder_lhs, hder_rhs] at hder_eq
  have hfact_ne : ((k.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [inhomPfdCoeff_def]
  change μ i j = ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * iteratedDeriv k H (c i)
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hfact_ne]
  exact hder_eq

/-- Inhomogeneous partial fraction decomposition: for `1 ≤ r`, pairwise distinct complex shifts
`c i`, positive integer multiplicities `b i ≥ 1`, and any `x` avoiding all poles `-c i`,
`∏ i, 1 / (c i + x) ^ b i` decomposes as
`∑ i, ∑ j ∈ Finset.Icc 1 (b i), inhomPfdCoeff c b i j / (c i + x) ^ j`. -/
theorem inhom_pfd_eq {r : ℕ} (hr : 1 ≤ r) {c : Fin r → ℂ} (hc : Function.Injective c)
    {b : Fin r → ℕ} (hb : ∀ i, 1 ≤ b i) {x : ℂ} (hx : ∀ i : Fin r, x ≠ -c i) :
    (∏ i : Fin r, (1 : ℂ) / (c i + x) ^ b i) =
      ∑ i : Fin r, ∑ j ∈ Finset.Icc 1 (b i), inhomPfdCoeff c b i j / (c i + x) ^ j := by
  obtain ⟨μ, hpoly⟩ := exists_cleared_inhom_poly hr hc hb
  have hμ_eq : ∀ i : Fin r, ∀ j ∈ Finset.Icc 1 (b i), μ i j = inhomPfdCoeff c b i j :=
    fun i j hj ↦ eq_inhomPfdCoeff_of_cleared_poly hc hpoly i hj
  have heval := congr_arg (Polynomial.eval x) hpoly
  simp only [eval_one, eval_finsetSum, eval_mul, eval_pow, eval_add, eval_X, eval_C,
    eval_prod] at heval
  have hcx_ne : ∀ l : Fin r, c l + x ≠ 0 := fun l h0 ↦
    hx l (eq_neg_of_add_eq_zero_right h0)
  have hprod_ne : (∏ l : Fin r, (c l + x) ^ b l) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact fun l _ ↦ pow_ne_zero (b l) (hcx_ne l)
  have hcomm : ∀ l : Fin r, x + c l = c l + x := fun l ↦ add_comm x (c l)
  simp_rw [hcomm] at heval
  have hrhs :
      (∑ i : Fin r, ∑ j ∈ Finset.Icc 1 (b i),
        μ i j * (c i + x) ^ (b i - j) *
          ∏ l ∈ Finset.univ.erase i, (c l + x) ^ b l) =
        (∑ i : Fin r, ∑ j ∈ Finset.Icc 1 (b i),
          inhomPfdCoeff c b i j / (c i + x) ^ j) * ∏ l : Fin r, (c l + x) ^ b l := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hμ_eq i j hj]
    rw [Finset.mem_Icc] at hj
    rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ (c l + x) ^ b l) (Finset.mem_univ i)]
    have hpow :
        inhomPfdCoeff c b i j / (c i + x) ^ j * (c i + x) ^ b i =
          inhomPfdCoeff c b i j * (c i + x) ^ (b i - j) := by
      rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero j (hcx_ne i))]
      calc
        inhomPfdCoeff c b i j * (c i + x) ^ b i
          = inhomPfdCoeff c b i j * ((c i + x) ^ (b i - j) * (c i + x) ^ j) := by
            rw [← pow_add, Nat.sub_add_cancel hj.2]
        _ = inhomPfdCoeff c b i j * (c i + x) ^ (b i - j) * (c i + x) ^ j := by ring
    calc
      inhomPfdCoeff c b i j * (c i + x) ^ (b i - j) *
          ∏ l ∈ Finset.univ.erase i, (c l + x) ^ b l
        = (inhomPfdCoeff c b i j / (c i + x) ^ j * (c i + x) ^ b i) *
            ∏ l ∈ Finset.univ.erase i, (c l + x) ^ b l := by rw [hpow]
      _ = inhomPfdCoeff c b i j / (c i + x) ^ j *
            ((c i + x) ^ b i * ∏ l ∈ Finset.univ.erase i, (c l + x) ^ b l) := by ring
  rw [hrhs] at heval
  calc
    (∏ i : Fin r, (1 : ℂ) / (c i + x) ^ b i)
      = 1 * (∏ i : Fin r, (c i + x) ^ b i)⁻¹ := by
        simp [one_div, Finset.prod_inv_distrib]
    _ = ((∑ i : Fin r, ∑ j ∈ Finset.Icc 1 (b i),
          inhomPfdCoeff c b i j / (c i + x) ^ j) * ∏ l : Fin r, (c l + x) ^ b l) *
          (∏ i : Fin r, (c i + x) ^ b i)⁻¹ := by rw [← heval]
    _ = ∑ i : Fin r, ∑ j ∈ Finset.Icc 1 (b i), inhomPfdCoeff c b i j / (c i + x) ^ j := by
        rw [mul_assoc, mul_inv_cancel₀ hprod_ne, mul_one]

/-- When every multiplicity equals `1`, the inhomogeneous residue `inhomPfdCoeff c b i 1`
coincides with the homogeneous weight `homPfdWeight c i`. -/
theorem inhomPfdCoeff_ones_eq_homPfdWeight {r : ℕ} (c : Fin r → ℂ) {b : Fin r → ℕ}
    (hb : ∀ i, b i = 1) (i : Fin r) :
    inhomPfdCoeff c b i 1 = homPfdWeight c i := by
  rw [inhomPfdCoeff_def, homPfdWeight_def, hb i]
  simp only [tsub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    iteratedDeriv_zero]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [hb l, pow_one]

/-- Whenever `c` is injective, all multiplicities `b i` are positive, and the total degree
`∑ i, b i` is at least `2`, the leading residues `inhomPfdCoeff c b i 1` sum to zero. -/
theorem sum_inhomPfdCoeff_one_eq_zero {r : ℕ} {c : Fin r → ℂ} (hc : Function.Injective c)
    {b : Fin r → ℕ} (hb : ∀ i, 1 ≤ b i) (hsum : 2 ≤ ∑ i : Fin r, b i) :
    (∑ i : Fin r, inhomPfdCoeff c b i 1) = 0 := by
  have hr : 1 ≤ r := by
    by_contra hr0
    have h0 : r = 0 := by omega
    subst h0
    simp at hsum
  obtain ⟨μ, hpoly⟩ := exists_cleared_inhom_poly hr hc hb
  let B : ℕ := ∑ i : Fin r, b i
  have hcoeff := congr_arg (fun p : ℂ[X] ↦ p.coeff (B - 1)) hpoly
  have hB_ne : B - 1 ≠ 0 := by change ∑ i : Fin r, b i - 1 ≠ 0; omega
  simp only [coeff_one, hB_ne, ↓reduceIte, finsetSum_coeff] at hcoeff
  have hterm : ∀ i : Fin r,
      (∑ j ∈ Finset.Icc 1 (b i),
        (C (μ i j) * (X + C (c i)) ^ (b i - j) *
          ∏ l ∈ Finset.univ.erase i, (X + C (c l)) ^ b l).coeff (B - 1)) =
        inhomPfdCoeff c b i 1 := by
    intro i
    have h1_mem : 1 ∈ Finset.Icc 1 (b i) := Finset.mem_Icc.mpr ⟨le_rfl, hb i⟩
    have hj_coeff : ∀ j ∈ Finset.Icc 1 (b i),
        (C (μ i j) * (X + C (c i)) ^ (b i - j) *
          ∏ l ∈ Finset.univ.erase i, (X + C (c l)) ^ b l).coeff (B - 1) =
          if j = 1 then inhomPfdCoeff c b i 1 else 0 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      let Q : ℂ[X] := (X + C (c i)) ^ (b i - j) *
        ∏ l ∈ Finset.univ.erase i, (X + C (c l)) ^ b l
      have hQ_monic : Q.Monic :=
        ((monic_X_add_C (c i)).pow (b i - j)).mul (monic_prod_X_add_C_pow _ c b)
      have hQ_deg : Q.natDegree = B - j := by
        rw [natDegree_mul ((monic_X_add_C (c i)).pow (b i - j)).ne_zero
          (monic_prod_X_add_C_pow _ c b).ne_zero]
        rw [(monic_X_add_C (c i)).natDegree_pow, natDegree_X_add_C, mul_one,
          natDegree_prod_X_add_C_pow]
        have hsplit := Finset.add_sum_erase Finset.univ b (Finset.mem_univ i)
        change b i - j + ∑ l ∈ Finset.univ.erase i, b l = (∑ l : Fin r, b l) - j
        omega
      rw [mul_assoc (C (μ i j)), coeff_C_mul]
      change μ i j * Q.coeff (B - 1) = _
      by_cases hj1 : j = 1
      · subst hj1
        have hlead : Q.coeff (B - 1) = 1 := by
          rw [← hQ_deg]
          exact hQ_monic.coeff_natDegree
        simp only [↓reduceIte, hlead, mul_one]
        exact eq_inhomPfdCoeff_of_cleared_poly hc hpoly i h1_mem
      · simp only [hj1, ↓reduceIte]
        have hgt : Q.natDegree < B - 1 := by
          rw [hQ_deg]
          have : B ≥ b i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
    rw [Finset.sum_congr rfl hj_coeff, Finset.sum_ite_eq' (Finset.Icc 1 (b i)) 1]
    simp [h1_mem]
  simp_rw [hterm] at hcoeff
  exact hcoeff.symm

/-- When `2 ≤ r`, `c` is injective, and every multiplicity `b i` is positive, the leading residues
`inhomPfdCoeff c b i 1` sum to zero. -/
theorem sum_inhomPfdCoeff_one_eq_zero_of_two_le {r : ℕ} (hr : 2 ≤ r) {c : Fin r → ℂ}
    (hc : Function.Injective c) {b : Fin r → ℕ} (hb : ∀ i, 1 ≤ b i) :
    (∑ i : Fin r, inhomPfdCoeff c b i 1) = 0 := by
  refine sum_inhomPfdCoeff_one_eq_zero hc hb ?_
  calc
    2 ≤ r := hr
    _ = ∑ _i : Fin r, 1 := by simp
    _ ≤ ∑ i : Fin r, b i := Finset.sum_le_sum fun i _ ↦ hb i

/-- At the boundary `r = 1` with multiplicity `b 0 = 1`, the residue sum equals `1`. -/
theorem sum_inhomPfdCoeff_one_single (c : Fin 1 → ℂ) {b : Fin 1 → ℕ} (hb : b 0 = 1) :
    (∑ i : Fin 1, inhomPfdCoeff c b i 1) = 1 := by
  have hb_all : ∀ i : Fin 1, b i = 1 := fun i ↦ by rwa [Fin.eq_zero i]
  simp_rw [inhomPfdCoeff_ones_eq_homPfdWeight c hb_all]
  exact sum_homPfdWeight_one c

/-- At the boundary `r = 1` with multiplicity `b 0 = 1`, the residue sum is nonzero, confirming
sharpness of `2 ≤ ∑ i, b i` in `sum_inhomPfdCoeff_one_eq_zero`. -/
theorem sum_inhomPfdCoeff_one_single_ne_zero (c : Fin 1 → ℂ) {b : Fin 1 → ℕ} (hb : b 0 = 1) :
    (∑ i : Fin 1, inhomPfdCoeff c b i 1) ≠ 0 := by
  rw [sum_inhomPfdCoeff_one_single c hb]
  exact one_ne_zero

/-! ### Rational specialization and denominator divisibility for integer poles -/

/-- Rational partial fraction coefficient for nonnegative integer poles `c` and multiplicities `b`,
defined via the multi-index Leibniz expansion for `1 ≤ j ≤ b i` and `0` outside that range. -/
def inhomPfdCoeffRat {r : ℕ} (c : Fin r → ℕ) (b : Fin r → ℕ) (i : Fin r) (j : ℕ) : ℚ :=
  if j = 0 ∨ b i < j then 0
  else
    (-1 : ℚ) ^ (b i - j) *
      ∑ m ∈ Finset.piAntidiag (Finset.univ.erase i) (b i - j),
        ∏ l ∈ Finset.univ.erase i,
          ((b l + m l - 1).choose (m l) : ℚ) / (((c l : ℚ) - (c i : ℚ)) ^ (b l + m l))

theorem inhomPfdCoeffRat_def {r : ℕ} (c : Fin r → ℕ) (b : Fin r → ℕ) (i : Fin r) (j : ℕ) :
    inhomPfdCoeffRat c b i j =
      if j = 0 ∨ b i < j then 0
      else
        (-1 : ℚ) ^ (b i - j) *
          ∑ m ∈ Finset.piAntidiag (Finset.univ.erase i) (b i - j),
            ∏ l ∈ Finset.univ.erase i,
              ((b l + m l - 1).choose (m l) : ℚ) / (((c l : ℚ) - (c i : ℚ)) ^ (b l + m l)) := by
  rfl

/-- Unfolding formula for `inhomPfdCoeffRat` when `1 ≤ j ≤ b i`. -/
theorem inhomPfdCoeffRat_of_le {r : ℕ} (c : Fin r → ℕ) (b : Fin r → ℕ) (i : Fin r)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ b i) :
    inhomPfdCoeffRat c b i j =
      (-1 : ℚ) ^ (b i - j) *
        ∑ m ∈ Finset.piAntidiag (Finset.univ.erase i) (b i - j),
          ∏ l ∈ Finset.univ.erase i,
            ((b l + m l - 1).choose (m l) : ℚ) / (((c l : ℚ) - (c i : ℚ)) ^ (b l + m l)) := by
  rw [inhomPfdCoeffRat_def]
  have hcond : ¬(j = 0 ∨ b i < j) := by omega
  simp [hcond]

private lemma contDiffAt_finset_prod {ι : Type*} (t : Finset ι) (f : ι → ℂ → ℂ) (M : ℕ) (z₀ : ℂ)
    (hf : ∀ l ∈ t, ContDiffAt ℂ M (f l) z₀) :
    ContDiffAt ℂ M (fun z ↦ ∏ l ∈ t, f l z) z₀ := by
  induction t using Finset.cons_induction with
  | empty =>
    simpa only [Finset.prod_empty] using contDiffAt_const
  | cons b u hb ih =>
    simp_rw [Finset.prod_cons]
    exact (hf b (Finset.mem_cons_self b u)).mul
      (ih fun l hl ↦ hf l (Finset.mem_cons_of_mem hl))

private lemma sum_antidiagonal_eq_sum_range {α : Type*} [AddCommMonoid α] (M : ℕ)
    (F : ℕ × ℕ → α) :
    (∑ q ∈ Finset.antidiagonal M, F q) = ∑ p ∈ Finset.range (M + 1), F (p, M - p) := by
  refine Finset.sum_nbij' (fun q ↦ q.1) (fun p ↦ (p, M - p))
    (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl) (fun q hq ↦ ?_)
  · rw [Finset.mem_antidiagonal] at hq
    rw [Finset.mem_range]
    omega
  · rw [Finset.mem_range] at hp
    rw [Finset.mem_antidiagonal]
    omega
  · rw [Finset.mem_antidiagonal] at hq
    exact Prod.ext rfl (by omega)
  · rw [Finset.mem_antidiagonal] at hq
    have hq_eq : (q.1, M - q.1) = q := Prod.ext rfl (by omega)
    rw [hq_eq]

/-- Divided iterated Leibniz rule for a finite product of smooth complex functions. -/
private lemma iteratedDeriv_prod_div_factorial {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℂ → ℂ) (M : ℕ) (z₀ : ℂ)
    (hf : ∀ l ∈ s, ContDiffAt ℂ M (f l) z₀) :
    iteratedDeriv M (fun z ↦ ∏ l ∈ s, f l z) z₀ / (M.factorial : ℂ) =
      ∑ m ∈ Finset.piAntidiag s M,
        ∏ l ∈ s, (iteratedDeriv (m l) (f l) z₀ / ((m l).factorial : ℂ)) := by
  induction s using Finset.cons_induction generalizing M with
  | empty =>
    simp only [Finset.prod_empty, Finset.piAntidiag_empty]
    rw [iteratedDeriv_const]
    split_ifs with hM
    · subst hM
      simp
    · simp
  | cons a s ha ih =>
    have hf_a : ContDiffAt ℂ M (f a) z₀ := hf a (Finset.mem_cons_self a s)
    have hf_s : ∀ l ∈ s, ContDiffAt ℂ M (f l) z₀ :=
      fun l hl ↦ hf l (Finset.mem_cons_of_mem hl)
    have hprod_cd : ContDiffAt ℂ M (fun z ↦ ∏ l ∈ s, f l z) z₀ :=
      contDiffAt_finset_prod s f M z₀ hf_s
    simp_rw [Finset.prod_cons]
    rw [iteratedDeriv_fun_mul hf_a hprod_cd, div_eq_mul_inv, Finset.sum_mul]
    rw [Finset.piAntidiag_cons ha M, Finset.sum_disjiUnion, sum_antidiagonal_eq_sum_range]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_range] at hp
    have hp_le : p ≤ M := by omega
    have hchoose : (M.choose p : ℂ) / (M.factorial : ℂ) =
        1 / ((p.factorial : ℂ) * ((M - p).factorial : ℂ)) := by
      have hnat : M.choose p * p.factorial * (M - p).factorial = M.factorial :=
        Nat.choose_mul_factorial_mul_factorial hp_le
      have hpf : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      have hmpf : ((M - p).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (M - p))
      have hMf : (M.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
      rw [div_eq_div_iff hMf (mul_ne_zero hpf hmpf), one_mul]
      exact_mod_cast (by linear_combination hnat)
    have hsplit :
        (M.choose p : ℂ) * iteratedDeriv p (f a) z₀ *
            iteratedDeriv (M - p) (fun z ↦ ∏ l ∈ s, f l z) z₀ * ((M.factorial : ℂ))⁻¹ =
          (iteratedDeriv p (f a) z₀ / (p.factorial : ℂ)) *
            (iteratedDeriv (M - p) (fun z ↦ ∏ l ∈ s, f l z) z₀ / ((M - p).factorial : ℂ)) := by
      calc
        (M.choose p : ℂ) * iteratedDeriv p (f a) z₀ *
            iteratedDeriv (M - p) (fun z ↦ ∏ l ∈ s, f l z) z₀ * ((M.factorial : ℂ))⁻¹
          = ((M.choose p : ℂ) / (M.factorial : ℂ)) *
              (iteratedDeriv p (f a) z₀ *
                iteratedDeriv (M - p) (fun z ↦ ∏ l ∈ s, f l z) z₀) := by ring
        _ = (1 / ((p.factorial : ℂ) * ((M - p).factorial : ℂ))) *
              (iteratedDeriv p (f a) z₀ *
                iteratedDeriv (M - p) (fun z ↦ ∏ l ∈ s, f l z) z₀) := by rw [hchoose]
        _ = (iteratedDeriv p (f a) z₀ / (p.factorial : ℂ)) *
              (iteratedDeriv (M - p) (fun z ↦ ∏ l ∈ s, f l z) z₀ / ((M - p).factorial : ℂ)) := by
            ring
    rw [hsplit]
    have hf_sub : ∀ l ∈ s, ContDiffAt ℂ (M - p) (f l) z₀ :=
      fun l hl ↦ (hf_s l hl).of_le (Nat.cast_le.mpr (Nat.sub_le M p))
    rw [ih (M - p) hf_sub, Finset.mul_sum, Finset.sum_map]
    refine Finset.sum_congr rfl fun m' hm' ↦ ?_
    rw [Finset.mem_piAntidiag] at hm'
    have hm'_a : m' a = 0 := by
      by_contra h0
      exact ha (hm'.2 a h0)
    have h_at_a :
        ((addRightEmbedding fun t ↦ if t = a then p else 0) m') a = p := by
      simp [hm'_a]
    rw [h_at_a]
    congr 1
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    have hla : l ≠ a := fun h ↦ ha (h ▸ hl)
    have h_at_l :
        ((addRightEmbedding fun t ↦ if t = a then p else 0) m') l = m' l := by
      simp [hla]
    rw [h_at_l]

/-- Iterated derivative of `z ↦ 1 / (a - z) ^ B` for positive integer exponent `B ≥ 1`. -/
private lemma iteratedDeriv_one_div_sub_pow (a : ℂ) {B : ℕ} (hB : 1 ≤ B) (m : ℕ) :
    ∀ {z₀ : ℂ}, a - z₀ ≠ 0 →
      iteratedDeriv m (fun z : ℂ ↦ (1 : ℂ) / (a - z) ^ B) z₀ =
        (m.factorial : ℂ) * ((B + m - 1).choose m : ℂ) / (a - z₀) ^ (B + m) := by
  induction m with
  | zero =>
    intro z₀ _
    simp
  | succ m ih =>
    intro z₀ hz₀
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {z : ℂ | a - z ≠ 0} :=
      isOpen_ne.preimage (continuous_const.sub continuous_id)
    have hev : iteratedDeriv m (fun z : ℂ ↦ (1 : ℂ) / (a - z) ^ B) =ᶠ[nhds z₀]
        fun z : ℂ ↦ (m.factorial : ℂ) * ((B + m - 1).choose m : ℂ) / (a - z) ^ (B + m) :=
      Filter.eventually_of_mem (hopen.mem_nhds hz₀) fun z hz ↦ ih hz
    rw [hev.deriv_eq]
    let C₀ : ℂ := (m.factorial : ℂ) * ((B + m - 1).choose m : ℂ)
    have hpow_d : HasDerivAt (fun z : ℂ ↦ (a - z) ^ (B + m))
        (((B + m : ℕ) : ℂ) * (a - z₀) ^ (B + m - 1) * (-1)) z₀ :=
      (hasDerivAt_const_sub_id a z₀).pow (B + m)
    have hdiv_d : HasDerivAt (fun z : ℂ ↦ C₀ / (a - z) ^ (B + m))
        ((0 * (a - z₀) ^ (B + m) -
          C₀ * (((B + m : ℕ) : ℂ) * (a - z₀) ^ (B + m - 1) * (-1))) /
          ((a - z₀) ^ (B + m)) ^ 2) z₀ :=
      (hasDerivAt_const z₀ C₀).fun_div hpow_d (pow_ne_zero (B + m) hz₀)
    change deriv (fun z : ℂ ↦ C₀ / (a - z) ^ (B + m)) z₀ = _
    rw [hdiv_d.deriv]
    have hcomb_nat :
        (m + 1).factorial * (B + (m + 1) - 1).choose (m + 1) =
          m.factorial * (B + m - 1).choose m * (B + m) := by
      have hbm : B + m - 1 + 1 = B + m := by omega
      have hbm2 : B + (m + 1) - 1 = B + m := by omega
      have hch := Nat.add_one_mul_choose_eq (B + m - 1) m
      rw [hbm] at hch
      rw [hbm2, Nat.factorial_succ]
      calc
        (m + 1) * m.factorial * (B + m).choose (m + 1)
          = m.factorial * ((B + m).choose (m + 1) * (m + 1)) := by ring
        _ = m.factorial * ((B + m) * (B + m - 1).choose m) := by rw [← hch]
        _ = m.factorial * (B + m - 1).choose m * (B + m) := by ring
    have hcomb :
        ((m + 1).factorial : ℂ) * ((B + (m + 1) - 1).choose (m + 1) : ℂ) =
          C₀ * ((B + m : ℕ) : ℂ) := by
      dsimp only [C₀]
      exact_mod_cast hcomb_nat
    rw [hcomb]
    have hp1 : ((a - z₀) ^ (B + m)) ^ 2 = (a - z₀) ^ (B + m - 1) * (a - z₀) ^ (B + (m + 1)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hne1 : (a - z₀) ^ (B + m - 1) ≠ 0 := pow_ne_zero _ hz₀
    have hne2 : (a - z₀) ^ (B + (m + 1)) ≠ 0 := pow_ne_zero _ hz₀
    rw [hp1, div_eq_div_iff (mul_ne_zero hne1 hne2) hne2]
    ring

/-- Casting `inhomPfdCoeffRat c b i j` from `ℚ` to `ℂ` agrees with `inhomPfdCoeff` evaluated at
the cast poles `fun k ↦ (c k : ℂ)` for all `1 ≤ j ≤ b i`. -/
theorem cast_complex_inhomPfdCoeffRat {r : ℕ} {c : Fin r → ℕ} (hc : Function.Injective c)
    {b : Fin r → ℕ} (hb : ∀ i, 1 ≤ b i) (i : Fin r) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ b i) :
    ((inhomPfdCoeffRat c b i j : ℚ) : ℂ) = inhomPfdCoeff (fun k ↦ (c k : ℂ)) b i j := by
  rw [inhomPfdCoeffRat_of_le c b i hj1 hj2, inhomPfdCoeff_def]
  let M : ℕ := b i - j
  let s : Finset (Fin r) := Finset.univ.erase i
  let f : Fin r → ℂ → ℂ := fun l z ↦ (1 : ℂ) / ((c l : ℂ) - z) ^ b l
  have hf_cd : ∀ l ∈ s, ContDiffAt ℂ M (f l) (c i : ℂ) := by
    intro l hl
    have hne : (c l : ℂ) - (c i : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne (hc.ne (Finset.mem_erase.mp hl).1))
    refine ContDiffAt.div contDiffAt_const ?_ (pow_ne_zero (b l) hne)
    exact (contDiffAt_const.sub contDiffAt_id).pow (b l)
  have hleib := iteratedDeriv_prod_div_factorial s f M (c i : ℂ) hf_cd
  have hrew :
      ((-1 : ℂ) ^ M / (M.factorial : ℂ)) *
          iteratedDeriv M (fun z ↦ ∏ l ∈ s, f l z) (c i : ℂ) =
        (-1 : ℂ) ^ M *
          (iteratedDeriv M (fun z ↦ ∏ l ∈ s, f l z) (c i : ℂ) / (M.factorial : ℂ)) := by
    ring
  change ((_ : ℚ) : ℂ) =
    ((-1 : ℂ) ^ M / (M.factorial : ℂ)) *
      iteratedDeriv M (fun z ↦ ∏ l ∈ s, f l z) (c i : ℂ)
  rw [hrew, hleib]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hne : (c l : ℂ) - (c i : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne (hc.ne (Finset.mem_erase.mp hl).1))
  have hfl := iteratedDeriv_one_div_sub_pow (c l : ℂ) (hb l) (m l) hne
  have hmf : ((m l).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m l))
  change (((b l + m l - 1).choose (m l) : ℂ) / ((c l : ℂ) - (c i : ℂ)) ^ (b l + m l)) =
    iteratedDeriv (m l) (f l) (c i : ℂ) / ((m l).factorial : ℂ)
  rw [hfl, mul_div_assoc, mul_div_cancel_left₀ _ hmf]

/-- Real inhomogeneous partial fraction decomposition for distinct nonnegative integer shifts `c`
and positive multiplicities `b` at any real `x` avoiding all poles `-(c i : ℝ)`. -/
theorem inhom_pfd_real_eq {r : ℕ} (hr : 1 ≤ r) {c : Fin r → ℕ} (hc : Function.Injective c)
    {b : Fin r → ℕ} (hb : ∀ i, 1 ≤ b i) {x : ℝ} (hx : ∀ i : Fin r, x ≠ -(c i : ℝ)) :
    (∏ i : Fin r, (1 : ℝ) / ((c i : ℝ) + x) ^ b i) =
      ∑ i : Fin r, ∑ j ∈ Finset.Icc 1 (b i),
        (inhomPfdCoeffRat c b i j : ℝ) / ((c i : ℝ) + x) ^ j := by
  apply Complex.ofReal_injective
  have hcC : Function.Injective (fun k : Fin r ↦ (c k : ℂ)) :=
    fun i l hil ↦ hc (Nat.cast_injective hil)
  have hxC : ∀ i : Fin r, (x : ℂ) ≠ -(c i : ℂ) := by
    intro i h
    apply hx i
    exact Complex.ofReal_injective (by simpa using h)
  have hC := inhom_pfd_eq hr hcC hb hxC
  push_cast
  refine hC.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [← cast_complex_inhomPfdCoeffRat hc hb i hj.1 hj.2]

/-- When `2 ≤ r`, `c` is injective, and every multiplicity `b i` is positive, the rational leading
residues `inhomPfdCoeffRat c b i 1` sum to zero. -/
theorem sum_inhomPfdCoeffRat_one_eq_zero {r : ℕ} (hr : 2 ≤ r) {c : Fin r → ℕ}
    (hc : Function.Injective c) {b : Fin r → ℕ} (hb : ∀ i, 1 ≤ b i) :
    (∑ i : Fin r, inhomPfdCoeffRat c b i 1) = 0 := by
  apply Rat.cast_injective (α := ℂ)
  rw [Rat.cast_sum, Rat.cast_zero]
  have hcC : Function.Injective (fun k : Fin r ↦ (c k : ℂ)) :=
    fun i l hil ↦ hc (Nat.cast_injective hil)
  have hcongr :
      (∑ i : Fin r, ((inhomPfdCoeffRat c b i 1 : ℚ) : ℂ)) =
        ∑ i : Fin r, inhomPfdCoeff (fun k ↦ (c k : ℂ)) b i 1 :=
    Finset.sum_congr rfl fun i _ ↦ cast_complex_inhomPfdCoeffRat hc hb i le_rfl (hb i)
  rw [hcongr]
  exact sum_inhomPfdCoeff_one_eq_zero_of_two_le hr hcC hb

/-! ### Denominator divisibility bounds -/

private lemma rat_den_dvd_of_mul_natCast_eq_intCast {q : ℚ} {D : ℕ} {z : ℤ}
    (h : q * (D : ℚ) = (z : ℚ)) : q.den ∣ D := by
  by_cases hD : D = 0
  · subst hD
    exact dvd_zero q.den
  · have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
    have hq_eq : q = Rat.divInt z (D : ℤ) := by
      rw [← Rat.intCast_div_eq_divInt, Int.cast_natCast, eq_div_iff hDq]
      exact h
    rw [hq_eq]
    exact Int.ofNat_dvd.mp (Rat.den_dvd z (D : ℤ))

/-- Sharp product denominator divisibility: for injective nonnegative integer poles `c` and
positive multiplicities `b`, the reduced denominator of `inhomPfdCoeffRat c b i j` divides
`∏ l ≠ i, |c l - c i| ^ (b l + b i - 1)` for every `1 ≤ j ≤ b i`. -/
theorem inhomPfdCoeffRat_den_dvd_prod {r : ℕ} {c : Fin r → ℕ} (hc : Function.Injective c)
    {b : Fin r → ℕ} (hb : ∀ i, 1 ≤ b i) (i : Fin r) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ b i) :
    (inhomPfdCoeffRat c b i j).den ∣
      ∏ l ∈ Finset.univ.erase i, ((c l : ℤ) - (c i : ℤ)).natAbs ^ (b l + b i - 1) := by
  rw [inhomPfdCoeffRat_of_le c b i hj1 hj2]
  let s : Finset (Fin r) := Finset.univ.erase i
  let P : ℕ := ∏ l ∈ s, ((c l : ℤ) - (c i : ℤ)).natAbs ^ (b l + b i - 1)
  have hfactor_int : ∀ l ∈ s, ∀ m_l : ℕ, m_l ≤ b i - j →
      ∃ z : ℤ,
        (((b l + m_l - 1).choose m_l : ℚ) / (((c l : ℚ) - (c i : ℚ)) ^ (b l + m_l))) *
          ((((c l : ℤ) - (c i : ℤ)).natAbs ^ (b l + b i - 1) : ℕ) : ℚ) = (z : ℚ) := by
    intro l hl m_l hml
    have hli : l ≠ i := (Finset.mem_erase.mp hl).1
    let d : ℤ := (c l : ℤ) - (c i : ℤ)
    have hd_ne : (d : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne (hc.ne hli)))
    have hex_sign_int : ∃ ε : ℤ, (d.natAbs : ℤ) = ε * d := by
      rcases Int.natAbs_eq d with hd_eq | hd_eq
      · exact ⟨1, by omega⟩
      · exact ⟨-1, by omega⟩
    rcases hex_sign_int with ⟨ε, hε_int⟩
    have hε : ((d.natAbs : ℤ) : ℚ) = (ε : ℚ) * (d : ℚ) := by exact_mod_cast hε_int
    let E : ℕ := (b l + b i - 1) - (b l + m_l)
    refine ⟨((b l + m_l - 1).choose m_l : ℤ) * ε ^ (b l + b i - 1) * d ^ E, ?_⟩
    have hdq : ((c l : ℚ) - (c i : ℚ)) = (d : ℚ) := by simp [d]
    have hnatq : ((((c l : ℤ) - (c i : ℤ)).natAbs ^ (b l + b i - 1) : ℕ) : ℚ) =
        (ε : ℚ) ^ (b l + b i - 1) * (d : ℚ) ^ (b l + b i - 1) := by
      change (((d.natAbs ^ (b l + b i - 1) : ℕ) : ℚ)) = _
      rw [Nat.cast_pow, ← Int.cast_natCast, hε, mul_pow]
    rw [hdq, hnatq]
    have hpow_split : (d : ℚ) ^ (b l + b i - 1) = (d : ℚ) ^ (b l + m_l) * (d : ℚ) ^ E := by
      rw [← pow_add]
      congr 1
      have hbl := hb l
      omega
    rw [hpow_split, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero (b l + m_l) hd_ne)]
    push_cast
    ring
  choose Z hZ using hfactor_int
  let totalZ : ℤ :=
    (-1 : ℤ) ^ (b i - j) *
      ∑ m ∈ Finset.piAntidiag s (b i - j),
        ∏ l ∈ s, if hl : l ∈ s then
          if hml : m l ≤ b i - j then Z l hl (m l) hml else 0
        else 0
  refine rat_den_dvd_of_mul_natCast_eq_intCast (z := totalZ) ?_
  rw [mul_assoc, Finset.sum_mul]
  push_cast [totalZ, P]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_piAntidiag] at hm
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hml : m l ≤ b i - j := by
    rw [← hm.1]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hl
  simp only [hl, hml, ↓reduceDIte]
  exact_mod_cast hZ l hl (m l) hml

/-- Local denominator divisibility for `inhomPfdCoeffRat`: for strictly increasing nonnegative
integer poles `c`, positive multiplicities `b`, and `1 ≤ j ≤ b i`, the reduced denominator of
`inhomPfdCoeffRat c b i j` divides
`(b i - 1)! * ∏ l ≠ i, |c l - c i| ^ (b l + b i - 1)`. -/
theorem inhomPfdCoeffRat_den_dvd_local {r : ℕ} {c : Fin r → ℕ} (hc : StrictMono c)
    {b : Fin r → ℕ} (hb : ∀ i, 1 ≤ b i) (i : Fin r) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ b i) :
    (inhomPfdCoeffRat c b i j).den ∣
      (b i - 1).factorial *
        ∏ l ∈ Finset.univ.erase i, ((c l : ℤ) - (c i : ℤ)).natAbs ^ (b l + b i - 1) :=
  dvd_mul_of_dvd_right (inhomPfdCoeffRat_den_dvd_prod hc.injective hb i hj1 hj2) _

/-- Global denominator divisibility for `inhomPfdCoeffRat`: for strictly increasing nonnegative
integer poles `c`, positive multiplicities `b` summing to `n` and bounded above by `bMax`, and
`1 ≤ j ≤ b i`, the reduced denominator of `inhomPfdCoeffRat c b i j` divides
`(bMax - 1)! * ∏ s, ∏ t > s, (c t - c s) ^ (n - 1)`. -/
theorem inhomPfdCoeffRat_den_dvd_global {r n bMax : ℕ} {c : Fin r → ℕ} (hc : StrictMono c)
    {b : Fin r → ℕ} (hb : ∀ i, 1 ≤ b i) (hsum : ∑ i : Fin r, b i = n)
    (hbMax : ∀ i, b i ≤ bMax) (i : Fin r) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ b i) :
    (inhomPfdCoeffRat c b i j).den ∣
      (bMax - 1).factorial *
        ∏ s : Fin r, ∏ t ∈ Finset.univ.filter (s < ·), (c t - c s) ^ (n - 1) := by
  refine (inhomPfdCoeffRat_den_dvd_local hc hb i hj1 hj2).trans (mul_dvd_mul ?_ ?_)
  · exact Nat.factorial_dvd_factorial (Nat.sub_le_sub_right (hbMax i) 1)
  · have hpow_dvd :
        (∏ l ∈ Finset.univ.erase i, ((c l : ℤ) - (c i : ℤ)).natAbs ^ (b l + b i - 1)) ∣
          ∏ l ∈ Finset.univ.erase i, ((c l : ℤ) - (c i : ℤ)).natAbs ^ (n - 1) := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun l hl ↦ pow_dvd_pow _ ?_
      have hsplit := Finset.add_sum_erase Finset.univ b (Finset.mem_univ i)
      have hbl : b l ≤ ∑ k ∈ Finset.univ.erase i, b k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hl
      omega
    refine hpow_dvd.trans ?_
    let pairs : Finset (Fin r × Fin r) :=
      (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 < p.2
    have hflat :
        (∏ p ∈ pairs, (c p.2 - c p.1) ^ (n - 1)) =
          ∏ s : Fin r, ∏ t ∈ Finset.univ.filter (s < ·), (c t - c s) ^ (n - 1) := by
      simp only [pairs, Finset.prod_filter, Finset.prod_product]
    rw [← hflat]
    let φ : Fin r → Fin r × Fin r := fun l ↦ if l < i then (l, i) else (i, l)
    have hφ_inj : Set.InjOn φ (Finset.univ.erase i) := by
      intro l₁ hl₁ l₂ hl₂ heq
      rw [Finset.mem_coe, Finset.mem_erase] at hl₁ hl₂
      dsimp only [φ] at heq
      split_ifs at heq with h1 h2 h2
      · exact (Prod.mk.inj heq).1
      · exfalso
        exact h1.ne (Prod.mk.inj heq).1
      · exfalso
        exact h2.ne (Prod.mk.inj heq).1.symm
      · exact (Prod.mk.inj heq).2
    have hφ_sub : (Finset.univ.erase i).image φ ⊆ pairs := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨l, hl, rfl⟩
      rw [Finset.mem_erase] at hl
      simp only [pairs, φ, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      split_ifs with hli
      · exact hli
      · exact lt_of_le_of_ne (not_lt.mp hli) hl.1.symm
    have hφ_val : ∀ l ∈ Finset.univ.erase i,
        ((c l : ℤ) - (c i : ℤ)).natAbs ^ (n - 1) = (c (φ l).2 - c (φ l).1) ^ (n - 1) := by
      intro l hl
      rw [Finset.mem_erase] at hl
      congr 1
      dsimp only [φ]
      split_ifs with hli
      · have hle : c l ≤ c i := (hc hli).le
        rw [← Int.natAbs_neg, neg_sub, ← Int.ofNat_sub hle, Int.natAbs_natCast]
      · have hgt : i < l := lt_of_le_of_ne (not_lt.mp hli) hl.1.symm
        have hle : c i ≤ c l := (hc hgt).le
        rw [← Int.ofNat_sub hle, Int.natAbs_natCast]
    have himg := Finset.prod_image (f := fun p : Fin r × Fin r ↦ (c p.2 - c p.1) ^ (n - 1)) hφ_inj
    rw [Finset.prod_congr rfl hφ_val, ← himg]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hφ_sub

end Papers.arxiv_2101_11396
