module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Munesh Kumari, Jagmohan Tanti, "On the role
   of the Fibonacci matrix as key in modified ECC", arXiv:2112.11013 (v1),
   https://arxiv.org/abs/2112.11013. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2112_11013.Preliminaries

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Key-Space Cardinality and Brute-Force Security Analysis

This module formalizes Section 4 (*Analysis of Key space* and *Brute Force Analysis*) of
Munesh Kumari and Jagmohan Tanti, *"On the role of the Fibonacci matrix as key in modified ECC"*
(`arXiv:2112.11013v1`).

## Main declarations

* `Papers.arxiv_2112_11013.card_GL_zmod`,
  `Papers.arxiv_2112_11013.card_GL_zmod_descending`: the cardinality formula
  $|\mathrm{GL}_n(\mathbb{F}_p)| = \prod_{i=0}^{n-1} (p^n - p^i) =
  (p^n - p^{n-1})(p^n - p^{n-2}) \cdots (p^n - p)(p^n - 1)$ for a prime $p$.
* `Papers.arxiv_2112_11013.card_GL_three_zmod`,
  `Papers.arxiv_2112_11013.card_GL_four_zmod`: explicit factored formulas for
  $|\mathrm{GL}_3(\mathbb{F}_p)|$ and $|\mathrm{GL}_4(\mathbb{F}_p)|$.
* `Papers.arxiv_2112_11013.genFibGL`, `Papers.arxiv_2112_11013.genFibKeySubgroup`: the
  generalized Fibonacci matrix $F_n^k$ bundled as an element of $\mathrm{GL}_n(R)$ for $n > 0$
  and $k \in \mathbb{Z}$, and the cyclic subgroup $\langle F_n \rangle \le
  \mathrm{GL}_n(\mathbb{F}_p)$ of generalized Fibonacci key matrices with Lagrange divisibility
  `card_genFibKeySubgroup_dvd` and cardinality bound `card_genFibKeySubgroup_le`.
* `Papers.arxiv_2112_11013.glKeySpaceSize`,
  `Papers.arxiv_2112_11013.glKeySpaceSize_succ`: the general linear key-space cardinality
  function $\prod_{i=0}^{n-1} (p^n - p^i)$ and its multiplicative recurrence
  $\mathrm{glKeySpaceSize}(p, n + 1) = (p^{n+1} - 1) p^n \, \mathrm{glKeySpaceSize}(p, n)$.
* `Papers.arxiv_2112_11013.table1_glKeySpaceSize_three`,
  `Papers.arxiv_2112_11013.table1_glKeySpaceSize_four`: exact key-space sizes for orders
  $n = 3$ and $n = 4$ across the ten benchmark primes
  $p \in \{29, 31, 37, 41, 43, 47, 53, 59, 61, 67\}$.
* `Papers.arxiv_2112_11013.glKeySpaceSize_strictMono_prime`,
  `Papers.arxiv_2112_11013.glKeySpaceSize_strictMono_dim`,
  `Papers.arxiv_2112_11013.glKeySpaceSize_strictMono_dim_of_three_le`: strict monotonicity of
  the key-space cardinality with respect to the prime $p$ and the matrix order $n$.
* `Papers.arxiv_2112_11013.bruteForceProbability`,
  `Papers.arxiv_2112_11013.bruteForceProbability_strictAnti_prime`,
  `Papers.arxiv_2112_11013.bruteForceProbability_strictAnti_dim`,
  `Papers.arxiv_2112_11013.tendsto_bruteForceProbability_prime_atTop`,
  `Papers.arxiv_2112_11013.tendsto_bruteForceProbability_dim_atTop`: the uniform brute-force
  key retrieval probability $1 / |\mathrm{GL}_n(\mathbb{F}_p)|$, its strict decrease in $p$ and
  $n$, quantitative exponential upper bounds, and asymptotic vanishing as $p \to \infty$ or
  $n \to \infty$.

## Source correspondence

* Section 4, Eq. (4.1): `card_GL_zmod`, `card_GL_zmod_descending`,
  `card_GL_zmod_pos`, `card_GL_three_zmod`, `card_GL_four_zmod`, `genFibGL`,
  `genFibKeySubgroup`, `card_genFibKeySubgroup_dvd`, `card_genFibKeySubgroup_le`.
* Section 4, Table 1 and monotonicity analysis: `glKeySpaceSize`, `glKeySpaceSize_succ`,
  `glKeySpaceSize_three`, `glKeySpaceSize_four`, `table1_glKeySpaceSize_three`,
  `table1_glKeySpaceSize_four`, `glKeySpaceSize_strictMono_prime`,
  `glKeySpaceSize_strictMono_dim`, `glKeySpaceSize_strictMono_dim_of_three_le`,
  `card_GL_zmod_strictMono_prime`, `card_GL_zmod_strictMono_dim`.
* Section 4, *Brute Force Analysis* and Table 2: `bruteForceProbability`,
  `bruteForceProbability_eq_inv_card_GL`, `bruteForceProbability_pos`,
  `bruteForceProbability_le_one`, `bruteForceProbability_strictAnti_prime`,
  `bruteForceProbability_strictAnti_dim`, `bruteForceProbability_le_one_div_sub_one_pow`,
  `bruteForceProbability_le_one_div_pow_pred`, `table2_bruteForceProbability_three_bounds`,
  `table2_bruteForceProbability_four_bounds`, `tendsto_bruteForceProbability_prime_atTop`,
  `tendsto_bruteForceProbability_dim_atTop`.

## Formalization Notes

None.
-/

public section

open Finset Filter Matrix

namespace Papers.arxiv_2112_11013

/-! ## Section 4: Order of $\mathrm{GL}_n(\mathbb{F}_p)$ -/

/-- For a prime $p$ and dimension $n$, the order of the general linear group
$\mathrm{GL}_n(\mathbb{F}_p)$ is $\prod_{i=0}^{n-1} (p^n - p^i)$. -/
theorem card_GL_zmod (p n : ℕ) [Fact p.Prime] :
    Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) =
      ∏ i : Fin n, (p ^ n - p ^ (i : ℕ)) := by
  simpa [ZMod.card] using (Matrix.card_GL_field (𝔽 := ZMod p) n)

/-- Descending-exponent product formula for the order of $\mathrm{GL}_n(\mathbb{F}_p)$:
$|\mathrm{GL}_n(\mathbb{F}_p)| = (p^n - p^{n-1})(p^n - p^{n-2}) \cdots (p^n - p)(p^n - 1)$. -/
theorem card_GL_zmod_descending (p n : ℕ) [Fact p.Prime] :
    Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) =
      ∏ i : Fin n, (p ^ n - p ^ (n - 1 - (i : ℕ))) := by
  rw [card_GL_zmod, ← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fin.revPerm_apply, Fin.val_rev]
  have := i.isLt
  exact congrArg (fun k ↦ p ^ n - p ^ k) (by omega)

/-- The general linear group $\mathrm{GL}_n(\mathbb{F}_p)$ over a prime field $\mathbb{F}_p$ has
strictly positive finite cardinality. -/
theorem card_GL_zmod_pos (p n : ℕ) [Fact p.Prime] :
    0 < Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :=
  Nat.card_pos

/-- Closed-form polynomial expression for the order of $\mathrm{GL}_3(\mathbb{F}_p)$:
$|\mathrm{GL}_3(\mathbb{F}_p)| = (p^3 - p^2)(p^3 - p)(p^3 - 1)$. -/
theorem card_GL_three_zmod (p : ℕ) [Fact p.Prime] :
    Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) =
      (p ^ 3 - p ^ 2) * (p ^ 3 - p) * (p ^ 3 - 1) := by
  rw [card_GL_zmod_descending, Fin.prod_univ_three]
  simp

/-- Closed-form polynomial expression for the order of $\mathrm{GL}_4(\mathbb{F}_p)$:
$|\mathrm{GL}_4(\mathbb{F}_p)| = (p^4 - p^3)(p^4 - p^2)(p^4 - p)(p^4 - 1)$. -/
theorem card_GL_four_zmod (p : ℕ) [Fact p.Prime] :
    Nat.card (Matrix.GeneralLinearGroup (Fin 4) (ZMod p)) =
      (p ^ 4 - p ^ 3) * (p ^ 4 - p ^ 2) * (p ^ 4 - p) * (p ^ 4 - 1) := by
  rw [card_GL_zmod_descending, Fin.prod_univ_four]
  simp

/-! ## Section 4: Generalized Fibonacci Matrices in $\mathrm{GL}_n(R)$ -/

/-- The generalized Fibonacci matrix $F_n^k$ of positive order $n > 0$ and exponent
$k \in \mathbb{Z}$ bundled as an element of the general linear group $\mathrm{GL}_n(R)$, with
explicit inverse $F_n^{-k}$. -/
abbrev genFibGL {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    Matrix.GeneralLinearGroup (Fin n) R :=
  LinearRecurrence.multinacciGL hn R k

/-- Defining equation for `genFibGL`. -/
theorem genFibGL_def {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    genFibGL hn R k =
      ⟨genFibMatrix n R k, genFibMatrix n R (-k),
        genFibMatrix_mul_neg hn R k, genFibMatrix_neg_mul hn R k⟩ :=
  rfl

/-- Coercing `genFibGL hn R k` to an $n \times n$ matrix recovers `genFibMatrix n R k`. -/
@[grind =]
theorem coe_genFibGL {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    ((genFibGL hn R k : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      genFibMatrix n R k :=
  LinearRecurrence.coe_multinacciGL hn R k

/-- Coercing the inverse `(genFibGL hn R k)⁻¹` to an $n \times n$ matrix recovers
`genFibMatrix n R (-k)`. -/
@[grind =]
theorem coe_genFibGL_inv {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    (((genFibGL hn R k)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      genFibMatrix n R (-k) :=
  LinearRecurrence.coe_multinacciGL_inv hn R k

/-- In $\mathrm{GL}_n(R)$, `genFibGL hn R k` coincides with the $k$-th integer power
`(fibInitGL n R) ^ k` of the initial generalized Fibonacci matrix unit. -/
theorem genFibGL_eq_fibInitGL_zpow {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    genFibGL hn R k = fibInitGL n R ^ k :=
  LinearRecurrence.multinacciGL_eq_multinacciInitGL_zpow hn R k

/-- At $k = 0$, `genFibGL hn R 0` is the identity element of $\mathrm{GL}_n(R)$. -/
theorem genFibGL_zero {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] :
    genFibGL hn R 0 = 1 :=
  LinearRecurrence.multinacciGL_zero hn R

/-- At $k = 1$, `genFibGL hn R 1` is `fibInitGL n R`. -/
theorem genFibGL_one {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] :
    genFibGL hn R 1 = fibInitGL n R :=
  LinearRecurrence.multinacciGL_one hn R

/-- Exponent addition law $F_n^{k+l} = F_n^k F_n^l$ in $\mathrm{GL}_n(R)$. -/
theorem genFibGL_add {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k l : ℤ) :
    genFibGL hn R (k + l) = genFibGL hn R k * genFibGL hn R l :=
  LinearRecurrence.multinacciGL_add hn R k l

/-- Negating the exponent inverts `genFibGL hn R k` in $\mathrm{GL}_n(R)$. -/
theorem genFibGL_neg {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    genFibGL hn R (-k) = (genFibGL hn R k)⁻¹ :=
  LinearRecurrence.multinacciGL_neg hn R k

/-- The cyclic subgroup $\langle F_n \rangle = \{F_n^k \mid k \in \mathbb{Z}\}$ of generalized
Fibonacci key matrices inside $\mathrm{GL}_n(\mathbb{F}_p)$. -/
@[expose]
def genFibKeySubgroup (p n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :=
  Subgroup.zpowers (fibInitGL n (ZMod p))

/-- Defining equation for `genFibKeySubgroup`. -/
theorem genFibKeySubgroup_def (p n : ℕ) :
    genFibKeySubgroup p n = Subgroup.zpowers (fibInitGL n (ZMod p)) := by
  rfl

/-- An element $g \in \mathrm{GL}_n(\mathbb{F}_p)$ belongs to `genFibKeySubgroup p n` if and only
if $g = F_n^k$ for some integer exponent $k \in \mathbb{Z}$. -/
@[simp, grind =]
theorem mem_genFibKeySubgroup_iff (p n : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :
    g ∈ genFibKeySubgroup p n ↔ ∃ k : ℤ, fibInitGL n (ZMod p) ^ k = g :=
  Subgroup.mem_zpowers_iff

/-- Every generalized Fibonacci matrix unit $F_n^k$ ($n > 0$, $k \in \mathbb{Z}$) over
$\mathbb{F}_p$ belongs to `genFibKeySubgroup p n`. -/
theorem genFibGL_mem_genFibKeySubgroup {p n : ℕ} (hn : 0 < n) (k : ℤ) :
    genFibGL hn (ZMod p) k ∈ genFibKeySubgroup p n := by
  rw [mem_genFibKeySubgroup_iff, genFibGL_eq_fibInitGL_zpow]
  exact ⟨k, rfl⟩

/-- By Lagrange's theorem, the number of distinct generalized Fibonacci key matrices over
$\mathbb{F}_p$ divides the order of $\mathrm{GL}_n(\mathbb{F}_p)$. -/
theorem card_genFibKeySubgroup_dvd (p n : ℕ) [Fact p.Prime] :
    Nat.card (genFibKeySubgroup p n) ∣
      Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :=
  Subgroup.card_subgroup_dvd_card (genFibKeySubgroup p n)

/-- The number of distinct generalized Fibonacci key matrices over $\mathbb{F}_p$ is bounded above
by the total key-space cardinality $|\mathrm{GL}_n(\mathbb{F}_p)|$. -/
theorem card_genFibKeySubgroup_le (p n : ℕ) [Fact p.Prime] :
    Nat.card (genFibKeySubgroup p n) ≤
      Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :=
  Nat.le_of_dvd (card_GL_zmod_pos p n) (card_genFibKeySubgroup_dvd p n)

/-! ## Section 4: Key-Space Size Function, Table 1 Evaluations, and Monotonicity -/

/-- The general linear key-space cardinality function
$\mathrm{glKeySpaceSize}(p, n) = \prod_{i=0}^{n-1} (p^n - p^i)$. -/
@[expose]
def glKeySpaceSize (p n : ℕ) : ℕ :=
  ∏ i : Fin n, (p ^ n - p ^ (i : ℕ))

/-- Defining equation for `glKeySpaceSize`. -/
theorem glKeySpaceSize_def (p n : ℕ) :
    glKeySpaceSize p n = ∏ i : Fin n, (p ^ n - p ^ (i : ℕ)) := by
  rfl

/-- For a prime $p$, the cardinality of $\mathrm{GL}_n(\mathbb{F}_p)$ equals
`glKeySpaceSize p n`. -/
theorem card_GL_zmod_eq_glKeySpaceSize (p n : ℕ) [Fact p.Prime] :
    Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) = glKeySpaceSize p n :=
  card_GL_zmod p n

/-- Descending-exponent product formula for `glKeySpaceSize`:
$\mathrm{glKeySpaceSize}(p, n) = \prod_{i=0}^{n-1} (p^n - p^{n - 1 - i})$. -/
theorem glKeySpaceSize_eq_descending (p n : ℕ) :
    glKeySpaceSize p n = ∏ i : Fin n, (p ^ n - p ^ (n - 1 - (i : ℕ))) := by
  rw [glKeySpaceSize, ← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fin.revPerm_apply, Fin.val_rev]
  have := i.isLt
  exact congrArg (fun k ↦ p ^ n - p ^ k) (by omega)

/-- At dimension $n = 0$, `glKeySpaceSize p 0 = 1`. -/
@[simp]
theorem glKeySpaceSize_zero (p : ℕ) : glKeySpaceSize p 0 = 1 := by
  simp [glKeySpaceSize]

/-- Multiplicative dimension recurrence for `glKeySpaceSize`:
$\mathrm{glKeySpaceSize}(p, n + 1) = (p^{n+1} - 1) p^n \, \mathrm{glKeySpaceSize}(p, n)$. -/
theorem glKeySpaceSize_succ (p n : ℕ) :
    glKeySpaceSize p (n + 1) = (p ^ (n + 1) - 1) * p ^ n * glKeySpaceSize p n := by
  rw [glKeySpaceSize, Fin.prod_univ_succ, Fin.val_zero, pow_zero]
  have hprod :
      (∏ i : Fin n, (p ^ (n + 1) - p ^ (i.succ : ℕ))) =
        (∏ _i : Fin n, p) * ∏ i : Fin n, (p ^ n - p ^ (i : ℕ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fin.val_succ, pow_succ', pow_succ', ← Nat.mul_sub_left_distrib]
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc, glKeySpaceSize]

/-- At dimension $n = 1$, `glKeySpaceSize p 1 = p - 1`. -/
theorem glKeySpaceSize_one (p : ℕ) : glKeySpaceSize p 1 = p - 1 := by
  simp [glKeySpaceSize_succ]

/-- At dimension $n = 2$, `glKeySpaceSize p 2 = (p^2 - p)(p^2 - 1)`. -/
theorem glKeySpaceSize_two (p : ℕ) :
    glKeySpaceSize p 2 = (p ^ 2 - p) * (p ^ 2 - 1) := by
  rw [glKeySpaceSize_eq_descending, Fin.prod_univ_two]
  simp

/-- At dimension $n = 3$,
$\mathrm{glKeySpaceSize}(p, 3) = (p^3 - p^2)(p^3 - p)(p^3 - 1)$. -/
theorem glKeySpaceSize_three (p : ℕ) :
    glKeySpaceSize p 3 = (p ^ 3 - p ^ 2) * (p ^ 3 - p) * (p ^ 3 - 1) := by
  rw [glKeySpaceSize_eq_descending, Fin.prod_univ_three]
  simp

/-- At dimension $n = 4$,
$\mathrm{glKeySpaceSize}(p, 4) = (p^4 - p^3)(p^4 - p^2)(p^4 - p)(p^4 - 1)$. -/
theorem glKeySpaceSize_four (p : ℕ) :
    glKeySpaceSize p 4 = (p ^ 4 - p ^ 3) * (p ^ 4 - p ^ 2) * (p ^ 4 - p) * (p ^ 4 - 1) := by
  rw [glKeySpaceSize_eq_descending, Fin.prod_univ_four]
  simp

/-- Exact key-space cardinalities $|\mathrm{GL}_3(\mathbb{F}_p)|$ for the ten benchmark primes
$p \in \{29, 31, 37, 41, 43, 47, 53, 59, 61, 67\}$. -/
theorem table1_glKeySpaceSize_three :
    glKeySpaceSize 29 3 = 13989670880640 ∧
    glKeySpaceSize 31 3 = 25559248032000 ∧
    glKeySpaceSize 37 3 = 126354399631488 ∧
    glKeySpaceSize 41 3 = 319202373504000 ∧
    glKeySpaceSize 43 3 = 490632743395872 ∧
    glKeySpaceSize 47 3 = 1094812797441408 ∧
    glKeySpaceSize 53 3 = 3236329616188032 ∧
    glKeySpaceSize 59 3 = 8513677456402080 ∧
    glKeySpaceSize 61 3 = 11499296895216000 ∧
    glKeySpaceSize 67 3 = 26794407377108448 := by
  repeat' rw [glKeySpaceSize_three]
  decide

/-- Exact key-space cardinalities $|\mathrm{GL}_4(\mathbb{F}_p)|$ for the ten benchmark primes
$p \in \{29, 31, 37, 41, 43, 47, 53, 59, 61, 67\}$. -/
theorem table1_glKeySpaceSize_four :
    glKeySpaceSize 29 4 = 241319751100575994828800 ∧
    glKeySpaceSize 31 4 = 703200966636194058240000 ∧
    glKeySpaceSize 37 4 = 11995053940800994760202240 ∧
    glKeySpaceSize 41 4 = 62166004473116489379840000 ∧
    glKeySpaceSize 43 4 = 133363071864745524541555200 ∧
    glKeySpaceSize 47 4 = 554657362095843394609029120 ∧
    glKeySpaceSize 53 4 = 3801751970505439528412190720 ∧
    glKeySpaceSize 59 4 = 21187574294614521211077235200 ∧
    glKeySpaceSize 61 4 = 36139330326596703334352640000 ∧
    glKeySpaceSize 67 4 = 162393167689427029758676922880 := by
  repeat' rw [glKeySpaceSize_four]
  decide

/-- For $p \ge 2$ and any dimension $n$, `glKeySpaceSize p n` is strictly positive. -/
theorem glKeySpaceSize_pos {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    0 < glKeySpaceSize p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [glKeySpaceSize_succ]
    have hp_pos : 0 < p := by omega
    have hpow : 2 ≤ p ^ (n + 1) := by
      calc
        2 = 2 ^ 1 := by rfl
        _ ≤ p ^ (n + 1) := Nat.pow_le_pow_iff_left (by omega) |>.2 hp
            |>.trans (Nat.pow_le_pow_right hp_pos (by omega))
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos hp_pos)) ih

/-- Equivalently, `1 ≤ glKeySpaceSize p n` for $p \ge 2$. -/
theorem one_le_glKeySpaceSize {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    1 ≤ glKeySpaceSize p n :=
  glKeySpaceSize_pos hp n

/-- Monotonicity of `glKeySpaceSize p n` in the base parameter $p$: if $p_1 \le p_2$, then
$\mathrm{glKeySpaceSize}(p_1, n) \le \mathrm{glKeySpaceSize}(p_2, n)$. -/
theorem glKeySpaceSize_mono_prime {p₁ p₂ : ℕ} (h : p₁ ≤ p₂) (n : ℕ) :
    glKeySpaceSize p₁ n ≤ glKeySpaceSize p₂ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [glKeySpaceSize_succ, glKeySpaceSize_succ]
    have h1 : p₁ ^ (n + 1) - 1 ≤ p₂ ^ (n + 1) - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_left h (n + 1)) 1
    have h2 : p₁ ^ n ≤ p₂ ^ n := Nat.pow_le_pow_left h n
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) ih

/-- Strict monotonicity of the key-space size with respect to $p$: for any positive matrix order
$n > 0$ and $2 \le p_1 < p_2$,
$\mathrm{glKeySpaceSize}(p_1, n) < \mathrm{glKeySpaceSize}(p_2, n)$. -/
theorem glKeySpaceSize_strictMono_prime {n : ℕ} (hn : 0 < n) {p₁ p₂ : ℕ} (hp₁ : 2 ≤ p₁)
    (h : p₁ < p₂) :
    glKeySpaceSize p₁ n < glKeySpaceSize p₂ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [glKeySpaceSize_succ, glKeySpaceSize_succ, mul_assoc, mul_assoc]
  have hpow_lt : p₁ ^ (m + 1) < p₂ ^ (m + 1) := Nat.pow_lt_pow_left h (by omega)
  have hpow_ge : 2 ≤ p₁ ^ (m + 1) := by
    calc
      2 ≤ p₁ ^ 1 := by simpa using hp₁
      _ ≤ p₁ ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsub_lt : p₁ ^ (m + 1) - 1 < p₂ ^ (m + 1) - 1 := by omega
  have hrest_pos : 0 < p₁ ^ m * glKeySpaceSize p₁ m :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (glKeySpaceSize_pos hp₁ m)
  have hrest_le : p₁ ^ m * glKeySpaceSize p₁ m ≤ p₂ ^ m * glKeySpaceSize p₂ m :=
    Nat.mul_le_mul (Nat.pow_le_pow_left h.le m) (glKeySpaceSize_mono_prime h.le m)
  calc
    (p₁ ^ (m + 1) - 1) * (p₁ ^ m * glKeySpaceSize p₁ m) <
        (p₂ ^ (m + 1) - 1) * (p₁ ^ m * glKeySpaceSize p₁ m) :=
      Nat.mul_lt_mul_of_pos_right hsub_lt hrest_pos
    _ ≤ (p₂ ^ (m + 1) - 1) * (p₂ ^ m * glKeySpaceSize p₂ m) :=
      Nat.mul_le_mul_left _ hrest_le

/-- Monotonicity of `glKeySpaceSize p n` in the matrix dimension $n$ for $p \ge 2$:
if $n_1 \le n_2$, then $\mathrm{glKeySpaceSize}(p, n_1) \le \mathrm{glKeySpaceSize}(p, n_2)$. -/
theorem glKeySpaceSize_mono_dim {p : ℕ} (hp : 2 ≤ p) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    glKeySpaceSize p n₁ ≤ glKeySpaceSize p n₂ := by
  refine monotone_nat_of_le_succ (fun n ↦ ?_) h
  rw [glKeySpaceSize_succ]
  have hpow : 2 ≤ p ^ (n + 1) := by
    calc
      2 ≤ p ^ 1 := by simpa using hp
      _ ≤ p ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hfac : 1 ≤ (p ^ (n + 1) - 1) * p ^ n :=
    Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  exact Nat.le_mul_of_pos_left _ hfac

/-- Single-step strict dimension growth of `glKeySpaceSize p n` for $p \ge 2$ and $n > 0$. -/
private lemma glKeySpaceSize_lt_succ_of_pos {p n : ℕ} (hp : 2 ≤ p) (hn : 0 < n) :
    glKeySpaceSize p n < glKeySpaceSize p (n + 1) := by
  rw [glKeySpaceSize_succ]
  have hpow1 : 2 ≤ p ^ (n + 1) := by
    calc
      2 ≤ p ^ 1 := by simpa using hp
      _ ≤ p ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow2 : 2 ≤ p ^ n := by
    calc
      2 ≤ p ^ 1 := by simpa using hp
      _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
  have hfac : 1 < (p ^ (n + 1) - 1) * p ^ n := by
    calc
      1 < 1 * 2 := by decide
      _ ≤ (p ^ (n + 1) - 1) * p ^ n := Nat.mul_le_mul (by omega) hpow2
  calc
    glKeySpaceSize p n = 1 * glKeySpaceSize p n := (Nat.one_mul _).symm
    _ < (p ^ (n + 1) - 1) * p ^ n * glKeySpaceSize p n :=
      Nat.mul_lt_mul_of_pos_right hfac (glKeySpaceSize_pos hp n)

/-- Strict monotonicity of the key-space size with respect to the matrix dimension $n$: for
$p \ge 2$ and $0 < n_1 < n_2$,
$\mathrm{glKeySpaceSize}(p, n_1) < \mathrm{glKeySpaceSize}(p, n_2)$. -/
theorem glKeySpaceSize_strictMono_dim {p : ℕ} (hp : 2 ≤ p) {n₁ n₂ : ℕ} (hn₁ : 0 < n₁)
    (h : n₁ < n₂) :
    glKeySpaceSize p n₁ < glKeySpaceSize p n₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  induction k with
  | zero =>
    simpa using glKeySpaceSize_lt_succ_of_pos hp hn₁
  | succ k ih =>
    exact (ih (by omega)).trans (glKeySpaceSize_lt_succ_of_pos hp (by omega))

/-- For $p \ge 3$ (in particular for every odd prime $p$), `glKeySpaceSize p` is strictly
increasing across all dimensions $0 \le n_1 < n_2$. -/
theorem glKeySpaceSize_strictMono_dim_of_three_le {p : ℕ} (hp : 3 ≤ p) {n₁ n₂ : ℕ}
    (h : n₁ < n₂) :
    glKeySpaceSize p n₁ < glKeySpaceSize p n₂ := by
  refine strictMono_nat_of_lt_succ (fun n ↦ ?_) h
  rw [glKeySpaceSize_succ]
  have hpow1 : 3 ≤ p ^ (n + 1) := by
    calc
      3 ≤ p ^ 1 := by simpa using hp
      _ ≤ p ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow2 : 1 ≤ p ^ n := Nat.pow_pos (by omega)
  have hfac : 1 < (p ^ (n + 1) - 1) * p ^ n := by
    calc
      1 < 2 * 1 := by decide
      _ ≤ (p ^ (n + 1) - 1) * p ^ n := Nat.mul_le_mul (by omega) hpow2
  calc
    glKeySpaceSize p n = 1 * glKeySpaceSize p n := (Nat.one_mul _).symm
    _ < (p ^ (n + 1) - 1) * p ^ n * glKeySpaceSize p n :=
      Nat.mul_lt_mul_of_pos_right hfac (glKeySpaceSize_pos (by omega) n)

/-- Strict increase of $|\mathrm{GL}_n(\mathbb{F}_p)|$ with respect to the prime modulus $p$ for
any positive matrix dimension $n > 0$. -/
theorem card_GL_zmod_strictMono_prime {n : ℕ} (hn : 0 < n) {p₁ p₂ : ℕ}
    [Fact p₁.Prime] [Fact p₂.Prime] (h : p₁ < p₂) :
    Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod p₁)) <
      Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod p₂)) := by
  rw [card_GL_zmod_eq_glKeySpaceSize, card_GL_zmod_eq_glKeySpaceSize]
  exact glKeySpaceSize_strictMono_prime hn (Fact.out : p₁.Prime).two_le h

/-- Strict increase of $|\mathrm{GL}_n(\mathbb{F}_p)|$ with respect to the matrix dimension $n$
for $0 < n_1 < n_2$ and any prime $p$. -/
theorem card_GL_zmod_strictMono_dim (p : ℕ) [Fact p.Prime] {n₁ n₂ : ℕ} (hn₁ : 0 < n₁)
    (h : n₁ < n₂) :
    Nat.card (Matrix.GeneralLinearGroup (Fin n₁) (ZMod p)) <
      Nat.card (Matrix.GeneralLinearGroup (Fin n₂) (ZMod p)) := by
  rw [card_GL_zmod_eq_glKeySpaceSize, card_GL_zmod_eq_glKeySpaceSize]
  exact glKeySpaceSize_strictMono_dim (Fact.out : p.Prime).two_le hn₁ h

/-! ## Section 4: Quantitative Lower Bounds and Asymptotic Growth of the Key Space -/

/-- Exponential lower bound $(p - 1)^n \le \mathrm{glKeySpaceSize}(p, n)$ in terms of $p - 1$. -/
theorem pow_sub_one_le_glKeySpaceSize (p n : ℕ) :
    (p - 1) ^ n ≤ glKeySpaceSize p n := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · cases n <;> simp [glKeySpaceSize_succ]
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', glKeySpaceSize_succ]
      have hpow : p ≤ p ^ (n + 1) := by
        simpa using Nat.pow_le_pow_right hp (by omega : 1 ≤ n + 1)
      have hfac : p - 1 ≤ (p ^ (n + 1) - 1) * p ^ n := by
        calc
          p - 1 = (p - 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (p ^ (n + 1) - 1) * p ^ n :=
            Nat.mul_le_mul (Nat.sub_le_sub_right hpow 1) (Nat.pow_pos hp)
      exact Nat.mul_le_mul hfac ih

/-- Exponential lower bound $p^{n-1} \le \mathrm{glKeySpaceSize}(p, n)$ for $p \ge 2$. -/
theorem pow_pred_le_glKeySpaceSize {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    p ^ (n - 1) ≤ glKeySpaceSize p n := by
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, glKeySpaceSize_succ]
    have hpow : 2 ≤ p ^ (n + 1) := by
      calc
        2 ≤ p ^ 1 := by simpa using hp
        _ ≤ p ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    calc
      p ^ n = 1 * p ^ n * 1 := by ring
      _ ≤ (p ^ (n + 1) - 1) * p ^ n * glKeySpaceSize p n :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (one_le_glKeySpaceSize hp n)

/-- For fixed positive dimension $n > 0$, the key-space size $\mathrm{glKeySpaceSize}(p, n)$ tends
to $\infty$ as $p \to \infty$. -/
theorem tendsto_glKeySpaceSize_prime_atTop {n : ℕ} (hn : 0 < n) :
    Filter.Tendsto (fun p ↦ glKeySpaceSize p n) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b + 2, fun p hp ↦ ?_⟩
  have h1 : b ≤ p - 1 := by omega
  have h2 : p - 1 ≤ (p - 1) ^ n := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < p - 1) hn
  exact h1.trans (h2.trans (pow_sub_one_le_glKeySpaceSize p n))

/-- Elementary inequality $m \le 2^m$ for all $m \in \mathbb{N}$. -/
private lemma le_two_pow (m : ℕ) : m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

/-- For fixed base $p \ge 2$, the key-space size $\mathrm{glKeySpaceSize}(p, n)$ tends to
$\infty$ as $n \to \infty$. -/
theorem tendsto_glKeySpaceSize_dim_atTop {p : ℕ} (hp : 2 ≤ p) :
    Filter.Tendsto (fun n ↦ glKeySpaceSize p n) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b + 1, fun n hn ↦ ?_⟩
  have h1 : b ≤ n - 1 := by omega
  have h2 : n - 1 ≤ 2 ^ (n - 1) := le_two_pow (n - 1)
  have h3 : 2 ^ (n - 1) ≤ p ^ (n - 1) := Nat.pow_le_pow_left hp (n - 1)
  exact h1.trans (h2.trans (h3.trans (pow_pred_le_glKeySpaceSize hp n)))

/-! ## Section 4: Brute-Force Key Retrieval Probability -/

/-- The uniform brute-force probability $1 / \mathrm{glKeySpaceSize}(p, n)$ of guessing the
encryption key matrix in a single trial over $\mathrm{GL}_n(\mathbb{F}_p)$. -/
@[expose]
noncomputable def bruteForceProbability (p n : ℕ) : ℝ :=
  1 / (glKeySpaceSize p n : ℝ)

/-- Defining equation for `bruteForceProbability`. -/
theorem bruteForceProbability_def (p n : ℕ) :
    bruteForceProbability p n = 1 / (glKeySpaceSize p n : ℝ) := by
  rfl

/-- For a prime $p$, `bruteForceProbability p n` equals $1 / |\mathrm{GL}_n(\mathbb{F}_p)|$. -/
theorem bruteForceProbability_eq_inv_card_GL (p n : ℕ) [Fact p.Prime] :
    bruteForceProbability p n =
      1 / (Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) : ℝ) := by
  rw [bruteForceProbability, card_GL_zmod_eq_glKeySpaceSize]

/-- For $p \ge 2$ and any dimension $n$, the brute-force retrieval probability is strictly
positive. -/
theorem bruteForceProbability_pos {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    0 < bruteForceProbability p n := by
  rw [bruteForceProbability]
  exact one_div_pos.mpr (Nat.cast_pos.mpr (glKeySpaceSize_pos hp n))

/-- For $p \ge 2$ and any dimension $n$, the brute-force retrieval probability is at most $1$. -/
theorem bruteForceProbability_le_one {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    bruteForceProbability p n ≤ 1 := by
  rw [bruteForceProbability, div_le_iff₀ (Nat.cast_pos.mpr (glKeySpaceSize_pos hp n)), one_mul]
  exact Nat.one_le_cast.mpr (one_le_glKeySpaceSize hp n)

/-- Strict decrease (antitonicity) of the brute-force key retrieval probability with respect to
$p$: for $n > 0$ and $2 \le p_1 < p_2$,
$\mathrm{bruteForceProbability}(p_2, n) < \mathrm{bruteForceProbability}(p_1, n)$. -/
theorem bruteForceProbability_strictAnti_prime {n : ℕ} (hn : 0 < n) {p₁ p₂ : ℕ} (hp₁ : 2 ≤ p₁)
    (h : p₁ < p₂) :
    bruteForceProbability p₂ n < bruteForceProbability p₁ n := by
  rw [bruteForceProbability, bruteForceProbability]
  exact one_div_lt_one_div_of_lt
    (Nat.cast_pos.mpr (glKeySpaceSize_pos hp₁ n))
    (Nat.cast_lt.mpr (glKeySpaceSize_strictMono_prime hn hp₁ h))

/-- Antitonicity of the brute-force key retrieval probability with respect to the matrix dimension
$n$ for $p \ge 2$ and $n_1 \le n_2$. -/
theorem bruteForceProbability_anti_dim {p : ℕ} (hp : 2 ≤ p) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    bruteForceProbability p n₂ ≤ bruteForceProbability p n₁ := by
  rw [bruteForceProbability, bruteForceProbability]
  exact one_div_le_one_div_of_le
    (Nat.cast_pos.mpr (glKeySpaceSize_pos hp n₁))
    (Nat.cast_le.mpr (glKeySpaceSize_mono_dim hp h))

/-- Strict decrease (antitonicity) of the brute-force key retrieval probability with respect to
the matrix dimension $n$: for $p \ge 2$ and $0 < n_1 < n_2$,
$\mathrm{bruteForceProbability}(p, n_2) < \mathrm{bruteForceProbability}(p, n_1)$. -/
theorem bruteForceProbability_strictAnti_dim {p : ℕ} (hp : 2 ≤ p) {n₁ n₂ : ℕ} (hn₁ : 0 < n₁)
    (h : n₁ < n₂) :
    bruteForceProbability p n₂ < bruteForceProbability p n₁ := by
  rw [bruteForceProbability, bruteForceProbability]
  exact one_div_lt_one_div_of_lt
    (Nat.cast_pos.mpr (glKeySpaceSize_pos hp n₁))
    (Nat.cast_lt.mpr (glKeySpaceSize_strictMono_dim hp hn₁ h))

/-- For $p \ge 3$, the brute-force key retrieval probability is strictly decreasing in the matrix
dimension across all $0 \le n_1 < n_2$. -/
theorem bruteForceProbability_strictAnti_dim_of_three_le {p : ℕ} (hp : 3 ≤ p) {n₁ n₂ : ℕ}
    (h : n₁ < n₂) :
    bruteForceProbability p n₂ < bruteForceProbability p n₁ := by
  rw [bruteForceProbability, bruteForceProbability]
  exact one_div_lt_one_div_of_lt
    (Nat.cast_pos.mpr (glKeySpaceSize_pos (by omega) n₁))
    (Nat.cast_lt.mpr (glKeySpaceSize_strictMono_dim_of_three_le hp h))

/-- Quantitative exponential upper bound
$\mathrm{bruteForceProbability}(p, n) \le (1 / (p - 1))^n$ for $p \ge 2$. -/
theorem bruteForceProbability_le_one_div_sub_one_pow {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    bruteForceProbability p n ≤ (1 / ((p : ℝ) - 1)) ^ n := by
  rw [bruteForceProbability, one_div_pow]
  have hpos : (0 : ℝ) < (((p - 1 : ℕ) ^ n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  have hle : (((p - 1 : ℕ) ^ n : ℕ) : ℝ) ≤ (glKeySpaceSize p n : ℝ) :=
    Nat.cast_le.mpr (pow_sub_one_le_glKeySpaceSize p n)
  have hcast : (((p - 1 : ℕ) ^ n : ℕ) : ℝ) = ((p : ℝ) - 1) ^ n := by
    rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
  rw [← hcast]
  exact one_div_le_one_div_of_le hpos hle

/-- Quantitative exponential upper bound
$\mathrm{bruteForceProbability}(p, n) \le (1 / p)^{n - 1}$ for $p \ge 2$. -/
theorem bruteForceProbability_le_one_div_pow_pred {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    bruteForceProbability p n ≤ (1 / (p : ℝ)) ^ (n - 1) := by
  rw [bruteForceProbability, one_div_pow]
  have hpos : (0 : ℝ) < ((p ^ (n - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  have hle : ((p ^ (n - 1) : ℕ) : ℝ) ≤ (glKeySpaceSize p n : ℝ) :=
    Nat.cast_le.mpr (pow_pred_le_glKeySpaceSize hp n)
  simpa only [Nat.cast_pow] using one_div_le_one_div_of_le hpos hle

/-- Tight two-sided decimal bounds (matching Table 2 to 3 significant figures) on the brute-force
retrieval probabilities over $\mathrm{GL}_3(\mathbb{F}_p)$ for the ten benchmark primes
$p \in \{29, 31, 37, 41, 43, 47, 53, 59, 61, 67\}$. -/
theorem table2_bruteForceProbability_three_bounds :
    (714 / 10 ^ 16 < bruteForceProbability 29 3 ∧ bruteForceProbability 29 3 < 715 / 10 ^ 16) ∧
    (391 / 10 ^ 16 < bruteForceProbability 31 3 ∧ bruteForceProbability 31 3 < 392 / 10 ^ 16) ∧
    (791 / 10 ^ 17 < bruteForceProbability 37 3 ∧ bruteForceProbability 37 3 < 792 / 10 ^ 17) ∧
    (313 / 10 ^ 17 < bruteForceProbability 41 3 ∧ bruteForceProbability 41 3 < 314 / 10 ^ 17) ∧
    (203 / 10 ^ 17 < bruteForceProbability 43 3 ∧ bruteForceProbability 43 3 < 204 / 10 ^ 17) ∧
    (913 / 10 ^ 18 < bruteForceProbability 47 3 ∧ bruteForceProbability 47 3 < 914 / 10 ^ 18) ∧
    (308 / 10 ^ 18 < bruteForceProbability 53 3 ∧ bruteForceProbability 53 3 < 309 / 10 ^ 18) ∧
    (117 / 10 ^ 18 < bruteForceProbability 59 3 ∧ bruteForceProbability 59 3 < 118 / 10 ^ 18) ∧
    (869 / 10 ^ 19 < bruteForceProbability 61 3 ∧ bruteForceProbability 61 3 < 870 / 10 ^ 19) ∧
    (373 / 10 ^ 19 < bruteForceProbability 67 3 ∧ bruteForceProbability 67 3 < 374 / 10 ^ 19) := by
  rcases table1_glKeySpaceSize_three with ⟨h29, h31, h37, h41, h43, h47, h53, h59, h61, h67⟩
  simp only [bruteForceProbability, h29, h31, h37, h41, h43, h47, h53, h59, h61, h67]
  norm_num

/-- Tight two-sided decimal bounds (matching Table 2 to 3 significant figures) on the brute-force
retrieval probabilities over $\mathrm{GL}_4(\mathbb{F}_p)$ for the ten benchmark primes
$p \in \{29, 31, 37, 41, 43, 47, 53, 59, 61, 67\}$. -/
theorem table2_bruteForceProbability_four_bounds :
    (414 / 10 ^ 26 < bruteForceProbability 29 4 ∧ bruteForceProbability 29 4 < 415 / 10 ^ 26) ∧
    (142 / 10 ^ 26 < bruteForceProbability 31 4 ∧ bruteForceProbability 31 4 < 143 / 10 ^ 26) ∧
    (833 / 10 ^ 28 < bruteForceProbability 37 4 ∧ bruteForceProbability 37 4 < 834 / 10 ^ 28) ∧
    (160 / 10 ^ 28 < bruteForceProbability 41 4 ∧ bruteForceProbability 41 4 < 161 / 10 ^ 28) ∧
    (749 / 10 ^ 29 < bruteForceProbability 43 4 ∧ bruteForceProbability 43 4 < 750 / 10 ^ 29) ∧
    (180 / 10 ^ 29 < bruteForceProbability 47 4 ∧ bruteForceProbability 47 4 < 181 / 10 ^ 29) ∧
    (263 / 10 ^ 30 < bruteForceProbability 53 4 ∧ bruteForceProbability 53 4 < 264 / 10 ^ 30) ∧
    (471 / 10 ^ 31 < bruteForceProbability 59 4 ∧ bruteForceProbability 59 4 < 472 / 10 ^ 31) ∧
    (276 / 10 ^ 31 < bruteForceProbability 61 4 ∧ bruteForceProbability 61 4 < 277 / 10 ^ 31) ∧
    (615 / 10 ^ 32 < bruteForceProbability 67 4 ∧ bruteForceProbability 67 4 < 616 / 10 ^ 32) := by
  rcases table1_glKeySpaceSize_four with ⟨h29, h31, h37, h41, h43, h47, h53, h59, h61, h67⟩
  simp only [bruteForceProbability, h29, h31, h37, h41, h43, h47, h53, h59, h61, h67]
  norm_num

/-- For any positive matrix order $n > 0$, the brute-force key retrieval probability tends to $0$
as the modulus parameter $p \to \infty$. -/
theorem tendsto_bruteForceProbability_prime_atTop {n : ℕ} (hn : 0 < n) :
    Filter.Tendsto (fun p ↦ bruteForceProbability p n) Filter.atTop (nhds 0) := by
  simp only [bruteForceProbability, one_div]
  exact tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_glKeySpaceSize_prime_atTop hn))

/-- For any base parameter $p \ge 2$, the brute-force key retrieval probability tends to $0$ as
the matrix order $n \to \infty$. -/
theorem tendsto_bruteForceProbability_dim_atTop {p : ℕ} (hp : 2 ≤ p) :
    Filter.Tendsto (fun n ↦ bruteForceProbability p n) Filter.atTop (nhds 0) := by
  simp only [bruteForceProbability, one_div]
  exact tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_glKeySpaceSize_dim_atTop hp))

end Papers.arxiv_2112_11013
