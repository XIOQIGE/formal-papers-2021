module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerhold, Thomas Simon, "A converse
   to the neo-classical inequality with an application to the Mittag-Leffler function",
   arXiv:2111.02747, https://arxiv.org/abs/2111.02747, DOI:
   https://doi.org/10.1007/s00605-022-01817-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02747.EvenFloorConverse
public import Papers.arxiv_2111_02747.HaraHinoBinomial
public import Papers.arxiv_2111_02747.MittagLefflerSeries
public import Papers.arxiv_2111_02747.OddAndSublinearConverse

/-!
# Converse Neo-Classical Inequalities and Multiplicativity of Mittag-Leffler Functions

Assembles the main results of Stefan Gerhold and Thomas Simon, *A converse to the neo-classical
inequality with an application to the Mittag-Leffler function* (`arXiv:2111.02747`), proved in
full under standard Lean axioms:

1. **Neo-classical inequality and $(1, 2]$ partial converse**: deduces Hara and Hino's sharp
   neo-classical inequality for $0 < \alpha < 1$ (`neoclassical_inequality`,
   `neoclassical_inequality_strict`) and the partial converse for $1 < \alpha \le 2$
   (`haraHino_partial_converse`) from `haraHino_generalized_binomial`.
2. **Converse neo-classical inequalities**: combines the sublinear ($0 < \alpha < 1$), integer
   ($\alpha \in \mathbb{N}_{\ge 2}$), odd-floor ($\lfloor \alpha \rfloor$ odd), and even-floor
   ($\lfloor \alpha \rfloor$ even) regimes with `haraHino_generalized_binomial` and
   `integral_haraHinoKernel_zero` to prove both strict (`x, y > 0`) and non-strict (`x, y ≥ 0`)
   converse neo-classical inequalities across all $\alpha \in (0, 1) \cup (1, \infty)$ and
   $k \ge 1$.
3. **Mittag-Leffler sub- and super-multiplicativity**: derives strict and non-strict
   submultiplicativity ($0 < \alpha < 1$) and supermultiplicativity ($\alpha > 1$) of
   $x \mapsto E_\alpha(x^\alpha)$ on $[0, \infty)$, logarithmic sub- and super-additivity, the
   complementary lower bound $\alpha E_\alpha(x^\alpha) E_\alpha(y^\alpha) \le
   E_\alpha((x + y)^\alpha)$ for $0 < \alpha < 1$, and the exact equality characterization
   $E_\alpha((x + y)^\alpha) = E_\alpha(x^\alpha) E_\alpha(y^\alpha) \iff
   \alpha = 1 \lor x = 0 \lor y = 0$.

## Main declarations

* `neoclassical_inequality_inhomog`, `neoclassical_inequality`,
  `neoclassical_inequality_strict`: Hara--Hino neo-classical inequality for $0 < \alpha < 1$.
* `haraHino_partial_converse`: partial converse $\alpha \sum_{j=0}^k \binom{\alpha k}{\alpha j}
  x^{\alpha j} y^{\alpha(k-j)} \ge (x + y)^{\alpha k}$ for $1 < \alpha \le 2$.
* `converse_neoclassical_inhomog_of_lt_one`, `converse_neoclassical_of_lt_one`,
  `converse_neoclassical_strict_of_lt_one`: converse neo-classical inequality for $0 < \alpha < 1$.
* `converse_neoclassical_inhomog_of_one_lt`, `converse_neoclassical_of_one_lt`,
  `converse_neoclassical_strict_of_one_lt`: converse neo-classical inequality for $\alpha > 1$.
* `mittagLefflerOne_add_rpow_le_mul`, `mittagLefflerOne_add_rpow_lt_mul`,
  `mul_le_mittagLefflerOne_add_rpow`, `mul_lt_mittagLefflerOne_add_rpow`: submultiplicativity and
  supermultiplicativity of $x \mapsto E_\alpha(x^\alpha)$ with strictness on $(0, \infty)$.
* `log_mittagLefflerOne_add_rpow_le`, `log_mittagLefflerOne_add_rpow_lt`,
  `log_mittagLefflerOne_add_rpow_ge`, `log_mittagLefflerOne_add_rpow_gt`: subadditivity and
  superadditivity of $x \mapsto \log E_\alpha(x^\alpha)$.
* `mul_mittagLefflerOne_lt_add_rpow`, `mul_mittagLefflerOne_le_add_rpow`: complementary lower bound
  $\alpha E_\alpha(x^\alpha) E_\alpha(y^\alpha) \le E_\alpha((x + y)^\alpha)$ for $0 < \alpha < 1$.
* `mittagLefflerOne_add_rpow_eq_mul_iff`: equality characterization
  $E_\alpha((x + y)^\alpha) = E_\alpha(x^\alpha) E_\alpha(y^\alpha) \iff
  \alpha = 1 \lor x = 0 \lor y = 0$.

## Source correspondence

In `mittag-leffler06.tex`:
* Theorem 1.1 (`\label{thm:ml}`, `\eqref{eq:ML1}`, `\eqref{eq:ML2}`):
  `mittagLefflerOne_add_rpow_le_mul`, `mittagLefflerOne_add_rpow_lt_mul`,
  `mul_le_mittagLefflerOne_add_rpow`, `mul_lt_mittagLefflerOne_add_rpow`,
  `log_mittagLefflerOne_add_rpow_le`, `log_mittagLefflerOne_add_rpow_lt`,
  `log_mittagLefflerOne_add_rpow_ge`, `log_mittagLefflerOne_add_rpow_gt`,
  `mittagLefflerOne_add_rpow_eq_mul_iff`.
* Complementary lower estimate (`\eqref{eq:nc to ml}`, lines 107--124):
  `mul_mittagLefflerOne_le_add_rpow`, `mul_mittagLefflerOne_lt_add_rpow`.
* Theorem 1.2 (`\label{thm:nc}`, `\eqref{eq:nc}`): `neoclassical_inequality`,
  `neoclassical_inequality_strict`, `neoclassical_inequality_inhomog`.
* Theorem 1.3 (`\label{thm:cnc}`, `\eqref{eq:cnc1 xy}`, `\eqref{eq:cnc2 xy}`):
  `converse_neoclassical_of_lt_one`, `converse_neoclassical_strict_of_lt_one`,
  `converse_neoclassical_of_one_lt`, `converse_neoclassical_strict_of_one_lt`.
* Section 3 (`\label{se:prelim}`): `\eqref{eq:cnc1}` (`converse_neoclassical_inhomog_of_lt_one`),
  `\eqref{eq:cnc2}` (`converse_neoclassical_inhomog_of_one_lt`), $(1, 2]$ display at lines
  371--374 (`haraHino_partial_converse`), and Conjecture 3.2 at lines 383--391
  (`Real.GerholdSimonConjecture`, `Real.gerholdSimonConjectureAt_one`,
  `Real.sSup_one_add_rpow_div_one_add_rpow` in
  `PaperLib.Analysis.SpecialFunctions.FractionalBinomial`).
-/

public section

open Filter MeasureTheory Real Set
open scoped Real Topology

namespace Papers.arxiv_2111_02747

/-! ### Neo-Classical Inequality and $(1, 2]$ Partial Converse -/

private lemma not_nat_of_oo {α : ℝ} {m : ℕ} (hlo : (m : ℝ) < α) (hhi : α < ((m + 1 : ℕ) : ℝ)) :
    ∀ n : ℕ, α ≠ n := by
  intro n hn
  have h1 : m < n := by exact_mod_cast hn ▸ hlo
  have h2 : n < m + 1 := by exact_mod_cast hn ▸ hhi
  omega

private lemma singleton_one_sum_cpow_re {α lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    (∑ ω ∈ ({1} : Finset ℂ), ((1 : ℂ) + (lam : ℂ) * ω) ^ ((α * (k : ℝ) : ℝ) : ℂ)).re =
      (1 + lam) ^ (α * (k : ℝ)) := by
  rw [Finset.sum_singleton, mul_one,
    show (1 : ℂ) + (lam : ℂ) = ((1 + lam : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (by linarith), Complex.ofReal_re]

/-- Inhomogeneous neo-classical inequality: for $0 < \alpha < 1$, $0 < \lambda \le 1$, and
$k \in \mathbb{N}$,
$$\alpha \sum_{j=0}^k \binom{\alpha k}{\alpha j} \lambda^{\alpha j} < (1 + \lambda)^{\alpha k}.$$ -/
theorem neoclassical_inequality_inhomog {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (k : ℕ) :
    α * ∑ j ∈ Finset.range (k + 1),
        gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * lam ^ (α * (j : ℝ)) <
      (1 + lam) ^ (α * (k : ℝ)) := by
  have hnotint : ∀ n : ℕ, α ≠ n :=
    not_nat_of_oo (m := 0) (by simpa using hα0) (by simpa using hα1)
  rw [haraHino_generalized_binomial hα0 hlam0 hlam1 k, rootsOfUnitySet_of_lt_one hα0 hα1,
    singleton_one_sum_cpow_re hlam0.le k]
  have hsin : 0 < Real.sin (α * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  have hint : 0 < ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_haraHinoKernel hα0 hnotint hlam0 hlam1 k)
      (fun t ht ↦ haraHinoKernel_pos hα0 hnotint ht.1 ht.2 hlam0 k) zero_lt_one
  have hpos : 0 < α * lam ^ α * Real.sin (α * Real.pi) / Real.pi *
      ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k := by positivity
  linarith

/-- Hara--Hino neo-classical inequality: for $0 < \alpha < 1$, $k \in \mathbb{N}$, and $x, y \ge 0$,
$$\alpha \sum_{j=0}^k \binom{\alpha k}{\alpha j} x^{\alpha j} y^{\alpha(k - j)}
  \le (x + y)^{\alpha k}.$$ -/
theorem neoclassical_inequality {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    α * ∑ j ∈ Finset.range (k + 1),
        gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * x ^ (α * (j : ℝ)) *
          y ^ (α * ((k - j : ℕ) : ℝ)) ≤
      (x + y) ^ (α * (k : ℝ)) :=
  mul_gammaChoose_sum_le_add_rpow_of_inhomog hα0 hα1.le
    (fun _ hlam0 hlam1 ↦ (neoclassical_inequality_inhomog hα0 hα1 hlam0 hlam1 k).le) hx hy

/-- Strict neo-classical inequality for $0 < \alpha < 1$, $k \in \mathbb{N}$, and $x, y > 0$. -/
theorem neoclassical_inequality_strict {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    α * ∑ j ∈ Finset.range (k + 1),
        gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * x ^ (α * (j : ℝ)) *
          y ^ (α * ((k - j : ℕ) : ℝ)) <
      (x + y) ^ (α * (k : ℝ)) := by
  rcases le_or_gt x y with hxy | hyx
  · rw [gammaChoose_sum_eq_mul_inhomog α hx.le hy k,
      show x + y = y * (1 + x / y) by field_simp [hy.ne']; ring,
      Real.mul_rpow hy.le (by positivity), mul_left_comm α]
    exact mul_lt_mul_of_pos_left
      (neoclassical_inequality_inhomog hα0 hα1 (div_pos hx hy) ((div_le_one hy).mpr hxy) k)
      (Real.rpow_pos_of_pos hy _)
  · rw [gammaChoose_sum_symm α x y k, gammaChoose_sum_eq_mul_inhomog α hy.le hx k,
      show x + y = x * (1 + y / x) by field_simp [hx.ne'],
      Real.mul_rpow hx.le (by positivity), mul_left_comm α]
    exact mul_lt_mul_of_pos_left
      (neoclassical_inequality_inhomog hα0 hα1 (div_pos hy hx) ((div_le_one hx).mpr hyx.le) k)
      (Real.rpow_pos_of_pos hx _)

/-- Hara--Hino partial converse on $(1, 2]$: for $1 < \alpha \le 2$, $k \in \mathbb{N}$, and
$x, y \ge 0$,
$$(x + y)^{\alpha k} \le \alpha \sum_{j=0}^k \binom{\alpha k}{\alpha j} x^{\alpha j}
  y^{\alpha(k - j)}.$$ -/
theorem haraHino_partial_converse {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) (k : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ (α * (k : ℝ)) ≤
      α * ∑ j ∈ Finset.range (k + 1),
        gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * x ^ (α * (j : ℝ)) *
          y ^ (α * ((k - j : ℕ) : ℝ)) := by
  have hα0 : 0 < α := by linarith
  refine mul_gammaChoose_sum_ge_add_rpow_of_inhomog hα0 hα1.le (fun lam hlam0 hlam1 ↦ ?_) hx hy
  rw [haraHino_generalized_binomial hα0 hlam0 hlam1 k]
  rcases lt_or_eq_of_le hα2 with hlt2 | rfl
  · have hnotint : ∀ n : ℕ, α ≠ n :=
      not_nat_of_oo (m := 1) (by simpa using hα1) (by norm_num; exact hlt2)
    have hfl : ⌊α⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    have hfl_nat : ⌊α⌋₊ = 1 := by
      have : (⌊α⌋₊ : ℤ) = ⌊α⌋ := Int.natCast_floor_eq_floor hα0.le
      omega
    have hodd_nat : Odd ⌊α⌋₊ := by rw [hfl_nat]; exact odd_one
    have hodd : Odd ⌊α⌋ := (odd_floor_iff_odd_natFloor hα0.le).mpr hodd_nat
    have hcard : (rootsOfUnitySet α).card = 1 := by
      rw [card_rootsOfUnitySet_of_odd_floor hα0 hnotint hodd_nat, hfl_nat]
    have hset : rootsOfUnitySet α = {1} := by
      obtain ⟨ω, hω⟩ := Finset.card_eq_one.mp hcard
      have h1 := one_mem_rootsOfUnitySet hα0
      rw [hω, Finset.mem_singleton] at h1
      subst h1; exact hω
    rw [hset, singleton_one_sum_cpow_re hlam0.le k]
    have hsin : Real.sin (α * Real.pi) < 0 := sin_mul_pi_neg_of_odd_floor hα0.le hnotint hodd
    have hint : 0 < ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        (intervalIntegrable_haraHinoKernel hα0 hnotint hlam0 hlam1 k)
        (fun t ht ↦ haraHinoKernel_pos hα0 hnotint ht.1 ht.2 hlam0 k) zero_lt_one
    have hneg : α * lam ^ α * Real.sin (α * Real.pi) / Real.pi *
        ∫ t in (0 : ℝ)..1, haraHinoKernel α t lam k < 0 :=
      mul_neg_of_neg_of_pos
        (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hsin) Real.pi_pos) hint
    linarith
  · have hsin : Real.sin ((2 : ℝ) * Real.pi) = 0 := by simp
    rw [hsin, mul_zero, zero_div, zero_mul, sub_zero]
    have hset2 : rootsOfUnitySet 2 = {1, -1} := by
      rw [rootsOfUnitySet_def]
      have hfl1 : ⌊-(2 : ℝ) / 2⌋ = -1 := by norm_num
      have hfl2 : ⌊(2 : ℝ) / 2⌋ = 1 := by norm_num
      rw [hfl1, hfl2]
      have hioc : Finset.Ioc (-1 : ℤ) 1 = {0, 1} := by decide
      rw [hioc, Finset.image_insert, Finset.image_singleton]
      have hexp1 :
          Complex.exp (2 * ((1 : ℤ) : ℂ) * Real.pi * Complex.I / ((2 : ℝ) : ℂ)) = -1 := by
        rw [show 2 * ((1 : ℤ) : ℂ) * Real.pi * Complex.I / ((2 : ℝ) : ℂ) =
            Real.pi * Complex.I by push_cast; ring]
        exact Complex.exp_pi_mul_I
      rw [hexp1]
      simp
    rw [hset2, Finset.sum_pair (by norm_num : (1 : ℂ) ≠ -1), Complex.add_re]
    have hterm1 : (((1 : ℂ) + (lam : ℂ) * 1) ^ (((2 : ℝ) * (k : ℝ) : ℝ) : ℂ)).re =
        (1 + lam) ^ ((2 : ℝ) * (k : ℝ)) := by
      simpa using singleton_one_sum_cpow_re hlam0.le (α := 2) k
    have hterm2 : 0 ≤ (((1 : ℂ) + (lam : ℂ) * (-1)) ^ (((2 : ℝ) * (k : ℝ) : ℝ) : ℂ)).re := by
      rw [mul_neg_one, ← sub_eq_add_neg,
        show (1 : ℂ) - (lam : ℂ) = ((1 - lam : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by linarith), Complex.ofReal_re]
      exact Real.rpow_nonneg (by linarith) _
    linarith

/-! ### Converse Neo-Classical Inequalities across $(0, 1) \cup (1, \infty)$ -/

/-- Inhomogeneous converse neo-classical inequality for $0 < \alpha < 1$: for $0 < \lambda \le 1$
and $k \ge 1$,
$$(1 + \lambda)^{\alpha k} < \sum_{j=0}^k \binom{\alpha k}{\alpha j} \lambda^{\alpha j}.$$ -/
theorem converse_neoclassical_inhomog_of_lt_one {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    (1 + lam) ^ (α * (k : ℝ)) <
      ∑ j ∈ Finset.range (k + 1),
        gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * lam ^ (α * (j : ℝ)) := by
  have hrhs := sublinear_haraHino_rhs_gt hα0 hα1 hlam0 hlam1 hk
  rw [← haraHino_generalized_binomial hα0 hlam0 hlam1 k] at hrhs
  exact lt_of_mul_lt_mul_left hrhs hα0.le

/-- Inhomogeneous converse neo-classical inequality for $\alpha > 1$: for $0 < \lambda \le 1$ and
$k \ge 1$,
$$\sum_{j=0}^k \binom{\alpha k}{\alpha j} \lambda^{\alpha j} < (1 + \lambda)^{\alpha k}.$$ -/
theorem converse_neoclassical_inhomog_of_one_lt {α lam : ℝ} (hα1 : 1 < α)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k + 1),
        gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * lam ^ (α * (j : ℝ)) <
      (1 + lam) ^ (α * (k : ℝ)) := by
  have hα0 : 0 < α := by linarith
  by_cases hnat : ∃ n : ℕ, α = n
  · obtain ⟨n, rfl⟩ := hnat
    have hn2 : 2 ≤ n := by
      have : 1 < n := by exact_mod_cast hα1
      omega
    exact gammaChoose_sum_lt_add_rpow_nat hn2 hlam0 hk
  · push Not at hnat
    rcases Nat.even_or_odd ⌊α⌋₊ with heven | hodd_nat
    · have hfl_ge1 : 1 ≤ ⌊α⌋₊ := (Nat.le_floor_iff hα0.le).mpr (by norm_num; linarith)
      obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp heven
      have hm1 : 1 ≤ m := by omega
      have hfl_ge2 : (2 : ℝ) ≤ (⌊α⌋₊ : ℝ) := by exact_mod_cast (show 2 ≤ ⌊α⌋₊ by omega)
      have hle_α : (⌊α⌋₊ : ℝ) ≤ α := Nat.floor_le hα0.le
      have hα2 : 2 < α := lt_of_le_of_ne (hfl_ge2.trans hle_α) (hnat 2).symm
      have hrhs := evenFloor_haraHino_rhs_lt hα2 hnat heven hlam0 hlam1 hk
      rw [← haraHino_generalized_binomial hα0 hlam0 hlam1 k] at hrhs
      exact lt_of_mul_lt_mul_left hrhs hα0.le
    · have hodd : Odd ⌊α⌋ := (odd_floor_iff_odd_natFloor hα0.le).mpr hodd_nat
      have hrhs := oddFloor_haraHino_rhs_lt hα1 hnat hodd hlam0 hlam1 hk
      rw [← haraHino_generalized_binomial hα0 hlam0 hlam1 k] at hrhs
      exact lt_of_mul_lt_mul_left hrhs hα0.le

/-- Converse neo-classical inequality for $0 < \alpha < 1$, $k \ge 1$, and $x, y \ge 0$:
$$(x + y)^{\alpha k} \le \sum_{j=0}^k \binom{\alpha k}{\alpha j}
  x^{\alpha j} y^{\alpha(k - j)}.$$ -/
theorem converse_neoclassical_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ}
    (hk : 1 ≤ k) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ (α * (k : ℝ)) ≤
      ∑ j ∈ Finset.range (k + 1),
        gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * x ^ (α * (j : ℝ)) *
          y ^ (α * ((k - j : ℕ) : ℝ)) :=
  gammaChoose_sum_ge_add_rpow_of_inhomog hα0
    (fun _ hlam0 hlam1 ↦ (converse_neoclassical_inhomog_of_lt_one hα0 hα1 hlam0 hlam1 hk).le)
    hx hy

/-- Strict converse neo-classical inequality for $0 < \alpha < 1$, $k \ge 1$, and $x, y > 0$:
$$(x + y)^{\alpha k} < \sum_{j=0}^k \binom{\alpha k}{\alpha j} x^{\alpha j} y^{\alpha(k - j)}.$$ -/
theorem converse_neoclassical_strict_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ}
    (hk : 1 ≤ k) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x + y) ^ (α * (k : ℝ)) <
      ∑ j ∈ Finset.range (k + 1),
        gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * x ^ (α * (j : ℝ)) *
          y ^ (α * ((k - j : ℕ) : ℝ)) :=
  gammaChoose_sum_gt_add_rpow_of_inhomog
    (fun _ hlam0 hlam1 ↦ converse_neoclassical_inhomog_of_lt_one hα0 hα1 hlam0 hlam1 hk) hx hy

/-- Converse neo-classical inequality for $\alpha > 1$, $k \ge 1$, and $x, y \ge 0$:
$$\sum_{j=0}^k \binom{\alpha k}{\alpha j} x^{\alpha j} y^{\alpha(k - j)}
  \le (x + y)^{\alpha k}.$$ -/
theorem converse_neoclassical_of_one_lt {α : ℝ} (hα1 : 1 < α) {k : ℕ}
    (hk : 1 ≤ k) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∑ j ∈ Finset.range (k + 1),
        gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * x ^ (α * (j : ℝ)) *
          y ^ (α * ((k - j : ℕ) : ℝ)) ≤
      (x + y) ^ (α * (k : ℝ)) :=
  gammaChoose_sum_le_add_rpow_of_inhomog (by linarith)
    (fun _ hlam0 hlam1 ↦ (converse_neoclassical_inhomog_of_one_lt hα1 hlam0 hlam1 hk).le) hx hy

/-- Strict converse neo-classical inequality for $\alpha > 1$, $k \ge 1$, and $x, y > 0$:
$$\sum_{j=0}^k \binom{\alpha k}{\alpha j} x^{\alpha j} y^{\alpha(k - j)} < (x + y)^{\alpha k}.$$ -/
theorem converse_neoclassical_strict_of_one_lt {α : ℝ} (hα1 : 1 < α) {k : ℕ}
    (hk : 1 ≤ k) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∑ j ∈ Finset.range (k + 1),
        gammaChoose (α * (k : ℝ)) (α * (j : ℝ)) * x ^ (α * (j : ℝ)) *
          y ^ (α * ((k - j : ℕ) : ℝ)) <
      (x + y) ^ (α * (k : ℝ)) :=
  gammaChoose_sum_lt_add_rpow_of_inhomog
    (fun _ hlam0 hlam1 ↦ converse_neoclassical_inhomog_of_one_lt hα1 hlam0 hlam1 hk) hx hy

/-! ### Mittag-Leffler Multiplicativity Inequalities and Equality Characterization -/

/-- Submultiplicativity of $x \mapsto E_\alpha(x^\alpha)$ for $0 < \alpha < 1$ and $x, y \ge 0$:
$$E_\alpha((x + y)^\alpha) \le E_\alpha(x^\alpha)\,E_\alpha(y^\alpha).$$ -/
theorem mittagLefflerOne_add_rpow_le_mul {α x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.mittagLefflerOne α ((x + y) ^ α) ≤
      Real.mittagLefflerOne α (x ^ α) * Real.mittagLefflerOne α (y ^ α) :=
  mittagLefflerOne_add_rpow_le_mul_of_binom_ge hα0 hx hy fun _ hk ↦
    converse_neoclassical_of_lt_one hα0 hα1 hk hx hy

/-- Strict submultiplicativity of $x \mapsto E_\alpha(x^\alpha)$ for $0 < \alpha < 1$ and
$x, y > 0$:
$$E_\alpha((x + y)^\alpha) < E_\alpha(x^\alpha)\,E_\alpha(y^\alpha).$$ -/
theorem mittagLefflerOne_add_rpow_lt_mul {α x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 < x) (hy : 0 < y) :
    Real.mittagLefflerOne α ((x + y) ^ α) <
      Real.mittagLefflerOne α (x ^ α) * Real.mittagLefflerOne α (y ^ α) :=
  mittagLefflerOne_add_rpow_lt_mul_of_binom_gt hα0 hx.le hy.le fun _ hk ↦
    converse_neoclassical_strict_of_lt_one hα0 hα1 hk hx hy

/-- Supermultiplicativity of $x \mapsto E_\alpha(x^\alpha)$ for $\alpha > 1$ and $x, y \ge 0$:
$$E_\alpha(x^\alpha)\,E_\alpha(y^\alpha) \le E_\alpha((x + y)^\alpha).$$ -/
theorem mul_le_mittagLefflerOne_add_rpow {α x y : ℝ} (hα1 : 1 < α)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.mittagLefflerOne α (x ^ α) * Real.mittagLefflerOne α (y ^ α) ≤
      Real.mittagLefflerOne α ((x + y) ^ α) :=
  mittagLefflerOne_mul_le_add_rpow_of_binom_le_one_lt (by linarith) hx hy fun _ hk ↦
    converse_neoclassical_of_one_lt hα1 hk hx hy

/-- Strict supermultiplicativity of $x \mapsto E_\alpha(x^\alpha)$ for $\alpha > 1$ and $x, y > 0$:
$$E_\alpha(x^\alpha)\,E_\alpha(y^\alpha) < E_\alpha((x + y)^\alpha).$$ -/
theorem mul_lt_mittagLefflerOne_add_rpow {α x y : ℝ} (hα1 : 1 < α)
    (hx : 0 < x) (hy : 0 < y) :
    Real.mittagLefflerOne α (x ^ α) * Real.mittagLefflerOne α (y ^ α) <
      Real.mittagLefflerOne α ((x + y) ^ α) :=
  mittagLefflerOne_mul_lt_add_rpow_of_binom_lt (by linarith) hx.le hy.le fun _ hk ↦
    converse_neoclassical_strict_of_one_lt hα1 hk hx hy

/-- Subadditivity of $x \mapsto \log E_\alpha(x^\alpha)$ on $[0, \infty)$ for $0 < \alpha < 1$. -/
theorem log_mittagLefflerOne_add_rpow_le {α x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.log (Real.mittagLefflerOne α ((x + y) ^ α)) ≤
      Real.log (Real.mittagLefflerOne α (x ^ α)) + Real.log (Real.mittagLefflerOne α (y ^ α)) := by
  have hpx := Real.mittagLefflerOne_pos hα0 (Real.rpow_nonneg hx α)
  have hpy := Real.mittagLefflerOne_pos hα0 (Real.rpow_nonneg hy α)
  have hpxy := Real.mittagLefflerOne_pos hα0 (Real.rpow_nonneg (add_nonneg hx hy) α)
  rw [← Real.log_mul hpx.ne' hpy.ne']
  exact Real.log_le_log hpxy (mittagLefflerOne_add_rpow_le_mul hα0 hα1 hx hy)

/-- Strict subadditivity of $x \mapsto \log E_\alpha(x^\alpha)$ on $(0, \infty)$ for
$0 < \alpha < 1$. -/
theorem log_mittagLefflerOne_add_rpow_lt {α x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 < x) (hy : 0 < y) :
    Real.log (Real.mittagLefflerOne α ((x + y) ^ α)) <
      Real.log (Real.mittagLefflerOne α (x ^ α)) + Real.log (Real.mittagLefflerOne α (y ^ α)) := by
  have hpx := Real.mittagLefflerOne_pos hα0 (Real.rpow_nonneg hx.le α)
  have hpy := Real.mittagLefflerOne_pos hα0 (Real.rpow_nonneg hy.le α)
  have hpxy := Real.mittagLefflerOne_pos hα0 (Real.rpow_nonneg (add_nonneg hx.le hy.le) α)
  rw [← Real.log_mul hpx.ne' hpy.ne']
  exact Real.log_lt_log hpxy (mittagLefflerOne_add_rpow_lt_mul hα0 hα1 hx hy)

/-- Superadditivity of $x \mapsto \log E_\alpha(x^\alpha)$ on $[0, \infty)$ for $\alpha > 1$. -/
theorem log_mittagLefflerOne_add_rpow_ge {α x y : ℝ} (hα1 : 1 < α)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.log (Real.mittagLefflerOne α (x ^ α)) + Real.log (Real.mittagLefflerOne α (y ^ α)) ≤
      Real.log (Real.mittagLefflerOne α ((x + y) ^ α)) := by
  have hα0 : 0 < α := by linarith
  have hpx := Real.mittagLefflerOne_pos hα0 (Real.rpow_nonneg hx α)
  have hpy := Real.mittagLefflerOne_pos hα0 (Real.rpow_nonneg hy α)
  rw [← Real.log_mul hpx.ne' hpy.ne']
  exact Real.log_le_log (mul_pos hpx hpy) (mul_le_mittagLefflerOne_add_rpow hα1 hx hy)

/-- Strict superadditivity of $x \mapsto \log E_\alpha(x^\alpha)$ on $(0, \infty)$ for
$\alpha > 1$. -/
theorem log_mittagLefflerOne_add_rpow_gt {α x y : ℝ} (hα1 : 1 < α)
    (hx : 0 < x) (hy : 0 < y) :
    Real.log (Real.mittagLefflerOne α (x ^ α)) + Real.log (Real.mittagLefflerOne α (y ^ α)) <
      Real.log (Real.mittagLefflerOne α ((x + y) ^ α)) := by
  have hα0 : 0 < α := by linarith
  have hpx := Real.mittagLefflerOne_pos hα0 (Real.rpow_nonneg hx.le α)
  have hpy := Real.mittagLefflerOne_pos hα0 (Real.rpow_nonneg hy.le α)
  rw [← Real.log_mul hpx.ne' hpy.ne']
  exact Real.log_lt_log (mul_pos hpx hpy) (mul_lt_mittagLefflerOne_add_rpow hα1 hx hy)

/-- Strict complementary lower bound $\alpha E_\alpha(x^\alpha) E_\alpha(y^\alpha) <
E_\alpha((x + y)^\alpha)$ for $0 < \alpha < 1$ and $x, y \ge 0$. -/
theorem mul_mittagLefflerOne_lt_add_rpow {α x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    α * Real.mittagLefflerOne α (x ^ α) * Real.mittagLefflerOne α (y ^ α) <
      Real.mittagLefflerOne α ((x + y) ^ α) :=
  mittagLefflerOne_mul_lt_add_rpow_of_binom_le hα0 hα1 hx hy fun k _ ↦
    neoclassical_inequality hα0 hα1 k hx hy

/-- Complementary lower bound $\alpha E_\alpha(x^\alpha) E_\alpha(y^\alpha) \le
E_\alpha((x + y)^\alpha)$ for $0 < \alpha < 1$ and $x, y \ge 0$. -/
theorem mul_mittagLefflerOne_le_add_rpow {α x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    α * Real.mittagLefflerOne α (x ^ α) * Real.mittagLefflerOne α (y ^ α) ≤
      Real.mittagLefflerOne α ((x + y) ^ α) :=
  (mul_mittagLefflerOne_lt_add_rpow hα0 hα1 hx hy).le

/-- Exact characterization of the functional equation $E_\alpha((x + y)^\alpha) =
E_\alpha(x^\alpha) E_\alpha(y^\alpha)$ on $[0, \infty)$ for $\alpha > 0$: equality holds if and
only if $\alpha = 1$, $x = 0$, or $y = 0$. -/
theorem mittagLefflerOne_add_rpow_eq_mul_iff {α x y : ℝ} (hα : 0 < α)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.mittagLefflerOne α ((x + y) ^ α) =
        Real.mittagLefflerOne α (x ^ α) * Real.mittagLefflerOne α (y ^ α) ↔
      α = 1 ∨ x = 0 ∨ y = 0 := by
  constructor
  · intro heq
    by_contra! h
    obtain ⟨hα1, hx0, hy0⟩ := h
    have hx_pos : 0 < x := lt_of_le_of_ne hx hx0.symm
    have hy_pos : 0 < y := lt_of_le_of_ne hy hy0.symm
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · exact (mittagLefflerOne_add_rpow_lt_mul hα hlt hx_pos hy_pos).ne heq
    · exact (mul_lt_mittagLefflerOne_add_rpow hgt hx_pos hy_pos).ne' heq
  · rintro (rfl | rfl | rfl)
    · simp only [Real.rpow_one, Real.mittagLefflerOne_one, Real.exp_add]
    · simp [Real.zero_rpow hα.ne', Real.mittagLefflerOne_zero]
    · simp [Real.zero_rpow hα.ne', Real.mittagLefflerOne_zero]

/-! ### Concrete Intended-Domain Instantiations Across All Exponent Regimes -/

/-- Concrete intended-domain check across all four exponent regimes ($\alpha = 1/2 \in (0, 1)$,
$\alpha = 3 \in \mathbb{N}_{\ge 2}$, $\alpha = 7/2$ with odd floor $3$, and $\alpha = 5/2$ with
even floor $2$) at $x = 1, y = 2$. -/
theorem mittagLefflerOne_regime_examples :
    (1 / 2 : ℝ) * Real.mittagLefflerOne (1 / 2) ((1 : ℝ) ^ (1 / 2 : ℝ)) *
        Real.mittagLefflerOne (1 / 2) ((2 : ℝ) ^ (1 / 2 : ℝ)) <
      Real.mittagLefflerOne (1 / 2) (((1 : ℝ) + 2) ^ (1 / 2 : ℝ)) ∧
    Real.mittagLefflerOne (1 / 2) (((1 : ℝ) + 2) ^ (1 / 2 : ℝ)) <
      Real.mittagLefflerOne (1 / 2) ((1 : ℝ) ^ (1 / 2 : ℝ)) *
        Real.mittagLefflerOne (1 / 2) ((2 : ℝ) ^ (1 / 2 : ℝ)) ∧
    Real.mittagLefflerOne 3 ((1 : ℝ) ^ (3 : ℝ)) *
        Real.mittagLefflerOne 3 ((2 : ℝ) ^ (3 : ℝ)) <
      Real.mittagLefflerOne 3 (((1 : ℝ) + 2) ^ (3 : ℝ)) ∧
    Real.mittagLefflerOne (7 / 2) ((1 : ℝ) ^ (7 / 2 : ℝ)) *
        Real.mittagLefflerOne (7 / 2) ((2 : ℝ) ^ (7 / 2 : ℝ)) <
      Real.mittagLefflerOne (7 / 2) (((1 : ℝ) + 2) ^ (7 / 2 : ℝ)) ∧
    Real.mittagLefflerOne (5 / 2) ((1 : ℝ) ^ (5 / 2 : ℝ)) *
        Real.mittagLefflerOne (5 / 2) ((2 : ℝ) ^ (5 / 2 : ℝ)) <
      Real.mittagLefflerOne (5 / 2) (((1 : ℝ) + 2) ^ (5 / 2 : ℝ)) :=
  ⟨mul_mittagLefflerOne_lt_add_rpow (by norm_num) (by norm_num) zero_le_one zero_le_two,
   mittagLefflerOne_add_rpow_lt_mul (by norm_num) (by norm_num) zero_lt_one zero_lt_two,
   mul_lt_mittagLefflerOne_add_rpow (by norm_num) zero_lt_one zero_lt_two,
   mul_lt_mittagLefflerOne_add_rpow (by norm_num) zero_lt_one zero_lt_two,
   mul_lt_mittagLefflerOne_add_rpow (by norm_num) zero_lt_one zero_lt_two⟩

end Papers.arxiv_2111_02747
