module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Int.ModEq

import PaperLib.Data.ZMod.CongruenceRootBound
import PaperLib.NumberTheory.ExponentialSum.LaurentPolyPrime
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Data.Nat.Factorization.Basic

/-!
# Stečkin--Hua Complete Polynomial Exponential Sum Bounds and Singular Series Convergence

This module establishes the non-archimedean local major-arc pillar needed for the supercritical
$\varepsilon$-free Vinogradov mean value estimate
(`Papers.arxiv_2107_14536.SupercriticalVinogradov`), proved under standard Lean axioms:

1. **CRT multiplicativity (`completePolySum_mul_of_coprime`)**: for coprime moduli $q_1, q_2 \ge 1$,
   the complete degree-$k$ exponential sum
   $$S(q, \mathbf{a}) = \sum_{x=0}^{q-1} e\Bigl(\frac{1}{q}\sum_{j=1}^k a_j x^j\Bigr)$$
   factors as $S(q_1 q_2, \mathbf{a}) = S(q_1, \mathbf{a}^{(1)}) S(q_2, \mathbf{a}^{(2)})$ with
   $a_j^{(1)} = a_j q_2^{j-1}$ and $a_j^{(2)} = a_j q_1^{j-1}$.
2. **Stečkin--Hua prime-power bound (`norm_completePolySum_prime_pow_le`)**: for every prime $p$,
   exponent $l \ge 1$, and tuple $\mathbf{a}$ not divisible by $p$,
   $|S(p^l, \mathbf{a})| \le C_k (p^l)^{1 - 1/k}$.
3. **Global Hua bound (`exists_norm_completePolySum_le`) and singular series convergence
   (`summable_singularSeriesTerm`)**: for $\gcd(a_1, \dots, a_k, q) = 1$,
   $|S(q, \mathbf{a})| \le C_{k,\varepsilon} q^{1 - 1/k + \varepsilon}$, and the Vinogradov
   singular series converges absolutely whenever $2t > k(k + 1)$.

## Main declarations

- `Papers.arxiv_2107_14536.completePolySum`,
  `Papers.arxiv_2107_14536.completePolySum_mul_of_coprime`.
- `Papers.arxiv_2107_14536.norm_completePolySum_prime_pow_le`,
  `Papers.arxiv_2107_14536.exists_norm_completePolySum_le`,
  `Papers.arxiv_2107_14536.summable_singularSeriesTerm`.

## Source correspondence

- Non-archimedean major-arc and singular series estimates for `\label{thm2.3.1}` in
  `main.tex` (`arXiv:2107.14536v1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_14536

open Polynomial
open scoped BigOperators

/-! ### Part 1: Complete polynomial exponential sum and CRT multiplicativity -/

/-- Complete multivariate-coefficient polynomial exponential sum
$S(q, \mathbf{a}) = \sum_{x=0}^{q-1} e\bigl((\sum_{j=1}^k a_j x^j) / q\bigr)$. -/
noncomputable def completePolySum (k q : ℕ) (a : Fin k → ℤ) : ℂ :=
  ∑ x : Fin q,
    CircleMethod.stdExp
      ((∑ j : Fin k, (a j : ℝ) * ((x : ℕ) : ℝ) ^ ((j : ℕ) + 1)) / (q : ℝ))

/-- Definitional unfolding of `completePolySum`. -/
theorem completePolySum_def (k q : ℕ) (a : Fin k → ℤ) :
    completePolySum k q a =
      ∑ x : Fin q,
        CircleMethod.stdExp
          ((∑ j : Fin k, (a j : ℝ) * ((x : ℕ) : ℝ) ^ ((j : ℕ) + 1)) / (q : ℝ)) := by rfl

/-- At modulus `q = 0`, `completePolySum k 0 a = 0`. -/
@[simp]
theorem completePolySum_zero (k : ℕ) (a : Fin k → ℤ) : completePolySum k 0 a = 0 := by
  simp [completePolySum_def]

/-- At modulus `q = 1`, `completePolySum k 1 a = 1`. -/
@[simp]
theorem completePolySum_one (k : ℕ) (a : Fin k → ℤ) : completePolySum k 1 a = 1 := by
  rw [completePolySum_def, Fin.sum_univ_one]
  simp [CircleMethod.stdExp_zero]

/-- Trivial triangle-inequality bound `‖completePolySum k q a‖ ≤ q`. -/
theorem norm_completePolySum_le (k q : ℕ) (a : Fin k → ℤ) :
    ‖completePolySum k q a‖ ≤ q := by
  rw [completePolySum_def]
  calc ‖∑ x : Fin q,
        CircleMethod.stdExp
          ((∑ j : Fin k, (a j : ℝ) * ((x : ℕ) : ℝ) ^ ((j : ℕ) + 1)) / (q : ℝ))‖
      ≤ ∑ x : Fin q,
          ‖CircleMethod.stdExp
            ((∑ j : Fin k, (a j : ℝ) * ((x : ℕ) : ℝ) ^ ((j : ℕ) + 1)) / (q : ℝ))‖ :=
        norm_sum_le _ _
    _ = q := by simp [CircleMethod.norm_stdExp]

private lemma stdExp_int_div_eq_of_dvd {q : ℕ} (hq : 1 ≤ q) {m n : ℤ}
    (h : (q : ℤ) ∣ m - n) :
    CircleMethod.stdExp ((m : ℝ) / (q : ℝ)) = CircleMethod.stdExp ((n : ℝ) / (q : ℝ)) := by
  rcases h with ⟨c, hc⟩
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm : (m : ℝ) / (q : ℝ) = (n : ℝ) / (q : ℝ) + (c : ℝ) := by
    have hmc : (m : ℝ) = (n : ℝ) + (q : ℝ) * (c : ℝ) := by
      have h1 : m = n + (q : ℤ) * c := by rw [add_comm]; exact eq_add_of_sub_eq hc
      exact_mod_cast h1
    rw [hmc, add_div, mul_div_cancel_left₀ _ hq0]
  rw [hm, CircleMethod.stdExp_add_intCast]

private noncomputable def coeffIntPoly {k : ℕ} (a : Fin k → ℤ) : ℤ[X] :=
  ∑ j : Fin k, C (a j) * X ^ ((j : ℕ) + 1)

private lemma eval_coeffIntPoly {k : ℕ} (a : Fin k → ℤ) (x : ℤ) :
    (coeffIntPoly a).eval x = ∑ j : Fin k, a j * x ^ ((j : ℕ) + 1) := by
  change Polynomial.evalRingHom x (coeffIntPoly a) = _
  rw [coeffIntPoly, map_sum]
  simp

private noncomputable def polyExpSum (q : ℕ) (f : ℤ[X]) : ℂ :=
  ∑ x : Fin q, CircleMethod.stdExp (((f.eval (x.val : ℤ) : ℤ) : ℝ) / (q : ℝ))

private lemma completePolySum_eq_polyExpSum (k q : ℕ) (a : Fin k → ℤ) :
    completePolySum k q a = polyExpSum q (coeffIntPoly a) := by
  rw [completePolySum_def, polyExpSum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [eval_coeffIntPoly]
  push_cast
  rfl

/-- Periodicity of `completePolySum` modulo `q` in every coefficient `a j`. -/
theorem completePolySum_modEq {k q : ℕ} {a b : Fin k → ℤ}
    (h : ∀ j : Fin k, a j ≡ b j [ZMOD q]) :
    completePolySum k q a = completePolySum k q b := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
  rw [completePolySum_eq_polyExpSum, completePolySum_eq_polyExpSum, polyExpSum, polyExpSum]
  refine Finset.sum_congr rfl fun x _ ↦ stdExp_int_div_eq_of_dvd hq1 ?_
  rw [eval_coeffIntPoly, eval_coeffIntPoly, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ ↦ ?_
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (Int.ModEq.dvd (h j).symm) _

private lemma eval_sub_dvd_of_dvd {m : ℤ} {x y : ℤ} (hxy : m ∣ x - y) (f : ℤ[X]) :
    m ∣ f.eval x - f.eval y :=
  dvd_trans hxy (Polynomial.sub_dvd_eval_sub x y f)

private lemma dvd_iff_of_dvd_sub {d a b : ℤ} (h : d ∣ a - b) : d ∣ a ↔ d ∣ b :=
  ⟨fun ha ↦ by simpa using dvd_sub ha h, fun hb ↦ by simpa using dvd_add h hb⟩

/-- Chinese Remainder Theorem twisted multiplicativity of `completePolySum`:
for coprime `q₁, q₂ ≥ 1`, `completePolySum k (q₁ * q₂) a` factors into the product of sums modulo
`q₁` and `q₂` with twisted coefficients `a j * q₂ ^ j` and `a j * q₁ ^ j`. -/
theorem completePolySum_mul_of_coprime {k q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hcop : Nat.Coprime q₁ q₂) (a : Fin k → ℤ) :
    completePolySum k (q₁ * q₂) a =
      completePolySum k q₁ (fun j ↦ a j * (q₂ : ℤ) ^ (j : ℕ)) *
        completePolySum k q₂ (fun j ↦ a j * (q₁ : ℤ) ^ (j : ℕ)) := by
  have hq12 : 1 ≤ q₁ * q₂ := Nat.mul_pos hq₁ hq₂
  let φ : Fin q₁ × Fin q₂ → Fin (q₁ * q₂) := fun p ↦
    ⟨(p.1.val * q₂ + p.2.val * q₁) % (q₁ * q₂), Nat.mod_lt _ hq12⟩
  have hbij : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨?_, by simp [Fintype.card_fin]⟩
    intro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ heq
    have hmod : ((x₁.val * q₂ + x₂.val * q₁ : ℕ) : ℤ) ≡
        ((y₁.val * q₂ + y₂.val * q₁ : ℕ) : ℤ) [ZMOD ((q₁ * q₂ : ℕ) : ℤ)] :=
      Int.natCast_modEq_iff.mpr (congrArg Fin.val heq)
    have hdvd12 : ((q₁ * q₂ : ℕ) : ℤ) ∣
        ((x₁.val * q₂ + x₂.val * q₁ : ℕ) : ℤ) - ((y₁.val * q₂ + y₂.val * q₁ : ℕ) : ℤ) :=
      Int.ModEq.dvd hmod.symm
    have hsplit : ∀ (u₁ u₂ v₁ v₂ c₁ c₂ : ℕ),
        (c₁ : ℤ) ∣ ((u₁ * c₂ + v₁ * c₁ : ℕ) : ℤ) - ((u₂ * c₂ + v₂ * c₁ : ℕ) : ℤ) →
        (c₁ : ℤ) ∣ ((u₁ : ℤ) - (u₂ : ℤ)) * (c₂ : ℤ) := fun u₁ u₂ v₁ v₂ c₁ c₂ h ↦ by
      have hrew : ((u₁ * c₂ + v₁ * c₁ : ℕ) : ℤ) - ((u₂ * c₂ + v₂ * c₁ : ℕ) : ℤ) =
          ((u₁ : ℤ) - (u₂ : ℤ)) * (c₂ : ℤ) + (c₁ : ℤ) * ((v₁ : ℤ) - (v₂ : ℤ)) := by
        push_cast; ring
      rw [hrew] at h
      exact (dvd_add_left (dvd_mul_right (c₁ : ℤ) _)).mp h
    have hx1 : x₁ = y₁ := by
      have hd1 := hsplit x₁.val y₁.val x₂.val y₂.val q₁ q₂
        (dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) hdvd12)
      have hd := (Nat.Coprime.isCoprime hcop).dvd_of_dvd_mul_right hd1
      have h0 := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩)
      exact Fin.ext (by omega)
    have hx2 : x₂ = y₂ := by
      have h12' : ((q₂ * q₁ : ℕ) : ℤ) ∣
          ((x₂.val * q₁ + x₁.val * q₂ : ℕ) : ℤ) - ((y₂.val * q₁ + y₁.val * q₂ : ℕ) : ℤ) := by
        simpa [Nat.mul_comm, Nat.add_comm] using hdvd12
      have hd2 := hsplit x₂.val y₂.val x₁.val y₁.val q₂ q₁
        (dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) h12')
      have hd := (Nat.Coprime.isCoprime hcop).symm.dvd_of_dvd_mul_right hd2
      have h0 := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩)
      exact Fin.ext (by omega)
    exact Prod.ext hx1 hx2
  rw [completePolySum_eq_polyExpSum, completePolySum_eq_polyExpSum, completePolySum_eq_polyExpSum,
    polyExpSum, polyExpSum, polyExpSum, ← Fintype.sum_bijective φ hbij _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  set z : ℤ := (x₁.val : ℤ) * (q₂ : ℤ) + (x₂.val : ℤ) * (q₁ : ℤ)
  have hmod_z : (((φ (x₁, x₂)).val : ℤ) - z) % ((q₁ * q₂ : ℕ) : ℤ) = 0 := by
    have hm : ((φ (x₁, x₂)).val : ℤ) = z % ((q₁ * q₂ : ℕ) : ℤ) := by
      change ((((x₁.val * q₂ + x₂.val * q₁) % (q₁ * q₂) : ℕ) : ℤ)) = _
      rw [Int.natCast_emod]; push_cast [z]; rfl
    rw [hm, Int.emod_sub_emod, sub_self, Int.zero_emod]
  rw [stdExp_int_div_eq_of_dvd hq12
    (eval_sub_dvd_of_dvd (Int.dvd_of_emod_eq_zero hmod_z) (coeffIntPoly a))]
  let a₁ : Fin k → ℤ := fun j ↦ a j * (q₂ : ℤ) ^ (j : ℕ)
  let a₂ : Fin k → ℤ := fun j ↦ a j * (q₁ : ℤ) ^ (j : ℕ)
  have hdvd_split : ((q₁ * q₂ : ℕ) : ℤ) ∣
      (coeffIntPoly a).eval z -
        ((q₂ : ℤ) * (coeffIntPoly a₁).eval (x₁.val : ℤ) +
          (q₁ : ℤ) * (coeffIntPoly a₂).eval (x₂.val : ℤ)) := by
    rw [eval_coeffIntPoly, eval_coeffIntPoly, eval_coeffIntPoly, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ ↦ ?_
    have hj_dvd : ((q₁ * q₂ : ℕ) : ℤ) ∣
        z ^ ((j : ℕ) + 1) -
          ((q₂ : ℤ) ^ ((j : ℕ) + 1) * (x₁.val : ℤ) ^ ((j : ℕ) + 1) +
            (q₁ : ℤ) ^ ((j : ℕ) + 1) * (x₂.val : ℤ) ^ ((j : ℕ) + 1)) := by
      rw [Nat.cast_mul]
      refine (Nat.Coprime.isCoprime hcop).mul_dvd ?_ ?_ <;>
        · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; dsimp [z]; push_cast; simp [mul_pow, mul_comm]
    have hrew : a j * z ^ ((j : ℕ) + 1) -
          ((q₂ : ℤ) * (a₁ j * (x₁.val : ℤ) ^ ((j : ℕ) + 1)) +
            (q₁ : ℤ) * (a₂ j * (x₂.val : ℤ) ^ ((j : ℕ) + 1))) =
        a j * (z ^ ((j : ℕ) + 1) -
          ((q₂ : ℤ) ^ ((j : ℕ) + 1) * (x₁.val : ℤ) ^ ((j : ℕ) + 1) +
            (q₁ : ℤ) ^ ((j : ℕ) + 1) * (x₂.val : ℤ) ^ ((j : ℕ) + 1))) := by
      dsimp [a₁, a₂]; rw [pow_succ', pow_succ']; ring
    rw [hrew]; exact dvd_mul_of_dvd_right hj_dvd (a j)
  rw [stdExp_int_div_eq_of_dvd hq12 hdvd_split]
  have hq1_ne : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq2_ne : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfrac : (((q₂ : ℤ) * (coeffIntPoly a₁).eval (x₁.val : ℤ) +
        (q₁ : ℤ) * (coeffIntPoly a₂).eval (x₂.val : ℤ) : ℤ) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ) =
      (((coeffIntPoly a₁).eval (x₁.val : ℤ) : ℤ) : ℝ) / (q₁ : ℝ) +
        (((coeffIntPoly a₂).eval (x₂.val : ℤ) : ℤ) : ℝ) / (q₂ : ℝ) := by
    push_cast; field_simp [hq1_ne, hq2_ne]
  rw [hfrac, CircleMethod.stdExp_add]

/-! ### Part 2: Polynomial `p`-adic content extraction and Hasse--Taylor helpers -/

private lemma pow_not_dvd_of_gt_natAbs {p : ℕ} (hp : p.Prime) {c : ℤ} (hc : c ≠ 0)
    {e : ℕ} (he : c.natAbs < e) : ¬ ((p : ℤ) ^ e ∣ c) := by
  intro hdvd
  have h1 : p ^ e ∣ c.natAbs := Int.natAbs_dvd_natAbs.mpr (by simpa using hdvd)
  have hle : p ^ e ≤ c.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) h1
  have h2 : e < 2 ^ e := e.lt_two_pow_self
  have h3 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
  omega

private noncomputable def pValPoly (p : ℕ) (h : ℤ[X]) : ℕ :=
  ((Finset.range ((h.coeff h.natDegree).natAbs + 1)).filter
    fun e ↦ ∀ r ∈ h.support, (p : ℤ) ^ e ∣ h.coeff r).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩⟩

private noncomputable def pPrimPart (p : ℕ) (h : ℤ[X]) : ℤ[X] :=
  h.sum fun r c ↦ monomial r (c / (p : ℤ) ^ pValPoly p h)

private lemma coeff_pPrimPart (p : ℕ) (h : ℤ[X]) (r : ℕ) :
    (pPrimPart p h).coeff r = h.coeff r / (p : ℤ) ^ pValPoly p h := by
  by_cases hr : r ∈ h.support
  · simp [pPrimPart, sum_def, Finsupp.single_apply, Finset.sum_ite_eq', hr]
  · have hr0 : h.coeff r = 0 := notMem_support_iff.mp hr
    simp [pPrimPart, sum_def, Finsupp.single_apply, Finset.sum_ite_eq', hr, hr0]

private lemma pPrimPart_spec {p : ℕ} (hp : p.Prime) {h : ℤ[X]} (hh : h ≠ 0) :
    h = C ((p : ℤ) ^ pValPoly p h) * pPrimPart p h ∧
      (pPrimPart p h).isPrimitiveModPrime p ∧
      (pPrimPart p h).natDegree = h.natDegree ∧
      (∀ e : ℕ, e ≤ pValPoly p h ↔ ∀ r : ℕ, (p : ℤ) ^ e ∣ h.coeff r) := by
  have hlc : h.coeff h.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh
  let S : Finset ℕ := (Finset.range ((h.coeff h.natDegree).natAbs + 1)).filter
    fun e ↦ ∀ r ∈ h.support, (p : ℤ) ^ e ∣ h.coeff r
  have h0_mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩
  have ht_mem : pValPoly p h ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
  have hall_dvd : ∀ e : ℕ, (∀ r ∈ h.support, (p : ℤ) ^ e ∣ h.coeff r) ↔
      (∀ r : ℕ, (p : ℤ) ^ e ∣ h.coeff r) := fun e ↦
    ⟨fun H r ↦ if hr : r ∈ h.support then H r hr
      else by rw [notMem_support_iff.mp hr]; exact dvd_zero _,
     fun H r _ ↦ H r⟩
  have ht_dvd : ∀ r : ℕ, (p : ℤ) ^ pValPoly p h ∣ h.coeff r :=
    (hall_dvd _).mp (Finset.mem_filter.mp ht_mem).2
  have hmem_S : ∀ e : ℕ, (∀ r : ℕ, (p : ℤ) ^ e ∣ h.coeff r) → e ∈ S := by
    intro e hall
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, (hall_dvd e).mpr hall⟩
    by_contra! hge
    exact pow_not_dvd_of_gt_natAbs hp hlc (by omega) (hall h.natDegree)
  have hle_iff : ∀ e : ℕ, e ≤ pValPoly p h ↔ ∀ r : ℕ, (p : ℤ) ^ e ∣ h.coeff r := fun e ↦
    ⟨fun hle r ↦ dvd_trans (pow_dvd_pow (p : ℤ) hle) (ht_dvd r),
     fun hall ↦ Finset.le_max' S e (hmem_S e hall)⟩
  have hmul : C ((p : ℤ) ^ pValPoly p h) * pPrimPart p h = h := by
    ext r
    rw [coeff_C_mul, coeff_pPrimPart, Int.mul_ediv_cancel' (ht_dvd r)]
  have hprim : (pPrimPart p h).isPrimitiveModPrime p := by
    rw [Polynomial.isPrimitiveModPrime_iff_exists_not_dvd_coeff]
    by_contra! hall
    have hsucc : ∀ r : ℕ, (p : ℤ) ^ (pValPoly p h + 1) ∣ h.coeff r := fun r ↦ by
      conv_rhs => rw [← hmul]
      rw [coeff_C_mul, pow_succ]
      exact mul_dvd_mul_left _ (hall r)
    have hle := (hle_iff (pValPoly p h + 1)).mpr hsucc
    omega
  have hdeg : (pPrimPart p h).natDegree = h.natDegree := by
    have hp_ne : C ((p : ℤ) ^ pValPoly p h) ≠ 0 :=
      C_ne_zero.mpr (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))
    have hpp_ne : pPrimPart p h ≠ 0 := fun h0 ↦ hh (by rw [← hmul, h0, mul_zero])
    have hnd := Polynomial.natDegree_mul hp_ne hpp_ne
    rw [Polynomial.natDegree_C, zero_add] at hnd
    exact hnd.symm.trans (congrArg Polynomial.natDegree hmul)
  exact ⟨hmul.symm, hprim, hdeg, hle_iff⟩

private lemma eq_of_C_prime_pow_mul_eq {p a b : ℕ} (hp : p.Prime) {q₁ q₂ : ℤ[X]}
    (hq₁ : q₁.isPrimitiveModPrime p) (hq₂ : q₂.isPrimitiveModPrime p)
    (heq : C ((p : ℤ) ^ a) * q₁ = C ((p : ℤ) ^ b) * q₂) : q₁ = q₂ := by
  have hlt_absurd : ∀ {u v : ℕ} {r₁ r₂ : ℤ[X]}, r₁.isPrimitiveModPrime p →
      u < v → C ((p : ℤ) ^ u) * r₁ = C ((p : ℤ) ^ v) * r₂ → False := by
    intro u v r₁ r₂ hr₁ huv h
    obtain ⟨d, hd, rfl⟩ : ∃ d, 1 ≤ d ∧ v = u + d := ⟨v - u, by omega, by omega⟩
    have hpu : C ((p : ℤ) ^ u) ≠ 0 :=
      C_ne_zero.mpr (pow_ne_zero u (Int.natCast_ne_zero.mpr hp.ne_zero))
    rw [pow_add, C_mul, mul_assoc] at h
    have hr1_eq := mul_left_cancel₀ hpu h
    have hdvd : C (p : ℤ) ∣ r₁ := by
      rw [hr1_eq, show d = 1 + (d - 1) by omega, pow_add, pow_one, C_mul, mul_assoc]
      exact dvd_mul_right _ _
    exact (Polynomial.isPrimitiveModPrime_iff_not_C_dvd r₁ p).mp hr₁ hdvd
  have hab : a = b := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact (hlt_absurd hq₁ hlt heq).elim
    · rfl
    · exact (hlt_absurd hq₂ hgt heq.symm).elim
  subst hab
  exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero a (Int.natCast_ne_zero.mpr hp.ne_zero))) heq

private lemma coeff_comp_C_add_C_mul_X (f : ℤ[X]) (u a : ℤ) (r : ℕ) :
    (f.comp (C u + C a * X)).coeff r = a ^ r * (f.taylor u).coeff r := by
  have hcomp : f.comp (C u + C a * X) = (f.taylor u).comp (C a * X) := by
    rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, add_comm]
  rw [hcomp]
  conv_lhs => rw [(f.taylor u).as_sum_range_C_mul_X_pow]
  rw [sum_comp]
  simp only [mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, ← mul_assoc, ← map_mul,
    finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hr
  · ring
  · rw [coeff_eq_zero_of_natDegree_lt (not_lt.mp hr), mul_zero]

private lemma natDegree_comp_linear_le (f : ℤ[X]) (u a : ℤ) :
    (f.comp (C u + C a * X)).natDegree ≤ f.natDegree := by
  have hlin : (C u + C a * X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  exact Polynomial.natDegree_comp_le.trans
    ((Nat.mul_le_mul_left f.natDegree hlin).trans (Nat.mul_one _).le)

/-! ### Part 3: Stečkin--Hua prime-power bound via strong induction on `l` -/

private def IsPrimPolyUpTo (k p : ℕ) (f : ℤ[X]) : Prop :=
  f.natDegree ≤ k ∧ f.coeff 0 = 0 ∧ ∃ j ∈ Finset.Icc 1 k, ¬ ((p : ℤ) ∣ f.coeff j)

private noncomputable def derivDegMod (p : ℕ) (f : ℤ[X]) : ℕ :=
  ((pPrimPart p f.derivative).map (Int.castRingHom (ZMod p))).natDegree

private lemma deriv_ne_zero_of_isPrimPolyUpTo {k p : ℕ} (_hp : p.Prime) {f : ℤ[X]}
    (hf : IsPrimPolyUpTo k p f) : f.derivative ≠ 0 := by
  rcases hf.2.2 with ⟨j₀, hj₀_mem, hj₀_ndvd⟩
  have hj₀1 : 1 ≤ j₀ := (Finset.mem_Icc.mp hj₀_mem).1
  have hc_ne : f.coeff j₀ ≠ 0 := fun h0 ↦ hj₀_ndvd (by simp [h0])
  intro h0
  have hcoeff := congr_arg (fun q : ℤ[X] ↦ q.coeff (j₀ - 1)) h0
  rw [coeff_zero, coeff_derivative, Nat.sub_add_cancel hj₀1] at hcoeff
  have hj_ne : (j₀ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : (((j₀ - 1 : ℕ) : ℤ) + 1) = (j₀ : ℤ) := by
    rw [Nat.cast_sub hj₀1, Nat.cast_one, sub_add_cancel]
  rw [hcast] at hcoeff
  exact mul_ne_zero hc_ne hj_ne hcoeff

private lemma pow_pValPoly_deriv_le {k p : ℕ} (hp : p.Prime) {f : ℤ[X]}
    (hf : IsPrimPolyUpTo k p f) : p ^ pValPoly p f.derivative ≤ k := by
  have hd_ne := deriv_ne_zero_of_isPrimPolyUpTo hp hf
  obtain ⟨_, _, _, hle_iff⟩ := pPrimPart_spec hp hd_ne
  rcases hf.2.2 with ⟨j₀, hj₀_mem, hj₀_ndvd⟩
  obtain ⟨hj₀1, hj₀k⟩ := Finset.mem_Icc.mp hj₀_mem
  have hdvd : (p : ℤ) ^ pValPoly p f.derivative ∣ f.coeff j₀ * (j₀ : ℤ) := by
    have h := (hle_iff (pValPoly p f.derivative)).mp le_rfl (j₀ - 1)
    rwa [coeff_derivative, Nat.sub_add_cancel hj₀1, Nat.cast_sub hj₀1, Nat.cast_one,
      sub_add_cancel] at h
  have hdvd_nat : p ^ pValPoly p f.derivative ∣ (f.coeff j₀).natAbs * j₀ := by
    have h1 : (p ^ pValPoly p f.derivative : ℤ).natAbs ∣ (f.coeff j₀ * (j₀ : ℤ)).natAbs :=
      Int.natAbs_dvd_natAbs.mpr hdvd
    have hp_abs : (p ^ pValPoly p f.derivative : ℤ).natAbs = p ^ pValPoly p f.derivative := by
      rw [← Nat.cast_pow, Int.natAbs_natCast]
    rwa [hp_abs, Int.natAbs_mul, Int.natAbs_natCast] at h1
  have hnot_abs : ¬ (p ∣ (f.coeff j₀).natAbs) := fun hd ↦
    hj₀_ndvd (Int.natAbs_dvd_natAbs.mp hd)
  have hcop : Nat.Coprime (p ^ pValPoly p f.derivative) (f.coeff j₀).natAbs :=
    (hp.coprime_iff_not_dvd.mpr hnot_abs).pow_left _
  exact (Nat.le_of_dvd hj₀1 (hcop.dvd_of_dvd_mul_left hdvd_nat)).trans hj₀k

private lemma derivDegMod_le_pred {k p : ℕ} (hp : p.Prime) {f : ℤ[X]}
    (hf : IsPrimPolyUpTo k p f) : derivDegMod p f ≤ k - 1 := by
  have hd_ne := deriv_ne_zero_of_isPrimPolyUpTo hp hf
  obtain ⟨_, _, hdeg, _⟩ := pPrimPart_spec hp hd_ne
  refine Polynomial.natDegree_map_le.trans (hdeg.le.trans ?_)
  rcases eq_or_ne f.natDegree 0 with h0 | hne
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, derivative_C, natDegree_zero]; omega
  · have := Polynomial.natDegree_derivative_lt hne; have := hf.1; omega

/-- Base case `l = 1` of Stečkin--Hua: bound `‖polyExpSum p f‖` via Bombieri--Weil when `p > k`
and trivially when `p ≤ k`. -/
private lemma norm_polyExpSum_prime_le {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) {f : ℤ[X]}
    (hf : IsPrimPolyUpTo k p f) :
    ‖polyExpSum p f‖ ≤
      max 1 (derivDegMod p f : ℝ) * max ((k : ℝ) + 1) ((k : ℝ) ^ 3) *
        (p : ℝ) ^ (1 - 1 / (k : ℝ)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hmax1 : (1 : ℝ) ≤ max 1 (derivDegMod p f : ℝ) := le_max_left _ _
  suffices hmain : ‖polyExpSum p f‖ ≤
      max ((k : ℝ) + 1) ((k : ℝ) ^ 3) * (p : ℝ) ^ (1 - 1 / (k : ℝ)) by
    exact (hmain.trans (le_mul_of_one_le_left (by positivity) hmax1)).trans_eq
      (mul_assoc _ _ _).symm
  rcases le_or_gt p k with hpk | hkp
  · have htriv : ‖polyExpSum p f‖ ≤ p := by
      rw [polyExpSum]
      exact (norm_sum_le _ _).trans (by simp [CircleMethod.norm_stdExp])
    have hrpow : (p : ℝ) ^ (1 / (k : ℝ)) ≤ k := by
      calc (p : ℝ) ^ (1 / (k : ℝ))
          ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp_ge1
            (div_le_one_of_le₀ (by exact_mod_cast hk) hk_pos.le)
        _ = (p : ℝ) := Real.rpow_one _
        _ ≤ (k : ℝ) := by exact_mod_cast hpk
    have hsplit : (p : ℝ) = (p : ℝ) ^ (1 / (k : ℝ)) * (p : ℝ) ^ (1 - 1 / (k : ℝ)) := by
      rw [← Real.rpow_add hp_pos, add_sub_cancel, Real.rpow_one]
    have hBk : (k : ℝ) ≤ max ((k : ℝ) + 1) ((k : ℝ) ^ 3) :=
      (by linarith : (k : ℝ) ≤ (k : ℝ) + 1).trans (le_max_left _ _)
    calc ‖polyExpSum p f‖
        ≤ (p : ℝ) := htriv
      _ = (p : ℝ) ^ (1 / (k : ℝ)) * (p : ℝ) ^ (1 - 1 / (k : ℝ)) := hsplit
      _ ≤ max ((k : ℝ) + 1) ((k : ℝ) ^ 3) * (p : ℝ) ^ (1 - 1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (hrpow.trans hBk) (by positivity)
  · let fbar : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))
    have hfbar_c0 : fbar.coeff 0 = 0 := by simp [fbar, hf.2.1]
    have hfbar_deg_le : fbar.natDegree ≤ k := Polynomial.natDegree_map_le.trans hf.1
    rcases hf.2.2 with ⟨j₀, hj₀_mem, hj₀_ndvd⟩
    have hfbar_j0 : fbar.coeff j₀ ≠ 0 := by
      rw [Polynomial.coeff_map, Int.coe_castRingHom]
      exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hj₀_ndvd
    have hfbar_ne : fbar ≠ 0 := fun h0 ↦ hfbar_j0 (by simp [h0])
    have hν_ge1 : 1 ≤ fbar.natDegree :=
      (Finset.mem_Icc.mp hj₀_mem).1.trans (Polynomial.le_natDegree_of_ne_zero hfbar_j0)
    have hsum_zmod : polyExpSum p f =
        ∑ z : ZMod p, (ZMod.stdAddChar (fbar.eval z) : ℂ) := by
      rw [polyExpSum]
      have heq : ∀ x : Fin p,
          CircleMethod.stdExp (((f.eval (x.val : ℤ) : ℤ) : ℝ) / (p : ℝ)) =
            (ZMod.stdAddChar (fbar.eval (x.val : ZMod p)) : ℂ) := fun x ↦ by
        rw [CircleMethod.stdExp_div_eq_stdAddChar]
        congr 1
        simp [fbar, Polynomial.eval_map]
      simp_rw [heq]
      refine Fintype.sum_bijective (fun x : Fin p ↦ (x.val : ZMod p)) ?_ _ _ (fun _ ↦ rfl)
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y hxy ↦ ?_, by simp⟩
      have h1 : x.val % p = y.val % p := by simpa [ZMod.natCast_eq_natCast_iff'] using hxy
      exact Fin.ext (by rwa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h1)
    rcases eq_or_ne k 1 with rfl | hk_ne1
    · have hfbar_eq : fbar = C (fbar.coeff 1) * X := by
        ext r
        rcases r with _ | _ | r
        · simp [hfbar_c0]
        · simp
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_C_mul, Polynomial.coeff_X_of_ne_one (by omega), mul_zero]
      have hc1 : fbar.coeff 1 ≠ 0 := by
        obtain rfl : j₀ = 1 := by have := Finset.mem_Icc.mp hj₀_mem; omega
        exact hfbar_j0
      have hzero : polyExpSum p f = 0 := by
        rw [hsum_zmod]
        have hbij : Function.Bijective (fun z : ZMod p ↦ fbar.coeff 1 * z) :=
          mulLeft_bijective₀ _ hc1
        have h1 : ∑ z : ZMod p, (ZMod.stdAddChar (fbar.eval z) : ℂ) =
            ∑ w : ZMod p, (ZMod.stdAddChar w : ℂ) := by
          have heval : ∀ z : ZMod p, fbar.eval z = fbar.coeff 1 * z := fun z ↦ by
            conv_lhs => rw [hfbar_eq]; simp
          simp_rw [heval]
          exact Fintype.sum_bijective _ hbij _ _ (fun _ ↦ rfl)
        rw [h1]
        exact AddChar.sum_eq_zero_of_ne_one fun htriv_ch ↦ by
          have hch1 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) = (ZMod.stdAddChar (0 : ZMod p) : ℂ) := by
            rw [htriv_ch]; simp
          exact one_ne_zero (ZMod.injective_stdAddChar hch1)
      rw [hzero, norm_zero]
      positivity
    · have hk2 : 2 ≤ k := by omega
      have hsplit_u : ∑ z : ZMod p, (ZMod.stdAddChar (fbar.eval z) : ℂ) =
          1 + ∑ u : (ZMod p)ˣ, (ZMod.stdAddChar (fbar.eval (u : ZMod p)) : ℂ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
        have h0 : (ZMod.stdAddChar (fbar.eval (0 : ZMod p)) : ℂ) = 1 := by
          rw [← Polynomial.coeff_zero_eq_eval_zero, hfbar_c0]
          exact AddChar.map_zero_eq_one _
        rw [h0]
        congr 1
        symm
        refine Finset.sum_bij (fun (u : (ZMod p)ˣ) _ ↦ (u : ZMod p))
          (fun u _ ↦ Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Units.ext h)
          (fun z hz ↦ ⟨Units.mk0 z (Finset.mem_erase.mp hz).1, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      let glaur : AddMonoidAlgebra (ZMod p) ℤ :=
        ∑ n ∈ Finset.Icc 1 fbar.natDegree, AddMonoidAlgebra.single (n : ℤ) (fbar.coeff n)
      have hg_coeff : ∀ e : ℤ, glaur.coeff e =
          if ∃ n ∈ Finset.Icc 1 fbar.natDegree, (n : ℤ) = e then fbar.coeff e.toNat else 0 := by
        intro e
        dsimp [glaur]
        rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
        simp_rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hex : ∃ n ∈ Finset.Icc 1 fbar.natDegree, (n : ℤ) = e
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hex).elim]
          rcases hex with ⟨n, hn, rfl⟩
          rw [Finset.sum_eq_single n]
          · simp
          · intro m _ hmn
            have hne : (n : ℤ) ≠ (m : ℤ) := by omega
            simp [hne.symm]
          · intro hnot; exact (hnot hn).elim
        · rw [ite_eq_right_iff.mpr fun h ↦ (hex h).elim]
          refine Finset.sum_eq_zero fun n hn ↦ ?_
          have hne : (n : ℤ) ≠ e := fun heq ↦ hex ⟨n, hn, heq⟩
          simp [hne]
      have hg_eval : ∀ u : (ZMod p)ˣ,
          (glaur.coeff.sum fun e c ↦ c * ((u ^ e : (ZMod p)ˣ) : ZMod p)) =
            fbar.eval (u : ZMod p) := by
        intro u
        have hsum_fn : ∀ (s : Finset ℕ),
            ((∑ n ∈ s, AddMonoidAlgebra.single (n : ℤ) (fbar.coeff n)).coeff.sum
              fun e c ↦ c * ((u ^ e : (ZMod p)ˣ) : ZMod p)) =
              ∑ n ∈ s, fbar.coeff n * (u : ZMod p) ^ n := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert n s hn ih =>
            rw [Finset.sum_insert hn, Finset.sum_insert hn, AddMonoidAlgebra.coeff_add,
              Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _), ih,
              AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _), zpow_natCast,
              Units.val_pow_eq_pow_val]
        rw [hsum_fn]
        conv_rhs => rw [Polynomial.eval_eq_sum_range]
        rw [Finset.sum_range_succ', hfbar_c0, zero_mul, add_zero]
        have hIcc : Finset.Icc 1 fbar.natDegree = (Finset.range fbar.natDegree).map
            ⟨Nat.succ, Nat.succ_injective⟩ := by
          ext m
          simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
          constructor
          · intro hm; exact ⟨m - 1, by omega, by omega⟩
          · rintro ⟨a, ha, rfl⟩; omega
        rw [hIcc, Finset.sum_map]; rfl
      have hbw := ExponentialSum.norm_laurentExpSum_oneVar_prime_le (p := p) glaur 0 fbar.natDegree
        (Or.inr (by omega))
        (fun e he ↦ by
          rw [Finsupp.mem_support_iff, hg_coeff] at he
          by_cases hex : ∃ n ∈ Finset.Icc 1 fbar.natDegree, (n : ℤ) = e
          · rcases hex with ⟨n, _, rfl⟩; omega
          · rw [ite_eq_right_iff.mpr fun h ↦ (hex h).elim] at he; exact (he rfl).elim)
        (fun e he ↦ by
          rw [Finsupp.mem_support_iff, hg_coeff] at he
          by_cases hex : ∃ n ∈ Finset.Icc 1 fbar.natDegree, (n : ℤ) = e
          · rcases hex with ⟨n, hn, rfl⟩; exact_mod_cast (Finset.mem_Icc.mp hn).2
          · rw [ite_eq_right_iff.mpr fun h ↦ (hex h).elim] at he; exact (he rfl).elim)
        (fun h0 ↦ by omega)
        (fun _ ↦ by
          rw [Finsupp.mem_support_iff, hg_coeff]
          have hex : ∃ n ∈ Finset.Icc 1 fbar.natDegree, (n : ℤ) = (fbar.natDegree : ℤ) :=
            ⟨fbar.natDegree, Finset.mem_Icc.mpr ⟨hν_ge1, le_rfl⟩, rfl⟩
          rw [ite_eq_left_iff.mpr fun h ↦ (h hex).elim, Int.toNat_natCast]
          exact Polynomial.leadingCoeff_ne_zero.mpr hfbar_ne)
        (fun h0 ↦ by omega)
        (fun _ ↦ Nat.not_dvd_of_pos_of_lt (by omega) (lt_of_le_of_lt hfbar_deg_le hkp))
      simp_rw [hg_eval] at hbw
      rw [zero_add] at hbw
      rw [hsum_zmod, hsplit_u]
      have htri : ‖(1 : ℂ) + ∑ u : (ZMod p)ˣ, (ZMod.stdAddChar (fbar.eval (u : ZMod p)) : ℂ)‖ ≤
          1 + (k : ℝ) * Real.sqrt p := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one]
        have hdegR : (fbar.natDegree : ℝ) ≤ (k : ℝ) := by exact_mod_cast hfbar_deg_le
        have hbw' : ‖∑ u : (ZMod p)ˣ, (ZMod.stdAddChar (fbar.eval (u : ZMod p)) : ℂ)‖ ≤
            (k : ℝ) * Real.sqrt p :=
          hbw.trans (mul_le_mul_of_nonneg_right hdegR (Real.sqrt_nonneg p))
        linarith
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt p := by simpa using Real.sqrt_le_sqrt hp_ge1
      have hsqrt_eq : Real.sqrt p = (p : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow p
      have hexp_le : (p : ℝ) ^ ((1 : ℝ) / 2) ≤ (p : ℝ) ^ (1 - 1 / (k : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
        have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hk2R
        linarith
      calc ‖(1 : ℂ) + ∑ u : (ZMod p)ˣ, (ZMod.stdAddChar (fbar.eval (u : ZMod p)) : ℂ)‖
          ≤ 1 + (k : ℝ) * Real.sqrt p := htri
        _ ≤ ((k : ℝ) + 1) * Real.sqrt p := by nlinarith
        _ = ((k : ℝ) + 1) * (p : ℝ) ^ ((1 : ℝ) / 2) := by rw [hsqrt_eq]
        _ ≤ max ((k : ℝ) + 1) ((k : ℝ) ^ 3) * (p : ℝ) ^ (1 - 1 / (k : ℝ)) :=
            mul_le_mul (le_max_left _ _) hexp_le (by positivity) (by positivity)

private def finMulEquiv {a b : ℕ} (ha : 1 ≤ a) (_hb : 1 ≤ b) : Fin a × Fin b ≃ Fin (a * b) where
  toFun p := ⟨p.1.val + a * p.2.val, by
    have h1 : p.1.val + 1 ≤ a := p.1.isLt
    have hmul : a * (p.2.val + 1) ≤ a * b := Nat.mul_le_mul_left a p.2.isLt
    nlinarith⟩
  invFun x := (⟨x.val % a, Nat.mod_lt _ ha⟩, ⟨x.val / a, Nat.div_lt_of_lt_mul x.isLt⟩)
  left_inv p := by
    ext
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
    · simp [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt p.1.isLt]
  right_inv x := Fin.ext (Nat.mod_add_div x.val a)

private lemma sum_stdExp_linear_prime_pow_eq_zero {p B : ℕ} (hp : p.Prime) (hB : 1 ≤ B) {m : ℤ}
    (hm : ¬ ((p : ℤ) ∣ m)) :
    ∑ z : Fin (p ^ B), CircleMethod.stdExp (((m * (z.val : ℤ) : ℤ) : ℝ) / (p : ℝ)) = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 1 ≤ p := hp.one_le
  have hpow : p ^ B = p * p ^ (B - 1) := by
    conv_lhs => rw [show B = 1 + (B - 1) by omega, pow_add, pow_one]
  let e : Fin p × Fin (p ^ (B - 1)) ≃ Fin (p ^ B) :=
    (finMulEquiv hp_pos (Nat.one_le_pow _ _ hp_pos)).trans (finCongr hpow.symm)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun z₁ _ ↦ ?_
  have hterm : ∀ z₀ : Fin p,
      CircleMethod.stdExp (((m * ((e (z₀, z₁)).val : ℤ) : ℤ) : ℝ) / (p : ℝ)) =
        (ZMod.stdAddChar ((m : ZMod p) * (z₀.val : ZMod p)) : ℂ) := by
    intro z₀
    have heval : (e (z₀, z₁)).val = z₀.val + p * z₁.val := rfl
    rw [heval]
    have hdvd : (p : ℤ) ∣ m * ((z₀.val + p * z₁.val : ℕ) : ℤ) - m * (z₀.val : ℤ) := by
      rw [show m * ((z₀.val + p * z₁.val : ℕ) : ℤ) - m * (z₀.val : ℤ) =
          (p : ℤ) * (m * (z₁.val : ℤ)) by push_cast; ring]
      exact dvd_mul_right _ _
    rw [stdExp_int_div_eq_of_dvd hp_pos hdvd, CircleMethod.stdExp_div_eq_stdAddChar]
    push_cast; rfl
  simp_rw [hterm]
  have hm_ne : (m : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
  have hbij1 : Function.Bijective (fun z₀ : Fin p ↦ (z₀.val : ZMod p)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y hxy ↦ ?_, by simp⟩
    have h1 : x.val % p = y.val % p := by simpa [ZMod.natCast_eq_natCast_iff'] using hxy
    exact Fin.ext (by rwa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h1)
  rw [Fintype.sum_bijective (fun z₀ : Fin p ↦ (z₀.val : ZMod p)) hbij1
    (fun z₀ ↦ (ZMod.stdAddChar ((m : ZMod p) * (z₀.val : ZMod p)) : ℂ))
    (fun z ↦ (ZMod.stdAddChar ((m : ZMod p) * z) : ℂ)) (fun _ ↦ rfl)]
  rw [Fintype.sum_bijective (fun z : ZMod p ↦ (m : ZMod p) * z)
    (mulLeft_bijective₀ _ hm_ne) _ (fun w ↦ (ZMod.stdAddChar w : ℂ)) (fun _ ↦ rfl)]
  exact AddChar.sum_eq_zero_of_ne_one fun htriv_ch ↦ by
    have hch1 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) = (ZMod.stdAddChar (0 : ZMod p) : ℂ) := by
      rw [htriv_ch]; simp
    exact one_ne_zero (ZMod.injective_stdAddChar hch1)

/-- Reduction of `polyExpSum (p ^ l) f` for `l ≥ 2 * t + 2` to roots of the primitive derivative
`g` modulo `p`. -/
private lemma polyExpSum_eq_sum_roots_of_ge {p l : ℕ} (hp : p.Prime) {f : ℤ[X]}
    (hd_ne : f.derivative ≠ 0) (hl : 2 * pValPoly p f.derivative + 2 ≤ l) :
    polyExpSum (p ^ l) f =
      ∑ u ∈ (Finset.univ : Finset (Fin p)).filter
          (fun u ↦ (p : ℤ) ∣ (pPrimPart p f.derivative).eval (u.val : ℤ)),
        ∑ w : Fin (p ^ (l - 1)),
          CircleMethod.stdExp (((f.eval ((u.val : ℤ) + (p : ℤ) * (w.val : ℤ)) : ℤ) : ℝ) /
            ((p ^ l : ℕ) : ℝ)) := by
  classical
  set t := pValPoly p f.derivative
  set g := pPrimPart p f.derivative
  obtain ⟨hderiv_eq, _, _, _⟩ := pPrimPart_spec hp hd_ne
  have hp1 : 1 ≤ p := hp.one_le
  have hpl1 : 1 ≤ p ^ l := Nat.one_le_pow l p hp1
  let P_pred : ℤ → Prop := fun x ↦ (p : ℤ) ∣ g.eval x
  rw [polyExpSum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin (p ^ l) ↦
    P_pred (x.val : ℤ))]
  have hvanish : ∑ x ∈ Finset.univ.filter (fun x : Fin (p ^ l) ↦ ¬ P_pred (x.val : ℤ)),
      CircleMethod.stdExp (((f.eval (x.val : ℤ) : ℤ) : ℝ) / ((p ^ l : ℕ) : ℝ)) = 0 := by
    let A : ℕ := l - t - 1
    let B : ℕ := t + 1
    have hA1 : 1 ≤ A := by omega
    have hB1 : 1 ≤ B := by omega
    have hAB : A + B = l := by omega
    have hpowAB : p ^ A * p ^ B = p ^ l := by rw [← pow_add, hAB]
    let eAB : Fin (p ^ A) × Fin (p ^ B) ≃ Fin (p ^ l) :=
      (finMulEquiv (Nat.one_le_pow A p hp1) (Nat.one_le_pow B p hp1)).trans (finCongr hpowAB)
    have hpA_split : (p : ℤ) ^ A = (p : ℤ) * (p : ℤ) ^ (A - 1) := by
      conv_lhs => rw [show A = 1 + (A - 1) by omega, pow_add, pow_one]
    have hpred_eq : ∀ y : Fin (p ^ A), ∀ z : Fin (p ^ B),
        P_pred ((eAB (y, z)).val : ℤ) ↔ P_pred (y.val : ℤ) := by
      intro y z
      have hval : (eAB (y, z)).val = y.val + p ^ A * z.val := rfl
      have hdvd_p : (p : ℤ) ∣ ((eAB (y, z)).val : ℤ) - (y.val : ℤ) := by
        rw [hval]
        have hrew : ((y.val + p ^ A * z.val : ℕ) : ℤ) - (y.val : ℤ) =
            (p : ℤ) * ((p : ℤ) ^ (A - 1) * (z.val : ℤ)) := by
          push_cast; rw [hpA_split]; ring
        rw [hrew]
        exact dvd_mul_right _ _
      exact dvd_iff_of_dvd_sub (eval_sub_dvd_of_dvd hdvd_p g)
    rw [Finset.sum_filter, ← Equiv.sum_comp eAB, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp_rw [hpred_eq y]
    by_cases hy : P_pred (y.val : ℤ)
    · simp [hy]
    · simp only [hy, not_false_eq_true, ↓reduceIte]
      have htaylor : ∀ z : Fin (p ^ B),
          CircleMethod.stdExp (((f.eval ((eAB (y, z)).val : ℤ) : ℤ) : ℝ) / ((p ^ l : ℕ) : ℝ)) =
            CircleMethod.stdExp (((f.eval (y.val : ℤ) : ℤ) : ℝ) / ((p ^ l : ℕ) : ℝ)) *
              CircleMethod.stdExp (((g.eval (y.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / (p : ℝ)) := by
        intro z
        have hval : ((eAB (y, z)).val : ℤ) = (y.val : ℤ) + (p : ℤ) ^ A * (z.val : ℤ) := by
          change ((y.val + p ^ A * z.val : ℕ) : ℤ) = _; push_cast; rfl
        rw [hval]
        have hdvd_l : ((p ^ l : ℕ) : ℤ) ∣
            f.eval ((y.val : ℤ) + (p : ℤ) ^ A * (z.val : ℤ)) -
              (f.eval (y.val : ℤ) + (p : ℤ) ^ (l - 1) * g.eval (y.val : ℤ) * (z.val : ℤ)) := by
          have heval_comp : f.eval ((y.val : ℤ) + (p : ℤ) ^ A * (z.val : ℤ)) =
              (f.comp (C (y.val : ℤ) + C ((p : ℤ) ^ A) * X)).eval (z.val : ℤ) := by
            simp [Polynomial.eval_comp]
          rw [heval_comp]
          let Q := f.comp (C (y.val : ℤ) + C ((p : ℤ) ^ A) * X)
          have hQ0 : Q.coeff 0 = f.eval (y.val : ℤ) := by
            dsimp [Q]; rw [coeff_comp_C_add_C_mul_X, pow_zero, one_mul, taylor_coeff_zero]
          have hQ1 : Q.coeff 1 = (p : ℤ) ^ (l - 1) * g.eval (y.val : ℤ) := by
            dsimp [Q]
            rw [coeff_comp_C_add_C_mul_X, pow_one, taylor_coeff_one, hderiv_eq,
              Polynomial.eval_mul, Polynomial.eval_C, ← mul_assoc, ← pow_add,
              show A + t = l - 1 by omega]
          have hQ_sum : Q.eval (z.val : ℤ) =
              ∑ r ∈ Finset.range (Q.natDegree + 2), Q.coeff r * (z.val : ℤ) ^ r :=
            Polynomial.eval_eq_sum_range' (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 1)) (z.val : ℤ)
          rw [hQ_sum, Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, mul_one, pow_one,
            hQ0, hQ1]
          have hcancel : (∑ k ∈ Finset.range Q.natDegree,
                Q.coeff (k + 1 + 1) * (z.val : ℤ) ^ (k + 1 + 1)) +
              (p : ℤ) ^ (l - 1) * g.eval (y.val : ℤ) * (z.val : ℤ) + f.eval (y.val : ℤ) -
              (f.eval (y.val : ℤ) + (p : ℤ) ^ (l - 1) * g.eval (y.val : ℤ) * (z.val : ℤ)) =
              ∑ k ∈ Finset.range Q.natDegree,
                Q.coeff (k + 1 + 1) * (z.val : ℤ) ^ (k + 1 + 1) := by ring
          rw [hcancel, Nat.cast_pow]
          refine Finset.dvd_sum fun m _ ↦ ?_
          dsimp [Q]
          rw [coeff_comp_C_add_C_mul_X, ← pow_mul]
          have h2A : l ≤ A * (m + 1 + 1) := by
            have hl2A : l ≤ 2 * A := by dsimp [A]; omega
            exact hl2A.trans (by rw [mul_comm 2 A]; exact Nat.mul_le_mul_left A (by omega))
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) h2A) _) _
        rw [stdExp_int_div_eq_of_dvd hpl1 hdvd_l]
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hfrac : ((f.eval (y.val : ℤ) +
              (p : ℤ) ^ (l - 1) * g.eval (y.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) /
              ((p ^ l : ℕ) : ℝ) =
            ((f.eval (y.val : ℤ) : ℤ) : ℝ) / ((p ^ l : ℕ) : ℝ) +
              ((g.eval (y.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
          have hpowR : ((p ^ l : ℕ) : ℝ) = (p : ℝ) ^ (l - 1) * (p : ℝ) := by
            rw [Nat.cast_pow]
            conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_add, pow_one]
          rw [hpowR]
          push_cast
          have hp_pow_ne : (p : ℝ) ^ (l - 1) ≠ 0 := pow_ne_zero _ hp_ne
          field_simp [hp_ne, hp_pow_ne]
        rw [hfrac, CircleMethod.stdExp_add]
      simp_rw [htaylor]
      rw [← Finset.mul_sum, sum_stdExp_linear_prime_pow_eq_zero hp hB1 hy, mul_zero]
  rw [hvanish, add_zero]
  have hpow1 : p * p ^ (l - 1) = p ^ l := by
    conv_rhs => rw [show l = 1 + (l - 1) by omega, pow_add, pow_one]
  let e1 : Fin p × Fin (p ^ (l - 1)) ≃ Fin (p ^ l) :=
    (finMulEquiv hp1 (Nat.one_le_pow (l - 1) p hp1)).trans (finCongr hpow1)
  have hpred1 : ∀ u : Fin p, ∀ w : Fin (p ^ (l - 1)),
      P_pred ((e1 (u, w)).val : ℤ) ↔ P_pred (u.val : ℤ) := by
    intro u w
    have hdvd_p : (p : ℤ) ∣ ((e1 (u, w)).val : ℤ) - (u.val : ℤ) := by
      change (p : ℤ) ∣ ((u.val + p * w.val : ℕ) : ℤ) - (u.val : ℤ)
      rw [show ((u.val + p * w.val : ℕ) : ℤ) - (u.val : ℤ) = (p : ℤ) * (w.val : ℤ) by
        push_cast; ring]
      exact dvd_mul_right _ _
    exact dvd_iff_of_dvd_sub (eval_sub_dvd_of_dvd hdvd_p g)
  rw [Finset.sum_filter, ← Equiv.sum_comp e1, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp_rw [hpred1 u]
  by_cases hu : P_pred (u.val : ℤ)
  · simp only [hu, ↓reduceIte]
    have hu' : (p : ℤ) ∣ g.eval (u.val : ℤ) := hu
    rw [ite_eq_left_iff.mpr fun h ↦ (h hu').elim]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hval : ((e1 (u, w)).val : ℤ) = (u.val : ℤ) + (p : ℤ) * (w.val : ℤ) := by
      change ((u.val + p * w.val : ℕ) : ℤ) = _; push_cast; rfl
    rw [hval]
  · simp only [hu, ↓reduceIte, Finset.sum_const_zero]
    have hu' : ¬ ((p : ℤ) ∣ g.eval (u.val : ℤ)) := hu
    rw [ite_eq_right_iff.mpr fun h ↦ (hu' h).elim]

/-- Properties of the shifted polynomial `f_u = pPrimPart p (f(u + p X) - f(u))` at a root `u` of
`g` modulo `p`. -/
private lemma shift_poly_spec {k p : ℕ} (hp : p.Prime) {f : ℤ[X]} (hf : IsPrimPolyUpTo k p f)
    (u : ℤ) (hu : (p : ℤ) ∣ (pPrimPart p f.derivative).eval u) :
    let h_u := f.comp (C u + C (p : ℤ) * X) - C (f.eval u)
    let σ_u := pValPoly p h_u
    let f_u := pPrimPart p h_u
    let gbar := (pPrimPart p f.derivative).map (Int.castRingHom (ZMod p))
    2 ≤ σ_u ∧ σ_u ≤ k ∧ IsPrimPolyUpTo k p f_u ∧
      h_u = C ((p : ℤ) ^ σ_u) * f_u ∧
      1 ≤ gbar.rootMultiplicity (u : ZMod p) ∧
      derivDegMod p f_u ≤ gbar.rootMultiplicity (u : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro h_u σ_u f_u gbar
  have hd_ne := deriv_ne_zero_of_isPrimPolyUpTo hp hf
  set t := pValPoly p f.derivative
  set g := pPrimPart p f.derivative
  obtain ⟨hderiv_eq, hg_prim, _, _⟩ := pPrimPart_spec hp hd_ne
  have hex_j1 : ∃ j₁ ∈ Finset.Icc 1 k, ¬ ((p : ℤ) ∣ (f.taylor u).coeff j₁) := by
    by_contra! hall
    rcases hf.2.2 with ⟨j₀, hj₀_mem, hj₀_ndvd⟩
    let fbar := f.map (Int.castRingHom (ZMod p))
    have hfbar_j0 : fbar.coeff j₀ ≠ 0 := by
      rw [Polynomial.coeff_map, Int.coe_castRingHom]
      exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hj₀_ndvd
    have htaylor_deg : (f.taylor u).natDegree ≤ k := by
      rw [taylor_apply, show X + C u = C u + C 1 * X by simp [add_comm]]
      exact (natDegree_comp_linear_le f u 1).trans hf.1
    have htbar_const : fbar.taylor (u : ZMod p) = C ((fbar.taylor (u : ZMod p)).coeff 0) := by
      ext r
      rcases r with _ | r
      · simp
      · rw [Polynomial.coeff_C_succ]
        have hmap_t : fbar.taylor (u : ZMod p) = (f.taylor u).map (Int.castRingHom (ZMod p)) := by
          dsimp [fbar]; rw [map_taylor]; rfl
        rw [hmap_t, Polynomial.coeff_map]
        rcases le_or_gt (r + 1) k with hrk | hgt
        · rw [Int.coe_castRingHom]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
            (hall (r + 1) (Finset.mem_Icc.mpr ⟨by omega, hrk⟩))
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt htaylor_deg hgt), map_zero]
    have hfbar_eq := Polynomial.sum_taylor_eq fbar (u : ZMod p)
    rw [htbar_const, Polynomial.sum_C_index (by simp)] at hfbar_eq
    simp only [pow_zero, mul_one] at hfbar_eq
    have hj0_pos : 1 ≤ j₀ := (Finset.mem_Icc.mp hj₀_mem).1
    rw [← hfbar_eq, Polynomial.coeff_C_of_ne_zero (by omega)] at hfbar_j0
    exact hfbar_j0 rfl
  rcases hex_j1 with ⟨j₁, hj₁_mem, hj₁_ndvd⟩
  obtain ⟨hj₁1, hj₁k⟩ := Finset.mem_Icc.mp hj₁_mem
  have hhu_c0 : h_u.coeff 0 = 0 := by
    dsimp [h_u]
    rw [coeff_comp_C_add_C_mul_X, pow_zero, one_mul, taylor_coeff_zero, coeff_C_zero,
      sub_self]
  have hhu_coeff_pos : ∀ r : ℕ, 1 ≤ r → h_u.coeff r = (p : ℤ) ^ r * (f.taylor u).coeff r := by
    intro r hr
    dsimp [h_u]
    rw [coeff_comp_C_add_C_mul_X, Polynomial.coeff_C_of_ne_zero (by omega), sub_zero]
  have hhu_ne : h_u ≠ 0 := by
    intro h0
    have hc := congr_arg (fun q : ℤ[X] ↦ q.coeff j₁) h0
    rw [coeff_zero, hhu_coeff_pos j₁ hj₁1] at hc
    have hp_ne : (p : ℤ) ^ j₁ ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
    have ht_ne : (f.taylor u).coeff j₁ ≠ 0 := fun hz ↦ hj₁_ndvd (by simp [hz])
    exact mul_ne_zero hp_ne ht_ne hc
  obtain ⟨hhu_eq, hfu_prim, hfu_deg, hσ_iff⟩ := pPrimPart_spec hp hhu_ne
  have hσ_ge2 : 2 ≤ σ_u := by
    refine (hσ_iff 2).mpr fun r ↦ ?_
    rcases r with _ | _ | r
    · simp [hhu_c0]
    · rw [hhu_coeff_pos 1 le_rfl, pow_one, taylor_coeff_one, hderiv_eq, Polynomial.eval_mul,
        Polynomial.eval_C]
      rcases hu with ⟨q, hq⟩
      rw [hq, show (p : ℤ) * ((p : ℤ) ^ t * ((p : ℤ) * q)) =
          (p : ℤ) ^ 2 * ((p : ℤ) ^ t * q) by ring]
      exact dvd_mul_right _ _
    · rw [hhu_coeff_pos (r + 2) (by omega)]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega)) _
  have hσ_lek : σ_u ≤ k := by
    have hnot : ¬ (j₁ + 1 ≤ σ_u) := by
      intro hle
      have hdvd := (hσ_iff (j₁ + 1)).mp hle j₁
      rw [hhu_coeff_pos j₁ hj₁1, pow_succ] at hdvd
      exact hj₁_ndvd ((mul_dvd_mul_iff_left
        (pow_ne_zero j₁ (Int.natCast_ne_zero.mpr hp.ne_zero))).mp hdvd)
    omega
  have hhu_deg_le : h_u.natDegree ≤ k := by
    dsimp [h_u]
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((natDegree_comp_linear_le f u (p : ℤ)).trans hf.1) (by simp))
  have hfu_c0 : f_u.coeff 0 = 0 := by
    have h := congr_arg (fun q : ℤ[X] ↦ q.coeff 0) hhu_eq
    rw [hhu_c0, coeff_C_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))
  have hfu_deg_le : f_u.natDegree ≤ k := hfu_deg.le.trans hhu_deg_le
  have hfu_prim_up : IsPrimPolyUpTo k p f_u := by
    refine ⟨hfu_deg_le, hfu_c0, ?_⟩
    obtain ⟨j, hj_ndvd⟩ := (Polynomial.isPrimitiveModPrime_iff_exists_not_dvd_coeff f_u p).mp
      hfu_prim
    have hj_ne0 : j ≠ 0 := fun h0 ↦ hj_ndvd (by simp [h0, hfu_c0])
    have hj_lek : j ≤ k := by
      by_contra hgt
      exact hj_ndvd (by simp [Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt hfu_deg_le (not_le.mp hgt))])
    exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj_lek⟩, hj_ndvd⟩
  have hgbar_ne : gbar ≠ 0 := (Polynomial.isPrimitiveModPrime_def g p).mp hg_prim
  have hroot_g : gbar.IsRoot (u : ZMod p) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hu
  have hm_pos : 1 ≤ gbar.rootMultiplicity (u : ZMod p) :=
    Nat.one_le_iff_ne_zero.mpr ((Polynomial.rootMultiplicity_pos hgbar_ne).mpr hroot_g).ne'
  obtain ⟨lg, gtilde, _, hlg_le, hgtilde_prim, hgtilde_deg, hg_comp⟩ :=
    Polynomial.exists_taylorShift_content_decomp (p := p) (r₀ := u) hg_prim hm_pos
  have hfud_ne := deriv_ne_zero_of_isPrimPolyUpTo hp hfu_prim_up
  obtain ⟨hfud_eq, hgu_prim, _, _⟩ := pPrimPart_spec hp hfud_ne
  have hchain : C ((p : ℤ) ^ (t + 1 + lg)) * gtilde =
      C ((p : ℤ) ^ (σ_u + pValPoly p f_u.derivative)) * pPrimPart p f_u.derivative := by
    have hd1 : h_u.derivative = C (p : ℤ) * f.derivative.comp (C u + C (p : ℤ) * X) := by
      dsimp [h_u]
      rw [derivative_sub, derivative_C, sub_zero, derivative_comp, derivative_add, derivative_C,
        zero_add, derivative_C_mul, derivative_X, mul_one, mul_comm]
    have hd2 : h_u.derivative =
        C ((p : ℤ) ^ (σ_u + pValPoly p f_u.derivative)) * pPrimPart p f_u.derivative := by
      conv_lhs => rw [hhu_eq, derivative_C_mul, hfud_eq]
      rw [← mul_assoc, ← C_mul, ← pow_add]
    rw [hderiv_eq, mul_comp, C_comp, hg_comp, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul] at hd1
    have hexp : (p : ℤ) * (p : ℤ) ^ t * (p : ℤ) ^ lg = (p : ℤ) ^ (t + 1 + lg) := by
      rw [pow_add, pow_add, pow_one]; ring
    rw [hexp] at hd1
    exact hd1.symm.trans hd2
  have hgu_eq : pPrimPart p f_u.derivative = gtilde :=
    eq_of_C_prime_pow_mul_eq hp hgu_prim hgtilde_prim hchain.symm
  have hdeg_drop : derivDegMod p f_u ≤ gbar.rootMultiplicity (u : ZMod p) := by
    dsimp [derivDegMod]
    rw [hgu_eq]
    exact hgtilde_deg.trans hlg_le
  exact ⟨hσ_ge2, hσ_lek, hfu_prim_up, hhu_eq, hm_pos, hdeg_drop⟩

/-- Periodicity collapse for `∑ w : Fin (p ^ (l - 1)), e(p ^ σ * f_u(w) / p ^ l)` when `σ < l`. -/
private lemma sum_shift_eq_pow_mul_polyExpSum {p l σ : ℕ} (hp : p.Prime) (hσ2 : 2 ≤ σ)
    (hσl : σ < l) (f_u : ℤ[X]) :
    (∑ w : Fin (p ^ (l - 1)),
        CircleMethod.stdExp
          ((((p : ℤ) ^ σ * f_u.eval (w.val : ℤ) : ℤ) : ℝ) / ((p ^ l : ℕ) : ℝ))) =
      ((p ^ (σ - 1) : ℕ) : ℂ) * polyExpSum (p ^ (l - σ)) f_u := by
  have hp1 : 1 ≤ p := hp.one_le
  let l' : ℕ := l - σ
  have hpow : p ^ l' * p ^ (σ - 1) = p ^ (l - 1) := by
    rw [← pow_add, show l' + (σ - 1) = l - 1 by omega]
  let e : Fin (p ^ l') × Fin (p ^ (σ - 1)) ≃ Fin (p ^ (l - 1)) :=
    (finMulEquiv (Nat.one_le_pow l' p hp1) (Nat.one_le_pow (σ - 1) p hp1)).trans (finCongr hpow)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  have hterm : ∀ w₁ : Fin (p ^ (σ - 1)), ∀ w₀ : Fin (p ^ l'),
      CircleMethod.stdExp
          ((((p : ℤ) ^ σ * f_u.eval ((e (w₀, w₁)).val : ℤ) : ℤ) : ℝ) / ((p ^ l : ℕ) : ℝ)) =
        CircleMethod.stdExp (((f_u.eval (w₀.val : ℤ) : ℤ) : ℝ) / ((p ^ l' : ℕ) : ℝ)) := by
    intro w₁ w₀
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hfrac : ∀ m : ℤ,
        (((p : ℤ) ^ σ * m : ℤ) : ℝ) / ((p ^ l : ℕ) : ℝ) =
          (m : ℝ) / ((p ^ l' : ℕ) : ℝ) := fun m ↦ by
      have hpl : ((p ^ l : ℕ) : ℝ) = (p : ℝ) ^ σ * ((p ^ l' : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_pow, ← pow_add, show σ + l' = l by omega]
      rw [hpl]; push_cast
      have hpσ_ne : (p : ℝ) ^ σ ≠ 0 := pow_ne_zero σ hp_ne
      exact mul_div_mul_left _ _ hpσ_ne
    rw [hfrac]
    refine stdExp_int_div_eq_of_dvd (Nat.one_le_pow l' p hp1) ?_
    refine eval_sub_dvd_of_dvd ?_ f_u
    change ((p ^ l' : ℕ) : ℤ) ∣ ((w₀.val + p ^ l' * w₁.val : ℕ) : ℤ) - (w₀.val : ℤ)
    rw [show ((w₀.val + p ^ l' * w₁.val : ℕ) : ℤ) - (w₀.val : ℤ) =
        ((p ^ l' : ℕ) : ℤ) * (w₁.val : ℤ) by push_cast; ring]
    exact dvd_mul_right _ _
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, polyExpSum]

/-- Full inductive Stečkin--Hua bound for `polyExpSum (p ^ l) f`. -/
private lemma norm_polyExpSum_prime_pow_le_ind {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    ∀ (l : ℕ), 1 ≤ l → ∀ (f : ℤ[X]), IsPrimPolyUpTo k p f →
      ‖polyExpSum (p ^ l) f‖ ≤
        max 1 (derivDegMod p f : ℝ) * max ((k : ℝ) + 1) ((k : ℝ) ^ 3) *
          ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
  classical
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro hl f hf
    set Bk : ℝ := max ((k : ℝ) + 1) ((k : ℝ) ^ 3)
    have hBk_pos : 0 < Bk := by dsimp [Bk]; positivity
    have hBk_ge1 : (1 : ℝ) ≤ Bk :=
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ (k : ℝ) + 1).trans (le_max_left _ _)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hexp_nonneg : 0 ≤ 1 - 1 / (k : ℝ) :=
      sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hk) hk_pos.le)
    rcases eq_or_lt_of_le hl with rfl | hl2
    · simpa [Bk] using norm_polyExpSum_prime_le hk hp hf
    set t := pValPoly p f.derivative
    rcases lt_or_ge l (2 * t + 2) with hmid | hbig
    · have ht1 : 1 ≤ t := by omega
      have hpt_le : p ^ t ≤ k := pow_pValPoly_deriv_le hp hf
      have hp_lek : p ≤ k := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ t := Nat.pow_le_pow_right hp.pos ht1
          _ ≤ k := hpt_le
      have hpl_le : p ^ l ≤ k ^ 3 := by
        calc p ^ l
            ≤ p ^ (2 * t + 1) := Nat.pow_le_pow_right hp.pos (by omega)
          _ = (p ^ t) ^ 2 * p := by rw [pow_add, pow_one, pow_mul']
          _ ≤ k ^ 2 * k := Nat.mul_le_mul (Nat.pow_le_pow_left hpt_le 2) hp_lek
          _ = k ^ 3 := by ring
      have htriv : ‖polyExpSum (p ^ l) f‖ ≤ (p ^ l : ℕ) := by
        rw [polyExpSum]
        exact (norm_sum_le _ _).trans (by simp [CircleMethod.norm_stdExp])
      have hpl_ge1 : (1 : ℝ) ≤ ((p ^ l : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow l p hp.one_le
      have hrpow_ge1 : (1 : ℝ) ≤ ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
        simpa using Real.rpow_le_rpow zero_le_one hpl_ge1 hexp_nonneg
      have hmax1 : (1 : ℝ) ≤ max 1 (derivDegMod p f : ℝ) := le_max_left _ _
      calc ‖polyExpSum (p ^ l) f‖
          ≤ ((p ^ l : ℕ) : ℝ) := htriv
        _ ≤ (k : ℝ) ^ 3 := by exact_mod_cast hpl_le
        _ ≤ Bk := le_max_right _ _
        _ ≤ max 1 (derivDegMod p f : ℝ) * Bk * ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
            have h1 : Bk ≤ max 1 (derivDegMod p f : ℝ) * Bk :=
              le_mul_of_one_le_left hBk_pos.le hmax1
            exact h1.trans (le_mul_of_one_le_right (by positivity) hrpow_ge1)
    · have : Fact p.Prime := ⟨hp⟩
      have hd_ne := deriv_ne_zero_of_isPrimPolyUpTo hp hf
      set g := pPrimPart p f.derivative
      let gbar := g.map (Int.castRingHom (ZMod p))
      rw [polyExpSum_eq_sum_roots_of_ge hp hd_ne hbig]
      let R : Finset (Fin p) := (Finset.univ : Finset (Fin p)).filter
        (fun u ↦ (p : ℤ) ∣ g.eval (u.val : ℤ))
      have hbranch : ∀ u ∈ R,
          ‖∑ w : Fin (p ^ (l - 1)),
              CircleMethod.stdExp (((f.eval ((u.val : ℤ) + (p : ℤ) * (w.val : ℤ)) : ℤ) : ℝ) /
                ((p ^ l : ℕ) : ℝ))‖ ≤
            (gbar.rootMultiplicity (u.val : ZMod p) : ℝ) * Bk *
              ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
        intro u hu
        have hu_dvd : (p : ℤ) ∣ g.eval (u.val : ℤ) := (Finset.mem_filter.mp hu).2
        obtain ⟨hσ2, hσk, hfu_prim, hhu_eq, hm_pos, hdeg_drop⟩ :=
          shift_poly_spec hp hf (u.val : ℤ) hu_dvd
        let h_u := f.comp (C (u.val : ℤ) + C (p : ℤ) * X) - C (f.eval (u.val : ℤ))
        set σ_u := pValPoly p h_u
        set f_u := pPrimPart p h_u
        set m_u := gbar.rootMultiplicity (u.val : ZMod p)
        have hrew_sum : (∑ w : Fin (p ^ (l - 1)),
              CircleMethod.stdExp (((f.eval ((u.val : ℤ) + (p : ℤ) * (w.val : ℤ)) : ℤ) : ℝ) /
                ((p ^ l : ℕ) : ℝ))) =
            CircleMethod.stdExp (((f.eval (u.val : ℤ) : ℤ) : ℝ) / ((p ^ l : ℕ) : ℝ)) *
              ∑ w : Fin (p ^ (l - 1)),
                CircleMethod.stdExp ((((p : ℤ) ^ σ_u * f_u.eval (w.val : ℤ) : ℤ) : ℝ) /
                  ((p ^ l : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          have hev : f.eval ((u.val : ℤ) + (p : ℤ) * (w.val : ℤ)) =
              f.eval (u.val : ℤ) + (p : ℤ) ^ σ_u * f_u.eval (w.val : ℤ) := by
            have hc := congr_arg (fun q : ℤ[X] ↦ q.eval (w.val : ℤ)) hhu_eq
            change (f.comp (C (u.val : ℤ) + C (p : ℤ) * X) - C (f.eval (u.val : ℤ))).eval
                (w.val : ℤ) =
              (C ((p : ℤ) ^ σ_u) * f_u).eval (w.val : ℤ) at hc
            simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hc
            linarith
          rw [hev, Int.cast_add, add_div, CircleMethod.stdExp_add]
        rw [hrew_sum, norm_mul, CircleMethod.norm_stdExp, one_mul]
        rcases le_or_gt l σ_u with hlσ | hσl
        · have htriv : ‖∑ w : Fin (p ^ (l - 1)),
                CircleMethod.stdExp ((((p : ℤ) ^ σ_u * f_u.eval (w.val : ℤ) : ℤ) : ℝ) /
                  ((p ^ l : ℕ) : ℝ))‖ ≤ ((p ^ (l - 1) : ℕ) : ℝ) :=
            (norm_sum_le _ _).trans (by simp [CircleMethod.norm_stdExp])
          have hpow_le : ((p ^ (l - 1) : ℕ) : ℝ) ≤ ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
            rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) (l - 1),
              ← Real.rpow_natCast (p : ℝ) l, ← Real.rpow_mul (by positivity)]
            refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
            have hlk : (l : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlσ.trans hσk
            have hdiv : (l : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hlk hk_pos.le
            rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
            linarith [show (l : ℝ) * (1 - 1 / (k : ℝ)) = (l : ℝ) - (l : ℝ) / (k : ℝ) by ring]
          have hm1 : (1 : ℝ) ≤ (m_u : ℝ) * Bk := by
            have hmR : (1 : ℝ) ≤ (m_u : ℝ) := by exact_mod_cast hm_pos
            nlinarith
          exact htriv.trans (hpow_le.trans (le_mul_of_one_le_left (by positivity) hm1))
        · rw [sum_shift_eq_pow_mul_polyExpSum hp hσ2 hσl f_u, norm_mul, Complex.norm_natCast]
          have hih := ih (l - σ_u) (by omega) (by omega) f_u hfu_prim
          have hmax_mu : max 1 (derivDegMod p f_u : ℝ) ≤ (m_u : ℝ) :=
            max_le (by exact_mod_cast hm_pos) (by exact_mod_cast hdeg_drop)
          have hpow_combine : ((p ^ (σ_u - 1) : ℕ) : ℝ) *
                ((p ^ (l - σ_u) : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) ≤
              ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
            rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
              ← Real.rpow_natCast (p : ℝ) (σ_u - 1),
              ← Real.rpow_natCast (p : ℝ) (l - σ_u),
              ← Real.rpow_natCast (p : ℝ) l,
              ← Real.rpow_mul (by positivity),
              ← Real.rpow_mul (by positivity),
              ← Real.rpow_add (Nat.cast_pos.mpr hp.pos)]
            refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
            have hσkR : (σ_u : ℝ) ≤ (k : ℝ) := by exact_mod_cast hσk
            have hdiv : (σ_u : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hσkR hk_pos.le
            rw [Nat.cast_sub (by omega : 1 ≤ σ_u), Nat.cast_sub hσl.le, Nat.cast_one]
            linarith [show ((l : ℝ) - (σ_u : ℝ)) * (1 - 1 / (k : ℝ)) =
                (l : ℝ) * (1 - 1 / (k : ℝ)) - (σ_u : ℝ) + (σ_u : ℝ) / (k : ℝ) by ring]
          calc ((p ^ (σ_u - 1) : ℕ) : ℝ) * ‖polyExpSum (p ^ (l - σ_u)) f_u‖
              ≤ ((p ^ (σ_u - 1) : ℕ) : ℝ) *
                  (max 1 (derivDegMod p f_u : ℝ) * Bk *
                    ((p ^ (l - σ_u) : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ))) :=
                mul_le_mul_of_nonneg_left hih (by positivity)
            _ ≤ ((p ^ (σ_u - 1) : ℕ) : ℝ) *
                  ((m_u : ℝ) * Bk * ((p ^ (l - σ_u) : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ))) := by
                gcongr
            _ = (m_u : ℝ) * Bk *
                  (((p ^ (σ_u - 1) : ℕ) : ℝ) *
                    ((p ^ (l - σ_u) : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ))) := by ring
            _ ≤ (m_u : ℝ) * Bk * ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) :=
                mul_le_mul_of_nonneg_left hpow_combine (by positivity)
      have hsum_mult : ∑ u ∈ R, gbar.rootMultiplicity (u.val : ZMod p) ≤ derivDegMod p f := by
        have himg : ∑ u ∈ R, gbar.rootMultiplicity (u.val : ZMod p) =
            ∑ r ∈ R.image (fun u : Fin p ↦ (u.val : ZMod p)), gbar.rootMultiplicity r := by
          refine Finset.sum_bij (fun u _ ↦ (u.val : ZMod p))
            (fun u hu ↦ Finset.mem_image_of_mem _ hu) ?_ ?_ (fun _ _ ↦ rfl)
          · intro x _ y _ hxy
            have h1 : x.val % p = y.val % p := by
              simpa [ZMod.natCast_eq_natCast_iff'] using hxy
            exact Fin.ext (by rwa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h1)
          · intro r hr
            rcases Finset.mem_image.mp hr with ⟨u, hu, rfl⟩
            exact ⟨u, hu, rfl⟩
        rw [himg]
        exact Polynomial.sum_rootMultiplicity_le_natDegree gbar _
      have hsum_R : (∑ u ∈ R, (gbar.rootMultiplicity (u.val : ZMod p) : ℝ)) ≤
          max 1 (derivDegMod p f : ℝ) :=
        (by exact_mod_cast hsum_mult :
          (∑ u ∈ R, (gbar.rootMultiplicity (u.val : ZMod p) : ℝ)) ≤
            (derivDegMod p f : ℝ)).trans (le_max_right _ _)
      calc ‖∑ u ∈ R, ∑ w : Fin (p ^ (l - 1)),
              CircleMethod.stdExp (((f.eval ((u.val : ℤ) + (p : ℤ) * (w.val : ℤ)) : ℤ) : ℝ) /
                ((p ^ l : ℕ) : ℝ))‖
          ≤ ∑ u ∈ R, ‖∑ w : Fin (p ^ (l - 1)),
              CircleMethod.stdExp (((f.eval ((u.val : ℤ) + (p : ℤ) * (w.val : ℤ)) : ℤ) : ℝ) /
                ((p ^ l : ℕ) : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ u ∈ R, (gbar.rootMultiplicity (u.val : ZMod p) : ℝ) * Bk *
              ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := Finset.sum_le_sum hbranch
        _ = (∑ u ∈ R, (gbar.rootMultiplicity (u.val : ZMod p) : ℝ)) *
              (Bk * ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ))) := by
            simp_rw [mul_assoc]; rw [← Finset.sum_mul]
        _ ≤ max 1 (derivDegMod p f : ℝ) * (Bk * ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ))) :=
            mul_le_mul_of_nonneg_right hsum_R (by positivity)
        _ = max 1 (derivDegMod p f : ℝ) * Bk * ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by ring

/-- **Stečkin--Hua prime-power bound**: for every degree `k ≥ 1`, prime `p`, exponent `l ≥ 1`,
and coefficient tuple `a : Fin k → ℤ` not divisible modulo `p`,
`‖completePolySum k (p ^ l) a‖ ≤ (k * max (k + 1) (k ^ 3)) * (p ^ l) ^ (1 - 1 / k)`. -/
theorem norm_completePolySum_prime_pow_le {k p l : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hl : 1 ≤ l)
    {a : Fin k → ℤ} (ha : ∃ j : Fin k, ¬ ((p : ℤ) ∣ a j)) :
    ‖completePolySum k (p ^ l) a‖ ≤
      ((k : ℝ) * max ((k : ℝ) + 1) ((k : ℝ) ^ 3)) *
        ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
  have hprim : IsPrimPolyUpTo k p (coeffIntPoly a) := by
    refine ⟨?_, ?_, ?_⟩
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le k, fun j _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans
        (by rw [Polynomial.natDegree_X_pow]; omega)⟩
    · simp [coeffIntPoly, coeff_X_pow]
    · rcases ha with ⟨j, hj⟩
      refine ⟨j.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hcoeff : (coeffIntPoly a).coeff (j.val + 1) = a j := by
        simp only [coeffIntPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hij (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      rwa [hcoeff]
  rw [completePolySum_eq_polyExpSum]
  have hind := norm_polyExpSum_prime_pow_le_ind hk hp l hl (coeffIntPoly a) hprim
  have hdeg_le : max 1 (derivDegMod p (coeffIntPoly a) : ℝ) ≤ (k : ℝ) := by
    have hd := derivDegMod_le_pred hp hprim
    exact max_le (by exact_mod_cast hk) (by exact_mod_cast hd.trans (Nat.sub_le k 1))
  exact hind.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hdeg_le (by positivity)) (by positivity))

/-! ### Part 4: Global Hua bound and singular series convergence -/

private lemma norm_completePolySum_le_pow_primeFactors {k : ℕ} (hk : 1 ≤ k) :
    ∀ (q : ℕ), 1 ≤ q → ∀ (a : Fin k → ℤ),
      Nat.Coprime (Finset.univ.gcd fun j : Fin k ↦ (a j).natAbs) q →
      ‖completePolySum k q a‖ ≤
        ((k : ℝ) * max ((k : ℝ) + 1) ((k : ℝ) ^ 3)) ^ q.primeFactors.card *
          (q : ℝ) ^ (1 - 1 / (k : ℝ)) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq a hcop
    set Ak : ℝ := (k : ℝ) * max ((k : ℝ) + 1) ((k : ℝ) ^ 3)
    rcases eq_or_lt_of_le hq with rfl | hq2
    · simp
    let p : ℕ := q.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    let l : ℕ := q.factorization p
    let q' : ℕ := ordCompl[p] q
    have hq_ne : q ≠ 0 := by omega
    have hp_dvd_q : p ∣ q := Nat.minFac_dvd q
    have hl1 : 1 ≤ l :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
        (Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_q, hq_ne⟩))
    have hq'_pos : 1 ≤ q' := Nat.ordCompl_pos p hq_ne
    have hq'_lt : q' < q := Nat.ordCompl_minFac_lt hq2
    have hmul_q : p ^ l * q' = q := Nat.ordProj_mul_ordCompl_eq_self q p
    have hcop_pq' : Nat.Coprime p q' := Nat.coprime_ordCompl hp hq_ne
    have hcop_pl_q' : Nat.Coprime (p ^ l) q' := hcop_pq'.pow_left l
    have hcard_pf : q.primeFactors.card = q'.primeFactors.card + 1 := by
      have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_q, hq_ne⟩
      have herase : q'.primeFactors = q.primeFactors.erase p := by
        ext r
        simp only [Nat.mem_primeFactors, Finset.mem_erase, ne_eq]
        constructor
        · rintro ⟨hr, hr_q', _⟩
          refine ⟨fun hrp ↦ ?_, hr, dvd_trans hr_q' (Nat.ordCompl_dvd q p), hq_ne⟩
          subst hrp
          exact Nat.not_dvd_ordCompl hp hq_ne hr_q'
        · rintro ⟨hrp, hr, hr_q, _⟩
          refine ⟨hr, Nat.dvd_ordCompl_of_dvd_not_dvd hr_q ?_, by omega⟩
          intro hpr
          exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp hpr).symm
      rw [herase]
      exact (Finset.card_erase_add_one hp_mem).symm
    have ha1_prim : ∃ j : Fin k, ¬ ((p : ℤ) ∣ a j * (q' : ℤ) ^ (j : ℕ)) := by
      have hex_a : ∃ j : Fin k, ¬ (p ∣ (a j).natAbs) := by
        by_contra! hall
        have hp_gcd : p ∣ Finset.univ.gcd (fun j : Fin k ↦ (a j).natAbs) :=
          Finset.dvd_gcd fun j _ ↦ hall j
        have hp1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_gcd hp_dvd_q
        exact hp.not_dvd_one hp1
      rcases hex_a with ⟨j₀, hj₀⟩
      refine ⟨j₀, fun hdvd ↦ ?_⟩
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpZ.dvd_or_dvd hdvd with h1 | h2
      · exact hj₀ (Int.natAbs_dvd_natAbs.mpr (by simpa using h1))
      · have h3 : (p : ℤ) ∣ (q' : ℤ) := hpZ.dvd_of_dvd_pow h2
        exact (Nat.Prime.coprime_iff_not_dvd hp).mp hcop_pq' (Int.ofNat_dvd.mp h3)
    have ha2_cop : Nat.Coprime
        (Finset.univ.gcd fun j : Fin k ↦ (a j * (p ^ l : ℤ) ^ (j : ℕ)).natAbs) q' := by
      refine Nat.coprime_of_dvd' fun r hr hr_g hr_q' ↦ ?_
      have hr_ne_p : r ≠ p := fun hrp ↦ by
        subst hrp; exact Nat.not_dvd_ordCompl hp hq_ne hr_q'
      have hr_a : ∀ j : Fin k, r ∣ (a j).natAbs := by
        intro j
        have hd : r ∣ (a j * (p ^ l : ℤ) ^ (j : ℕ)).natAbs :=
          dvd_trans hr_g (Finset.gcd_dvd (Finset.mem_univ j))
        rw [Int.natAbs_mul, Int.natAbs_pow] at hd
        have hpl_abs : (p ^ l : ℤ).natAbs = p ^ l := by
          have : ((p ^ l : ℕ) : ℤ) = (p : ℤ) ^ l := Nat.cast_pow p l
          rw [← this, Int.natAbs_natCast]
        rw [hpl_abs, ← pow_mul] at hd
        rcases hr.dvd_or_dvd hd with h1 | h2
        · exact h1
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h2)) hr_ne_p
      have hr_gcd : r ∣ Finset.univ.gcd (fun j : Fin k ↦ (a j).natAbs) :=
        Finset.dvd_gcd fun j _ ↦ hr_a j
      have hr_q : r ∣ q := dvd_trans hr_q' (Nat.ordCompl_dvd q p)
      exact hcop.gcd_eq_one ▸ Nat.dvd_gcd hr_gcd hr_q
    conv_lhs => rw [← hmul_q]
    rw [completePolySum_mul_of_coprime (Nat.one_le_pow l p hp.one_le) hq'_pos hcop_pl_q' a,
      norm_mul]
    have hb1 := norm_completePolySum_prime_pow_le hk hp hl1 ha1_prim
    have hb2 := ih q' hq'_lt hq'_pos (fun j ↦ a j * ((p ^ l : ℕ) : ℤ) ^ (j : ℕ))
      (by simpa using ha2_cop)
    have hmul_rpow : ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) * (q' : ℝ) ^ (1 - 1 / (k : ℝ)) =
        (q : ℝ) ^ (1 - 1 / (k : ℝ)) := by
      rw [← Real.mul_rpow (by positivity) (by positivity), ← Nat.cast_mul, hmul_q]
    calc ‖completePolySum k (p ^ l) (fun j ↦ a j * (q' : ℤ) ^ (j : ℕ))‖ *
            ‖completePolySum k q' (fun j ↦ a j * ((p ^ l : ℕ) : ℤ) ^ (j : ℕ))‖
        ≤ (Ak * ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ))) *
            (Ak ^ q'.primeFactors.card * (q' : ℝ) ^ (1 - 1 / (k : ℝ))) :=
          mul_le_mul hb1 (by simpa [Ak] using hb2) (norm_nonneg _) (by dsimp [Ak]; positivity)
      _ = Ak ^ (q'.primeFactors.card + 1) *
            (((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) * (q' : ℝ) ^ (1 - 1 / (k : ℝ))) := by
          rw [pow_succ]; ring
      _ = Ak ^ q.primeFactors.card * (q : ℝ) ^ (1 - 1 / (k : ℝ)) := by
          rw [hcard_pf, hmul_rpow]

/-- **Global Hua complete polynomial sum bound**: for every `k ≥ 1` and `ε > 0`, there exists
`C > 0` such that for every `q ≥ 1` and every `a : Fin k → ℤ` with
`gcd(|a_1|, ..., |a_k|, q) = 1`, `‖completePolySum k q a‖ ≤ C * q ^ (1 - 1 / k + ε)`. -/
theorem exists_norm_completePolySum_le {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (a : Fin k → ℤ),
      Nat.Coprime (Finset.univ.gcd fun j : Fin k ↦ (a j).natAbs) q →
      ‖completePolySum k q a‖ ≤ C * (q : ℝ) ^ (1 - 1 / (k : ℝ) + ε) := by
  let Ak : ℝ := (k : ℝ) * max ((k : ℝ) + 1) ((k : ℝ) ^ 3)
  let m : ℕ := ⌈Ak⌉₊ + 1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hAk_le : Ak ≤ (2 : ℝ) ^ m := by
    calc Ak ≤ (⌈Ak⌉₊ : ℝ) := Nat.le_ceil Ak
      _ ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith
      _ ≤ (2 : ℝ) ^ m := by exact_mod_cast m.lt_two_pow_self.le
  let ε' : ℝ := ε / (m : ℝ)
  have hε' : 0 < ε' := div_pos hε hm_pos
  let C : ℝ := (Nat.divisorRpowBoundConst ε') ^ m
  have hC_pos : 0 < C := pow_pos (Nat.divisorRpowBoundConst_pos hε') m
  refine ⟨C, hC_pos, fun q hq a hcop ↦ ?_⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h1 := norm_completePolySum_le_pow_primeFactors hk q hq a hcop
  have hpf_le : Ak ^ q.primeFactors.card ≤ C * (q : ℝ) ^ ε := by
    have h2 : Ak ^ q.primeFactors.card ≤ ((2 : ℝ) ^ q.primeFactors.card) ^ m := by
      calc Ak ^ q.primeFactors.card
          ≤ ((2 : ℝ) ^ m) ^ q.primeFactors.card :=
            pow_le_pow_left₀ (by dsimp [Ak]; positivity) hAk_le _
        _ = ((2 : ℝ) ^ q.primeFactors.card) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
    have hdiv1 : ((2 : ℝ) ^ q.primeFactors.card) ≤ (q.divisors.card : ℝ) := by
      exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors (by omega : q ≠ 0)
    have hdiv2 : (q.divisors.card : ℝ) ≤ Nat.divisorRpowBoundConst ε' * (q : ℝ) ^ ε' :=
      Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε' q
    calc Ak ^ q.primeFactors.card
        ≤ ((2 : ℝ) ^ q.primeFactors.card) ^ m := h2
      _ ≤ (Nat.divisorRpowBoundConst ε' * (q : ℝ) ^ ε') ^ m :=
          pow_le_pow_left₀ (pow_nonneg zero_le_two _) (hdiv1.trans hdiv2) m
      _ = C * ((q : ℝ) ^ ε') ^ m := by rw [mul_pow]
      _ = C * (q : ℝ) ^ ε := by
          rw [← Real.rpow_natCast ((q : ℝ) ^ ε') m, ← Real.rpow_mul hq_pos.le]
          dsimp [ε']
          rw [div_mul_cancel₀ _ hm_pos.ne']
  calc ‖completePolySum k q a‖
      ≤ Ak ^ q.primeFactors.card * (q : ℝ) ^ (1 - 1 / (k : ℝ)) := h1
    _ ≤ (C * (q : ℝ) ^ ε) * (q : ℝ) ^ (1 - 1 / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hpf_le (by positivity)
    _ = C * (q : ℝ) ^ (1 - 1 / (k : ℝ) + ε) := by
        rw [mul_assoc, ← Real.rpow_add hq_pos, add_comm ε]

/-- **Vinogradov singular series convergence**: for every `k ≥ 1` and `2 * t > k * (k + 1)`,
the singular series modulus summand converges absolutely. -/
theorem summable_singularSeriesTerm {k t : ℕ} (hk : 1 ≤ k) (ht : k * (k + 1) < 2 * t) :
    Summable (fun q : ℕ ↦
      if 1 ≤ q then
        ((q : ℝ) ^ (2 * t))⁻¹ *
          ∑ a ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Ico (0 : ℤ) q).filter
            (fun a ↦ Nat.Coprime (Finset.univ.gcd fun j : Fin k ↦ (a j).natAbs) q),
            ‖completePolySum k q a‖ ^ (2 * t)
      else 0) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h2t_pos : (0 : ℝ) < (2 * t : ℕ) := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) ht
  let ε : ℝ := 1 / (2 * (k : ℝ) * ((2 * t : ℕ) : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_completePolySum_le hk hε
  let s : ℝ := 1 + 1 / (2 * (k : ℝ))
  have hs1 : 1 < s := by
    have : 0 < 1 / (2 * (k : ℝ)) := by positivity
    dsimp [s]; linarith
  have hsum_dom : Summable (fun q : ℕ ↦ C ^ (2 * t) * ((q : ℝ) ^ s)⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hs1).mul_left (C ^ (2 * t))
  refine Summable.of_nonneg_of_le (fun q ↦ ?_) (fun q ↦ ?_) hsum_dom
  · split_ifs
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    · exact le_rfl
  · by_cases hq : 1 ≤ q
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hq).elim]
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      let F := (Fintype.piFinset fun _ : Fin k ↦ Finset.Ico (0 : ℤ) q).filter
        (fun a ↦ Nat.Coprime (Finset.univ.gcd fun j : Fin k ↦ (a j).natAbs) q)
      have hcard_F : (F.card : ℝ) ≤ (q : ℝ) ^ k := by
        have h1 : F.card ≤ (Fintype.piFinset fun _ : Fin k ↦ Finset.Ico (0 : ℤ) q).card :=
          Finset.card_filter_le _ _
        have h2 : (Fintype.piFinset fun _ : Fin k ↦ Finset.Ico (0 : ℤ) q).card = q ^ k := by
          simp [Fintype.card_piFinset, Int.card_Ico]
        exact_mod_cast h1.trans_eq h2
      have hsum_le : (∑ a ∈ F, ‖completePolySum k q a‖ ^ (2 * t)) ≤
          (q : ℝ) ^ k * (C ^ (2 * t) *
            ((q : ℝ) ^ (1 - 1 / (k : ℝ) + ε)) ^ (2 * t)) := by
        calc ∑ a ∈ F, ‖completePolySum k q a‖ ^ (2 * t)
            ≤ ∑ _a ∈ F, (C * (q : ℝ) ^ (1 - 1 / (k : ℝ) + ε)) ^ (2 * t) := by
              refine Finset.sum_le_sum fun a ha ↦ ?_
              exact pow_le_pow_left₀ (norm_nonneg _)
                (hC q hq a (Finset.mem_filter.mp ha).2) (2 * t)
          _ = (F.card : ℝ) * (C ^ (2 * t) *
                ((q : ℝ) ^ (1 - 1 / (k : ℝ) + ε)) ^ (2 * t)) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
          _ ≤ (q : ℝ) ^ k * (C ^ (2 * t) *
                ((q : ℝ) ^ (1 - 1 / (k : ℝ) + ε)) ^ (2 * t)) :=
              mul_le_mul_of_nonneg_right hcard_F (by positivity)
      have hrpow_combine : ((q : ℝ) ^ (2 * t))⁻¹ *
            ((q : ℝ) ^ k * (C ^ (2 * t) *
              ((q : ℝ) ^ (1 - 1 / (k : ℝ) + ε)) ^ (2 * t))) =
          C ^ (2 * t) *
            (q : ℝ) ^ ((k : ℝ) - ((2 * t : ℕ) : ℝ) / (k : ℝ) + ((2 * t : ℕ) : ℝ) * ε) := by
        rw [← Real.rpow_natCast (q : ℝ) (2 * t), ← Real.rpow_neg hq_pos.le,
          ← Real.rpow_natCast (q : ℝ) k,
          ← Real.rpow_natCast ((q : ℝ) ^ (1 - 1 / (k : ℝ) + ε)) (2 * t),
          ← Real.rpow_mul hq_pos.le]
        have hprod : (q : ℝ) ^ (-((2 * t : ℕ) : ℝ)) *
              ((q : ℝ) ^ (k : ℝ) * (C ^ (2 * t) *
                (q : ℝ) ^ ((1 - 1 / (k : ℝ) + ε) * ((2 * t : ℕ) : ℝ)))) =
            C ^ (2 * t) * ((q : ℝ) ^ (-((2 * t : ℕ) : ℝ)) *
              ((q : ℝ) ^ (k : ℝ) *
                (q : ℝ) ^ ((1 - 1 / (k : ℝ) + ε) * ((2 * t : ℕ) : ℝ)))) := by ring
        rw [hprod, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
        congr 2
        ring
      have hexp_le : (k : ℝ) - ((2 * t : ℕ) : ℝ) / (k : ℝ) + ((2 * t : ℕ) : ℝ) * ε ≤ -s := by
        have ht1 : (k : ℝ) * ((k : ℝ) + 1) + 1 ≤ ((2 * t : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k * (k + 1) + 1 ≤ 2 * t)
        have hdiv : (k : ℝ) + 1 + 1 / (k : ℝ) ≤ ((2 * t : ℕ) : ℝ) / (k : ℝ) := by
          have hrew : ((k : ℝ) * ((k : ℝ) + 1) + 1) / (k : ℝ) =
              (k : ℝ) + 1 + 1 / (k : ℝ) := by field_simp [hk_pos.ne']
          rw [← hrew]
          exact div_le_div_of_nonneg_right ht1 hk_pos.le
        have hε_eq : ((2 * t : ℕ) : ℝ) * ε = 1 / (2 * (k : ℝ)) := by
          dsimp [ε]
          field_simp [hk_pos.ne', h2t_pos.ne']
        have hhalf : 1 / (k : ℝ) = 2 * (1 / (2 * (k : ℝ))) := by field_simp [hk_pos.ne']
        dsimp [s]
        linarith
      calc ((q : ℝ) ^ (2 * t))⁻¹ * ∑ a ∈ F, ‖completePolySum k q a‖ ^ (2 * t)
          ≤ ((q : ℝ) ^ (2 * t))⁻¹ *
              ((q : ℝ) ^ k * (C ^ (2 * t) *
                ((q : ℝ) ^ (1 - 1 / (k : ℝ) + ε)) ^ (2 * t))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = C ^ (2 * t) *
              (q : ℝ) ^ ((k : ℝ) - ((2 * t : ℕ) : ℝ) / (k : ℝ) + ((2 * t : ℕ) : ℝ) * ε) :=
            hrpow_combine
        _ ≤ C ^ (2 * t) * (q : ℝ) ^ (-s) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_le)
              (by positivity)
        _ = C ^ (2 * t) * ((q : ℝ) ^ s)⁻¹ := by rw [Real.rpow_neg hq_pos.le]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hq h).elim]
      positivity

end Papers.arxiv_2107_14536
