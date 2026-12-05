module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Veklych, "A Minimalist Proof of the
   Law of Quadratic Reciprocity", arXiv:2106.08121 (v1), https://arxiv.org/abs/2106.08121, DOI:
   https://doi.org/10.1080/00029890.2019.1655331. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Legendre Convolution Sums and Euler's Criterion Congruence

This module defines the $n$-fold additive Legendre convolution sum
$$S_n(t) = \sum_{x_1 + \dots + x_n = t} \left(\frac{x_1 \cdots x_n}{p}\right)$$
from Bogdan Veklych's proof of the law of quadratic reciprocity (`arXiv:2106.08121v1`,
*Amer. Math. Monthly* 126 (10): 928, 2019), and establishes its scaling laws, $n = 2$ values,
two-step odd-$n$ recurrence, closed-form evaluation of $S_n(1)$, and Euler-criterion congruence
for $S_q(1) \pmod q$.

## Main declarations

* `Papers.arxiv_2106_08121.legendreConvSum`: the convolution sum $S_n(t)$ over
  $\mathbb{Z}/p\mathbb{Z}$.
* `Papers.arxiv_2106_08121.legendreConvSum_def`,
  `Papers.arxiv_2106_08121.legendreConvSum_eq_sum_legendreSym`: definitional unfolding and
  compatibility with `legendreSym`.
* `Papers.arxiv_2106_08121.legendreConvSum_zero_len`,
  `Papers.arxiv_2106_08121.legendreConvSum_one`,
  `Papers.arxiv_2106_08121.legendreConvSum_one_one`,
  `Papers.arxiv_2106_08121.legendreConvSum_add`: base evaluations and additive convolution
  splitting.
* `Papers.arxiv_2106_08121.legendreConvSum_scaling`,
  `Papers.arxiv_2106_08121.legendreConvSum_scaling_of_odd`,
  `Papers.arxiv_2106_08121.legendreConvSum_zero_of_odd`,
  `Papers.arxiv_2106_08121.legendreConvSum_eq_quadraticChar_mul_one`,
  `Papers.arxiv_2106_08121.legendreConvSum_two_of_ne_zero`: scaling identities and zero/unit
  reductions.
* `Papers.arxiv_2106_08121.legendreConvSum_two_zero`,
  `Papers.arxiv_2106_08121.legendreConvSum_two_one`: explicit evaluations of $S_2(0)$ and
  $S_2(1)$.
* `Papers.arxiv_2106_08121.legendreConvSum_add_two_one`,
  `Papers.arxiv_2106_08121.legendreConvSum_odd_one`,
  `Papers.arxiv_2106_08121.legendreConvSum_odd_one_eq_pow`: two-step recurrence and closed form
  for $S_n(1)$ when $n$ is odd.
* `Papers.arxiv_2106_08121.legendreConvSum_prime_one_modEq_euler`: Euler's criterion congruence
  $S_q(1) \equiv (p/q)(-1)^{\frac{p-1}{2}\frac{q-1}{2}} \pmod q$.

## Source correspondence

* `main.tex` (`arXiv:2106.08121v1`, lines 29–32): formalizes the
  definition of $S_n(t)$, the scaling relations for odd $n$ and $n = 2$, $S_n(0) = 0$,
  $S_2(0) = (-1/p)(p - 1)$, $S_2(1) = -(-1/p)$, the recurrence $S_{n+2}(1) = S_n(1)(-1/p)p$,
  the closed form $S_n(1) = p^{(n-1)/2} (-1)^{\frac{p-1}{2}\frac{n-1}{2}}$, and the
  Euler-criterion congruence for $S_q(1) \pmod q$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_08121

open Finset

/-! ### 1. The Legendre Convolution Sum and Base Identities -/

section ConvolutionSum

/-- The $n$-fold additive convolution sum of the Legendre symbol modulo a prime $p$:
$$S_n(t) = \sum_{x_1 + \dots + x_n = t} \left(\frac{x_1 \cdots x_n}{p}\right),$$
for $t \in \mathbb{Z}/p\mathbb{Z}$. -/
def legendreConvSum (p : ℕ) [Fact p.Prime] (n : ℕ) (t : ZMod p) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod p ↦ ∑ i, x i = t),
    quadraticChar (ZMod p) (∏ i, x i)

/-- Unfolding lemma for `legendreConvSum`. -/
theorem legendreConvSum_def (p : ℕ) [Fact p.Prime] (n : ℕ) (t : ZMod p) :
    legendreConvSum p n t =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod p ↦ ∑ i, x i = t),
        quadraticChar (ZMod p) (∏ i, x i) := by
  rfl

/-- Compatibility of `legendreConvSum` with `legendreSym p` on integer lifts of residue
classes. -/
theorem legendreConvSum_eq_sum_legendreSym (p : ℕ) [Fact p.Prime] (n : ℕ) (t : ZMod p) :
    legendreConvSum p n t =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod p ↦ ∑ i, x i = t),
        legendreSym p (∏ i, ((x i).val : ℤ)) := by
  rw [legendreConvSum_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change quadraticChar (ZMod p) (∏ i, x i) =
    quadraticChar (ZMod p) (((∏ i, ((x i).val : ℤ)) : ℤ) : ZMod p)
  simp only [Int.cast_prod, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Evaluation of `legendreConvSum` for length $n = 0$: $S_0(0) = 1$ and $S_0(t) = 0$ for
$t \neq 0$. -/
theorem legendreConvSum_zero_len (p : ℕ) [Fact p.Prime] (t : ZMod p) :
    legendreConvSum p 0 t = if t = 0 then 1 else 0 := by
  rw [legendreConvSum_def, Finset.sum_filter]
  have huniv : (Finset.univ : Finset (Fin 0 → ZMod p)) = {Fin.elim0} := by
    ext x
    exact iff_of_true (Finset.mem_univ x) (Finset.mem_singleton.mpr (Subsingleton.elim x _))
  rw [huniv, Finset.sum_singleton]
  simp only [Fin.sum_univ_zero, Fin.prod_univ_zero, map_one]
  split_ifs with ht h0 h0
  · rfl
  · exact (h0 ht.symm).elim
  · exact (ht h0.symm).elim
  · rfl

/-- Base case $n = 1$: $S_1(t) = \left(\frac{t}{p}\right)$ for all
$t \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem legendreConvSum_one (p : ℕ) [Fact p.Prime] (t : ZMod p) :
    legendreConvSum p 1 t = quadraticChar (ZMod p) t := by
  rw [legendreConvSum_def, Finset.sum_filter]
  let e : ZMod p ≃ (Fin 1 → ZMod p) :=
    { toFun := fun a _ ↦ a
      invFun := fun x ↦ x 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by ext i; fin_cases i; rfl }
  rw [← Equiv.sum_comp e]
  simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_one, Fin.prod_univ_one, Fintype.sum_ite_eq']

/-- Base value $S_1(1) = 1$. -/
@[simp]
theorem legendreConvSum_one_one (p : ℕ) [Fact p.Prime] :
    legendreConvSum p 1 1 = 1 := by
  rw [legendreConvSum_one, map_one]

/-- Convolution splitting $S_{m+n}(c) = \sum_{t \in \mathbb{Z}/p\mathbb{Z}} S_m(t) S_n(c - t)$. -/
theorem legendreConvSum_add (p : ℕ) [Fact p.Prime] (m n : ℕ) (c : ZMod p) :
    legendreConvSum p (m + n) c =
      ∑ t : ZMod p, legendreConvSum p m t * legendreConvSum p n (c - t) := by
  simp only [legendreConvSum_def, Finset.sum_filter]
  rw [← Equiv.sum_comp (Fin.appendEquiv m n)]
  have hsum : ∀ x : (Fin m → ZMod p) × (Fin n → ZMod p),
      ∑ i : Fin (m + n), Fin.appendEquiv m n x i = (∑ i, x.1 i) + (∑ j, x.2 j) := by
    intro ⟨a, b⟩
    simp only [Fin.appendEquiv_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have hprod : ∀ x : (Fin m → ZMod p) × (Fin n → ZMod p),
      ∏ i : Fin (m + n), Fin.appendEquiv m n x i = (∏ i, x.1 i) * (∏ j, x.2 j) := by
    intro ⟨a, b⟩
    simp only [Fin.appendEquiv_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  simp_rw [hsum, hprod, map_mul]
  rw [Fintype.sum_prod_type]
  dsimp only
  have hsplit : ∀ (a : Fin m → ZMod p) (b : Fin n → ZMod p),
      (if (∑ i, a i) + (∑ j, b j) = c then
        quadraticChar (ZMod p) (∏ i, a i) * quadraticChar (ZMod p) (∏ j, b j)
      else 0) =
        ∑ t : ZMod p,
          (if ∑ i, a i = t then quadraticChar (ZMod p) (∏ i, a i) else 0) *
            (if ∑ j, b j = c - t then quadraticChar (ZMod p) (∏ j, b j) else 0) := by
    intro a b
    have hinner : ∀ t : ZMod p,
        (if ∑ i, a i = t then quadraticChar (ZMod p) (∏ i, a i) else 0) *
          (if ∑ j, b j = c - t then quadraticChar (ZMod p) (∏ j, b j) else 0) =
          if t = ∑ i, a i then
            if ∑ j, b j = c - t then
              quadraticChar (ZMod p) (∏ i, a i) * quadraticChar (ZMod p) (∏ j, b j)
            else 0
          else 0 := by
      intro t
      by_cases ht : ∑ i, a i = t
      · simp [ht]
      · simp [ht, Ne.symm ht]
    simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true, eq_sub_iff_add_eq']
  simp_rw [hsplit]
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact (Finset.sum_mul_sum Finset.univ Finset.univ
    (fun x : Fin m → ZMod p ↦
      if ∑ i, x i = t then quadraticChar (ZMod p) (∏ i, x i) else 0)
    (fun y : Fin n → ZMod p ↦
      if ∑ j, y j = c - t then quadraticChar (ZMod p) (∏ j, y j) else 0)).symm

end ConvolutionSum

/-! ### 2. Scaling Identities and $n = 2$ Evaluations -/

section ScalingAndQuadratic

/-- General scaling identity for the convolution sum: for any $n \in \mathbb{N}$ and any nonzero
$a \in \mathbb{Z}/p\mathbb{Z}$,
$$S_n(t) = \left(\frac{a}{p}\right)^n S_n(t / a).$$ -/
theorem legendreConvSum_scaling (p : ℕ) [Fact p.Prime] (n : ℕ) {a : ZMod p} (ha : a ≠ 0)
    (t : ZMod p) :
    legendreConvSum p n t = quadraticChar (ZMod p) a ^ n * legendreConvSum p n (t / a) := by
  simp only [legendreConvSum_def, Finset.sum_filter]
  let e : (Fin n → ZMod p) ≃ (Fin n → ZMod p) :=
    { toFun := fun y i ↦ a * y i
      invFun := fun x i ↦ a⁻¹ * x i
      left_inv := fun y ↦ by ext i; simp [ha]
      right_inv := fun x ↦ by ext i; simp [ha] }
  rw [← Equiv.sum_comp e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsum : (∑ i, e y i) = t ↔ ∑ i, y i = t / a := by
    simp only [e, Equiv.coe_fn_mk, ← Finset.mul_sum]
    exact ⟨fun h ↦ by rw [← h, mul_div_cancel_left₀ _ ha],
      fun h ↦ by rw [h, mul_div_cancel₀ _ ha]⟩
  have hprod : ∏ i, e y i = a ^ n * ∏ i, y i := by
    simp only [e, Equiv.coe_fn_mk, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  simp_rw [hsum, hprod, map_mul, map_pow]
  split_ifs <;> ring

/-- Odd-$n$ scaling identity: for odd $n$ and $a \in (\mathbb{Z}/p\mathbb{Z})^\times$,
$$S_n(t) = \left(\frac{a}{p}\right) S_n(t / a).$$ -/
theorem legendreConvSum_scaling_of_odd (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : Odd n)
    {a : ZMod p} (ha : a ≠ 0) (t : ZMod p) :
    legendreConvSum p n t = quadraticChar (ZMod p) a * legendreConvSum p n (t / a) := by
  rw [legendreConvSum_scaling p n ha t]
  rcases hn with ⟨k, rfl⟩
  rw [pow_add, pow_mul, quadraticChar_sq_one ha, one_pow, one_mul, pow_one]

/-- Vanishing at $t = 0$ for odd $n$ and odd prime $p$: $S_n(0) = 0$. -/
theorem legendreConvSum_zero_of_odd (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {n : ℕ} (hn : Odd n) :
    legendreConvSum p n 0 = 0 := by
  have hpchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨a, ha_neg⟩ := quadraticChar_exists_neg_one hpchar
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha_neg
  have hsc := legendreConvSum_scaling_of_odd p hn ha0 0
  rw [zero_div, ha_neg, neg_one_mul] at hsc
  omega

/-- Reduction of $S_n(a)$ to $S_n(1)$ for odd prime $p$ and odd $n$:
$$S_n(a) = \left(\frac{a}{p}\right) S_n(1)$$
for all $a \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem legendreConvSum_eq_quadraticChar_mul_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {n : ℕ} (hn : Odd n) (a : ZMod p) :
    legendreConvSum p n a = quadraticChar (ZMod p) a * legendreConvSum p n 1 := by
  by_cases ha : a = 0
  · subst ha
    rw [legendreConvSum_zero_of_odd p hp hn, quadraticChar_zero, zero_mul]
  · have hsc := legendreConvSum_scaling_of_odd p hn ha a
    rwa [div_self ha] at hsc

/-- For $n = 2$ and any nonzero $a \in \mathbb{Z}/p\mathbb{Z}$, $S_2(a) = S_2(1)$. -/
theorem legendreConvSum_two_of_ne_zero (p : ℕ) [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    legendreConvSum p 2 a = legendreConvSum p 2 1 := by
  rw [legendreConvSum_scaling p 2 ha a, div_self ha, quadraticChar_sq_one ha, one_mul]

/-- Explicit evaluation at $n = 2, t = 0$:
$$S_2(0) = \left(\frac{-1}{p}\right)(p - 1).$$ -/
theorem legendreConvSum_two_zero (p : ℕ) [Fact p.Prime] :
    legendreConvSum p 2 0 = quadraticChar (ZMod p) (-1) * ((p : ℤ) - 1) := by
  rw [legendreConvSum_def, Finset.sum_filter, ← Equiv.sum_comp (finTwoArrowEquiv (ZMod p)).symm]
  simp only [finTwoArrowEquiv_symm_apply, Fin.sum_univ_two, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_prod_type]
  have hinner : ∀ x : ZMod p,
      (∑ y : ZMod p, if x + y = 0 then quadraticChar (ZMod p) (x * y) else 0) =
        quadraticChar (ZMod p) (x * (-x)) := by
    intro x
    have hcond : ∀ y : ZMod p, (x + y = 0) ↔ (y = -x) := fun y ↦ by
      rw [add_comm, ← eq_neg_iff_add_eq_zero, eq_comm]
    simp_rw [hcond, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hinner]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
  have hzero : quadraticChar (ZMod p) ((0 : ZMod p) * (-0)) = 0 := by simp
  rw [hzero, zero_add]
  have hterm : ∀ x ∈ Finset.univ.erase (0 : ZMod p),
      quadraticChar (ZMod p) (x * (-x)) = quadraticChar (ZMod p) (-1) := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    rw [show x * (-x) = -1 * x ^ 2 by ring, map_mul, quadraticChar_sq_one' hx0, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, ZMod.card p, nsmul_eq_mul]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [Int.natCast_sub hp1, mul_comm]
  norm_cast

/-- Explicit evaluation at $n = 2, t = 1$ for an odd prime $p$:
$$S_2(1) = -\left(\frac{-1}{p}\right).$$ -/
theorem legendreConvSum_two_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    legendreConvSum p 2 1 = -quadraticChar (ZMod p) (-1) := by
  rw [legendreConvSum_def, Finset.sum_filter, ← Equiv.sum_comp (finTwoArrowEquiv (ZMod p)).symm]
  simp only [finTwoArrowEquiv_symm_apply, Fin.sum_univ_two, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_prod_type]
  have hinner : ∀ x : ZMod p,
      (∑ y : ZMod p, if x + y = 1 then quadraticChar (ZMod p) (x * y) else 0) =
        quadraticChar (ZMod p) (x * (1 - x)) := by
    intro x
    have hcond : ∀ y : ZMod p, (x + y = 1) ↔ (y = 1 - x) := fun y ↦ eq_sub_iff_add_eq'.symm
    simp_rw [hcond, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hinner]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
  have hzero : quadraticChar (ZMod p) ((0 : ZMod p) * (1 - 0)) = 0 := by simp
  rw [hzero, zero_add]
  have hfactor : ∀ x ∈ Finset.univ.erase (0 : ZMod p),
      quadraticChar (ZMod p) (x * (1 - x)) = quadraticChar (ZMod p) (x⁻¹ - 1) := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hid : x * (1 - x) = x ^ 2 * (x⁻¹ - 1) := by
      calc
        x * (1 - x) = x * x * (x⁻¹ * (1 - x)) := by
          rw [mul_assoc, ← mul_assoc x x⁻¹ _, mul_inv_cancel₀ hx0, one_mul]
        _ = x ^ 2 * (x⁻¹ - 1) := by
          rw [pow_two, mul_sub, mul_one, inv_mul_cancel₀ hx0]
    rw [hid, map_mul, quadraticChar_sq_one' hx0, one_mul]
  rw [Finset.sum_congr rfl hfactor]
  have herase :
      (∑ x ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) (x⁻¹ - 1)) =
        ∑ x : ZMod p, if x = 0 then 0 else quadraticChar (ZMod p) (x⁻¹ - 1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
    simp only [ite_true, zero_add]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp [(Finset.mem_erase.mp hx).1]
  rw [herase]
  let invEquiv : ZMod p ≃ ZMod p :=
    { toFun := Inv.inv
      invFun := Inv.inv
      left_inv := inv_inv
      right_inv := inv_inv }
  rw [← Equiv.sum_comp invEquiv]
  have hinv_body : ∀ y : ZMod p,
      (if invEquiv y = 0 then 0 else quadraticChar (ZMod p) ((invEquiv y)⁻¹ - 1)) =
        if y = 0 then 0 else quadraticChar (ZMod p) (y - 1) := by
    intro y
    simp only [invEquiv, Equiv.coe_fn_mk, inv_eq_zero, inv_inv]
  simp_rw [hinv_body]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
  simp only [ite_true, zero_add]
  have h_ite : ∀ y ∈ Finset.univ.erase (0 : ZMod p),
      (if y = 0 then (0 : ℤ) else quadraticChar (ZMod p) (y - 1)) =
        quadraticChar (ZMod p) (y - 1) :=
    fun y hy ↦ by simp [(Finset.mem_erase.mp hy).1]
  rw [Finset.sum_congr rfl h_ite]
  have hsub :
      (∑ y : ZMod p, quadraticChar (ZMod p) (y - 1)) =
        ∑ y : ZMod p, quadraticChar (ZMod p) y :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod p)) (quadraticChar (ZMod p))
  have hsum_all : ∑ y : ZMod p, quadraticChar (ZMod p) (y - 1) = 0 := by
    rw [hsub]
    exact quadraticChar_sum_zero (by rwa [ZMod.ringChar_zmod_n])
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun y : ZMod p ↦ quadraticChar (ZMod p) (y - 1)) (Finset.mem_univ 0)
  rw [hsum_all, zero_sub] at hsplit
  omega

end ScalingAndQuadratic

/-! ### 3. Recurrence, Closed Form for $S_n(1)$, and Euler's Criterion Congruence -/

section RecurrenceAndEuler

/-- Two-step recurrence for odd $n$ and odd prime $p$:
$$S_{n+2}(1) = S_n(1)\left(\frac{-1}{p}\right) p.$$ -/
theorem legendreConvSum_add_two_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {n : ℕ} (hn : Odd n) :
    legendreConvSum p (n + 2) 1 =
      legendreConvSum p n 1 * (quadraticChar (ZMod p) (-1) * p) := by
  rw [legendreConvSum_add]
  have h01 : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
    Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
    ← Finset.add_sum_erase (Finset.univ.erase 0) _ h01]
  rw [legendreConvSum_zero_of_odd p hp hn, zero_mul, zero_add, sub_self,
    legendreConvSum_two_zero p]
  have hrest : ∀ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1,
      legendreConvSum p n t * legendreConvSum p 2 (1 - t) =
        quadraticChar (ZMod p) t * (legendreConvSum p n 1 * (-quadraticChar (ZMod p) (-1))) := by
    intro t ht
    have ht1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
    rw [legendreConvSum_eq_quadraticChar_mul_one p hp hn t,
      legendreConvSum_two_of_ne_zero p h1t, legendreConvSum_two_one p hp]
    ring
  rw [Finset.sum_congr rfl hrest, ← Finset.sum_mul]
  have hsum_char :
      ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, quadraticChar (ZMod p) t = -1 := by
    have hfull := quadraticChar_sum_zero (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
      ← Finset.add_sum_erase (Finset.univ.erase 0) _ h01,
      quadraticChar_zero, zero_add, map_one] at hfull
    omega
  rw [hsum_char]
  ring

/-- Closed form for $S_n(1)$ for odd prime $p$ and odd $n$:
$$S_n(1) = \left(\left(\frac{-1}{p}\right) p\right)^{(n - 1)/2}.$$ -/
theorem legendreConvSum_odd_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {n : ℕ} (hn : Odd n) :
    legendreConvSum p n 1 = (quadraticChar (ZMod p) (-1) * p) ^ ((n - 1) / 2) := by
  have hstep : ∀ k : ℕ,
      legendreConvSum p (2 * k + 1) 1 = (quadraticChar (ZMod p) (-1) * p) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring,
        legendreConvSum_add_two_one p hp ⟨k, rfl⟩, ih, pow_succ]
  rcases hn with ⟨k, rfl⟩
  simpa only [show (2 * k + 1 - 1) / 2 = k by omega] using hstep k

/-- Explicit power formula for $S_n(1)$ for odd prime $p$ and odd $n$:
$$S_n(1) = p^{(n - 1)/2} (-1)^{\frac{p - 1}{2}\frac{n - 1}{2}}.$$ -/
theorem legendreConvSum_odd_one_eq_pow (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {n : ℕ} (hn : Odd n) :
    legendreConvSum p n 1 =
      (p : ℤ) ^ ((n - 1) / 2) * (-1 : ℤ) ^ ((p - 1) / 2 * ((n - 1) / 2)) := by
  have hp_odd : p % 2 = 1 :=
    (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : p.Prime)).mpr hp
  have hp_div : p / 2 = (p - 1) / 2 := by omega
  have hneg : quadraticChar (ZMod p) (-1) = (-1 : ℤ) ^ ((p - 1) / 2) := by
    rw [quadraticChar_neg_one (by rwa [ZMod.ringChar_zmod_n]), ZMod.card p,
      ZMod.χ₄_eq_neg_one_pow hp_odd, hp_div]
  rw [legendreConvSum_odd_one p hp hn, hneg, mul_pow, mul_comm ((p : ℤ) ^ ((n - 1) / 2)),
    ← pow_mul]

/-- Euler's criterion congruence for odd primes $p$ and $q$:
$$S_q(1) \equiv \left(\frac{p}{q}\right)(-1)^{\frac{p - 1}{2}\frac{q - 1}{2}} \pmod q.$$ -/
theorem legendreConvSum_prime_one_modEq_euler (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) :
    legendreConvSum p q 1 ≡
      legendreSym q p * (-1 : ℤ) ^ ((p - 1) / 2 * ((q - 1) / 2)) [ZMOD (q : ℤ)] := by
  have hq_odd : Odd q := Nat.Prime.odd_of_ne_two Fact.out hq
  have hq_div : (q - 1) / 2 = q / 2 := by
    rcases hq_odd with ⟨k, rfl⟩
    omega
  rw [← ZMod.intCast_eq_intCast_iff, legendreConvSum_odd_one_eq_pow p hp hq_odd, hq_div]
  push_cast
  have heuler := legendreSym.eq_pow q (p : ℤ)
  push_cast at heuler
  rw [← heuler]

end RecurrenceAndEuler

end Papers.arxiv_2106_08121
