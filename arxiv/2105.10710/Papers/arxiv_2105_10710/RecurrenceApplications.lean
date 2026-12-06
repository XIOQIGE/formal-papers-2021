module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Addea Gupta, "Diophantus Equations and
   Partially Ordered Sets", arXiv:2105.10710, https://arxiv.org/abs/2105.10710. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import «Papers».arxiv_2105_10710.MonotoneCriteria
import PaperLib.NumberTheory.LehmerSequence.RealPrimitiveDivisor

/-!
# Fibonacci and Linear Recurrence Applications on the Majorization Poset

This file formalizes the uniqueness property definition and shifted Fibonacci sequence from
Section 1 (`Project.tex`, lines 116–118), together with Theorems 3.5, 3.6, and 3.7
(`Project.tex`, lines 314–351) of Addea Gupta, *Diophantus Equations and Partially Ordered Sets*
(`arXiv:2105.10710`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_10710.HasUniquenessProperty`: the uniqueness property for positive-integer
  sequences under majorization (`Project.tex`, line 116).
* `Papers.arxiv_2105_10710.fibSeq`, `Papers.arxiv_2105_10710.fibSeq_binet`,
  `Papers.arxiv_2105_10710.fibSeq_even_cassini`, `Papers.arxiv_2105_10710.fibSeq_odd_cassini`:
  the shifted Fibonacci sequence `F₀ = 1`, `F₁ = 1`, `F_{n+2} = F_{n+1} + F_n` (`Project.tex`,
  line 118).
* `Papers.arxiv_2105_10710.hasUniquenessProperty_fibEven`,
  `Papers.arxiv_2105_10710.fibonacci_even_prod_eq_iff`: Theorem 3.5.
* `Papers.arxiv_2105_10710.hasUniquenessProperty_fibOdd`,
  `Papers.arxiv_2105_10710.fibonacci_odd_prod_eq_iff`,
  `Papers.arxiv_2105_10710.fibonacci_uniqueness_nonvacuous`: Theorem 3.6 and joint non-vacuity.
* `Papers.arxiv_2105_10710.linearRecurrence_pos`,
  `Papers.arxiv_2105_10710.linearRecurrence_ratio_strictAnti`,
  `Papers.arxiv_2105_10710.linearRecurrence_prod_eq_iff`,
  `Papers.arxiv_2105_10710.linearRecurrence_nonvacuous`,
  `Papers.arxiv_2105_10710.linearRecurrence_prod_nonvacuous`: Theorem 3.7 and joint non-vacuity.
-/

public section

namespace Papers.arxiv_2105_10710

/-! ### Section 1 Definitions: Uniqueness Property and Shifted Fibonacci Sequence -/

/-- A sequence `A : ℕ → ℕ` satisfies the *uniqueness property* if whenever `n₁ > ⋯ > n_k` and
`m₁ > ⋯ > m_ℓ` are strictly decreasing sequences of positive integers with
`(n₁, …, n_k) ≻ (m₁, …, m_ℓ)` and `A(n₁) ⋯ A(n_k) = A(m₁) ⋯ A(m_ℓ)`, we have `k = ℓ` and
`n_i = m_i` for all `i`. -/
@[expose, nolint defsWithUnderscore]
def HasUniquenessProperty (A : ℕ → ℕ) : Prop :=
  ∀ n m : PosSeq, n.IsStrictlyDecreasing → m.IsStrictlyDecreasing → Majorizes n m →
    (n.toList.map fun i : ℕ+ ↦ A (i : ℕ)).prod =
      (m.toList.map fun i : ℕ+ ↦ A (i : ℕ)).prod →
    n = m

theorem hasUniquenessProperty_def (A : ℕ → ℕ) :
    HasUniquenessProperty A ↔
      ∀ n m : PosSeq, n.IsStrictlyDecreasing → m.IsStrictlyDecreasing → Majorizes n m →
        (n.toList.map fun i : ℕ+ ↦ A (i : ℕ)).prod =
          (m.toList.map fun i : ℕ+ ↦ A (i : ℕ)).prod →
        n = m := Iff.rfl

/-- The shifted Fibonacci sequence defined by `F₀ = 1`, `F₁ = 1`, and `F_{n+2} = F_{n+1} + F_n`
for all `n ≥ 0` (`fibSeq n = Nat.fib (n + 1)`). -/
@[nolint defsWithUnderscore]
def fibSeq (n : ℕ) : ℕ := Nat.fib (n + 1)

@[simp] theorem fibSeq_zero : fibSeq 0 = 1 := by dsimp [fibSeq]
@[simp] theorem fibSeq_one : fibSeq 1 = 1 := by dsimp [fibSeq]

theorem fibSeq_add_two (n : ℕ) : fibSeq (n + 2) = fibSeq (n + 1) + fibSeq n := by
  dsimp [fibSeq]; rw [Nat.fib_add_two, add_comm]

theorem fibSeq_pos (n : ℕ) : 0 < fibSeq n :=
  Nat.fib_pos.mpr (Nat.succ_pos n)

/-- Binet's formula `F_n = (α^{n+1} - β^{n+1}) / (α - β)` where `α = Real.goldenRatio` and
`β = Real.goldenConj` are the roots of `x^2 - x - 1 = 0`. -/
theorem fibSeq_binet (n : ℕ) :
    (fibSeq n : ℝ) =
      (Real.goldenRatio ^ (n + 1) - Real.goldenConj ^ (n + 1)) /
        (Real.goldenRatio - Real.goldenConj) := by
  have hdiff : Real.goldenRatio - Real.goldenConj ≠ 0 := by
    rw [Real.goldenRatio_sub_goldenConj]
    exact Real.sqrt_ne_zero'.mpr (by norm_num)
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [fibSeq_zero, Nat.cast_one, zero_add, pow_one]
    exact (div_self hdiff).symm
  | one =>
    simp only [fibSeq_one, Nat.cast_one, Nat.reduceAdd]
    rw [Real.goldenRatio_sq, Real.goldenConj_sq,
      show Real.goldenRatio + 1 - (Real.goldenConj + 1) =
        Real.goldenRatio - Real.goldenConj by ring, div_self hdiff]
  | more k ih0 ih1 =>
    rw [fibSeq_add_two, Nat.cast_add, ih1, ih0, ← add_div]
    congr 1
    have hα : Real.goldenRatio ^ (k + 3) =
        Real.goldenRatio ^ (k + 2) + Real.goldenRatio ^ (k + 1) := by
      calc
        Real.goldenRatio ^ (k + 3) = Real.goldenRatio ^ (k + 1) * Real.goldenRatio ^ 2 := by
          rw [← pow_add]
        _ = Real.goldenRatio ^ (k + 1) * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
        _ = Real.goldenRatio ^ (k + 2) + Real.goldenRatio ^ (k + 1) := by
          rw [mul_add, mul_one, ← pow_succ]
    have hβ : Real.goldenConj ^ (k + 3) =
        Real.goldenConj ^ (k + 2) + Real.goldenConj ^ (k + 1) := by
      calc
        Real.goldenConj ^ (k + 3) = Real.goldenConj ^ (k + 1) * Real.goldenConj ^ 2 := by
          rw [← pow_add]
        _ = Real.goldenConj ^ (k + 1) * (Real.goldenConj + 1) := by rw [Real.goldenConj_sq]
        _ = Real.goldenConj ^ (k + 2) + Real.goldenConj ^ (k + 1) := by
          rw [mul_add, mul_one, ← pow_succ]
    rw [hα, hβ]; ring

private theorem fibSeq_step2_cassini (m : ℕ) :
    (fibSeq (m + 4) : ℤ) * (fibSeq m : ℤ) - (fibSeq (m + 2) : ℤ) ^ 2 = (-1 : ℤ) ^ m := by
  induction m with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 4 = k + 5 by omega, show k + 1 + 2 = k + 3 by omega]
    have h5 : (fibSeq (k + 5) : ℤ) = (fibSeq (k + 4) : ℤ) + (fibSeq (k + 3) : ℤ) := by
      exact_mod_cast fibSeq_add_two (k + 3)
    have h4 : (fibSeq (k + 4) : ℤ) = (fibSeq (k + 3) : ℤ) + (fibSeq (k + 2) : ℤ) := by
      exact_mod_cast fibSeq_add_two (k + 2)
    have h3 : (fibSeq (k + 3) : ℤ) = (fibSeq (k + 2) : ℤ) + (fibSeq (k + 1) : ℤ) := by
      exact_mod_cast fibSeq_add_two (k + 1)
    have h2 : (fibSeq (k + 2) : ℤ) = (fibSeq (k + 1) : ℤ) + (fibSeq k : ℤ) := by
      exact_mod_cast fibSeq_add_two k
    rw [h5]
    rw [h4, h3, h2] at ih ⊢
    rw [pow_succ]
    linear_combination -ih

/-- Even-index Cassini identity `F_{2n+4} F_{2n} = F_{2n+2}^2 + 1`. -/
theorem fibSeq_even_cassini (n : ℕ) :
    fibSeq (2 * n + 4) * fibSeq (2 * n) = fibSeq (2 * n + 2) ^ 2 + 1 := by
  have h := fibSeq_step2_cassini (2 * n)
  have hpow : (-1 : ℤ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
  rw [hpow] at h
  exact_mod_cast (by linarith :
    (fibSeq (2 * n + 4) : ℤ) * (fibSeq (2 * n) : ℤ) = (fibSeq (2 * n + 2) : ℤ) ^ 2 + 1)

/-- Odd-index Cassini identity `F_{2n+3}^2 = F_{2n+5} F_{2n+1} + 1`. -/
theorem fibSeq_odd_cassini (n : ℕ) :
    fibSeq (2 * n + 3) ^ 2 = fibSeq (2 * n + 5) * fibSeq (2 * n + 1) + 1 := by
  have h := fibSeq_step2_cassini (2 * n + 1)
  have hpow : (-1 : ℤ) ^ (2 * n + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
  rw [show 2 * n + 1 + 4 = 2 * n + 5 by omega,
    show 2 * n + 1 + 2 = 2 * n + 3 by omega, hpow] at h
  exact_mod_cast (by linarith :
    (fibSeq (2 * n + 3) : ℤ) ^ 2 = (fibSeq (2 * n + 5) : ℤ) * (fibSeq (2 * n + 1) : ℤ) + 1)

private theorem nat_prod_eq_evalProd_real (g : ℕ → ℕ) (a : PosSeq) :
    ((a.toList.map fun i : ℕ+ ↦ g (i : ℕ)).prod : ℝ) = a.evalProd (fun x ↦ (g x : ℝ)) := by
  rcases a with ⟨l⟩
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, PosSeq.evalProd_cons, ih]

/-! ### Theorem 3.5 (`Project.tex`, line 314) -/

/-- The even-indexed Fibonacci sequence `(F_{2n})_{n ≥ 0}` satisfies the uniqueness property. -/
theorem hasUniquenessProperty_fibEven : HasUniquenessProperty (fun n ↦ fibSeq (2 * n)) := by
  intro n m hn hm hab hprod
  let f : ℕ → ℝ := fun x ↦ (fibSeq (2 * x) : ℝ)
  have hfpos : ∀ x : ℕ, 0 < f x := fun x ↦ Nat.cast_pos.mpr (fibSeq_pos _)
  have hmono : StrictMono fun x : ℕ ↦ f (x + 1) / f x := by
    refine strictMono_nat_of_lt_succ fun x ↦ ?_
    dsimp [f]
    rw [div_lt_div_iff₀ (hfpos _) (hfpos _), ← sq]
    have hcas : (fibSeq (2 * x + 2) : ℝ) ^ 2 + 1 =
        (fibSeq (2 * x + 4) : ℝ) * (fibSeq (2 * x) : ℝ) := by
      exact_mod_cast (fibSeq_even_cassini x).symm
    have h1 : 2 * (x + 1) = 2 * x + 2 := by omega
    have h2 : 2 * (x + 1 + 1) = 2 * x + 4 := by omega
    rw [h1, h2]; linarith
  have hprod_real : n.evalProd f = m.evalProd f := by
    rw [← nat_prod_eq_evalProd_real, ← nat_prod_eq_evalProd_real, hprod]
  exact (prod_eq_iff_of_majorizes_of_strictMono_ratio
    (by simp [f, fibSeq]) hfpos hmono
    hn.isNonIncreasing hm.isNonIncreasing hab
    (Or.inr (by norm_num [f, fibSeq]))).mp hprod_real

/-- For strictly decreasing sequences `n ≻ m` of positive integers,
`F_{2n₁} ⋯ F_{2n_k} = F_{2m₁} ⋯ F_{2m_ℓ}` if and only if `n = m`. -/
theorem fibonacci_even_prod_eq_iff {n m : PosSeq}
    (hn : n.IsStrictlyDecreasing) (hm : m.IsStrictlyDecreasing) (hab : Majorizes n m) :
    (n.toList.map fun i : ℕ+ ↦ fibSeq (2 * (i : ℕ))).prod =
      (m.toList.map fun i : ℕ+ ↦ fibSeq (2 * (i : ℕ))).prod ↔ n = m :=
  ⟨hasUniquenessProperty_fibEven n m hn hm hab, fun h ↦ by rw [h]⟩

/-! ### Theorem 3.6 (`Project.tex`, line 322) -/

private theorem prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ {l : List ℕ}, p ∣ l.prod → ∃ a ∈ l, p ∣ a
  | [], h => absurd h (Nat.Prime.not_dvd_one hp)
  | a :: as, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | has
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨b, hb, hpb⟩ := prime_dvd_list_prod hp has
      exact ⟨b, List.mem_cons_of_mem a hb, hpb⟩

private theorem fibOdd_prod_pos (l : List ℕ+) :
    0 < (l.map fun i : ℕ+ ↦ Nat.fib (2 * (i : ℕ) + 2)).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (Nat.fib_pos.mpr (by omega)) ih

private theorem fibOdd_ge_three (x : ℕ+) : 3 ≤ Nat.fib (2 * (x : ℕ) + 2) := by
  have hx : 4 ≤ 2 * (x : ℕ) + 2 := by have := x.pos; omega
  exact (show 3 = Nat.fib 4 by decide) ▸ Nat.fib_mono hx

private theorem fibOdd_odd_of_le_four_ne_two {z : ℕ+} (hz : (z : ℕ) ≤ 4) (hz2 : (z : ℕ) ≠ 2) :
    Nat.fib (2 * (z : ℕ) + 2) % 2 = 1 := by
  have hpos := z.pos
  have hcases : (z : ℕ) = 1 ∨ (z : ℕ) = 3 ∨ (z : ℕ) = 4 := by omega
  rcases hcases with h | h | h <;> rw [h] <;> decide

private theorem fibOdd_prod_odd_of_le_four_ne_two :
    ∀ {l : List ℕ+}, (∀ z ∈ l, (z : ℕ) ≤ 4 ∧ (z : ℕ) ≠ 2) →
      (l.map fun i : ℕ+ ↦ Nat.fib (2 * (i : ℕ) + 2)).prod % 2 = 1
  | [], _ => rfl
  | z :: zs, h => by
    rw [List.map_cons, List.prod_cons]
    have hz := h z List.mem_cons_self
    have h1 : Nat.fib (2 * (z : ℕ) + 2) % 2 = 1 := fibOdd_odd_of_le_four_ne_two hz.1 hz.2
    have h2 := fibOdd_prod_odd_of_le_four_ne_two (fun w hw ↦ h w (List.mem_cons_of_mem z hw))
    rw [Nat.mul_mod, h1, h2]

private theorem mul_mod_sixteen_of_odd_of_mod_eight {a b : ℕ}
    (ha : a % 2 = 1) (hb : b % 16 = 8) : (a * b) % 16 = 8 := by
  have ha' : a = 2 * (a / 2) + 1 := by omega
  have hb' : b = 16 * (b / 16) + 8 := by omega
  rw [ha', hb']
  have hrew : (2 * (a / 2) + 1) * (16 * (b / 16) + 8) =
      8 + 16 * (2 * (a / 2) * (b / 16) + (a / 2) + (b / 16)) := by ring
  rw [hrew, Nat.add_mul_mod_self_left]

private theorem fibOdd_prod_mod_of_le_four :
    ∀ {l : List ℕ+}, l.Pairwise (· > ·) → (∀ z ∈ l, (z : ℕ) ≤ 4) →
      (l.map fun i : ℕ+ ↦ Nat.fib (2 * (i : ℕ) + 2)).prod % 2 = 1 ∨
        (l.map fun i : ℕ+ ↦ Nat.fib (2 * (i : ℕ) + 2)).prod % 16 = 8
  | [], _, _ => Or.inl rfl
  | z :: zs, hpw, hle => by
    obtain ⟨hz_gt, hzs_pw⟩ := List.pairwise_cons.mp hpw
    rw [List.map_cons, List.prod_cons]
    by_cases hz2 : (z : ℕ) = 2
    · right
      have hzs_odd : (zs.map fun i : ℕ+ ↦ Nat.fib (2 * (i : ℕ) + 2)).prod % 2 = 1 :=
        fibOdd_prod_odd_of_le_four_ne_two fun w hw ↦ by
          have hwlt : (w : ℕ) < (z : ℕ) := hz_gt w hw
          exact ⟨by omega, by omega⟩
      have hfib : Nat.fib (2 * (z : ℕ) + 2) = 8 := by rw [hz2]; decide
      rw [hfib, mul_comm]
      exact mul_mod_sixteen_of_odd_of_mod_eight hzs_odd (by decide)
    · have hz_odd : Nat.fib (2 * (z : ℕ) + 2) % 2 = 1 :=
        fibOdd_odd_of_le_four_ne_two (hle z List.mem_cons_self) hz2
      rcases fibOdd_prod_mod_of_le_four hzs_pw (fun w hw ↦ hle w (List.mem_cons_of_mem z hw)) with
        hodd | hmod8
      · left
        rw [Nat.mul_mod, hz_odd, hodd]
      · right
        exact mul_mod_sixteen_of_odd_of_mod_eight hz_odd hmod8

private theorem fibOdd_prod_ne_of_head_gt {x y : ℕ+} {xs ys : List ℕ+}
    (hy : (y :: ys).Pairwise (· > ·)) (hyx : y < x)
    (heq : ((x :: xs).map fun i : ℕ+ ↦ Nat.fib (2 * (i : ℕ) + 2)).prod =
      ((y :: ys).map fun i : ℕ+ ↦ Nat.fib (2 * (i : ℕ) + 2)).prod) : False := by
  have hy_pos := y.pos
  have hlt : (y : ℕ) < (x : ℕ) := hyx
  have hle_y : ∀ z ∈ y :: ys, (z : ℕ) ≤ (y : ℕ) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp hy).1 z hmem)
  by_cases hx2 : (x : ℕ) = 2
  · have hy1 : (y : ℕ) = 1 := by omega
    have hys_nil : ys = [] := by
      cases ys with
      | nil => rfl
      | cons v vs =>
        have hv : (v : ℕ) < (y : ℕ) := (List.pairwise_cons.mp hy).1 v List.mem_cons_self
        have hv_pos := v.pos
        omega
    subst hys_nil
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at heq
    have hfx : Nat.fib (2 * (x : ℕ) + 2) = 8 := by rw [hx2]; decide
    have hfy : Nat.fib (2 * (y : ℕ) + 2) = 3 := by rw [hy1]; decide
    have hxs_pos : 1 ≤ (xs.map fun i : ℕ+ ↦ Nat.fib (2 * (i : ℕ) + 2)).prod :=
      fibOdd_prod_pos xs
    rw [hfx, hfy] at heq
    omega
  · by_cases hx5 : (x : ℕ) = 5
    · have hdvd16 : 16 ∣ ((y :: ys).map fun i : ℕ+ ↦ Nat.fib (2 * (i : ℕ) + 2)).prod := by
        rw [← heq, List.map_cons, List.prod_cons]
        have hfib12 : Nat.fib (2 * (x : ℕ) + 2) = 144 := by rw [hx5]; decide
        rw [hfib12]
        exact dvd_mul_of_dvd_left (by decide : 16 ∣ 144) _
      have hmod := fibOdd_prod_mod_of_le_four hy fun z hz ↦ by
        have := hle_y z hz; omega
      rcases hdvd16 with ⟨k, hk⟩
      rcases hmod with hodd | hmod8 <;> omega
    · obtain ⟨p, hp, hpdvd, hpmin⟩ :=
        Nat.exists_prime_dvd_fib_and_forall_lt_not_dvd (j := 2 * (x : ℕ) + 2)
          (by omega) (by omega) (by omega)
      have hp_rhs : p ∣ ((y :: ys).map fun i : ℕ+ ↦ Nat.fib (2 * (i : ℕ) + 2)).prod := by
        rw [← heq, List.map_cons, List.prod_cons]
        exact dvd_mul_of_dvd_left hpdvd _
      obtain ⟨a, ha_mem, hpa⟩ := prime_dvd_list_prod hp hp_rhs
      obtain ⟨z, hz_mem, rfl⟩ := List.mem_map.mp ha_mem
      have hz_le : (z : ℕ) ≤ (y : ℕ) := hle_y z hz_mem
      exact hpmin (2 * (z : ℕ) + 2) (by omega) (by omega) hpa

private theorem fibOdd_list_eq_of_prod_eq :
    ∀ {l₁ l₂ : List ℕ+}, l₁.Pairwise (· > ·) → l₂.Pairwise (· > ·) →
      (l₁.map fun i : ℕ+ ↦ Nat.fib (2 * (i : ℕ) + 2)).prod =
        (l₂.map fun i : ℕ+ ↦ Nat.fib (2 * (i : ℕ) + 2)).prod →
      l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, heq => by
    exfalso
    simp only [List.map_nil, List.prod_nil, List.map_cons, List.prod_cons] at heq
    have h1 : 3 ≤ Nat.fib (2 * (y : ℕ) + 2) := fibOdd_ge_three y
    have h2 : 1 ≤ (ys.map fun i : ℕ+ ↦ Nat.fib (2 * (i : ℕ) + 2)).prod := fibOdd_prod_pos ys
    have h3 : 3 ≤ Nat.fib (2 * (y : ℕ) + 2) *
        (ys.map fun i : ℕ+ ↦ Nat.fib (2 * (i : ℕ) + 2)).prod := by nlinarith
    omega
  | x :: xs, [], _, _, heq => by
    exfalso
    simp only [List.map_nil, List.prod_nil, List.map_cons, List.prod_cons] at heq
    have h1 : 3 ≤ Nat.fib (2 * (x : ℕ) + 2) := fibOdd_ge_three x
    have h2 : 1 ≤ (xs.map fun i : ℕ+ ↦ Nat.fib (2 * (i : ℕ) + 2)).prod := fibOdd_prod_pos xs
    have h3 : 3 ≤ Nat.fib (2 * (x : ℕ) + 2) *
        (xs.map fun i : ℕ+ ↦ Nat.fib (2 * (i : ℕ) + 2)).prod := by nlinarith
    omega
  | x :: xs, y :: ys, hx, hy, heq => by
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · exact False.elim (fibOdd_prod_ne_of_head_gt hy hyx heq)
    · simp only [List.map_cons, List.prod_cons] at heq
      have hpos : 0 < Nat.fib (2 * (y : ℕ) + 2) := Nat.fib_pos.mpr (by omega)
      have htail : (xs.map fun i : ℕ+ ↦ Nat.fib (2 * (i : ℕ) + 2)).prod =
          (ys.map fun i : ℕ+ ↦ Nat.fib (2 * (i : ℕ) + 2)).prod :=
        Nat.eq_of_mul_eq_mul_left hpos heq
      congr 1
      exact fibOdd_list_eq_of_prod_eq
        (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2 htail
    · exact False.elim (fibOdd_prod_ne_of_head_gt hx hxy heq.symm)

/-- The odd-indexed Fibonacci sequence `(F_{2n+1})_{n ≥ 0}` satisfies the uniqueness property. -/
theorem hasUniquenessProperty_fibOdd : HasUniquenessProperty (fun n ↦ fibSeq (2 * n + 1)) := by
  intro n m hn hm _hab hprod
  rcases n with ⟨l₁⟩
  rcases m with ⟨l₂⟩
  have hprod' : (l₁.map fun i : ℕ+ ↦ Nat.fib (2 * (i : ℕ) + 2)).prod =
      (l₂.map fun i : ℕ+ ↦ Nat.fib (2 * (i : ℕ) + 2)).prod := by
    simpa [fibSeq] using hprod
  exact congrArg PosSeq.ofList
    (fibOdd_list_eq_of_prod_eq ((PosSeq.isStrictlyDecreasing_def _).mp hn)
      ((PosSeq.isStrictlyDecreasing_def _).mp hm) hprod')

/-- For strictly decreasing sequences `n ≻ m` of positive integers,
`F_{2n₁+1} ⋯ F_{2n_k+1} = F_{2m₁+1} ⋯ F_{2m_ℓ+1}` if and only if `n = m`. -/
theorem fibonacci_odd_prod_eq_iff {n m : PosSeq}
    (hn : n.IsStrictlyDecreasing) (hm : m.IsStrictlyDecreasing) (hab : Majorizes n m) :
    (n.toList.map fun i : ℕ+ ↦ fibSeq (2 * (i : ℕ) + 1)).prod =
      (m.toList.map fun i : ℕ+ ↦ fibSeq (2 * (i : ℕ) + 1)).prod ↔ n = m :=
  ⟨hasUniquenessProperty_fibOdd n m hn hm hab, fun h ↦ by rw [h]⟩

/-! ### Theorem 3.7: Second-Order Linear Recurrences (`Project.tex`, lines 330–351) -/

private def recDisc (a b : ℤ) (A : ℕ → ℕ) (n : ℕ) : ℤ :=
  (A (n + 1) : ℤ) ^ 2 - a * (A (n + 1) : ℤ) * (A n : ℤ) - b * (A n : ℤ) ^ 2

private theorem recDisc_succ {a b : ℤ} {A : ℕ → ℕ}
    (hrec : ∀ n, (A (n + 2) : ℤ) = a * (A (n + 1) : ℤ) + b * (A n : ℤ)) (n : ℕ) :
    recDisc a b A (n + 1) = (-b) * recDisc a b A n := by
  dsimp [recDisc]; rw [hrec n]; ring

private theorem recDisc_pos {a b : ℤ} (hb : b < 0) {A : ℕ → ℕ}
    (hA0 : A 0 = 1) (hA1 : 0 < (A 1 : ℤ) ^ 2 - a * (A 1 : ℤ) - b)
    (hrec : ∀ n, (A (n + 2) : ℤ) = a * (A (n + 1) : ℤ) + b * (A n : ℤ)) (n : ℕ) :
    0 < recDisc a b A n := by
  induction n with
  | zero => dsimp [recDisc]; rw [hA0]; simpa using hA1
  | succ k ih => rw [recDisc_succ hrec]; exact mul_pos (by omega) ih

/-- Under the recurrence hypotheses `b < 0`, `A 0 = 1`, `A 1^2 - a A 1 - b > 0`, and
`A_{n+2} = a A_{n+1} + b A_n`, every term `A n` is strictly positive. -/
theorem linearRecurrence_pos {a b : ℤ} (hb : b < 0) {A : ℕ → ℕ}
    (hA0 : A 0 = 1) (hA1 : 0 < (A 1 : ℤ) ^ 2 - a * (A 1 : ℤ) - b)
    (hrec : ∀ n, (A (n + 2) : ℤ) = a * (A (n + 1) : ℤ) + b * (A n : ℤ)) (n : ℕ) :
    0 < A n := by
  cases n with
  | zero => rw [hA0]; exact zero_lt_one
  | succ k =>
    by_contra h0
    have hk1 : (A (k + 1) : ℤ) = 0 := by exact_mod_cast (by omega : A (k + 1) = 0)
    have h2 := hrec k
    rw [hk1, mul_zero, zero_add] at h2
    have hnonneg : (0 : ℤ) ≤ (A (k + 2) : ℤ) := Nat.cast_nonneg _
    have hknonneg : (0 : ℤ) ≤ (A k : ℤ) := Nat.cast_nonneg _
    have hk0 : (A k : ℤ) = 0 := by nlinarith
    have hd := recDisc_pos hb hA0 hA1 hrec k
    dsimp [recDisc] at hd; rw [hk1, hk0] at hd; linarith

/-- Consecutive ratios `A_{n+1} / A_n` are strictly decreasing under the second-order linear
recurrence hypotheses. -/
theorem linearRecurrence_ratio_strictAnti {a b : ℤ} (hb : b < 0) {A : ℕ → ℕ}
    (hA0 : A 0 = 1) (hA1 : 0 < (A 1 : ℤ) ^ 2 - a * (A 1 : ℤ) - b)
    (hrec : ∀ n, (A (n + 2) : ℤ) = a * (A (n + 1) : ℤ) + b * (A n : ℤ)) :
    StrictAnti fun n : ℕ ↦ (A (n + 1) : ℝ) / (A n : ℝ) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  have hpos_n : (0 : ℝ) < (A n : ℝ) :=
    Nat.cast_pos.mpr (linearRecurrence_pos hb hA0 hA1 hrec n)
  have hpos_n1 : (0 : ℝ) < (A (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (linearRecurrence_pos hb hA0 hA1 hrec (n + 1))
  rw [div_lt_div_iff₀ hpos_n1 hpos_n]
  have hd_pos : (0 : ℝ) < (recDisc a b A n : ℝ) :=
    Int.cast_pos.mpr (recDisc_pos hb hA0 hA1 hrec n)
  have hid : (recDisc a b A n : ℝ) =
      (A (n + 1) : ℝ) * (A (n + 1) : ℝ) - (A (n + 2) : ℝ) * (A n : ℝ) := by
    have hrec_r : (A (n + 2) : ℝ) = (a : ℝ) * (A (n + 1) : ℝ) + (b : ℝ) * (A n : ℝ) := by
      exact_mod_cast hrec n
    dsimp [recDisc]; push_cast; rw [hrec_r]; ring
  linarith

/-- Let `a` and `b < 0` be integers (in particular `a > 0`) and `A : ℕ → ℕ` satisfy `A 0 = 1`,
`A 1^2 - a A 1 - b > 0`, and `A_{n+2} = a A_{n+1} + b A_n`. For strictly decreasing
`(n₁, …, n_k) ≻ (m₁, …, m_ℓ)` with equal sum `n.sum = m.sum`, `A(n₁) ⋯ A(n_k) = A(m₁) ⋯ A(m_ℓ)`
if and only if `n = m`. -/
theorem linearRecurrence_prod_eq_iff {a b : ℤ} (hb : b < 0) {A : ℕ → ℕ}
    (hA0 : A 0 = 1) (hA1 : 0 < (A 1 : ℤ) ^ 2 - a * (A 1 : ℤ) - b)
    (hrec : ∀ n, (A (n + 2) : ℤ) = a * (A (n + 1) : ℤ) + b * (A n : ℤ))
    {n m : PosSeq} (hn : n.IsStrictlyDecreasing) (hm : m.IsStrictlyDecreasing)
    (hab : Majorizes n m) (hsum : n.sum = m.sum) :
    (n.toList.map fun i : ℕ+ ↦ A (i : ℕ)).prod =
      (m.toList.map fun i : ℕ+ ↦ A (i : ℕ)).prod ↔ n = m := by
  let f : ℕ → ℝ := fun x ↦ (A x : ℝ)
  have hfpos : ∀ x : ℕ, 0 < f x := fun x ↦
    Nat.cast_pos.mpr (linearRecurrence_pos hb hA0 hA1 hrec x)
  have hiff := prod_eq_iff_of_majorizes_of_strictAnti_ratio
    (by simp [f, hA0]) hfpos (linearRecurrence_ratio_strictAnti hb hA0 hA1 hrec)
    hn.isNonIncreasing hm.isNonIncreasing hab (Or.inl hsum)
  rw [← nat_prod_eq_evalProd_real, ← nat_prod_eq_evalProd_real] at hiff
  exact_mod_cast hiff

/-- Non-vacuity witness for the second-order linear recurrence criterion:
`a = 3`, `b = -2`, `A n = 2 ^ (n + 1) - 1`. -/
theorem linearRecurrence_nonvacuous :
    let a : ℤ := 3
    let b : ℤ := -2
    let A : ℕ → ℕ := fun n ↦ 2 ^ (n + 1) - 1
    0 < a ∧ b < 0 ∧ A 0 = 1 ∧ 0 < (A 1 : ℤ) ^ 2 - a * (A 1 : ℤ) - b ∧
      ∀ n, (A (n + 2) : ℤ) = a * (A (n + 1) : ℤ) + b * (A n : ℤ) := by
  refine ⟨by norm_num, by norm_num, rfl, by norm_num, fun n ↦ ?_⟩
  have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
  have h3 : 1 ≤ 2 ^ (n + 3) := Nat.one_le_two_pow
  zify [h1, h2, h3]
  rw [show n + 3 = (n + 1) + 2 by omega, show n + 2 = (n + 1) + 1 by omega, pow_add, pow_succ]
  ring

private theorem witness_41_32 :
    let n := PosSeq.ofList [4, 1]
    let m := PosSeq.ofList [3, 2]
    n.IsStrictlyDecreasing ∧ m.IsStrictlyDecreasing ∧ Majorizes n m ∧ n.sum = m.sum ∧ n ≠ m := by
  dsimp only
  have hn : (PosSeq.ofList [4, 1]).IsStrictlyDecreasing := by
    simp [PosSeq.isStrictlyDecreasing_ofList]
  have hm : (PosSeq.ofList [3, 2]).IsStrictlyDecreasing := by
    simp [PosSeq.isStrictlyDecreasing_ofList]
  have hmaj : Majorizes (PosSeq.ofList [4, 1]) (PosSeq.ofList [3, 2]) := by
    rw [majorizes_def]
    refine ⟨by simp, fun i hi ↦ ?_, by rw [PosSeq.sum_ofList, PosSeq.sum_ofList]; decide⟩
    simp only [PosSeq.length_ofList, List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | i <;>
      first | (simp only [PosSeq.take_ofList, PosSeq.sum_ofList]; decide) | omega
  exact ⟨hn, hm, hmaj, by rw [PosSeq.sum_ofList, PosSeq.sum_ofList]; decide,
    by rw [ne_eq, PosSeq.ext_iff]; decide⟩

/-- Joint-hypothesis non-vacuity witness for Theorems 3.5 and 3.6: the strictly decreasing
sequences `n = (4, 1)` and `m = (3, 2)` satisfy `(4, 1) ≻ (3, 2)` with equal sum `5`,
`n ≠ m`, `F_8 F_2 = 68 ≠ 65 = F_6 F_4`, and `F_9 F_3 = 165 ≠ 168 = F_7 F_5`. -/
theorem fibonacci_uniqueness_nonvacuous :
    let n := PosSeq.ofList [4, 1]
    let m := PosSeq.ofList [3, 2]
    n.IsStrictlyDecreasing ∧ m.IsStrictlyDecreasing ∧ Majorizes n m ∧ n.sum = m.sum ∧ n ≠ m ∧
      (n.toList.map fun i : ℕ+ ↦ fibSeq (2 * (i : ℕ))).prod ≠
        (m.toList.map fun i : ℕ+ ↦ fibSeq (2 * (i : ℕ))).prod ∧
      (n.toList.map fun i : ℕ+ ↦ fibSeq (2 * (i : ℕ) + 1)).prod ≠
        (m.toList.map fun i : ℕ+ ↦ fibSeq (2 * (i : ℕ) + 1)).prod := by
  obtain ⟨hn, hm, hmaj, hsum, hne⟩ := witness_41_32
  exact ⟨hn, hm, hmaj, hsum, hne, by decide, by decide⟩

/-- Joint-hypothesis non-vacuity witness for Theorem 3.7: `a = 3`, `b = -2`,
`A k = 2 ^ (k + 1) - 1`, `n = (4, 1)`, and `m = (3, 2)` jointly satisfy all hypotheses of
`linearRecurrence_prod_eq_iff` together with `n ≠ m` and `A 4 * A 1 = 93 ≠ 105 = A 3 * A 2`. -/
theorem linearRecurrence_prod_nonvacuous :
    let a : ℤ := 3
    let b : ℤ := -2
    let A : ℕ → ℕ := fun n ↦ 2 ^ (n + 1) - 1
    let n := PosSeq.ofList [4, 1]
    let m := PosSeq.ofList [3, 2]
    0 < a ∧ b < 0 ∧ A 0 = 1 ∧ 0 < (A 1 : ℤ) ^ 2 - a * (A 1 : ℤ) - b ∧
      (∀ k, (A (k + 2) : ℤ) = a * (A (k + 1) : ℤ) + b * (A k : ℤ)) ∧
      n.IsStrictlyDecreasing ∧ m.IsStrictlyDecreasing ∧ Majorizes n m ∧ n.sum = m.sum ∧ n ≠ m ∧
      (n.toList.map fun i : ℕ+ ↦ A (i : ℕ)).prod ≠
        (m.toList.map fun i : ℕ+ ↦ A (i : ℕ)).prod := by
  obtain ⟨ha, hb, hA0, hA1, hrec⟩ := linearRecurrence_nonvacuous
  obtain ⟨hn, hm, hmaj, hsum, hne⟩ := witness_41_32
  exact ⟨ha, hb, hA0, hA1, hrec, hn, hm, hmaj, hsum, hne, by decide⟩

end Papers.arxiv_2105_10710
