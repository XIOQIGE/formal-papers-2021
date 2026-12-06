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

public import «Papers».arxiv_2105_10710.FactorialDiffRoots
public import «Papers».arxiv_2105_10710.FactorialPowRatios
public import «Papers».arxiv_2105_10710.FactorialRatios
public import «Papers».arxiv_2105_10710.MonotoneCriteria

import PaperLib.NumberTheory.Real.RadicalIndependence
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Bertrand

/-!
# Diophantine Applications on the Majorization Poset (Theorems 3.1–3.4)

This file formalizes Theorems 3.1, 3.2, 3.3, and 3.4 of Section 3 (`Project.tex`, lines 218–312)
of Addea Gupta, *Diophantus Equations and Partially Ordered Sets* (`arXiv:2105.10710`).

## Main declarations

* `Papers.arxiv_2105_10710.isNonIncreasing_replicate`,
  `Papers.arxiv_2105_10710.majorizes_replicate`: majorization for constant sequences.
* `Papers.arxiv_2105_10710.factorial_pow_add_pow_eq_iff` and
  `Papers.arxiv_2105_10710.factorial_pow_sub_pow_eq_iff`: Theorem 3.1 (`(k!)^n ± k^n`).
* `Papers.arxiv_2105_10710.thm3_2_part1`, `Papers.arxiv_2105_10710.thm3_2_part2`,
  `Papers.arxiv_2105_10710.thm3_2_part2_of_two_le`, `Papers.arxiv_2105_10710.thm3_2_part3`,
  `Papers.arxiv_2105_10710.thm3_2_part3_of_two_le`: Theorem 3.2.
* `Papers.arxiv_2105_10710.thm3_3_part1`, `Papers.arxiv_2105_10710.thm3_3_part2`,
  `Papers.arxiv_2105_10710.thm3_3_part2_of_two_le`, `Papers.arxiv_2105_10710.thm3_3_part3`,
  `Papers.arxiv_2105_10710.thm3_3_part3_of_two_le`: Theorem 3.3.
* `Papers.arxiv_2105_10710.thm3_4_part1`, `Papers.arxiv_2105_10710.thm3_4_part2`:
  Theorem 3.4 without extraneous length or equal-sum hypotheses.
* `Papers.arxiv_2105_10710.section3_diophantine_nonvacuous`,
  `Papers.arxiv_2105_10710.section3_thm3_4_nonvacuous`: joint-hypothesis non-vacuity
  witnesses for Section 3.
-/

public section

open scoped Nat

namespace Papers.arxiv_2105_10710

/-! ### Theorem 3.1 (`Project.tex`, lines 222–228) -/

theorem isNonIncreasing_replicate (m : ℕ) (x : ℕ+) :
    (PosSeq.ofList (List.replicate m x)).IsNonIncreasing := by
  rw [PosSeq.isNonIncreasing_ofList]
  exact List.pairwise_replicate.mpr (Or.inr le_rfl)

private theorem sum_replicate (m : ℕ) (x : ℕ+) :
    (PosSeq.ofList (List.replicate m x)).sum = m * (x : ℕ) := by
  induction m with
  | zero => simp
  | succ d ih => simp [List.replicate_succ, ih]; ring

/-- For positive integers `n ≤ k`, `(k, …, k)` (`n` times) majorizes `(n, …, n)` (`k` times)
(`Project.tex`, line 220). -/
theorem majorizes_replicate {n k : ℕ+} (hnk : (n : ℕ) ≤ (k : ℕ)) :
    Majorizes (PosSeq.ofList (List.replicate (n : ℕ) k))
      (PosSeq.ofList (List.replicate (k : ℕ) n)) := by
  rw [majorizes_def]
  refine ⟨by simpa using hnk, fun i hi ↦ ?_,
    by simp only [sum_replicate]; exact le_of_eq (Nat.mul_comm _ _)⟩
  simp only [PosSeq.length_ofList, List.length_replicate] at hi
  simp only [PosSeq.take_ofList, List.take_replicate,
    Nat.min_eq_left hi, Nat.min_eq_left (hi.trans hnk), sum_replicate]
  exact Nat.mul_le_mul_left i hnk

private theorem factorialProd_replicate (m : ℕ) (x : ℕ+) :
    (PosSeq.ofList (List.replicate m x)).factorialProd = ((x : ℕ)!) ^ m := by
  induction m <;> simp [List.replicate_succ, pow_succ', *]

private theorem prod_replicate (m : ℕ) (x : ℕ+) :
    (PosSeq.ofList (List.replicate m x)).prod = (x : ℕ) ^ m := by
  induction m <;> simp [List.replicate_succ, pow_succ', *]

private theorem evalProd_replicate (f : ℕ → ℝ) (m : ℕ) (x : ℕ+) :
    (PosSeq.ofList (List.replicate m x)).evalProd f = (f (x : ℕ)) ^ m := by
  induction m <;> simp [List.replicate_succ, pow_succ', *]

/-- **Theorem 3.1(i) (`Project.tex`, line 224)**: For positive integers `n, k`,
`(k!)^n + k^n = (n!)^k + n^k` if and only if `k = n`. -/
theorem factorial_pow_add_pow_eq_iff (n k : ℕ+) :
    ((k : ℕ)!) ^ (n : ℕ) + (k : ℕ) ^ (n : ℕ) =
      ((n : ℕ)!) ^ (k : ℕ) + (n : ℕ) ^ (k : ℕ) ↔ k = n := by
  suffices h : ∀ a b : ℕ+, (a : ℕ) ≤ (b : ℕ) →
      (((b : ℕ)!) ^ (a : ℕ) + (b : ℕ) ^ (a : ℕ) =
        ((a : ℕ)!) ^ (b : ℕ) + (a : ℕ) ^ (b : ℕ) ↔ b = a) by
    rcases le_total (n : ℕ) (k : ℕ) with hnk | hkn
    · exact h n k hnk
    · rw [eq_comm, h k n hkn, eq_comm]
  intro a b hab
  have hiff := factorial_prod_add_prod_eq_iff
    (isNonIncreasing_replicate (a : ℕ) b) (isNonIncreasing_replicate (b : ℕ) a)
    (majorizes_replicate hab)
  rw [factorialProd_replicate, prod_replicate, factorialProd_replicate, prod_replicate] at hiff
  refine hiff.trans ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
  have hlen := congrArg PosSeq.length heq
  simp only [PosSeq.length_ofList, List.length_replicate] at hlen
  exact PNat.eq hlen.symm

/-- **Theorem 3.1(ii) (`Project.tex`, line 226)**: For positive integers `n, k`,
`(k!)^n - k^n = (n!)^k - n^k` if and only if `k = n` or `(k, n) = (1, 2)` or `(k, n) = (2, 1)`. -/
theorem factorial_pow_sub_pow_eq_iff (n k : ℕ+) :
    ((k : ℕ)!) ^ (n : ℕ) - (k : ℕ) ^ (n : ℕ) =
      ((n : ℕ)!) ^ (k : ℕ) - (n : ℕ) ^ (k : ℕ) ↔
      k = n ∨ (k = 1 ∧ n = 2) ∨ (k = 2 ∧ n = 1) := by
  suffices h : ∀ a b : ℕ+, (a : ℕ) ≤ (b : ℕ) →
      (((b : ℕ)!) ^ (a : ℕ) - (b : ℕ) ^ (a : ℕ) =
        ((a : ℕ)!) ^ (b : ℕ) - (a : ℕ) ^ (b : ℕ) ↔ b = a ∨ (b = 2 ∧ a = 1)) by
    rcases le_total (n : ℕ) (k : ℕ) with hnk | hkn
    · refine (h n k hnk).trans ⟨by rintro (h1 | h2); exacts [Or.inl h1, Or.inr (Or.inr h2)], ?_⟩
      rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [Or.inl rfl, absurd hnk (by norm_num), Or.inr ⟨rfl, rfl⟩]
    · rw [eq_comm]
      refine (h k n hkn).trans ⟨?_, ?_⟩
      · rintro (h1 | ⟨h2, h3⟩); exacts [Or.inl h1.symm, Or.inr (Or.inl ⟨h3, h2⟩)]
      · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [Or.inl rfl, Or.inr ⟨rfl, rfl⟩, absurd hkn (by norm_num)]
  intro a b hab
  have hiff := factorial_prod_sub_prod_eq_iff
    (isNonIncreasing_replicate (a : ℕ) b) (isNonIncreasing_replicate (b : ℕ) a)
    (majorizes_replicate hab)
  rw [factorialProd_replicate, prod_replicate, factorialProd_replicate, prod_replicate] at hiff
  refine hiff.trans ⟨?_, ?_⟩
  · rintro (heq | ⟨hb12, ha12⟩)
    · have hlen := congrArg PosSeq.length heq
      simp only [PosSeq.length_ofList, List.length_replicate] at hlen
      exact Or.inl (PNat.eq hlen.symm)
    · have hbm : b ∈ List.replicate (a : ℕ) b := List.mem_replicate.mpr ⟨a.pos.ne', rfl⟩
      have ham : a ∈ List.replicate (b : ℕ) a := List.mem_replicate.mpr ⟨b.pos.ne', rfl⟩
      rcases hb12 b hbm with rfl | rfl <;> rcases ha12 a ham with rfl | rfl
      exacts [Or.inl rfl, absurd hab (by norm_num), Or.inr ⟨rfl, rfl⟩, Or.inl rfl]
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨fun _ hx ↦ Or.inr (List.mem_replicate.mp hx).2,
        fun _ hy ↦ Or.inl (List.mem_replicate.mp hy).2⟩

/-! ### Theorem 3.2 (`Project.tex`, lines 230–277) -/

/-- **Theorem 3.2(1) (`Project.tex`, line 232)**:
For non-increasing sequences `(a₁, …, aₙ) ≻ (b₁, …, bₖ)` of positive integers,
`a₁! ⋯ aₙ! / (a₁^{a₁} ⋯ aₙ^{aₙ}) = b₁! ⋯ bₖ! / (b₁^{b₁} ⋯ bₖ^{bₖ})` if and only if `a = b`. -/
theorem thm3_2_part1 {a b : PosSeq}
    (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b) :
    a.evalProd factorialDivSelfPow = b.evalProd factorialDivSelfPow ↔ a = b :=
  prod_eq_iff_of_majorizes_of_strictAnti_ratio
    factorialDivSelfPow_zero factorialDivSelfPow_pos strictAnti_ratio_factorialDivSelfPow
    ha hb hab (Or.inr (by rw [factorialDivSelfPow_of_pos (by decide : 0 < 2)]; norm_num))

/-- **Theorem 3.2(2) (`Project.tex`, line 234)**:
For non-increasing sequences `(a₁, …, aₙ) ≻ (b₁, …, bₖ)` of positive integers with equal sum,
`∏_{i=1}^n a_i / ((a_i - 1)!)^{1/(a_i - 1)} = ∏_{i=1}^k b_i / ((b_i - 1)!)^{1/(b_i - 1)}`
if and only if `a = b`. -/
theorem thm3_2_part2 {a b : PosSeq}
    (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b)
    (hsum : a.sum = b.sum) :
    a.evalProd selfDivFactorialRoot = b.evalProd selfDivFactorialRoot ↔ a = b :=
  prod_eq_iff_of_majorizes_of_strictAnti_ratio
    selfDivFactorialRoot_zero selfDivFactorialRoot_pos strictAnti_ratio_selfDivFactorialRoot
    ha hb hab (Or.inl hsum)

/-- **Theorem 3.2(3) (`Project.tex`, line 236)**:
For non-increasing sequences `(a₁, …, aₙ) ≻ (b₁, …, bₖ)` of positive integers,
`∏_{i=1}^n a_i^{a_i+1} / ((a_i - 1)!)^{1/(a_i - 1)} =
∏_{i=1}^k b_i^{b_i+1} / ((b_i - 1)!)^{1/(b_i - 1)}` if and only if `a = b`. -/
theorem thm3_2_part3 {a b : PosSeq}
    (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b) :
    a.evalProd selfPowDivFactorialRoot = b.evalProd selfPowDivFactorialRoot ↔ a = b :=
  prod_eq_iff_of_majorizes_of_strictMono_ratio
    selfPowDivFactorialRoot_zero selfPowDivFactorialRoot_pos
    strictMono_ratio_selfPowDivFactorialRoot
    ha hb hab (Or.inr (by
      rw [selfPowDivFactorialRoot_one, selfPowDivFactorialRoot_of_two_le (by omega)]
      norm_num))

private theorem evalProd_congr_of_two_le {f g : ℕ → ℝ} (hfg : ∀ x : ℕ, 2 ≤ x → f x = g x)
    {s : PosSeq} (hs : ∀ x ∈ s.toList, 2 ≤ (x : ℕ)) :
    s.evalProd f = s.evalProd g := by
  rcases s with ⟨l⟩
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hs
    rw [PosSeq.evalProd_cons, PosSeq.evalProd_cons, hfg (x : ℕ) hs.1, ih hs.2]

/-- **Theorem 3.2(2) (`Project.tex`, line 234)** in literal form on sequences
with entries `≥ 2`. -/
theorem thm3_2_part2_of_two_le {a b : PosSeq}
    (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b)
    (hsum : a.sum = b.sum)
    (ha2 : ∀ x ∈ a.toList, 2 ≤ (x : ℕ)) (hb2 : ∀ y ∈ b.toList, 2 ≤ (y : ℕ)) :
    a.evalProd (fun x : ℕ ↦ (x : ℝ) / ((x - 1)! : ℝ) ^ (1 / ((x : ℝ) - 1))) =
      b.evalProd (fun x : ℕ ↦ (x : ℝ) / ((x - 1)! : ℝ) ^ (1 / ((x : ℝ) - 1))) ↔ a = b := by
  have hcongr : ∀ s : PosSeq, (∀ x ∈ s.toList, 2 ≤ (x : ℕ)) →
      s.evalProd (fun x : ℕ ↦ (x : ℝ) / ((x - 1)! : ℝ) ^ (1 / ((x : ℝ) - 1))) =
        s.evalProd selfDivFactorialRoot := fun s hs ↦
    evalProd_congr_of_two_le (fun x hx ↦ (selfDivFactorialRoot_of_two_le hx).symm) hs
  rw [hcongr a ha2, hcongr b hb2]
  exact thm3_2_part2 ha hb hab hsum

/-- **Theorem 3.2(3) (`Project.tex`, line 236)** in literal form on sequences
with entries `≥ 2`. -/
theorem thm3_2_part3_of_two_le {a b : PosSeq}
    (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b)
    (ha2 : ∀ x ∈ a.toList, 2 ≤ (x : ℕ)) (hb2 : ∀ y ∈ b.toList, 2 ≤ (y : ℕ)) :
    a.evalProd (fun x : ℕ ↦ (x : ℝ) ^ (x + 1) / ((x - 1)! : ℝ) ^ (1 / ((x : ℝ) - 1))) =
      b.evalProd (fun x : ℕ ↦ (x : ℝ) ^ (x + 1) / ((x - 1)! : ℝ) ^ (1 / ((x : ℝ) - 1))) ↔
      a = b := by
  have hcongr : ∀ s : PosSeq, (∀ x ∈ s.toList, 2 ≤ (x : ℕ)) →
      s.evalProd (fun x : ℕ ↦ (x : ℝ) ^ (x + 1) / ((x - 1)! : ℝ) ^ (1 / ((x : ℝ) - 1))) =
        s.evalProd selfPowDivFactorialRoot := fun s hs ↦
    evalProd_congr_of_two_le (fun x hx ↦ (selfPowDivFactorialRoot_of_two_le hx).symm) hs
  rw [hcongr a ha2, hcongr b hb2]
  exact thm3_2_part3 ha hb hab

/-! ### Theorem 3.3 (`Project.tex`, lines 281–296) -/

private theorem pow_eq_iff_of_evalProd_replicate_iff {f : ℕ → ℝ} {a b : ℕ+}
    (hiff : (PosSeq.ofList (List.replicate (a : ℕ) b)).evalProd f =
        (PosSeq.ofList (List.replicate (b : ℕ) a)).evalProd f ↔
      PosSeq.ofList (List.replicate (a : ℕ) b) =
        PosSeq.ofList (List.replicate (b : ℕ) a)) :
    (f (b : ℕ)) ^ (a : ℕ) = (f (a : ℕ)) ^ (b : ℕ) ↔ a = b := by
  rw [evalProd_replicate, evalProd_replicate] at hiff
  refine hiff.trans ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
  have hlen := congrArg PosSeq.length heq
  simp only [PosSeq.length_ofList, List.length_replicate] at hlen
  exact PNat.eq hlen

/-- **Theorem 3.3(i) (`Project.tex`, line 284)**:
For positive integers `n, k`, `(k!)^n · n^{nk} = (n!)^k · k^{nk}` if and only if `n = k`. -/
theorem thm3_3_part1 (n k : ℕ+) :
    ((k : ℕ)!) ^ (n : ℕ) * (n : ℕ) ^ ((n : ℕ) * (k : ℕ)) =
      ((n : ℕ)!) ^ (k : ℕ) * (k : ℕ) ^ ((n : ℕ) * (k : ℕ)) ↔ n = k := by
  have hreal_iff :
      (((k : ℕ)!) ^ (n : ℕ) * (n : ℕ) ^ ((n : ℕ) * (k : ℕ)) : ℝ) =
        (((n : ℕ)!) ^ (k : ℕ) * (k : ℕ) ^ ((n : ℕ) * (k : ℕ)) : ℝ) ↔
        (factorialDivSelfPow (k : ℕ)) ^ (n : ℕ) = (factorialDivSelfPow (n : ℕ)) ^ (k : ℕ) := by
    rw [factorialDivSelfPow_of_pos k.pos, factorialDivSelfPow_of_pos n.pos, div_pow, div_pow,
      div_eq_div_iff (by positivity) (by positivity), ← pow_mul, ← pow_mul,
      mul_comm (k : ℕ) (n : ℕ)]
  rw [show (((k : ℕ)!) ^ (n : ℕ) * (n : ℕ) ^ ((n : ℕ) * (k : ℕ)) =
      ((n : ℕ)!) ^ (k : ℕ) * (k : ℕ) ^ ((n : ℕ) * (k : ℕ))) ↔
      (((k : ℕ)!) ^ (n : ℕ) * (n : ℕ) ^ ((n : ℕ) * (k : ℕ)) : ℝ) =
        (((n : ℕ)!) ^ (k : ℕ) * (k : ℕ) ^ ((n : ℕ) * (k : ℕ)) : ℝ) from by exact_mod_cast Iff.rfl,
    hreal_iff]
  have hle : ∀ a b : ℕ+, (a : ℕ) ≤ (b : ℕ) →
      ((factorialDivSelfPow (b : ℕ)) ^ (a : ℕ) =
        (factorialDivSelfPow (a : ℕ)) ^ (b : ℕ) ↔ a = b) := fun a b hab ↦
    pow_eq_iff_of_evalProd_replicate_iff (thm3_2_part1 (isNonIncreasing_replicate (a : ℕ) b)
      (isNonIncreasing_replicate (b : ℕ) a) (majorizes_replicate hab))
  rcases le_total (n : ℕ) (k : ℕ) with hnk | hkn
  · exact hle n k hnk
  · rw [eq_comm, hle k n hkn, eq_comm]

private theorem selfDivFactorialRoot_pow_sub_one {m : ℕ} (hm : 2 ≤ m) :
    (selfDivFactorialRoot m) ^ (m - 1) = (m : ℝ) ^ (m - 1) / ((m - 1)! : ℝ) := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by have : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [selfDivFactorialRoot_of_two_le hm, div_pow,
    ← Real.rpow_natCast (((m - 1)! : ℝ) ^ (1 / ((m : ℝ) - 1))),
    ← Real.rpow_mul (by positivity), hcast, one_div_mul_cancel hm1.ne', Real.rpow_one]

private theorem selfPowDivFactorialRoot_pow_sub_one {m : ℕ} (hm : 2 ≤ m) :
    (selfPowDivFactorialRoot m) ^ (m - 1) = (m : ℝ) ^ (m ^ 2 - 1) / ((m - 1)! : ℝ) := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by have : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hexp : (m + 1) * (m - 1) = m ^ 2 - 1 := by
    zify [show 1 ≤ m by omega, show 1 ≤ m ^ 2 by nlinarith]; ring
  rw [selfPowDivFactorialRoot_of_two_le hm, div_pow, ← pow_mul, hexp,
    ← Real.rpow_natCast (((m - 1)! : ℝ) ^ (1 / ((m : ℝ) - 1))),
    ← Real.rpow_mul (by positivity), hcast, one_div_mul_cancel hm1.ne', Real.rpow_one]

private theorem thm3_3_pow_div_factorial_iff {g : ℕ → ℝ} {e : ℕ → ℕ}
    (hg_pos : ∀ m, 0 < g m)
    (hg_pow : ∀ {m : ℕ}, 2 ≤ m → g m ^ (m - 1) = (m : ℝ) ^ e m / ((m - 1)! : ℝ))
    (hrep : ∀ a b : ℕ+, (a : ℕ) ≤ (b : ℕ) →
      ((PosSeq.ofList (List.replicate (a : ℕ) b)).evalProd g =
        (PosSeq.ofList (List.replicate (b : ℕ) a)).evalProd g ↔
      PosSeq.ofList (List.replicate (a : ℕ) b) =
        PosSeq.ofList (List.replicate (b : ℕ) a)))
    (n k : ℕ+) :
    ((k : ℝ) ^ e (k : ℕ) / (((k : ℕ) - 1)! : ℝ)) ^ ((n : ℕ) * ((n : ℕ) - 1)) =
      ((n : ℝ) ^ e (n : ℕ) / (((n : ℕ) - 1)! : ℝ)) ^ ((k : ℕ) * ((k : ℕ) - 1)) ↔
      n = k ∨ n = 1 ∨ k = 1 := by
  by_cases hn1 : (n : ℕ) = 1
  · obtain rfl : n = 1 := PNat.eq hn1; simp
  by_cases hk1 : (k : ℕ) = 1
  · obtain rfl : k = 1 := PNat.eq hk1; simp
  have hn2 : 2 ≤ (n : ℕ) := by have := n.pos; omega
  have hk2 : 2 ≤ (k : ℕ) := by have := k.pos; omega
  have hexp_pos : 0 < ((k : ℕ) - 1) * ((n : ℕ) - 1) := Nat.mul_pos (by omega) (by omega)
  have hrew :
      (((k : ℝ) ^ e (k : ℕ) / (((k : ℕ) - 1)! : ℝ)) ^ ((n : ℕ) * ((n : ℕ) - 1)) =
        ((n : ℝ) ^ e (n : ℕ) / (((n : ℕ) - 1)! : ℝ)) ^ ((k : ℕ) * ((k : ℕ) - 1))) ↔
        (g (k : ℕ) ^ (n : ℕ)) ^ (((k : ℕ) - 1) * ((n : ℕ) - 1)) =
          (g (n : ℕ) ^ (k : ℕ)) ^ (((k : ℕ) - 1) * ((n : ℕ) - 1)) := by
    rw [← hg_pow hk2, ← hg_pow hn2, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      show ((k : ℕ) - 1) * ((n : ℕ) * ((n : ℕ) - 1)) =
        (n : ℕ) * (((k : ℕ) - 1) * ((n : ℕ) - 1)) by ring,
      show ((n : ℕ) - 1) * ((k : ℕ) * ((k : ℕ) - 1)) =
        (k : ℕ) * (((k : ℕ) - 1) * ((n : ℕ) - 1)) by ring]
  rw [hrew, pow_left_inj₀ (pow_nonneg (hg_pos _).le _)
    (pow_nonneg (hg_pos _).le _) hexp_pos.ne']
  have hmain : g (k : ℕ) ^ (n : ℕ) = g (n : ℕ) ^ (k : ℕ) ↔ n = k := by
    rcases le_total (n : ℕ) (k : ℕ) with hnk | hkn
    · exact pow_eq_iff_of_evalProd_replicate_iff (hrep n k hnk)
    · rw [eq_comm, pow_eq_iff_of_evalProd_replicate_iff (hrep k n hkn), eq_comm]
  refine hmain.trans ⟨Or.inl, ?_⟩
  rintro (hnk | rfl | rfl)
  · exact hnk
  · exact absurd rfl hn1
  · exact absurd rfl hk1

/-- **Theorem 3.3(ii) (`Project.tex`, line 285)**:
For positive integers `n, k`,
`(k^{k-1} / (k-1)!)^{n(n-1)} = (n^{n-1} / (n-1)!)^{k(k-1)}` if and only if `n = k`, `n = 1`, or
`k = 1`. -/
theorem thm3_3_part2 (n k : ℕ+) :
    ((k : ℝ) ^ ((k : ℕ) - 1) / (((k : ℕ) - 1)! : ℝ)) ^ ((n : ℕ) * ((n : ℕ) - 1)) =
      ((n : ℝ) ^ ((n : ℕ) - 1) / (((n : ℕ) - 1)! : ℝ)) ^ ((k : ℕ) * ((k : ℕ) - 1)) ↔
      n = k ∨ n = 1 ∨ k = 1 :=
  thm3_3_pow_div_factorial_iff (g := selfDivFactorialRoot) (e := fun m ↦ m - 1)
    selfDivFactorialRoot_pos selfDivFactorialRoot_pow_sub_one
    (fun a b hab ↦ thm3_2_part2 (isNonIncreasing_replicate (a : ℕ) b)
      (isNonIncreasing_replicate (b : ℕ) a) (majorizes_replicate hab)
      (by simp [PosSeq.sum_ofList, Nat.mul_comm]))
    n k

theorem thm3_3_part2_of_two_le {n k : ℕ+} (hn : 2 ≤ (n : ℕ)) (hk : 2 ≤ (k : ℕ)) :
    ((k : ℝ) ^ ((k : ℕ) - 1) / (((k : ℕ) - 1)! : ℝ)) ^ ((n : ℕ) * ((n : ℕ) - 1)) =
      ((n : ℝ) ^ ((n : ℕ) - 1) / (((n : ℕ) - 1)! : ℝ)) ^ ((k : ℕ) * ((k : ℕ) - 1)) ↔
      n = k := by
  rw [thm3_3_part2]
  exact ⟨by rintro (h | rfl | rfl); exacts [h, absurd hn (by norm_num), absurd hk (by norm_num)],
    Or.inl⟩

/-- **Theorem 3.3(iii) (`Project.tex`, line 286)**:
For positive integers `n, k`,
`(k^{k^2-1} / (k-1)!)^{n(n-1)} = (n^{n^2-1} / (n-1)!)^{k(k-1)}` if and only if `n = k`, `n = 1`,
or `k = 1`. -/
theorem thm3_3_part3 (n k : ℕ+) :
    ((k : ℝ) ^ ((k : ℕ) ^ 2 - 1) / (((k : ℕ) - 1)! : ℝ)) ^ ((n : ℕ) * ((n : ℕ) - 1)) =
      ((n : ℝ) ^ ((n : ℕ) ^ 2 - 1) / (((n : ℕ) - 1)! : ℝ)) ^ ((k : ℕ) * ((k : ℕ) - 1)) ↔
      n = k ∨ n = 1 ∨ k = 1 :=
  thm3_3_pow_div_factorial_iff (g := selfPowDivFactorialRoot) (e := fun m ↦ m ^ 2 - 1)
    selfPowDivFactorialRoot_pos selfPowDivFactorialRoot_pow_sub_one
    (fun a b hab ↦ thm3_2_part3 (isNonIncreasing_replicate (a : ℕ) b)
      (isNonIncreasing_replicate (b : ℕ) a) (majorizes_replicate hab))
    n k

theorem thm3_3_part3_of_two_le {n k : ℕ+} (hn : 2 ≤ (n : ℕ)) (hk : 2 ≤ (k : ℕ)) :
    ((k : ℝ) ^ ((k : ℕ) ^ 2 - 1) / (((k : ℕ) - 1)! : ℝ)) ^ ((n : ℕ) * ((n : ℕ) - 1)) =
      ((n : ℝ) ^ ((n : ℕ) ^ 2 - 1) / (((n : ℕ) - 1)! : ℝ)) ^ ((k : ℕ) * ((k : ℕ) - 1)) ↔
      n = k := by
  rw [thm3_3_part3]
  exact ⟨by rintro (h | rfl | rfl); exacts [h, absurd hn (by norm_num), absurd hk (by norm_num)],
    Or.inl⟩

/-! ### Theorem 3.4 (`Project.tex`, lines 298–312) -/

private theorem evalSum_sub_const (g : ℕ → ℝ) (c : ℝ) (a : PosSeq) :
    a.evalSum (fun x ↦ g x - c) = a.evalSum g - (a.length : ℝ) * c := by
  rcases a with ⟨l⟩
  induction l with
  | nil => simp [PosSeq.length_def]
  | cons x xs ih => simp [PosSeq.length_def, ih]; ring

private theorem evalSum_eq_finset_sum_smul (f : ℕ → ℝ) (a : PosSeq) :
    a.evalSum f = ∑ x ∈ a.toList.toFinset, (a.toList.count x : ℚ) • f (x : ℕ) := by
  rcases a with ⟨l⟩
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [PosSeq.evalSum_cons]; rw [ih, List.toFinset_cons]
    by_cases hy : y ∈ ys
    · have hyf : y ∈ ys.toFinset := List.mem_toFinset.mpr hy
      rw [Finset.insert_eq_of_mem hyf, ← Finset.add_sum_erase _ _ hyf,
        ← Finset.add_sum_erase _ _ hyf]
      have hrest : ∑ x ∈ ys.toFinset.erase y, ((y :: ys).count x : ℚ) • f (x : ℕ) =
          ∑ x ∈ ys.toFinset.erase y, (ys.count x : ℚ) • f (x : ℕ) :=
        Finset.sum_congr rfl fun _ hx ↦ by
          rw [List.count_cons_of_ne (Finset.mem_erase.mp hx).1.symm]
      rw [hrest, List.count_cons_self, Nat.cast_add, Nat.cast_one, add_smul, one_smul]; ring
    · have hyf : y ∉ ys.toFinset := by simpa using hy
      rw [Finset.sum_insert hyf, List.count_cons_self, List.count_eq_zero.mpr hy, zero_add,
        Nat.cast_one, one_smul]
      refine congrArg _ (Finset.sum_congr rfl fun x hx ↦ ?_)
      have hxy : x ≠ y := fun h ↦ hyf (h ▸ hx)
      rw [List.count_cons_of_ne hxy.symm]

private theorem list_eq_of_perm_of_pairwise_ge :
    ∀ {l₁ l₂ : List ℕ+}, l₁.Perm l₂ → l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _, _ => absurd hp.length_eq (by simp)
  | x :: xs, y :: ys, hp, h₁, h₂ => by
    rw [List.pairwise_cons] at h₁ h₂
    have hxy : x ≥ y :=
      (List.mem_cons.mp (hp.symm.subset List.mem_cons_self)).elim (fun h ↦ h ▸ le_rfl) (h₁.1 y)
    have hyx : y ≥ x :=
      (List.mem_cons.mp (hp.subset List.mem_cons_self)).elim (fun h ↦ h ▸ le_rfl) (h₂.1 x)
    obtain rfl : x = y := le_antisymm hyx hxy
    exact congrArg (x :: ·) (list_eq_of_perm_of_pairwise_ge hp.cons_inv h₁.2 h₂.2)

private theorem eq_of_evalSum_rpow_eq {F : ℕ → ℕ}
    (hF_pos : ∀ x : ℕ+, 0 < F (x : ℕ))
    (hF_not_dvd : ∀ (x : ℕ+) (p : ℕ), p ∈ (F (x : ℕ)).primeFactors →
      ¬ ((x : ℕ) + 2 ∣ (F (x : ℕ)).factorization p))
    (hF_diff : ∀ x y : ℕ+, x ≠ y → ∃ p,
      ¬ (((x : ℕ) + 2 : ℤ) * ((y : ℕ) + 2 : ℤ) ∣
        ((F (x : ℕ)).factorization p : ℤ) * ((y : ℕ) + 2 : ℤ) -
          ((F (y : ℕ)).factorization p : ℤ) * ((x : ℕ) + 2 : ℤ)))
    {a b : PosSeq} (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing)
    (heq : a.evalSum (fun n ↦ (F n : ℝ) ^ (1 / ((n : ℝ) + 2))) =
      b.evalSum (fun n ↦ (F n : ℝ) ^ (1 / ((n : ℝ) + 2)))) : a = b := by
  let g : ℕ → ℝ := fun n ↦ (F n : ℝ) ^ (1 / ((n : ℝ) + 2))
  have hli : LinearIndependent ℚ (fun x : ℕ+ ↦ g (x : ℕ)) := by
    have h := Real.linearIndependent_natCast_rpow_one_div
      (a := fun x : ℕ+ ↦ F (x : ℕ)) (d := fun x : ℕ+ ↦ (x : ℕ) + 2)
      hF_pos (fun _ ↦ by omega) hF_not_dvd (by simpa [Nat.cast_add] using hF_diff)
    convert h using 1; ext x; dsimp [g]; push_cast; rfl
  let S : Finset ℕ+ := a.toList.toFinset ∪ b.toList.toFinset
  have hS : ∀ c : PosSeq, c.toList.toFinset ⊆ S →
      c.evalSum g = ∑ x ∈ S, (c.toList.count x : ℚ) • g (x : ℕ) := fun c hsub ↦ by
    rw [evalSum_eq_finset_sum_smul]
    exact Finset.sum_subset hsub fun x _ hx ↦ by
      rw [List.count_eq_zero.mpr (by simpa using hx), Nat.cast_zero, zero_smul]
  have hlin : ∑ x ∈ S, ((a.toList.count x : ℚ) - (b.toList.count x : ℚ)) • g (x : ℕ) = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, ← hS a Finset.subset_union_left,
      ← hS b Finset.subset_union_right, heq, sub_self]
  have hcoeff := linearIndependent_iff'.mp hli S _ hlin
  have hcount : ∀ x : ℕ+, a.toList.count x = b.toList.count x := fun x ↦ by
    by_cases hx : x ∈ S
    · exact_mod_cast sub_eq_zero.mp (hcoeff x hx)
    · rw [List.count_eq_zero.mpr (fun h ↦ hx (Finset.mem_union_left _ (List.mem_toFinset.mpr h))),
        List.count_eq_zero.mpr (fun h ↦ hx (Finset.mem_union_right _ (List.mem_toFinset.mpr h)))]
  exact PosSeq.ext (list_eq_of_perm_of_pairwise_ge (List.perm_iff_count.mpr hcount)
    ((PosSeq.isNonIncreasing_def _).mp ha) ((PosSeq.isNonIncreasing_def _).mp hb))

private theorem factorial_shift_diff_not_dvd (c : ℕ) (hc1 : 1 ≤ c) (hc2 : c ≤ 2)
    (x y : ℕ+) (hxy : x ≠ y) :
    ∃ p, ¬ (((x : ℕ) + 2 : ℤ) * ((y : ℕ) + 2 : ℤ) ∣
      ((((x : ℕ) + c)!).factorization p : ℤ) * ((y : ℕ) + 2 : ℤ) -
        ((((y : ℕ) + c)!).factorization p : ℤ) * ((x : ℕ) + 2 : ℤ)) := by
  suffices h : ∀ u v : ℕ+, (v : ℕ) < (u : ℕ) →
      ∃ p, ¬ (((u : ℕ) + 2 : ℤ) * ((v : ℕ) + 2 : ℤ) ∣
        ((((u : ℕ) + c)!).factorization p : ℤ) * ((v : ℕ) + 2 : ℤ) -
          ((((v : ℕ) + c)!).factorization p : ℤ) * ((u : ℕ) + 2 : ℤ)) by
    rcases lt_or_gt_of_ne (fun hval ↦ hxy (PNat.eq hval)) with hlt | hgt
    · obtain ⟨p, hp⟩ := h y x hlt
      refine ⟨p, fun hdvd ↦ hp ?_⟩
      rw [mul_comm ((y : ℕ) + 2 : ℤ)]
      simpa [neg_sub] using dvd_neg.mpr hdvd
    · exact h x y hgt
  intro u v hvu
  set M : ℕ := (u : ℕ) + c; set M' : ℕ := (v : ℕ) + c
  have hu : 1 ≤ (u : ℕ) := u.pos; have hv : 1 ≤ (v : ℕ) := v.pos
  obtain ⟨p, hp, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (M / 2) (by omega)
  have hp2 : 2 ≤ p := hp.two_le
  have hpM : p ≤ M := by omega
  have hM_lt_2p : M < 2 * p := by omega
  have hM_lt_sq : M < p ^ 2 := by nlinarith
  have hval : ∀ k, 0 < k → k < p ^ 2 → (k !).factorization p = k / p := fun k hk0 hksq ↦ by
    rw [Nat.factorization_factorial hp (b := 2) (Nat.log_lt_of_lt_pow hk0.ne' hksq)]
    simp
  have hvM : (M !).factorization p = 1 := by
    rw [hval M (by omega) hM_lt_sq]
    have := Nat.div_lt_of_lt_mul (by omega : M < p * 2); have := Nat.div_pos hpM hp.pos; omega
  have hvM' : (M' !).factorization p = M' / p := hval M' (by omega) (by omega)
  refine ⟨p, fun hdvd ↦ ?_⟩; rw [hvM, hvM'] at hdvd
  by_cases hMp : M' < p
  · rw [Nat.div_eq_of_lt hMp] at hdvd
    have hdvd' : ((((u : ℕ) + 2) * ((v : ℕ) + 2) : ℕ) : ℤ) ∣ (((v : ℕ) + 2 : ℕ) : ℤ) := by
      convert hdvd using 1 <;> push_cast <;> ring
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by nlinarith) (Int.natCast_dvd_natCast.mp hdvd')
  · have hdiv1 : M' / p = 1 := by
      have := Nat.div_lt_of_lt_mul (by omega : M' < p * 2)
      have := Nat.div_pos (by omega : p ≤ M') hp.pos; omega
    rw [hdiv1] at hdvd
    have hdvd' : ((((u : ℕ) + 2) * ((v : ℕ) + 2) : ℕ) : ℤ) ∣ (((u : ℕ) - (v : ℕ) : ℕ) : ℤ) := by
      convert dvd_neg.mpr hdvd using 1
      · push_cast; ring
      · rw [Nat.cast_sub (le_of_lt hvu)]; push_cast; ring
    have hsub : (u : ℕ) - (v : ℕ) ≤ (u : ℕ) := Nat.sub_le _ _
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by nlinarith) (Int.natCast_dvd_natCast.mp hdvd')

/-- **Theorem 3.4(i) (`Project.tex`, line 300)**:
For non-increasing sequences `(a₁, …, aₙ) ≻ (b₁, …, bₖ)` of positive integers,
`∑_{i=1}^n ((a_i + 1)!)^{1/(a_i + 2)} = ∑_{i=1}^k ((b_i + 1)!)^{1/(b_i + 2)}` if and only if
`a = b`. -/
theorem thm3_4_part1 {a b : PosSeq}
    (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b) :
    a.evalSum factorialAddOneRoot = b.evalSum factorialAddOneRoot ↔ a = b := by
  by_cases hls : a.length = b.length ∧ a.sum = b.sum
  · let f : ℕ → ℝ := fun x ↦ factorialAddOneRoot x - factorialAddOneRoot 0
    have hmono : StrictMono fun x : ℕ ↦ f (x + 1) - f x := by
      simpa [f, sub_sub_sub_cancel_right] using strictMono_diff_factorialAddOneRoot
    have hiff := sum_eq_iff_of_majorizes_of_strictMono_diff
      (f := f) (by simp [f]) hmono ha hb hab (Or.inl hls.2)
    simpa [f, evalSum_sub_const, hls.1] using hiff
  · refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
    have hfun : factorialAddOneRoot = fun n ↦ (((n + 1)! : ℕ) : ℝ) ^ (1 / ((n : ℝ) + 2)) :=
      funext factorialAddOneRoot_def
    rw [hfun] at heq
    refine eq_of_evalSum_rpow_eq (F := fun n ↦ (n + 1)!) (fun _ ↦ Nat.factorial_pos _)
      (fun x p hp ↦ ?_) (factorial_shift_diff_not_dvd 1 le_rfl (by omega)) ha hb heq
    have hpos : 0 < (((x : ℕ) + 1)!).factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hle := Nat.factorization_factorial_le_div_pred (Nat.prime_of_mem_primeFactors hp)
      ((x : ℕ) + 1)
    exact Nat.not_dvd_of_pos_of_lt hpos
      (lt_of_le_of_lt (hle.trans (Nat.div_le_self _ _)) (by omega))

/-- **Theorem 3.4(ii) (`Project.tex`, line 302)**:
For non-increasing sequences `(a₁, …, aₙ) ≻ (b₁, …, bₖ)` of positive integers,
`∑_{i=1}^n ((a_i + 2)!)^{1/(a_i + 2)} = ∑_{i=1}^k ((b_i + 2)!)^{1/(b_i + 2)}` if and only if
`a = b`. -/
theorem thm3_4_part2 {a b : PosSeq}
    (ha : a.IsNonIncreasing) (hb : b.IsNonIncreasing) (hab : Majorizes a b) :
    a.evalSum factorialAddTwoRoot = b.evalSum factorialAddTwoRoot ↔ a = b := by
  by_cases hls : a.length = b.length ∧ a.sum = b.sum
  · let f : ℕ → ℝ := fun x ↦ factorialAddTwoRoot x - factorialAddTwoRoot 0
    have hanti : StrictAnti fun x : ℕ ↦ f (x + 1) - f x := by
      simpa [f, sub_sub_sub_cancel_right] using strictAnti_diff_factorialAddTwoRoot
    have hiff := sum_eq_iff_of_majorizes_of_strictAnti_diff
      (f := f) (by simp [f]) hanti ha hb hab (Or.inl hls.2)
    simpa [f, evalSum_sub_const, hls.1] using hiff
  · refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
    have hfun : factorialAddTwoRoot = fun n ↦ (((n + 2)! : ℕ) : ℝ) ^ (1 / ((n : ℝ) + 2)) :=
      funext factorialAddTwoRoot_def
    rw [hfun] at heq
    refine eq_of_evalSum_rpow_eq (F := fun n ↦ (n + 2)!) (fun _ ↦ Nat.factorial_pos _)
      (fun x p hp ↦ ?_) (factorial_shift_diff_not_dvd 2 (by omega) le_rfl) ha hb heq
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 0 < (((x : ℕ) + 2)!).factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hlt : (((x : ℕ) + 2)!).factorization p < (x : ℕ) + 2 := by
      rcases eq_or_lt_of_le hp_prime.two_le with rfl | hp3
      · have hleg := Nat.sub_one_mul_factorization_factorial (n := (x : ℕ) + 2) Nat.prime_two
        have hsum_pos : 0 < (Nat.digits 2 ((x : ℕ) + 2)).sum := by
          by_contra h0
          have hall := List.sum_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
          have hne : Nat.digits 2 ((x : ℕ) + 2) ≠ [] :=
            Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
          exact Nat.getLast_digit_ne_zero 2 (by omega) (hall _ (List.getLast_mem hne))
        omega
      · have hle := Nat.factorization_factorial_le_div_pred hp_prime ((x : ℕ) + 2)
        have hdiv : ((x : ℕ) + 2) / (p - 1) ≤ ((x : ℕ) + 2) / 2 :=
          Nat.div_le_div_left (by omega) (by omega)
        omega
    exact Nat.not_dvd_of_pos_of_lt hpos hlt

/-! ### Joint-Hypothesis Non-Vacuity Witness (Section 3) -/

private theorem majorizes_four_two_three_three :
    Majorizes (PosSeq.ofList [4, 2]) (PosSeq.ofList [3, 3]) := by
  rw [majorizes_def]
  refine ⟨by simp, fun i hi ↦ ?_, by rw [PosSeq.sum_ofList, PosSeq.sum_ofList]; decide⟩
  simp only [PosSeq.length_ofList, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | i <;>
    first | (simp only [PosSeq.take_ofList, PosSeq.sum_ofList]; decide) | omega

/-- Joint-hypothesis non-vacuity witness for Section 3 Diophantine theorems (`a = [4, 2]`,
`b = [3, 3]`): both sequences are non-increasing with `Majorizes a b`, equal sum, `a ≠ b`, and
strict inequalities for all three sequences of Theorem 3.2. -/
theorem section3_diophantine_nonvacuous :
    let a := PosSeq.ofList [4, 2]
    let b := PosSeq.ofList [3, 3]
    a.IsNonIncreasing ∧ b.IsNonIncreasing ∧ Majorizes a b ∧ a.sum = b.sum ∧ a ≠ b ∧
      a.evalProd factorialDivSelfPow < b.evalProd factorialDivSelfPow ∧
      a.evalProd selfDivFactorialRoot < b.evalProd selfDivFactorialRoot ∧
      b.evalProd selfPowDivFactorialRoot < a.evalProd selfPowDivFactorialRoot := by
  let a := PosSeq.ofList [4, 2]
  let b := PosSeq.ofList [3, 3]
  have ha : a.IsNonIncreasing := by rw [PosSeq.isNonIncreasing_ofList]; decide
  have hb : b.IsNonIncreasing := by rw [PosSeq.isNonIncreasing_ofList]; decide
  have hsum : a.sum = b.sum := by rw [PosSeq.sum_ofList, PosSeq.sum_ofList]; decide
  have hne : a ≠ b := by rw [ne_eq, PosSeq.ext_iff]; decide
  have hab : Majorizes a b := majorizes_four_two_three_three
  refine ⟨ha, hb, hab, hsum, hne,
    lt_of_le_of_ne (prod_le_of_majorizes_of_strictAnti_ratio factorialDivSelfPow_zero
      factorialDivSelfPow_pos strictAnti_ratio_factorialDivSelfPow ha hb hab (Or.inl hsum))
      (fun heq ↦ hne ((thm3_2_part1 ha hb hab).mp heq)),
    lt_of_le_of_ne (prod_le_of_majorizes_of_strictAnti_ratio selfDivFactorialRoot_zero
      selfDivFactorialRoot_pos strictAnti_ratio_selfDivFactorialRoot ha hb hab (Or.inl hsum))
      (fun heq ↦ hne ((thm3_2_part2 ha hb hab hsum).mp heq)),
    lt_of_le_of_ne (prod_ge_of_majorizes_of_strictMono_ratio selfPowDivFactorialRoot_zero
      selfPowDivFactorialRoot_pos strictMono_ratio_selfPowDivFactorialRoot ha hb hab (Or.inl hsum))
      (fun heq ↦ hne ((thm3_2_part3 ha hb hab).mp heq.symm))⟩

/-- Joint-hypothesis non-vacuity witness for Theorem 3.4 and `≥ 2` entry bounds (`a = [4, 2]`,
`b = [3, 3]`): both sequences are non-increasing with `Majorizes a b`, equal length, equal sum,
`a ≠ b`, all entries `≥ 2`, and strict inequalities for both sequences of Theorem 3.4. -/
theorem section3_thm3_4_nonvacuous :
    let a := PosSeq.ofList [4, 2]
    let b := PosSeq.ofList [3, 3]
    a.IsNonIncreasing ∧ b.IsNonIncreasing ∧ Majorizes a b ∧ a.length = b.length ∧
      a.sum = b.sum ∧ a ≠ b ∧ (∀ x ∈ a.toList, 2 ≤ (x : ℕ)) ∧
      (∀ y ∈ b.toList, 2 ≤ (y : ℕ)) ∧
      b.evalSum factorialAddOneRoot < a.evalSum factorialAddOneRoot ∧
      a.evalSum factorialAddTwoRoot < b.evalSum factorialAddTwoRoot := by
  let a := PosSeq.ofList [4, 2]
  let b := PosSeq.ofList [3, 3]
  have ha : a.IsNonIncreasing := by rw [PosSeq.isNonIncreasing_ofList]; decide
  have hb : b.IsNonIncreasing := by rw [PosSeq.isNonIncreasing_ofList]; decide
  have hab : Majorizes a b := majorizes_four_two_three_three
  have hlen : a.length = b.length := by rw [PosSeq.length_ofList, PosSeq.length_ofList]; decide
  have hsum : a.sum = b.sum := by rw [PosSeq.sum_ofList, PosSeq.sum_ofList]; decide
  have hne : a ≠ b := by rw [ne_eq, PosSeq.ext_iff]; decide
  have ha2 : ∀ x ∈ a.toList, 2 ≤ (x : ℕ) := by decide
  have hb2 : ∀ y ∈ b.toList, 2 ≤ (y : ℕ) := by decide
  let f₁ : ℕ → ℝ := fun x ↦ factorialAddOneRoot x - factorialAddOneRoot 0
  have hmono₁ : StrictMono fun x : ℕ ↦ f₁ (x + 1) - f₁ x := by
    simpa [f₁, sub_sub_sub_cancel_right] using strictMono_diff_factorialAddOneRoot
  have hle₁ : b.evalSum factorialAddOneRoot ≤ a.evalSum factorialAddOneRoot := by
    have hle := sum_ge_of_majorizes_of_strictMono_diff
      (f := f₁) (by simp [f₁]) hmono₁ ha hb hab (Or.inl hsum)
    simpa [f₁, evalSum_sub_const, hlen] using hle
  let f₂ : ℕ → ℝ := fun x ↦ factorialAddTwoRoot x - factorialAddTwoRoot 0
  have hanti₂ : StrictAnti fun x : ℕ ↦ f₂ (x + 1) - f₂ x := by
    simpa [f₂, sub_sub_sub_cancel_right] using strictAnti_diff_factorialAddTwoRoot
  have hle₂ : a.evalSum factorialAddTwoRoot ≤ b.evalSum factorialAddTwoRoot := by
    have hle := sum_le_of_majorizes_of_strictAnti_diff
      (f := f₂) (by simp [f₂]) hanti₂ ha hb hab (Or.inl hsum)
    simpa [f₂, evalSum_sub_const, hlen] using hle
  refine ⟨ha, hb, hab, hlen, hsum, hne, ha2, hb2,
    lt_of_le_of_ne hle₁ (fun heq ↦ hne ((thm3_4_part1 ha hb hab).mp heq.symm)),
    lt_of_le_of_ne hle₂ (fun heq ↦ hne ((thm3_4_part2 ha hb hab).mp heq))⟩

end Papers.arxiv_2105_10710
