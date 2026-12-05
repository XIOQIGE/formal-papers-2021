module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roudy El Haddad, "Multiple Sums and
   Partition Identities", arXiv:2102.00821, https://arxiv.org/abs/2102.00821, DOI:
   https://doi.org/10.7546/nntdm.2022.28.2.200-233. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Int.Defs
public import Papers.arxiv_2102_00821.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Variation Formulas for Multiple Sums

This module formalizes all variation formulas and Section 2 examples from Section 2 of
Roudy El Haddad, *Multiple Sums and Partition Identities* (`arXiv:2102.00821v1`).

Starting from the one-step upper-bound recurrence $P_{m,q,n+1} = P_{m,q,n} + a_{(m);n+1}
P_{m-1,q,n}$ (together with its symmetric and recurrent counterparts), we derive the full and
lower-order-truncated variation expansions over arbitrary (non-commutative) semirings using
`List.ofFn` products, their nested recursive Horner-type formulations via `iterVarInner` and
`iterVar`, their commutative `Finset.prod` equivalents, all specialized $m = 2$, $p = 2$, and
$p = m - 2$ examples from Section 2, and a concrete integer evaluation witness.

## Main declarations

- **One-step variation formulas**: `Papers.arxiv_2102_00821.multipleSum_succ_right`,
  `Papers.arxiv_2102_00821.multipleSum_succ_right_of_le`,
  `Papers.arxiv_2102_00821.symmMultipleSum_succ_right`,
  `Papers.arxiv_2102_00821.recurrentSum_succ_right`.
- **Full and truncated variation formulas (`List.ofFn` and `Finset.prod`)**:
  `Papers.arxiv_2102_00821.multipleSum_succ_eq_sum`,
  `Papers.arxiv_2102_00821.multipleSum_succ_eq_sum_comm`,
  `Papers.arxiv_2102_00821.symmMultipleSum_succ_eq_sum`,
  `Papers.arxiv_2102_00821.symmMultipleSum_succ_eq_sum_comm`,
  `Papers.arxiv_2102_00821.multipleSum_succ_eq_sum_ge`,
  `Papers.arxiv_2102_00821.multipleSum_succ_eq_sum_ge_comm`,
  `Papers.arxiv_2102_00821.symmMultipleSum_succ_eq_sum_ge`,
  `Papers.arxiv_2102_00821.symmMultipleSum_succ_eq_sum_ge_comm`.
- **Nested recursive variation formulas**: `Papers.arxiv_2102_00821.iterVarInner`,
  `Papers.arxiv_2102_00821.iterVar`,
  `Papers.arxiv_2102_00821.iterVarInner_eq_multipleSum`,
  `Papers.arxiv_2102_00821.multipleSum_succ_eq_iterVar_zero`,
  `Papers.arxiv_2102_00821.symmMultipleSum_succ_eq_iterVar_zero`,
  `Papers.arxiv_2102_00821.multipleSum_succ_eq_iterVar`,
  `Papers.arxiv_2102_00821.multipleSum_succ_eq_iterVarInner`,
  `Papers.arxiv_2102_00821.multipleSum_succ_sub_eq_iterVarInner`,
  `Papers.arxiv_2102_00821.symmMultipleSum_succ_eq_iterVar`,
  `Papers.arxiv_2102_00821.symmMultipleSum_succ_eq_iterVarInner`,
  `Papers.arxiv_2102_00821.symmMultipleSum_succ_sub_eq_iterVarInner`.
- **Section 2 examples and witness**: `Papers.arxiv_2102_00821.multipleSum_two_succ_eq`,
  `Papers.arxiv_2102_00821.multipleSum_two_succ_sub`,
  `Papers.arxiv_2102_00821.symmMultipleSum_two_succ_eq`,
  `Papers.arxiv_2102_00821.symmMultipleSum_two_succ_sub`,
  `Papers.arxiv_2102_00821.multipleSum_two_succ_eq_bracket`,
  `Papers.arxiv_2102_00821.multipleSum_two_succ_sub_bracket`,
  `Papers.arxiv_2102_00821.symmMultipleSum_two_succ_eq_bracket`,
  `Papers.arxiv_2102_00821.symmMultipleSum_two_succ_sub_bracket`,
  `Papers.arxiv_2102_00821.symmMultipleSum_succ_eq_sum_two`,
  `Papers.arxiv_2102_00821.symmMultipleSum_succ_eq_sum_two_comm`,
  `Papers.arxiv_2102_00821.symmMultipleSum_succ_eq_of_sub_two`,
  `Papers.arxiv_2102_00821.symmMultipleSum_succ_sub_eq_of_sub_two`,
  `Papers.arxiv_2102_00821.symmMultipleSum_succ_eq_of_sub_two_bracket`,
  `Papers.arxiv_2102_00821.symmMultipleSum_succ_sub_eq_of_sub_two_bracket`,
  `Papers.arxiv_2102_00821.multipleSum_int_witness`.

## Source correspondence

Source file: `Multiple_Sums_Arxiv.tex` (`arXiv:2102.00821v1`),
Section 2 (``, `lines 132–421`):

- Lemma 2.1 (``, `lines 137–151`): `multipleSum_succ_right`,
  `multipleSum_succ_right_of_le`.
- Theorem 2.1 (``, `lines 154–209`): `multipleSum_succ_eq_sum`,
  `multipleSum_succ_eq_sum_comm`.
- Corollary 2.1 (``, `lines 211–222`): `symmMultipleSum_succ_eq_sum`,
  `symmMultipleSum_succ_eq_sum_comm`.
- Example (`m = 2`, `lines 223–239`): `multipleSum_two_succ_eq`, `multipleSum_two_succ_sub`,
  `symmMultipleSum_two_succ_eq`, `symmMultipleSum_two_succ_sub`.
- Theorem 2.2 (``, `lines 243–284`): `multipleSum_succ_eq_iterVar_zero`.
- Corollary 2.2 (``, `lines 286–300`):
  `symmMultipleSum_succ_eq_iterVar_zero`.
- Example (`m = 2` bracketed, `lines 301–317`): `multipleSum_two_succ_eq_bracket`,
  `multipleSum_two_succ_sub_bracket`, `symmMultipleSum_two_succ_eq_bracket`,
  `symmMultipleSum_two_succ_sub_bracket`.
- Theorem 2.3 (``, `lines 321–357`): `multipleSum_succ_eq_sum_ge`,
  `multipleSum_succ_eq_sum_ge_comm`.
- Corollary 2.3 (``, `lines 359–372`): `symmMultipleSum_succ_eq_sum_ge`,
  `symmMultipleSum_succ_eq_sum_ge_comm`.
- Examples (`p = 2` and `p = m - 2`, `lines 373–389`): `symmMultipleSum_succ_eq_sum_two`,
  `symmMultipleSum_succ_eq_sum_two_comm`, `symmMultipleSum_succ_eq_of_sub_two`,
  `symmMultipleSum_succ_sub_eq_of_sub_two`.
- Theorem 2.4 (``, `lines 393–407`): `multipleSum_succ_eq_iterVar`,
  `multipleSum_succ_eq_iterVarInner`, `multipleSum_succ_sub_eq_iterVarInner`.
- Corollary 2.4 (``, `lines 409–413`): `symmMultipleSum_succ_eq_iterVar`,
  `symmMultipleSum_succ_eq_iterVarInner`, `symmMultipleSum_succ_sub_eq_iterVarInner`.
- Example (`p = m - 2` bracketed, `lines 414–421`): `symmMultipleSum_succ_eq_of_sub_two_bracket`,
  `symmMultipleSum_succ_sub_eq_of_sub_two_bracket`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_00821

open scoped Papers.arxiv_2102_00821

/-! ### Variation formulas over semirings -/

section Semiring

variable {R : Type*} [Semiring R]

/-- One-step upper-bound variation formula for general multiple sums: for $1 \le m$ and
$q \le n + 1$, $P_{m,q,n+1} = P_{m,q,n} + a_{(m);n+1} P_{m-1,q,n}$. -/
theorem multipleSum_succ_right {m q n : ℕ} (hm : 1 ≤ m) (hq : q ≤ n + 1) (a : ℕ → ℕ → R) :
    multipleSum m q (n + 1) a =
      multipleSum m q n a + a m (n + 1) * multipleSum (m - 1) q n a := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    by_cases hqm : q + m ≤ n + 1
    · rw [multipleSum_succ, multipleSum_succ, sum_Icc_succ_top hqm, Nat.add_sub_cancel]
    · have hm1 : 1 ≤ m := by omega
      rw [multipleSum_eq_zero_of_lt (by omega) (by omega),
        multipleSum_eq_zero_of_lt (by omega) (by omega),
        multipleSum_eq_zero_of_lt hm1 (by omega), mul_zero, add_zero]

/-- Specialization of `multipleSum_succ_right` under the non-empty-sum hypothesis
$q + m - 1 \le n$ with $1 \le m$. -/
theorem multipleSum_succ_right_of_le {m q n : ℕ} (hm : 1 ≤ m) (hn : q + m - 1 ≤ n)
    (a : ℕ → ℕ → R) :
    multipleSum m q (n + 1) a =
      multipleSum m q n a + a m (n + 1) * multipleSum (m - 1) q n a :=
  multipleSum_succ_right hm (by omega) a

/-- One-step upper-bound variation formula for symmetric multiple sums when $1 \le m$ and
$q \le n + 1$. -/
theorem symmMultipleSum_succ_right {m q n : ℕ} (hm : 1 ≤ m) (hq : q ≤ n + 1) (a : ℕ → R) :
    symmMultipleSum m q (n + 1) a =
      symmMultipleSum m q n a + a (n + 1) * symmMultipleSum (m - 1) q n a := by
  simp only [symmMultipleSum_def]
  exact multipleSum_succ_right hm hq (fun _ k ↦ a k)

/-- One-step upper-bound variation formula for recurrent sums when $1 \le m$ and $q \le n + 1$. -/
theorem recurrentSum_succ_right {m q n : ℕ} (hm : 1 ≤ m) (hq : q ≤ n + 1) (a : ℕ → R) :
    recurrentSum m q (n + 1) a =
      recurrentSum m q n a + a (n + 1) * recurrentSum (m - 1) q (n + 1) a := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [recurrentSum_succ, Nat.add_sub_cancel, sum_Icc_succ_top hq]

/-- Full expansion of $P_{m,q,n+1}$ in terms of $P_{k,q,n+k-m}$ for $0 \le k \le m$ over any
semiring, with ordered non-commutative products represented via `List.ofFn`. -/
theorem multipleSum_succ_eq_sum {m q n : ℕ} (hn : q + m ≤ n + 1) (a : ℕ → ℕ → R) :
    multipleSum m q (n + 1) a =
      ∑ k ∈ Finset.range (m + 1),
        (List.ofFn fun j : Fin (m - k) ↦ a (m - j.val) (n + 1 - j.val)).prod *
          multipleSum k q (n + k - m) a := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      rw [multipleSum_succ_right (by omega) (by omega), Finset.sum_range_succ,
        Finset.sum_range_one]
      simp [add_comm]
    | succ m =>
      have hn1 : 1 ≤ n := by omega
      have hpred : (n - 1) + 1 = n := by omega
      have hih :
          multipleSum (m + 1) q n a =
            ∑ k ∈ Finset.range (m + 2),
              (List.ofFn fun j : Fin (m + 1 - k) ↦
                  a (m + 1 - j.val) ((n - 1) + 1 - j.val)).prod *
                multipleSum k q ((n - 1) + k - (m + 1)) a := by
        simpa [hpred] using ih (n := n - 1) (by omega)
      rw [multipleSum_succ_right (by omega) (by omega), Nat.add_sub_cancel, hih, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_range_succ]
      have htop :
          (List.ofFn fun j : Fin (m + 2 - (m + 2)) ↦
              a (m + 2 - j.val) (n + 1 - j.val)).prod *
            multipleSum (m + 2) q (n + (m + 2) - (m + 2)) a =
          multipleSum (m + 2) q n a := by
        have hsub2 : n + (m + 2) - (m + 2) = n := by omega
        simp [hsub2]
      rw [htop, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [← mul_assoc]
      have hprod :
          (List.ofFn fun j : Fin (m + 2 - k) ↦ a (m + 2 - j.val) (n + 1 - j.val)).prod =
            a (m + 2) (n + 1) *
              (List.ofFn fun j : Fin (m + 1 - k) ↦
                a (m + 1 - j.val) ((n - 1) + 1 - j.val)).prod := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : m + 2 - k ≠ 0) with ⟨d, hd⟩
        have hd' : m + 1 - k = d := by omega
        rw [hd, hd', List.ofFn_succ, List.prod_cons]
        congr 1
        simp only [Fin.val_succ, hpred]
        congr 2
        funext j
        have h1 : m + 2 - (j.val + 1) = m + 1 - j.val := by omega
        have h2 : n + 1 - (j.val + 1) = n - j.val := by omega
        rw [h1, h2]
      have hms :
          multipleSum k q ((n - 1) + k - (m + 1)) a = multipleSum k q (n + k - (m + 2)) a := by
        cases k with
        | zero => simp
        | succ k =>
          have h1 : (n - 1) + (k + 1) = n + k := by
            rw [← add_assoc, Nat.add_right_comm (n - 1) k 1, hpred]
          have h2 : n + (k + 1) - (m + 2) = n + k - (m + 1) := by omega
          rw [h1, h2]
      rw [hprod, hms]

/-- Full expansion of the symmetric multiple sum $\hat{P}_{m,q,n+1}$ in terms of
$\hat{P}_{k,q,n+k-m}$ for $0 \le k \le m$ over any semiring. -/
theorem symmMultipleSum_succ_eq_sum {m q n : ℕ} (hn : q + m ≤ n + 1) (a : ℕ → R) :
    symmMultipleSum m q (n + 1) a =
      ∑ k ∈ Finset.range (m + 1),
        (List.ofFn fun j : Fin (m - k) ↦ a (n + 1 - j.val)).prod *
          symmMultipleSum k q (n + k - m) a := by
  simp only [symmMultipleSum_def]
  exact multipleSum_succ_eq_sum hn (fun _ k ↦ a k)

/-- Truncated expansion of $P_{m,q,n+1}$ stopping at order $p \le m$, expressing $P_{m,q,n+1}$ in
terms of $P_{k,q,n+k-m}$ for $p + 1 \le k \le m$ together with $P_{p,q,n+p+1-m}$. -/
theorem multipleSum_succ_eq_sum_ge {m q n p : ℕ} (hn : q + m ≤ n + 1) (hp : p ≤ m)
    (a : ℕ → ℕ → R) :
    multipleSum m q (n + 1) a =
      (∑ k ∈ Finset.Icc (p + 1) m,
        (List.ofFn fun j : Fin (m - k) ↦ a (m - j.val) (n + 1 - j.val)).prod *
          multipleSum k q (n + k - m) a) +
        (List.ofFn fun j : Fin (m - p) ↦ a (m - j.val) (n + 1 - j.val)).prod *
          multipleSum p q (n + p + 1 - m) a := by
  rw [multipleSum_succ_eq_sum hn]
  have hsplit : Finset.range (m + 1) = Finset.range (p + 1) ∪ Finset.Icc (p + 1) m := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range (p + 1)) (Finset.Icc (p + 1) m) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1
    rw [Finset.mem_Icc] at hk2
    omega
  rw [hsplit, Finset.sum_union hdisj, add_comm]
  congr 1
  cases p with
  | zero =>
    rw [Finset.sum_range_one]
    simp
  | succ p =>
    have hm_le : m ≤ n + (p + 1) := by omega
    have hnp : n + (p + 1) + 1 - m = (n + (p + 1) - m) + 1 := by omega
    have hqm' : q + (p + 1) ≤ (n + (p + 1) - m) + 1 := by omega
    rw [hnp, multipleSum_succ_eq_sum hqm', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [← mul_assoc]
    have h1 : n + (p + 1) - m + k = n + (p + 1) + k - m := (Nat.sub_add_comm hm_le).symm
    have h2 : n + (p + 1) + k - m - (p + 1) = n + (p + 1) + k - (p + 1) - m :=
      Nat.sub_right_comm _ _ _
    have h3 : n + (p + 1) + k - (p + 1) = n + k := by omega
    rw [h1, h2, h3]
    congr 1
    rw [← List.prod_append]
    congr 1
    refine List.ext_getElem ?_ fun j hj1 hj2 ↦ ?_
    · simp only [List.length_ofFn, List.length_append]
      omega
    · rw [List.getElem_ofFn]
      by_cases hjm : j < m - (p + 1)
      · rw [List.getElem_append_left (by simpa using hjm), List.getElem_ofFn]
      · rw [List.getElem_append_right (by simpa using Nat.not_lt.mp hjm), List.getElem_ofFn]
        simp only [List.length_ofFn]
        have h1 : m - j = p + 1 - (j - (m - (p + 1))) := by omega
        have h2 : n + 1 - j = (n + (p + 1) - m) + 1 - (j - (m - (p + 1))) := by omega
        rw [h1, h2]

/-- Truncated expansion of the symmetric multiple sum $\hat{P}_{m,q,n+1}$ stopping at order
$p \le m$ over any semiring. -/
theorem symmMultipleSum_succ_eq_sum_ge {m q n p : ℕ} (hn : q + m ≤ n + 1) (hp : p ≤ m)
    (a : ℕ → R) :
    symmMultipleSum m q (n + 1) a =
      (∑ k ∈ Finset.Icc (p + 1) m,
        (List.ofFn fun j : Fin (m - k) ↦ a (n + 1 - j.val)).prod *
          symmMultipleSum k q (n + k - m) a) +
        (List.ofFn fun j : Fin (m - p) ↦ a (n + 1 - j.val)).prod *
          symmMultipleSum p q (n + p + 1 - m) a := by
  simp only [symmMultipleSum_def]
  exact multipleSum_succ_eq_sum_ge hn hp (fun _ k ↦ a k)

/-- Inner Horner-like accumulator for the recursive variation formula of order $m$ starting from
lower order $p$: step $0$ starts at $P_{p,q,n+p+1-m}$, and step $d + 1$ forms
$a_{(p+d+1);n+p+d+2-m} \cdot (\text{step } d) + P_{p+d+1,q,n+p+d+1-m}$. -/
def iterVarInner (a : ℕ → ℕ → R) (q n m p : ℕ) : ℕ → R
  | 0 => multipleSum p q (n + p + 1 - m) a
  | d + 1 =>
    a (p + d + 1) (n + p + d + 2 - m) * iterVarInner a q n m p d +
      multipleSum (p + d + 1) q (n + p + d + 1 - m) a

/-- Structural unfolding equation for `iterVarInner`. -/
theorem iterVarInner_def (a : ℕ → ℕ → R) (q n m p d : ℕ) :
    iterVarInner a q n m p d =
      match d with
      | 0 => multipleSum p q (n + p + 1 - m) a
      | d + 1 =>
        a (p + d + 1) (n + p + d + 2 - m) * iterVarInner a q n m p d +
          multipleSum (p + d + 1) q (n + p + d + 1 - m) a := by
  cases d <;> rfl

/-- Base step of `iterVarInner` at $d = 0$. -/
@[simp, grind =]
theorem iterVarInner_zero (a : ℕ → ℕ → R) (q n m p : ℕ) :
    iterVarInner a q n m p 0 = multipleSum p q (n + p + 1 - m) a := by rfl

/-- Recursive step of `iterVarInner` at $d + 1$. -/
theorem iterVarInner_succ (a : ℕ → ℕ → R) (q n m p d : ℕ) :
    iterVarInner a q n m p (d + 1) =
      a (p + d + 1) (n + p + d + 2 - m) * iterVarInner a q n m p d +
        multipleSum (p + d + 1) q (n + p + d + 1 - m) a := by rfl

/-- Nested recursive variation expression for $P_{m,q,n+1}$ starting from order $p$, obtained by
running `iterVarInner` for $m - p$ steps. -/
def iterVar (a : ℕ → ℕ → R) (q n m p : ℕ) : R :=
  iterVarInner a q n m p (m - p)

/-- Unfolding equation for `iterVar`. -/
theorem iterVar_def (a : ℕ → ℕ → R) (q n m p : ℕ) :
    iterVar a q n m p = iterVarInner a q n m p (m - p) := by rfl

/-- At $p = m$, `iterVar a q n m m` simplifies directly to $P_{m,q,n+1}$. -/
@[simp, grind =]
theorem iterVar_self (a : ℕ → ℕ → R) (q n m : ℕ) :
    iterVar a q n m m = multipleSum m q (n + 1) a := by
  simp only [iterVar_def, Nat.sub_self, iterVarInner_zero]
  have hnm : n + m + 1 - m = n + 1 := by omega
  rw [hnm]

/-- For $p < m$, `iterVar a q n m p` peels off the outer bracket
$a_{(m);n+1} \cdot \mathrm{iterVarInner}(m - p - 1) + P_{m,q,n}$. -/
theorem iterVar_of_lt {m p : ℕ} (hp : p < m) (a : ℕ → ℕ → R) (q n : ℕ) :
    iterVar a q n m p =
      a m (n + 1) * iterVarInner a q n m p (m - p - 1) + multipleSum m q n a := by
  rw [iterVar_def]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m - p ≠ 0) with ⟨d, hd⟩
  have hd' : m - p - 1 = d := by omega
  have hpd1 : p + d + 1 = m := by omega
  have hnp2 : n + p + d + 2 - m = n + 1 := by omega
  have hnp1 : n + p + d + 1 - m = n := by omega
  rw [hd', hd, iterVarInner_succ, hpd1, hnp2, hnp1]

/-- Each intermediate stage $d$ of `iterVarInner` collapses via the one-step variation identity to
$P_{p+d,q,n+p+d+1-m}$ whenever $q + m \le n + 1$. -/
theorem iterVarInner_eq_multipleSum {q n m : ℕ} (hn : q + m ≤ n + 1) (a : ℕ → ℕ → R)
    (p d : ℕ) :
    iterVarInner a q n m p d = multipleSum (p + d) q (n + p + d + 1 - m) a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [iterVarInner_succ, ih]
    have hstep : n + p + d + 2 - m = (n + p + d + 1 - m) + 1 := by omega
    have h2 : n + p + (d + 1) + 1 - m = (n + p + d + 1 - m) + 1 := by omega
    have hord : p + (d + 1) = p + d + 1 := by omega
    have hr := multipleSum_succ_right (m := p + d + 1) (q := q) (n := n + p + d + 1 - m)
      (by omega) (by omega) a
    simp only [Nat.add_sub_cancel] at hr
    rw [hstep, h2, hord, add_comm, ← hr]

/-- General nested recursive variation formula: for $q + m \le n + 1$ and $p \le m$,
$P_{m,q,n+1}$ equals the nested Horner-like expression `iterVar a q n m p`. -/
theorem multipleSum_succ_eq_iterVar {m q n p : ℕ} (hn : q + m ≤ n + 1) (hp : p ≤ m)
    (a : ℕ → ℕ → R) :
    multipleSum m q (n + 1) a = iterVar a q n m p := by
  rw [iterVar_def, iterVarInner_eq_multipleSum hn]
  have hpm : p + (m - p) = m := by omega
  have hnm : n + p + (m - p) + 1 - m = n + 1 := by omega
  rw [hpm, hnm]

/-- Explicit outer-bracket form of the general nested recursive variation formula when $p < m$. -/
theorem multipleSum_succ_eq_iterVarInner {m q n p : ℕ} (hn : q + m ≤ n + 1) (hp : p < m)
    (a : ℕ → ℕ → R) :
    multipleSum m q (n + 1) a =
      a m (n + 1) * iterVarInner a q n m p (m - p - 1) + multipleSum m q n a := by
  rw [multipleSum_succ_eq_iterVar hn (Nat.le_of_lt hp), iterVar_of_lt hp]

/-- Symmetric specialization of the general nested recursive variation formula for $p \le m$. -/
theorem symmMultipleSum_succ_eq_iterVar {m q n p : ℕ} (hn : q + m ≤ n + 1) (hp : p ≤ m)
    (a : ℕ → R) :
    symmMultipleSum m q (n + 1) a = iterVar (fun _ k ↦ a k) q n m p := by
  simp only [symmMultipleSum_def]
  exact multipleSum_succ_eq_iterVar hn hp (fun _ k ↦ a k)

/-- Explicit outer-bracket symmetric form of the nested recursive variation formula when $p < m$.
-/
theorem symmMultipleSum_succ_eq_iterVarInner {m q n p : ℕ} (hn : q + m ≤ n + 1) (hp : p < m)
    (a : ℕ → R) :
    symmMultipleSum m q (n + 1) a =
      a (n + 1) * iterVarInner (fun _ k ↦ a k) q n m p (m - p - 1) +
        symmMultipleSum m q n a := by
  simp only [symmMultipleSum_def]
  exact multipleSum_succ_eq_iterVarInner hn hp (fun _ k ↦ a k)

/-- Full nested recursive variation formula starting from $P_{0,q,n+1-m} = 1$: for
$q + m \le n + 1$, $P_{m,q,n+1} = \mathrm{iterVar}\,a\,q\,n\,m\,0$. -/
theorem multipleSum_succ_eq_iterVar_zero {m q n : ℕ} (hn : q + m ≤ n + 1) (a : ℕ → ℕ → R) :
    multipleSum m q (n + 1) a = iterVar a q n m 0 :=
  multipleSum_succ_eq_iterVar hn (Nat.zero_le m) a

/-- Symmetric specialization of the nested recursive variation formula starting from order $0$. -/
theorem symmMultipleSum_succ_eq_iterVar_zero {m q n : ℕ} (hn : q + m ≤ n + 1) (a : ℕ → R) :
    symmMultipleSum m q (n + 1) a = iterVar (fun _ k ↦ a k) q n m 0 :=
  symmMultipleSum_succ_eq_iterVar hn (Nat.zero_le m) a

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- Difference form of the nested recursive variation formula over any ring when $p < m$. -/
theorem multipleSum_succ_sub_eq_iterVarInner {m q n p : ℕ} (hn : q + m ≤ n + 1) (hp : p < m)
    (a : ℕ → ℕ → R) :
    multipleSum m q (n + 1) a - multipleSum m q n a =
      a m (n + 1) * iterVarInner a q n m p (m - p - 1) :=
  sub_eq_of_eq_add (multipleSum_succ_eq_iterVarInner hn hp a)

/-- Difference form of the symmetric nested recursive variation formula over any ring when
$p < m$. -/
theorem symmMultipleSum_succ_sub_eq_iterVarInner {m q n p : ℕ} (hn : q + m ≤ n + 1) (hp : p < m)
    (a : ℕ → R) :
    symmMultipleSum m q (n + 1) a - symmMultipleSum m q n a =
      a (n + 1) * iterVarInner (fun _ k ↦ a k) q n m p (m - p - 1) :=
  sub_eq_of_eq_add (symmMultipleSum_succ_eq_iterVarInner hn hp a)

end Ring

/-! ### Commutative-semiring product forms -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Commutative-semiring form of `multipleSum_succ_eq_sum` using `Finset.prod` over
`Finset.range (m - k)`. -/
theorem multipleSum_succ_eq_sum_comm {m q n : ℕ} (hn : q + m ≤ n + 1) (a : ℕ → ℕ → R) :
    multipleSum m q (n + 1) a =
      ∑ k ∈ Finset.range (m + 1),
        (∏ j ∈ Finset.range (m - k), a (m - j) (n + 1 - j)) *
          multipleSum k q (n + k - m) a := by
  rw [multipleSum_succ_eq_sum hn]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [List.prod_ofFn, ← Fin.prod_univ_eq_prod_range (fun j ↦ a (m - j) (n + 1 - j))]

/-- Commutative-semiring form of `symmMultipleSum_succ_eq_sum` using `Finset.prod` over
`Finset.range (m - k)`. -/
theorem symmMultipleSum_succ_eq_sum_comm {m q n : ℕ} (hn : q + m ≤ n + 1) (a : ℕ → R) :
    symmMultipleSum m q (n + 1) a =
      ∑ k ∈ Finset.range (m + 1),
        (∏ j ∈ Finset.range (m - k), a (n + 1 - j)) *
          symmMultipleSum k q (n + k - m) a := by
  simp only [symmMultipleSum_def]
  exact multipleSum_succ_eq_sum_comm hn (fun _ k ↦ a k)

/-- Commutative-semiring form of `multipleSum_succ_eq_sum_ge` using `Finset.prod`. -/
theorem multipleSum_succ_eq_sum_ge_comm {m q n p : ℕ} (hn : q + m ≤ n + 1) (hp : p ≤ m)
    (a : ℕ → ℕ → R) :
    multipleSum m q (n + 1) a =
      (∑ k ∈ Finset.Icc (p + 1) m,
        (∏ j ∈ Finset.range (m - k), a (m - j) (n + 1 - j)) *
          multipleSum k q (n + k - m) a) +
        (∏ j ∈ Finset.range (m - p), a (m - j) (n + 1 - j)) *
          multipleSum p q (n + p + 1 - m) a := by
  rw [multipleSum_succ_eq_sum_ge hn hp]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [List.prod_ofFn, ← Fin.prod_univ_eq_prod_range (fun j ↦ a (m - j) (n + 1 - j))]
  · rw [List.prod_ofFn, ← Fin.prod_univ_eq_prod_range (fun j ↦ a (m - j) (n + 1 - j))]

/-- Commutative-semiring form of `symmMultipleSum_succ_eq_sum_ge` using `Finset.prod`. -/
theorem symmMultipleSum_succ_eq_sum_ge_comm {m q n p : ℕ} (hn : q + m ≤ n + 1) (hp : p ≤ m)
    (a : ℕ → R) :
    symmMultipleSum m q (n + 1) a =
      (∑ k ∈ Finset.Icc (p + 1) m,
        (∏ j ∈ Finset.range (m - k), a (n + 1 - j)) *
          symmMultipleSum k q (n + k - m) a) +
        (∏ j ∈ Finset.range (m - p), a (n + 1 - j)) *
          symmMultipleSum p q (n + p + 1 - m) a := by
  simp only [symmMultipleSum_def]
  exact multipleSum_succ_eq_sum_ge_comm hn hp (fun _ k ↦ a k)

end CommSemiring

/-! ### Specialized Section 2 examples -/

section Examples

section SemiringExamples

variable {R : Type*} [Semiring R]

/-- Bracketed $m = 2$ variation identity for two distinct sequences over any semiring:
$P_{2,q,n+1} = P_{2,q,n} + b_{n+1} \bigl(\sum_{N_1=q}^{n-1} a_{N_1} + a_n\bigr)$ when
$q + 1 \le n$. -/
theorem multipleSum_two_succ_eq_bracket {q n : ℕ} (hn : q + 1 ≤ n) (a b : ℕ → R) :
    multipleSum 2 q (n + 1) (fun i k ↦ if i = 1 then a k else b k) =
      multipleSum 2 q n (fun i k ↦ if i = 1 then a k else b k) +
        b (n + 1) * ((∑ k ∈ Finset.Icc q (n - 1), a k) + a n) := by
  have h := multipleSum_succ_eq_iterVarInner (m := 2) (q := q) (n := n) (p := 0)
    (by omega) (by omega) (fun i k ↦ if i = 1 then a k else b k)
  rw [h, add_comm]
  congr 1
  simp only [show 2 - 0 - 1 = 1 by rfl, iterVarInner_succ, iterVarInner_zero, multipleSum_zero]
  simp only [show (2 : ℕ) = 1 + 1 by rfl, show (0 : ℕ) + 0 + 1 = 1 by rfl,
    show n + 0 + 0 + 2 - 2 = n by omega, show n + 0 + 0 + 1 - 2 = n - 1 by omega]
  simp [multipleSum_one_eq_sum, add_comm]

/-- Expanded $m = 2$ variation identity for two distinct sequences over any semiring when
$q + 1 \le n$. -/
theorem multipleSum_two_succ_eq {q n : ℕ} (hn : q + 1 ≤ n) (a b : ℕ → R) :
    multipleSum 2 q (n + 1) (fun i k ↦ if i = 1 then a k else b k) =
      multipleSum 2 q n (fun i k ↦ if i = 1 then a k else b k) +
        b (n + 1) * (∑ k ∈ Finset.Icc q (n - 1), a k) + b (n + 1) * a n := by
  rw [multipleSum_two_succ_eq_bracket hn, mul_add, add_assoc]

/-- Bracketed $m = 2$ variation identity for a single sequence over any semiring when
$q + 1 \le n$. -/
theorem symmMultipleSum_two_succ_eq_bracket {q n : ℕ} (hn : q + 1 ≤ n) (a : ℕ → R) :
    symmMultipleSum 2 q (n + 1) a =
      symmMultipleSum 2 q n a + a (n + 1) * ((∑ k ∈ Finset.Icc q (n - 1), a k) + a n) := by
  simp only [symmMultipleSum_def]
  simpa using multipleSum_two_succ_eq_bracket hn a a

/-- Expanded $m = 2$ variation identity for a single sequence over any semiring when
$q + 1 \le n$. -/
theorem symmMultipleSum_two_succ_eq {q n : ℕ} (hn : q + 1 ≤ n) (a : ℕ → R) :
    symmMultipleSum 2 q (n + 1) a =
      symmMultipleSum 2 q n a +
        a (n + 1) * (∑ k ∈ Finset.Icc q (n - 1), a k) + a (n + 1) * a n := by
  rw [symmMultipleSum_two_succ_eq_bracket hn, mul_add, add_assoc]

/-- Truncated variation identity for $\hat{P}_{m,q,n+1}$ specialized at lower order $p = 2$ over
any semiring, with non-commutative products via `List.ofFn`. -/
theorem symmMultipleSum_succ_eq_sum_two {m q n : ℕ} (hm : 2 ≤ m) (hn : q + m ≤ n + 1)
    (a : ℕ → R) :
    symmMultipleSum m q (n + 1) a =
      (∑ k ∈ Finset.Icc 3 m,
        (List.ofFn fun j : Fin (m - k) ↦ a (n + 1 - j.val)).prod *
          symmMultipleSum k q (n + k - m) a) +
        (List.ofFn fun j : Fin (m - 2) ↦ a (n + 1 - j.val)).prod *
          symmMultipleSum 2 q (n + 3 - m) a := by
  simpa using symmMultipleSum_succ_eq_sum_ge hn hm a

/-- Bracketed variation identity for $\hat{P}_{m,q,n+1}$ specialized at $p = m - 2$ when $2 \le m$
and $q + m \le n + 1$ over any semiring. -/
theorem symmMultipleSum_succ_eq_of_sub_two_bracket {m q n : ℕ} (hm : 2 ≤ m) (hn : q + m ≤ n + 1)
    (a : ℕ → R) :
    symmMultipleSum m q (n + 1) a =
      symmMultipleSum m q n a +
        a (n + 1) *
          (symmMultipleSum (m - 1) q (n - 1) a + a n * symmMultipleSum (m - 2) q (n - 1) a) := by
  have hp : m - 2 < m := by omega
  have h := symmMultipleSum_succ_eq_iterVarInner hn hp a
  rw [h, add_comm]
  congr 1
  have hd : m - (m - 2) - 1 = 1 := by omega
  have h1 : m - 2 + 0 + 1 = m - 1 := by omega
  have h2 : n + (m - 2) + 0 + 2 - m = n := by omega
  have h3 : n + (m - 2) + 0 + 1 - m = n - 1 := by omega
  rw [hd, iterVarInner_succ, iterVarInner_zero, h1, h2, h3]
  simp only [symmMultipleSum_def, add_comm]

/-- Expanded variation identity for $\hat{P}_{m,q,n+1}$ specialized at $p = m - 2$ when $2 \le m$
and $q + m \le n + 1$ over any semiring. -/
theorem symmMultipleSum_succ_eq_of_sub_two {m q n : ℕ} (hm : 2 ≤ m) (hn : q + m ≤ n + 1)
    (a : ℕ → R) :
    symmMultipleSum m q (n + 1) a =
      symmMultipleSum m q n a +
        a (n + 1) * symmMultipleSum (m - 1) q (n - 1) a +
        (a (n + 1) * a n) * symmMultipleSum (m - 2) q (n - 1) a := by
  rw [symmMultipleSum_succ_eq_of_sub_two_bracket hm hn, mul_add, mul_assoc, add_assoc]

end SemiringExamples

section RingExamples

variable {R : Type*} [Ring R]

/-- Difference form of `multipleSum_two_succ_eq` over any ring. -/
theorem multipleSum_two_succ_sub {q n : ℕ} (hn : q + 1 ≤ n) (a b : ℕ → R) :
    multipleSum 2 q (n + 1) (fun i k ↦ if i = 1 then a k else b k) -
        multipleSum 2 q n (fun i k ↦ if i = 1 then a k else b k) =
      b (n + 1) * (∑ k ∈ Finset.Icc q (n - 1), a k) + b (n + 1) * a n := by
  rw [multipleSum_two_succ_eq hn, add_assoc]
  exact add_sub_cancel_left _ _

/-- Difference form of `symmMultipleSum_two_succ_eq` over any ring. -/
theorem symmMultipleSum_two_succ_sub {q n : ℕ} (hn : q + 1 ≤ n) (a : ℕ → R) :
    symmMultipleSum 2 q (n + 1) a - symmMultipleSum 2 q n a =
      a (n + 1) * (∑ k ∈ Finset.Icc q (n - 1), a k) + a (n + 1) * a n := by
  rw [symmMultipleSum_two_succ_eq hn, add_assoc]
  exact add_sub_cancel_left _ _

/-- Difference form of `multipleSum_two_succ_eq_bracket` over any ring. -/
theorem multipleSum_two_succ_sub_bracket {q n : ℕ} (hn : q + 1 ≤ n) (a b : ℕ → R) :
    multipleSum 2 q (n + 1) (fun i k ↦ if i = 1 then a k else b k) -
        multipleSum 2 q n (fun i k ↦ if i = 1 then a k else b k) =
      b (n + 1) * ((∑ k ∈ Finset.Icc q (n - 1), a k) + a n) :=
  (sub_eq_of_eq_add ((add_comm _ _).trans (multipleSum_two_succ_eq_bracket hn a b).symm).symm)

/-- Difference form of `symmMultipleSum_two_succ_eq_bracket` over any ring. -/
theorem symmMultipleSum_two_succ_sub_bracket {q n : ℕ} (hn : q + 1 ≤ n) (a : ℕ → R) :
    symmMultipleSum 2 q (n + 1) a - symmMultipleSum 2 q n a =
      a (n + 1) * ((∑ k ∈ Finset.Icc q (n - 1), a k) + a n) :=
  (sub_eq_of_eq_add ((add_comm _ _).trans (symmMultipleSum_two_succ_eq_bracket hn a).symm).symm)

/-- Difference form of `symmMultipleSum_succ_eq_of_sub_two` over any ring. -/
theorem symmMultipleSum_succ_sub_eq_of_sub_two {m q n : ℕ} (hm : 2 ≤ m) (hn : q + m ≤ n + 1)
    (a : ℕ → R) :
    symmMultipleSum m q (n + 1) a - symmMultipleSum m q n a =
      a (n + 1) * symmMultipleSum (m - 1) q (n - 1) a +
        (a (n + 1) * a n) * symmMultipleSum (m - 2) q (n - 1) a := by
  rw [symmMultipleSum_succ_eq_of_sub_two hm hn, add_assoc]
  exact add_sub_cancel_left _ _

/-- Difference form of `symmMultipleSum_succ_eq_of_sub_two_bracket` over any ring. -/
theorem symmMultipleSum_succ_sub_eq_of_sub_two_bracket {m q n : ℕ} (hm : 2 ≤ m)
    (hn : q + m ≤ n + 1) (a : ℕ → R) :
    symmMultipleSum m q (n + 1) a - symmMultipleSum m q n a =
      a (n + 1) *
        (symmMultipleSum (m - 1) q (n - 1) a + a n * symmMultipleSum (m - 2) q (n - 1) a) :=
  (sub_eq_of_eq_add
    ((add_comm _ _).trans (symmMultipleSum_succ_eq_of_sub_two_bracket hm hn a).symm).symm)

end RingExamples

section CommSemiringExamples

variable {R : Type*} [CommSemiring R]

/-- Commutative-semiring truncated variation identity for $\hat{P}_{m,q,n+1}$ specialized at
$p = 2$. -/
theorem symmMultipleSum_succ_eq_sum_two_comm {m q n : ℕ} (hm : 2 ≤ m) (hn : q + m ≤ n + 1)
    (a : ℕ → R) :
    symmMultipleSum m q (n + 1) a =
      (∑ k ∈ Finset.Icc 3 m,
        (∏ j ∈ Finset.range (m - k), a (n + 1 - j)) *
          symmMultipleSum k q (n + k - m) a) +
        (∏ j ∈ Finset.range (m - 2), a (n + 1 - j)) *
          symmMultipleSum 2 q (n + 3 - m) a := by
  simpa using symmMultipleSum_succ_eq_sum_ge_comm hn hm a

end CommSemiringExamples

end Examples

/-! ### Concrete non-vacuity witness over the integers -/

/-- Concrete evaluation and joint consistency check on $\mathbb{Z}$ for $a_{(i);k} = i \cdot k$ at
$m = 3$, $q = 1$, $n = 4$, and $p = 1$, confirming that $P_{3,1,5} = 1350$ and that all five
variation formulas evaluate to $1350$. -/
theorem multipleSum_int_witness :
    let a : ℕ → ℕ → ℤ := fun i k ↦ (i : ℤ) * (k : ℤ)
    multipleSum 3 1 5 a = 1350 ∧
      multipleSum 3 1 4 a + a 3 5 * multipleSum 2 1 4 a = 1350 ∧
      (∑ k ∈ Finset.range 4,
        (∏ j ∈ Finset.range (3 - k), a (3 - j) (5 - j)) *
          multipleSum k 1 (4 + k - 3) a) = 1350 ∧
      iterVar a 1 4 3 0 = 1350 ∧
      ((∑ k ∈ Finset.Icc 2 3,
        (∏ j ∈ Finset.range (3 - k), a (3 - j) (5 - j)) *
          multipleSum k 1 (4 + k - 3) a) +
        (∏ j ∈ Finset.range 2, a (3 - j) (5 - j)) * multipleSum 1 1 3 a) = 1350 ∧
      iterVar a 1 4 3 1 = 1350 := by
  intro a
  have hval : multipleSum 3 1 5 a = 1350 := by
    simp only [multipleSum_succ, multipleSum_zero,
      sum_Icc_succ_top (a := 3) (b := 4) (by omega),
      sum_Icc_succ_top (a := 3) (b := 3) (by omega),
      sum_Icc_succ_top (a := 2) (b := 3) (by omega),
      sum_Icc_succ_top (a := 2) (b := 2) (by omega),
      sum_Icc_succ_top (a := 1) (b := 2) (by omega),
      sum_Icc_succ_top (a := 1) (b := 1) (by omega),
      Finset.Icc_self, Finset.sum_singleton, a]
    norm_num
  refine ⟨hval, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← multipleSum_succ_right (m := 3) (q := 1) (n := 4) (by omega) (by omega) a, hval]
  · rw [← multipleSum_succ_eq_sum_comm (m := 3) (q := 1) (n := 4) (by omega) a, hval]
  · rw [← multipleSum_succ_eq_iterVar_zero (m := 3) (q := 1) (n := 4) (by omega) a, hval]
  · rw [← multipleSum_succ_eq_sum_ge_comm (m := 3) (q := 1) (n := 4) (p := 1)
      (by omega) (by omega) a, hval]
  · rw [← multipleSum_succ_eq_iterVar (m := 3) (q := 1) (n := 4) (p := 1)
      (by omega) (by omega) a, hval]

end Papers.arxiv_2102_00821

end
