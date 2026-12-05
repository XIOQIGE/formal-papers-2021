module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marie de Koninck, Nicolas Doyon, and
   William Verreault, "Repetitions of multinomial coefficients and a generalization of Singmaster's
   conjecture", arXiv:2107.09107 (v1), https://arxiv.org/abs/2107.09107 (Integers 21 (2021), A34).
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.NumberTheory.ArithmeticFunction.NormalOrder
public import Papers.arxiv_2107_09107.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average and Normal Order of the Multinomial Multiplicity Function

This module formalizes Theorem 1 of de Koninck, Doyon, and Verreault, *Repetitions of multinomial
coefficients and a generalization of Singmaster's conjecture* (`arXiv:2107.09107v1`), establishing
under standard Lean axioms that for every fixed $k \ge 2$, both the average order and the normal
order of the $k$-term multinomial multiplicity function $N_k(a)$ equal $k(k - 1)$.

## Main declarations

- `regularMultinomialFinset`, `singleMajorFinset`, `nonSingleMajorFinset`, together with their
  `_def` and `@[simp, grind =]` membership lemmas: the solution sets $\mathcal{S}(k, M)$,
  $\mathcal{S}_1(k, M)$, and $\mathcal{S}_2(k, M)$.
- `sum_Ioc_one_multinomialMultiplicity`: decomposition of $\sum_{1 < a \le M} N_k(a)$ into
  $\binom{k}{2} + \#\mathcal{S}_1(k, M) + \#\mathcal{S}_2(k, M)$.
- `card_singleMajorFinset`: exact count $\#\mathcal{S}_1(k, M) = k(k - 1)(M - 2)$.
- `sum_mul_sub_one_div_two_le_of_mem_nonSingleMajorFinset`, `card_nonSingleMajorFinset_le`,
  `card_nonSingleMajorFinset_le_real`, `isBigO_card_nonSingleMajorFinset`: coordinate bounds and
  asymptotic estimate $\#\mathcal{S}_2(k, M) = O(M^{1/2} (\log M)^{k - 1})$.
- `isBigO_sum_Ioc_multinomialMultiplicity_sub`, `tendsto_average_multinomialMultiplicity`,
  `tendsto_average_Icc_multinomialMultiplicity`: asymptotic summatory formula and average order
  $\lim_{M \to \infty} \frac{1}{M} \sum_{1 < a \le M} N_k(a) = k(k - 1)$.
- `ltMultiplicityCount`, `eqMultiplicityCount`, `gtMultiplicityCount`,
  `ltMultiplicityCount_eq_one`, `eqMultiplicityCount_add_gtMultiplicityCount`,
  `one_add_mul_add_gtMultiplicityCount_le_sum`, `isBigO_gtMultiplicityCount`,
  `tendsto_lt_add_gtMultiplicityCount_div_zero`, `hasNormalOrder_multinomialMultiplicity`, and
  `average_and_normal_order_multinomialMultiplicity`: exceptional-value counts $f_k(M), g_k(M),
  h_k(M)$ and normal order $N_k(a) \sim k(k - 1)$ along `Nat.densityOneFilter`.

## Source correspondence

Source file: `main.tex` (`arXiv:2107.09107v1`), Section 2:

- Theorem 1 (`\label{thm:}`, lines 158--231): `average_and_normal_order_multinomialMultiplicity`.
- Solution sets $\mathcal{S}(k, M)$, $\mathcal{S}_1(k, M)$, $\mathcal{S}_2(k, M)$ (lines 164--168)
  and equation `\label{eq:50}` (lines 171--176): `regularMultinomialFinset`, `singleMajorFinset`,
  `nonSingleMajorFinset`, `sum_Ioc_one_multinomialMultiplicity`.
- Equation `\label{eq:51}` (lines 178--182): `card_singleMajorFinset`.
- Equations `\label{eq:4}` and `\label{eq:52}` (lines 188--201):
  `sum_mul_sub_one_div_two_le_of_mem_nonSingleMajorFinset`, `card_nonSingleMajorFinset_le`,
  `card_nonSingleMajorFinset_le_real`, `isBigO_card_nonSingleMajorFinset`.
- Equation `\label{eq:1}` and average order limit (lines 205--214):
  `isBigO_sum_Ioc_multinomialMultiplicity_sub`, `tendsto_average_multinomialMultiplicity`,
  `tendsto_average_Icc_multinomialMultiplicity`.
- Counting functions $f_k, g_k, h_k$, equation `\label{eq:2}`, and normal order (lines 216--231):
  `ltMultiplicityCount`, `eqMultiplicityCount`, `gtMultiplicityCount`,
  `one_add_mul_add_gtMultiplicityCount_le_sum`, `isBigO_gtMultiplicityCount`,
  `hasNormalOrder_multinomialMultiplicity`.
-/

@[expose] public section

open Nat
open scoped BigOperators

namespace Papers.arxiv_2107_09107

/-! ### 1. Solution sets $\mathcal{S}(k, M)$, $\mathcal{S}_1(k, M)$, $\mathcal{S}_2(k, M)$ -/

/-- The finite set $\mathcal{S}(k, M)$ of $k$-tuples $m : \mathrm{Fin}\, k \to \mathbb{N}$ whose
multinomial coefficient satisfies $2 < \binom{\sum_i m_i}{m_0, \ldots, m_{k-1}} \le M$. -/
def regularMultinomialFinset (k M : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic M).filter
    (fun m ↦ 2 < Nat.multinomial Finset.univ m ∧ Nat.multinomial Finset.univ m ≤ M)

/-- Unfolding identity for `regularMultinomialFinset`. -/
theorem regularMultinomialFinset_def (k M : ℕ) :
    regularMultinomialFinset k M =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic M).filter
        (fun m ↦ 2 < Nat.multinomial Finset.univ m ∧ Nat.multinomial Finset.univ m ≤ M) :=
  rfl

/-- Membership characterization for `regularMultinomialFinset`. -/
@[simp, grind =]
theorem mem_regularMultinomialFinset {k M : ℕ} {m : Fin k → ℕ} :
    m ∈ regularMultinomialFinset k M ↔
      2 < Nat.multinomial Finset.univ m ∧ Nat.multinomial Finset.univ m ≤ M := by
  simp only [regularMultinomialFinset_def, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_Iic]
  refine ⟨And.right, fun ⟨hgt, hle⟩ ↦ ⟨fun i ↦ ?_, hgt, hle⟩⟩
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
    ((sum_le_multinomial_of_one_lt (by omega)).trans hle)

/-- The subset $\mathcal{S}_1(k, M) \subseteq \mathcal{S}(k, M)$ of tuples having a coordinate
equal to $(\sum_l m_l) - 1$, corresponding to permutations of $(a - 1, 1, 0, \ldots, 0)$. -/
def singleMajorFinset (k M : ℕ) : Finset (Fin k → ℕ) :=
  (regularMultinomialFinset k M).filter (fun m ↦ ∃ i : Fin k, m i = (∑ l, m l) - 1)

/-- Unfolding identity for `singleMajorFinset`. -/
theorem singleMajorFinset_def (k M : ℕ) :
    singleMajorFinset k M =
      (regularMultinomialFinset k M).filter (fun m ↦ ∃ i : Fin k, m i = (∑ l, m l) - 1) :=
  rfl

/-- Membership characterization for `singleMajorFinset`. -/
@[simp, grind =]
theorem mem_singleMajorFinset {k M : ℕ} {m : Fin k → ℕ} :
    m ∈ singleMajorFinset k M ↔
      m ∈ regularMultinomialFinset k M ∧ ∃ i : Fin k, m i = (∑ l, m l) - 1 := by
  simp only [singleMajorFinset_def, Finset.mem_filter]

/-- The complement $\mathcal{S}_2(k, M) = \mathcal{S}(k, M) \setminus \mathcal{S}_1(k, M)$ of
tuples in $\mathcal{S}(k, M)$ all of whose coordinates satisfy $m_i < (\sum_l m_l) - 1$. -/
def nonSingleMajorFinset (k M : ℕ) : Finset (Fin k → ℕ) :=
  regularMultinomialFinset k M \ singleMajorFinset k M

/-- Unfolding identity for `nonSingleMajorFinset`. -/
theorem nonSingleMajorFinset_def (k M : ℕ) :
    nonSingleMajorFinset k M = regularMultinomialFinset k M \ singleMajorFinset k M :=
  rfl

/-- Membership characterization for `nonSingleMajorFinset`. -/
@[simp, grind =]
theorem mem_nonSingleMajorFinset {k M : ℕ} {m : Fin k → ℕ} :
    m ∈ nonSingleMajorFinset k M ↔
      m ∈ regularMultinomialFinset k M ∧ ∀ i : Fin k, m i < (∑ l, m l) - 1 := by
  simp only [nonSingleMajorFinset_def, Finset.mem_sdiff, mem_singleMajorFinset, not_and, not_exists]
  refine ⟨fun ⟨hm, hne⟩ ↦ ⟨hm, fun i ↦ ?_⟩, fun ⟨hm, hlt⟩ ↦ ⟨hm, fun _ i ↦ (hlt i).ne⟩⟩
  have hle : m i ≤ ∑ l, m l :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hne_sum : m i ≠ ∑ l, m l := by
    intro heq
    have h1 : Nat.multinomial Finset.univ m = 1 := by
      refine multinomial_eq_one_iff.mpr fun u v huv ↦ ?_
      by_cases hui : u = i
      · right
        have hvi : v ≠ i := fun h ↦ huv (hui.trans h.symm)
        have hpair : m i + m v ≤ ∑ l, m l :=
          (Finset.sum_pair (f := m) hvi.symm) ▸
            Finset.sum_le_sum_of_subset (Finset.subset_univ {i, v})
        omega
      · left
        have hpair : m i + m u ≤ ∑ l, m l :=
          (Finset.sum_pair (f := m) (Ne.symm hui)) ▸
            Finset.sum_le_sum_of_subset (Finset.subset_univ {i, u})
        omega
    have := (mem_regularMultinomialFinset.mp hm).1
    omega
  have := hne hm i
  omega

/-- Partition of $\mathcal{S}(k, M)$ into $\mathcal{S}_1(k, M)$ and $\mathcal{S}_2(k, M)$. -/
theorem card_regularMultinomialFinset_eq_add (k M : ℕ) :
    (regularMultinomialFinset k M).card =
      (singleMajorFinset k M).card + (nonSingleMajorFinset k M).card := by
  have hsub : singleMajorFinset k M ⊆ regularMultinomialFinset k M :=
    Finset.filter_subset _ _
  rw [nonSingleMajorFinset_def, add_comm, Finset.card_sdiff_add_card_eq_card hsub]

/-- Fiber decomposition $\#\mathcal{S}(k, M) = \sum_{2 < a \le M} N_k(a)$. -/
theorem card_regularMultinomialFinset_eq_sum_Ioc (k M : ℕ) :
    (regularMultinomialFinset k M).card = ∑ a ∈ Finset.Ioc 2 M, multinomialMultiplicity k a := by
  have hbi : regularMultinomialFinset k M = (Finset.Ioc 2 M).biUnion (multinomialFinset k) := by
    ext m
    simp only [mem_regularMultinomialFinset, Finset.mem_biUnion, Finset.mem_Ioc]
    constructor
    · rintro ⟨h2, hM⟩
      exact ⟨Nat.multinomial Finset.univ m, ⟨h2, hM⟩,
        (mem_multinomialFinset_of_one_lt (by omega)).mpr rfl⟩
    · rintro ⟨a, ⟨h2, hM⟩, hm⟩
      rw [mem_multinomialFinset_of_one_lt (by omega)] at hm
      exact ⟨hm ▸ h2, hm ▸ hM⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Ioc 2 M : Set ℕ) (multinomialFinset k) := by
    intro a ha b hb hab
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_coe, Finset.mem_Ioc] at ha hb ⊢
    intro m hma hmb
    rw [mem_multinomialFinset_of_one_lt (by omega)] at hma hmb
    exact hab (hma.symm.trans hmb)
  rw [hbi, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha1 : 1 < a := by have := (Finset.mem_Ioc.mp ha).1; omega
  exact (multinomialMultiplicity_eq_card_multinomialFinset ha1).symm

/-- Equation `\eqref{eq:50}`: for every $M \ge 2$,
$\sum_{1 < a \le M} N_k(a) = \binom{k}{2} + \#\mathcal{S}_1(k, M) + \#\mathcal{S}_2(k, M)$. -/
theorem sum_Ioc_one_multinomialMultiplicity {k M : ℕ} (hM : 2 ≤ M) :
    ∑ a ∈ Finset.Ioc 1 M, multinomialMultiplicity k a =
      k.choose 2 + (singleMajorFinset k M).card + (nonSingleMajorFinset k M).card := by
  have hins : Finset.Ioc 1 M = insert 2 (Finset.Ioc 2 M) := by
    ext a
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  have hnotmem : (2 : ℕ) ∉ Finset.Ioc 2 M := by simp
  rw [hins, Finset.sum_insert hnotmem, multinomialMultiplicity_two_arg,
    ← card_regularMultinomialFinset_eq_sum_Ioc, card_regularMultinomialFinset_eq_add, add_assoc]

/-! ### 2. Exact count of $\mathcal{S}_1(k, M)$ (`\eqref{eq:51}`) -/

private lemma offDiag_fin_card (k : ℕ) :
    (Finset.univ : Finset (Fin k)).offDiag.card = k * (k - 1) := by
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · set r := k - 1
    have hr : k = r + 1 := (Nat.sub_add_cancel hk).symm
    rw [hr, show (r + 1) * (r + 1) = r * (r + 1) + (r + 1) by ring, Nat.add_sub_cancel, mul_comm]

/-- Equation `\eqref{eq:51}`: $\#\mathcal{S}_1(k, M) = k(k - 1)(M - 2)$. -/
theorem card_singleMajorFinset (k M : ℕ) :
    (singleMajorFinset k M).card = k * (k - 1) * (M - 2) := by
  have hsrc : ((Finset.univ : Finset (Fin k)).offDiag ×ˢ Finset.Ioc 2 M).card =
      k * (k - 1) * (M - 2) := by
    rw [Finset.card_product, offDiag_fin_card, Nat.card_Ioc]
  rw [← hsrc]
  symm
  refine Finset.card_bij
    (fun p _ ↦ twoSupportTuple k p.1.1 p.1.2 (p.2 - 1) 1)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun m hm ↦ ?_)
  · simp only [Finset.mem_product, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Finset.mem_Ioc] at hp
    rcases hp with ⟨hij, h2a, haM⟩
    rw [mem_singleMajorFinset, mem_regularMultinomialFinset]
    have hmult := multinomial_twoSupportTuple_sub_one hij (by omega : 1 ≤ p.2)
    have hsum := sum_twoSupportTuple hij (p.2 - 1) 1
    rw [hmult]
    refine ⟨⟨h2a, haM⟩, p.1.1, ?_⟩
    rw [hsum, Nat.add_sub_cancel, twoSupportTuple_apply]
    simp only [↓reduceIte]
  · simp only [Finset.mem_product, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Finset.mem_Ioc] at hp₁ hp₂
    have ha : p₁.2 = p₂.2 := by
      have hm1 := multinomial_twoSupportTuple_sub_one hp₁.1 (by omega : 1 ≤ p₁.2)
      have hm2 := multinomial_twoSupportTuple_sub_one hp₂.1 (by omega : 1 ≤ p₂.2)
      rw [← hm1, heq, hm2]
    have hi : p₁.1.1 = p₂.1.1 := by
      have h1 := congrFun heq p₁.1.1
      simp only [twoSupportTuple_apply, ↓reduceIte] at h1
      split_ifs at h1 with h12 <;> first | exact h12 | omega
    have hj : p₁.1.2 = p₂.1.2 := by
      have h2 := congrFun heq p₁.1.2
      have hne1 : p₁.1.2 ≠ p₁.1.1 := hp₁.1.symm
      have hne2 : p₁.1.2 ≠ p₂.1.1 := hi ▸ hne1
      simp only [twoSupportTuple_apply, hne1, hne2, ↓reduceIte] at h2
      split_ifs at h2 with h22
      exact h22
    exact Prod.ext (Prod.ext hi hj) ha
  · rw [mem_singleMajorFinset, mem_regularMultinomialFinset] at hm
    rcases hm with ⟨⟨h2m, hmM⟩, i, hmi⟩
    set a := ∑ l, m l
    have ha1 : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      have hzero : ∀ l : Fin k, m l = 0 := fun l ↦ by
        have hle := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
        omega
      have h1 : Nat.multinomial Finset.univ m = 1 :=
        multinomial_eq_one_iff.mpr fun u _ _ ↦ Or.inl (hzero u)
      omega
    have herase_sum : ∑ l ∈ Finset.univ.erase i, m l = 1 := by
      have hsplit := Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)
      omega
    have hex_j : ∃ j ∈ Finset.univ.erase i, m j ≠ 0 := by
      by_contra hno
      push Not at hno
      have hzero : ∑ l ∈ Finset.univ.erase i, m l = 0 :=
        Finset.sum_eq_zero fun l hl ↦ hno l hl
      omega
    rcases hex_j with ⟨j, hj_mem, hmj_ne⟩
    have hij : i ≠ j := (Finset.mem_erase.mp hj_mem).1.symm
    have hmj1 : m j = 1 := by
      have hle : m j ≤ ∑ l ∈ Finset.univ.erase i, m l :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj_mem
      omega
    have hm_eq : m = twoSupportTuple k i j (a - 1) 1 := by
      ext l
      simp only [twoSupportTuple_apply]
      split_ifs with hli hlj
      · subst hli; exact hmi
      · subst hlj; exact hmj1
      · have hl_erase : l ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩
        have hpair : m j + m l ≤ ∑ r ∈ Finset.univ.erase i, m r :=
          (Finset.sum_pair (f := m) (Ne.symm hlj)) ▸
            Finset.sum_le_sum_of_subset (fun r hr ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with rfl | rfl
              · exact hj_mem
              · exact hl_erase)
        omega
    have hmult_a : Nat.multinomial Finset.univ m = a := by
      rw [hm_eq]
      exact multinomial_twoSupportTuple_sub_one hij (by omega)
    refine ⟨((i, j), a), ?_, hm_eq.symm⟩
    simp only [Finset.mem_product, Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_Ioc]
    exact ⟨hij, hmult_a ▸ h2m, hmult_a ▸ hmM⟩

/-! ### 3. Bounds on $\mathcal{S}_2(k, M)$ (`\eqref{eq:4}` and `\eqref{eq:52}`) -/

private lemma choose_two_le_choose_of_le_half {n r : ℕ} (hr2 : 2 ≤ r) (hrh : r ≤ n / 2) :
    n.choose 2 ≤ n.choose r := by
  induction r, hr2 using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma choose_two_le_choose_of_two_le {n r : ℕ} (hr : 2 ≤ r) (hrn : r + 2 ≤ n) :
    n.choose 2 ≤ n.choose r := by
  by_cases hhalf : r ≤ n / 2
  · exact choose_two_le_choose_of_le_half hr hhalf
  · rw [← Nat.choose_symm (by omega : r ≤ n)]
    exact choose_two_le_choose_of_le_half (by omega) (by omega)

private lemma div_two_mul_sub_one_le_factorial (s : ℕ) : s * (s - 1) / 2 ≤ s.factorial := by
  rcases s with _ | _ | n
  · simp
  · simp
  · rw [Nat.factorial_succ, Nat.factorial_succ]
    have h1 : (n + 2) * (n + 1) / 2 ≤ (n + 2) * (n + 1) := Nat.div_le_self _ 2
    have h2 : (n + 2) * (n + 1) ≤ (n + 2) * ((n + 1) * n.factorial) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.factorial_pos n))
    simpa [Nat.add_sub_cancel] using h1.trans h2

/-- First inequality in `\eqref{eq:4}`: for any tuple $m \in \mathcal{S}_2(k, M)$ and indices
$i \ne j$ with $m_i \le m_j$, we have $m_i \le \lfloor \log_2 M \rfloor$. -/
theorem le_log_two_of_mem_nonSingleMajorFinset {k M : ℕ} {m : Fin k → ℕ} {i j : Fin k}
    (hm : m ∈ nonSingleMajorFinset k M) (hij : i ≠ j) (hle : m i ≤ m j) :
    m i ≤ Nat.log 2 M := by
  rcases mem_regularMultinomialFinset.mp (mem_nonSingleMajorFinset.mp hm).1 with ⟨h2m, hmM⟩
  exact le_log_two_of_le_other_of_multinomial_le (by omega) hij hle hmM

/-- Second inequality in `\eqref{eq:4}`: for any tuple $m \in \mathcal{S}_2(k, M)$, the coordinate
sum $s = \sum_l m_l$ satisfies $s(s - 1) / 2 \le M$ and $s \le 2\lfloor\sqrt{M}\rfloor + 1$. -/
theorem sum_mul_sub_one_div_two_le_of_mem_nonSingleMajorFinset {k M : ℕ} {m : Fin k → ℕ}
    (hm : m ∈ nonSingleMajorFinset k M) :
    ((∑ l, m l) * ((∑ l, m l) - 1)) / 2 ≤ M ∧ ∑ l, m l ≤ 2 * Nat.sqrt M + 1 := by
  rcases mem_nonSingleMajorFinset.mp hm with ⟨hm_reg, hm_lt⟩
  rcases mem_regularMultinomialFinset.mp hm_reg with ⟨h2m, hmM⟩
  have h1 : (∑ l, m l) * ((∑ l, m l) - 1) / 2 ≤ M := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
        ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      rcases Finset.exists_max_image Finset.univ m hne with ⟨j, _, hj⟩
      by_cases hmj2 : 2 ≤ m j
      · have hch : (∑ l, m l).choose 2 ≤ (∑ l, m l).choose (m j) :=
          choose_two_le_choose_of_two_le hmj2 (by have := hm_lt j; omega)
        rw [Nat.choose_two_right] at hch
        exact hch.trans ((choose_le_multinomial_univ m j).trans hmM)
      · have hprod1 : ∏ l, (m l).factorial = 1 := by
          refine Finset.prod_eq_one fun l _ ↦ ?_
          have hle1 : m l ≤ 1 := by have := hj l (Finset.mem_univ l); omega
          interval_cases m l <;> rfl
        have hspec := multinomial_univ_mul_prod_factorial m
        rw [hprod1, mul_one] at hspec
        exact (div_two_mul_sub_one_le_factorial _).trans (hspec ▸ hmM)
  refine ⟨h1, ?_⟩
  by_contra hbig
  set s := ∑ l, m l
  set q := Nat.sqrt M
  have hsq : M < (q + 1) * (q + 1) := Nat.lt_succ_sqrt M
  have hprod : (2 * q + 2) * (2 * q + 1) ≤ s * (s - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hexp1 : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by ring
  have hexp2 : (2 * q + 2) * (2 * q + 1) = 4 * (q * q) + 6 * q + 2 := by ring
  omega

/-- Quantitative upper bound on $\#\mathcal{S}_2(k, M)$ for $k \ge 2$ and $M \ge 1$. -/
theorem card_nonSingleMajorFinset_le {k M : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M) :
    (nonSingleMajorFinset k M).card ≤
      k.factorial * (2 * Nat.sqrt M + 2) * (Nat.log 2 M + 1) ^ (k - 1) := by
  let T := (Finset.univ : Finset (Equiv.Perm (Fin k))) ×ˢ
    (Fintype.piFinset fun _ : Fin (k - 1) ↦ Finset.Iic (Nat.log 2 M)) ×ˢ
    Finset.Iic (2 * Nat.sqrt M + 1)
  have hTcard : T.card =
      k.factorial * (2 * Nat.sqrt M + 2) * (Nat.log 2 M + 1) ^ (k - 1) := by
    dsimp only [T]
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_piFinset, Finset.prod_const, Nat.card_Iic,
      Finset.card_univ, Fintype.card_fin, Nat.card_Iic]
    ring
  rw [← hTcard]
  let idx : Fin (k - 1) → Fin k := fun i ↦ ⟨i.1, by omega⟩
  let lastIdx : Fin k := ⟨k - 1, by omega⟩
  refine Finset.card_le_card_of_injOn
    (fun m ↦ (Tuple.sort m, (fun i : Fin (k - 1) ↦ m (Tuple.sort m (idx i))), ∑ l, m l))
    (fun m hm ↦ ?_) (fun m₁ _ m₂ _ heq ↦ ?_)
  · rw [Finset.mem_coe] at hm
    rcases mem_nonSingleMajorFinset.mp hm with ⟨hm_reg, _⟩
    rcases mem_regularMultinomialFinset.mp hm_reg with ⟨_, hmM⟩
    simp only [T, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
      Fintype.mem_piFinset, Finset.mem_Iic]
    refine ⟨fun i ↦ ?_, (sum_mul_sub_one_div_two_le_of_mem_nonSingleMajorFinset hm).2⟩
    have hle : (m ∘ Tuple.sort m) (idx i) ≤ (m ∘ Tuple.sort m) lastIdx :=
      Tuple.monotone_sort m (Fin.mk_le_mk.mpr (by omega))
    have hne : Tuple.sort m (idx i) ≠ Tuple.sort m lastIdx := by
      intro heq_idx
      have := (Tuple.sort m).injective heq_idx
      have : (idx i).1 = lastIdx.1 := congrArg Fin.val this
      dsimp only [idx, lastIdx] at this
      omega
    exact le_log_two_of_le_other_of_multinomial_le hM hne hle hmM
  · simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hsort, hinit, hsum⟩
    set σ := Tuple.sort m₁
    have hinit' : ∀ i : Fin (k - 1), m₁ (σ (idx i)) = m₂ (σ (idx i)) := fun i ↦ by
      have := congrFun hinit i
      rw [← hsort] at this
      exact this
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
    have hsum_split : ∀ f : Fin k → ℕ,
        ∑ l, f l = (∑ i : Fin (k - 1), f (σ (idx i))) + f (σ lastIdx) := by
      intro f
      rw [← Equiv.sum_comp σ f]
      let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr hk_eq.symm
      rw [← Equiv.sum_comp e (fun u ↦ f (σ u)), Fin.sum_univ_castSucc]
      rfl
    have hlast : m₁ (σ lastIdx) = m₂ (σ lastIdx) := by
      have hs1 := hsum_split m₁
      have hs2 := hsum_split m₂
      have hpart : ∑ i : Fin (k - 1), m₁ (σ (idx i)) = ∑ i : Fin (k - 1), m₂ (σ (idx i)) :=
        Finset.sum_congr rfl fun i _ ↦ hinit' i
      omega
    have hall_perm : ∀ u : Fin k, m₁ (σ u) = m₂ (σ u) := by
      intro u
      by_cases hu : u.1 < k - 1
      · exact hinit' ⟨u.1, hu⟩
      · have hlast_eq : u = lastIdx := Fin.ext (by dsimp only [lastIdx]; omega)
        rw [hlast_eq]
        exact hlast
    ext l
    simpa using hall_perm (σ.symm l)

/-- Real-valued upper bound on $\#\mathcal{S}_2(k, M)$ for $k \ge 2$ and $M \ge 1$. -/
theorem card_nonSingleMajorFinset_le_real {k M : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M) :
    ((nonSingleMajorFinset k M).card : ℝ) ≤
      (k.factorial : ℝ) * (2 * Real.sqrt M + 2) * (Real.log M / Real.log 2 + 1) ^ (k - 1) := by
  have hnat : ((nonSingleMajorFinset k M).card : ℝ) ≤
      (k.factorial : ℝ) * (2 * (Nat.sqrt M : ℝ) + 2) * ((Nat.log 2 M : ℝ) + 1) ^ (k - 1) := by
    exact_mod_cast card_nonSingleMajorFinset_le hk hM
  have hsqrt : (Nat.sqrt M : ℝ) ≤ Real.sqrt (M : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact_mod_cast Nat.sqrt_le M
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpow2 : ((2 ^ Nat.log 2 M : ℕ) : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : M ≠ 0)
  have hlog_nat : (Nat.log 2 M : ℝ) * Real.log 2 ≤ Real.log (M : ℝ) := by
    simpa [Nat.cast_pow, Real.log_pow] using Real.log_le_log (by positivity) hpow2
  have hlog : (Nat.log 2 M : ℝ) ≤ Real.log (M : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr hlog_nat
  have hlog_nn : 0 ≤ Real.log (M : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hM)) hlog2_pos.le
  refine hnat.trans ?_
  gcongr

/-- Equation `\eqref{eq:52}`: $\#\mathcal{S}_2(k, M) = O(M^{1/2} (\log M)^{k - 1})$ as
$M \to \infty$ for every fixed $k \ge 2$. -/
theorem isBigO_card_nonSingleMajorFinset {k : ℕ} (hk : 2 ≤ k) :
    (fun M : ℕ ↦ ((nonSingleMajorFinset k M).card : ℝ)) =O[Filter.atTop]
      (fun M : ℕ ↦ Real.sqrt M * (Real.log M) ^ (k - 1)) := by
  refine Asymptotics.IsBigO.of_bound
    ((k.factorial : ℝ) * 4 * (2 / Real.log 2) ^ (k - 1)) ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with M hM
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_ge : Real.log (2 : ℝ) ≤ Real.log (M : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hM)
  have hlog_nn : 0 ≤ Real.log (M : ℝ) := hlog2_pos.le.trans hlog_ge
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hlog_nn _))]
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ M))
  have h1 : 2 * Real.sqrt (M : ℝ) + 2 ≤ 4 * Real.sqrt (M : ℝ) := by linarith
  have h2 : (1 : ℝ) ≤ Real.log (M : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
  have heq : 2 / Real.log 2 * Real.log (M : ℝ) = 2 * (Real.log (M : ℝ) / Real.log 2) := by ring
  have hbase : Real.log (M : ℝ) / Real.log 2 + 1 ≤ 2 / Real.log 2 * Real.log (M : ℝ) := by
    linarith
  have hpow : (Real.log (M : ℝ) / Real.log 2 + 1) ^ (k - 1) ≤
      (2 / Real.log 2) ^ (k - 1) * (Real.log (M : ℝ)) ^ (k - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbase (k - 1)
  have hS2 := card_nonSingleMajorFinset_le_real hk (by omega : 1 ≤ M)
  have hmul : (k.factorial : ℝ) * (2 * Real.sqrt (M : ℝ) + 2) *
      (Real.log (M : ℝ) / Real.log 2 + 1) ^ (k - 1) ≤
      (k.factorial : ℝ) * (4 * Real.sqrt (M : ℝ)) *
        ((2 / Real.log 2) ^ (k - 1) * (Real.log (M : ℝ)) ^ (k - 1)) := by
    gcongr
  exact (hS2.trans hmul).trans_eq (by ring)

/-! ### 4. Equation `\eqref{eq:1}` and average order of $N_k(a)$ -/

/-- Equation `\eqref{eq:1}`: for every fixed $k \ge 2$,
$\sum_{1 < a \le M} N_k(a) = \binom{k}{2} + k(k - 1)(M - 2) + O(M^{1/2}(\log M)^{k - 1})$. -/
theorem isBigO_sum_Ioc_multinomialMultiplicity_sub {k : ℕ} (hk : 2 ≤ k) :
    (fun M : ℕ ↦ (∑ a ∈ Finset.Ioc 1 M, (multinomialMultiplicity k a : ℝ)) -
      ((k.choose 2 : ℝ) + ((k * (k - 1) : ℕ) : ℝ) * ((M : ℝ) - 2))) =O[Filter.atTop]
      (fun M : ℕ ↦ Real.sqrt M * (Real.log M) ^ (k - 1)) := by
  refine (isBigO_card_nonSingleMajorFinset hk).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with M hM
  have hnat := sum_Ioc_one_multinomialMultiplicity (k := k) hM
  rw [card_singleMajorFinset] at hnat
  have hcast : ((∑ a ∈ Finset.Ioc 1 M, multinomialMultiplicity k a : ℕ) : ℝ) =
      ((k.choose 2 + k * (k - 1) * (M - 2) + (nonSingleMajorFinset k M).card : ℕ) : ℝ) :=
    congrArg Nat.cast hnat
  rw [Nat.cast_sum, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hM,
    Nat.cast_ofNat] at hcast
  linarith

private lemma isLittleO_sqrt_mul_log_pow_id (k : ℕ) :
    (fun M : ℕ ↦ Real.sqrt M * (Real.log M) ^ (k - 1)) =o[Filter.atTop]
      (fun M : ℕ ↦ (M : ℝ)) := by
  have hlog_rpow : (fun x : ℝ ↦ Real.log x ^ ((k - 1 : ℕ) : ℝ)) =o[Filter.atTop]
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) :=
    isLittleO_log_rpow_rpow_atTop ((k - 1 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog_nat : (fun M : ℕ ↦ (Real.log (M : ℝ)) ^ (k - 1)) =o[Filter.atTop]
      (fun M : ℕ ↦ Real.sqrt (M : ℝ)) := by
    simpa only [Function.comp_def, Real.rpow_natCast, ← Real.sqrt_eq_rpow] using
      hlog_rpow.comp_tendsto tendsto_natCast_atTop_atTop
  have hmul := (Asymptotics.isBigO_refl (fun M : ℕ ↦ Real.sqrt (M : ℝ)) Filter.atTop).mul_isLittleO
    hlog_nat
  refine hmul.congr' Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun M ↦ ?_)
  exact Real.mul_self_sqrt (Nat.cast_nonneg M)

/-- Average order of $N_k(a)$ over $1 < a \le M$: for every fixed $k \ge 2$,
$\lim_{M \to \infty} \frac{1}{M} \sum_{1 < a \le M} N_k(a) = k(k - 1)$. -/
theorem tendsto_average_multinomialMultiplicity {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto
      (fun M : ℕ ↦ (∑ a ∈ Finset.Ioc 1 M, (multinomialMultiplicity k a : ℝ)) / (M : ℝ))
      Filter.atTop (nhds ((k * (k - 1) : ℕ) : ℝ)) := by
  let c : ℝ := (k.choose 2 : ℝ) - 2 * ((k * (k - 1) : ℕ) : ℝ)
  let err : ℕ → ℝ := fun M ↦ (∑ a ∈ Finset.Ioc 1 M, (multinomialMultiplicity k a : ℝ)) -
    ((k.choose 2 : ℝ) + ((k * (k - 1) : ℕ) : ℝ) * ((M : ℝ) - 2))
  have herr_o : err =o[Filter.atTop] (fun M : ℕ ↦ (M : ℝ)) :=
    (isBigO_sum_Ioc_multinomialMultiplicity_sub hk).trans_isLittleO
      (isLittleO_sqrt_mul_log_pow_id k)
  have hlim : Filter.Tendsto
      (fun M : ℕ ↦ ((k * (k - 1) : ℕ) : ℝ) + c / (M : ℝ) + err M / (M : ℝ))
      Filter.atTop (nhds ((k * (k - 1) : ℕ) : ℝ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat c)).add
        herr_o.tendsto_div_nhds_zero
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [c, err]
  field_simp [hM0]
  ring

/-- Average order of $N_k(a)$ over $1 \le a \le M$: since $N_k(1) = 0$,
$\lim_{M \to \infty} \frac{1}{M} \sum_{1 \le a \le M} N_k(a) = k(k - 1)$. -/
theorem tendsto_average_Icc_multinomialMultiplicity {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto
      (fun M : ℕ ↦ (∑ a ∈ Finset.Icc 1 M, (multinomialMultiplicity k a : ℝ)) / (M : ℝ))
      Filter.atTop (nhds ((k * (k - 1) : ℕ) : ℝ)) := by
  refine (tendsto_average_multinomialMultiplicity hk).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM
  have hins : Finset.Icc 1 M = insert 1 (Finset.Ioc 1 M) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega
  have hnotmem : (1 : ℕ) ∉ Finset.Ioc 1 M := by simp
  rw [hins, Finset.sum_insert hnotmem, multinomialMultiplicity_one_right (by omega : 1 ≤ k),
    Nat.cast_zero, zero_add]

/-! ### 5. Exceptional counts $f_k, g_k, h_k$, equation `\eqref{eq:2}`, and normal order -/

/-- The count $f_k(M) = \#\{1 < a \le M : N_k(a) < k(k - 1)\}$. -/
noncomputable def ltMultiplicityCount (k M : ℕ) : ℕ := by
  classical
  exact ((Finset.Ioc 1 M).filter (fun a ↦ multinomialMultiplicity k a < k * (k - 1))).card

/-- Unfolding identity for `ltMultiplicityCount`. -/
theorem ltMultiplicityCount_def (k M : ℕ)
    [DecidablePred (fun a ↦ multinomialMultiplicity k a < k * (k - 1))] :
    ltMultiplicityCount k M =
      ((Finset.Ioc 1 M).filter (fun a ↦ multinomialMultiplicity k a < k * (k - 1))).card := by
  unfold ltMultiplicityCount
  congr!

/-- The count $g_k(M) = \#\{1 < a \le M : N_k(a) = k(k - 1)\}$. -/
noncomputable def eqMultiplicityCount (k M : ℕ) : ℕ := by
  classical
  exact ((Finset.Ioc 1 M).filter (fun a ↦ multinomialMultiplicity k a = k * (k - 1))).card

/-- Unfolding identity for `eqMultiplicityCount`. -/
theorem eqMultiplicityCount_def (k M : ℕ)
    [DecidablePred (fun a ↦ multinomialMultiplicity k a = k * (k - 1))] :
    eqMultiplicityCount k M =
      ((Finset.Ioc 1 M).filter (fun a ↦ multinomialMultiplicity k a = k * (k - 1))).card := by
  unfold eqMultiplicityCount
  congr!

/-- The count $h_k(M) = \#\{1 < a \le M : N_k(a) > k(k - 1)\}$. -/
noncomputable def gtMultiplicityCount (k M : ℕ) : ℕ := by
  classical
  exact ((Finset.Ioc 1 M).filter (fun a ↦ k * (k - 1) < multinomialMultiplicity k a)).card

/-- Unfolding identity for `gtMultiplicityCount`. -/
theorem gtMultiplicityCount_def (k M : ℕ)
    [DecidablePred (fun a ↦ k * (k - 1) < multinomialMultiplicity k a)] :
    gtMultiplicityCount k M =
      ((Finset.Ioc 1 M).filter (fun a ↦ k * (k - 1) < multinomialMultiplicity k a)).card := by
  unfold gtMultiplicityCount
  congr!

/-- For every $k \ge 2$ and $M \ge 2$, $f_k(M) = 1$ (attained solely at $a = 2$). -/
theorem ltMultiplicityCount_eq_one {k M : ℕ} (hk : 2 ≤ k) (hM : 2 ≤ M) :
    ltMultiplicityCount k M = 1 := by
  classical
  rw [ltMultiplicityCount_def]
  have hfilt :
      (Finset.Ioc 1 M).filter (fun a ↦ multinomialMultiplicity k a < k * (k - 1)) = {2} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1a, _⟩, hlt⟩
      exact (multinomialMultiplicity_lt_mul_sub_one_iff hk h1a).mp hlt
    · rintro rfl
      exact ⟨⟨by decide, hM⟩, (multinomialMultiplicity_lt_mul_sub_one_iff hk (by decide)).mpr rfl⟩
  rw [hfilt, Finset.card_singleton]

private lemma trichotomy_Ioc_partition (k M : ℕ)
    [DecidablePred (fun a ↦ multinomialMultiplicity k a < k * (k - 1))]
    [DecidablePred (fun a ↦ multinomialMultiplicity k a = k * (k - 1))]
    [DecidablePred (fun a ↦ k * (k - 1) < multinomialMultiplicity k a)] :
    Disjoint
        ((Finset.Ioc 1 M).filter (fun a ↦ multinomialMultiplicity k a < k * (k - 1)))
        ((Finset.Ioc 1 M).filter (fun a ↦ multinomialMultiplicity k a = k * (k - 1))) ∧
      Disjoint
        (((Finset.Ioc 1 M).filter (fun a ↦ multinomialMultiplicity k a < k * (k - 1))) ∪
          ((Finset.Ioc 1 M).filter (fun a ↦ multinomialMultiplicity k a = k * (k - 1))))
        ((Finset.Ioc 1 M).filter (fun a ↦ k * (k - 1) < multinomialMultiplicity k a)) ∧
      (((Finset.Ioc 1 M).filter (fun a ↦ multinomialMultiplicity k a < k * (k - 1))) ∪
        ((Finset.Ioc 1 M).filter (fun a ↦ multinomialMultiplicity k a = k * (k - 1)))) ∪
        ((Finset.Ioc 1 M).filter (fun a ↦ k * (k - 1) < multinomialMultiplicity k a)) =
        Finset.Ioc 1 M := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_filter]
    intro _ _ hlt heq
    omega
  · rw [Finset.disjoint_left]
    intro a ha12 ha3
    simp only [Finset.mem_union, Finset.mem_filter] at ha12 ha3
    omega
  · ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨?_, fun ha ↦ ?_⟩
    · rintro ((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
    · rcases lt_trichotomy (multinomialMultiplicity k a) (k * (k - 1)) with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨ha, hlt⟩)
      · exact Or.inl (Or.inr ⟨ha, heq⟩)
      · exact Or.inr ⟨ha, hgt⟩

/-- For every $k \ge 2$ and $M \ge 2$, $g_k(M) + h_k(M) = M - 2$. -/
theorem eqMultiplicityCount_add_gtMultiplicityCount {k M : ℕ} (hk : 2 ≤ k) (hM : 2 ≤ M) :
    eqMultiplicityCount k M + gtMultiplicityCount k M = M - 2 := by
  classical
  rcases trichotomy_Ioc_partition k M with ⟨h12, h123, hunion⟩
  have hpart : ltMultiplicityCount k M + eqMultiplicityCount k M + gtMultiplicityCount k M =
      (Finset.Ioc 1 M).card := by
    rw [ltMultiplicityCount_def, eqMultiplicityCount_def, gtMultiplicityCount_def,
      ← Finset.card_union_of_disjoint h12, ← Finset.card_union_of_disjoint h123, hunion]
  rw [ltMultiplicityCount_eq_one hk hM, Nat.card_Ioc] at hpart
  omega

/-- Equation `\eqref{eq:2}`: for every $k \ge 2$ and $M \ge 2$,
$1 + k(k - 1)(M - 2) + h_k(M) \le \sum_{1 < a \le M} N_k(a)$. -/
theorem one_add_mul_add_gtMultiplicityCount_le_sum {k M : ℕ} (hk : 2 ≤ k) (hM : 2 ≤ M) :
    1 + k * (k - 1) * (M - 2) + gtMultiplicityCount k M ≤
      ∑ a ∈ Finset.Ioc 1 M, multinomialMultiplicity k a := by
  classical
  rcases trichotomy_Ioc_partition k M with ⟨h12, h123, hunion⟩
  let Slt := (Finset.Ioc 1 M).filter (fun a ↦ multinomialMultiplicity k a < k * (k - 1))
  let Seq := (Finset.Ioc 1 M).filter (fun a ↦ multinomialMultiplicity k a = k * (k - 1))
  let Sgt := (Finset.Ioc 1 M).filter (fun a ↦ k * (k - 1) < multinomialMultiplicity k a)
  have hsum_split : ∑ a ∈ Finset.Ioc 1 M, multinomialMultiplicity k a =
      (∑ a ∈ Slt, multinomialMultiplicity k a) + (∑ a ∈ Seq, multinomialMultiplicity k a) +
        (∑ a ∈ Sgt, multinomialMultiplicity k a) := by
    rw [← hunion, Finset.sum_union h123, Finset.sum_union h12]
  have hlt_ge : 1 ≤ ∑ a ∈ Slt, multinomialMultiplicity k a := by
    have h2mem : 2 ∈ Slt := by
      simp only [Slt, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨by decide, hM⟩, (multinomialMultiplicity_lt_mul_sub_one_iff hk (by decide)).mpr rfl⟩
    have h2pos : 1 ≤ multinomialMultiplicity k 2 := by
      rw [multinomialMultiplicity_two_arg]
      exact Nat.choose_pos hk
    exact h2pos.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h2mem)
  have heq_sum : ∑ a ∈ Seq, multinomialMultiplicity k a =
      k * (k - 1) * eqMultiplicityCount k M := by
    rw [eqMultiplicityCount_def]
    calc
      ∑ a ∈ Seq, multinomialMultiplicity k a = ∑ _ ∈ Seq, k * (k - 1) :=
        Finset.sum_congr rfl fun a ha ↦ (Finset.mem_filter.mp ha).2
      _ = k * (k - 1) * Seq.card := by simp [mul_comm]
  have hgt_ge : (k * (k - 1) + 1) * gtMultiplicityCount k M ≤
      ∑ a ∈ Sgt, multinomialMultiplicity k a := by
    rw [gtMultiplicityCount_def]
    calc
      (k * (k - 1) + 1) * Sgt.card = ∑ _ ∈ Sgt, (k * (k - 1) + 1) := by simp [mul_comm]
      _ ≤ ∑ a ∈ Sgt, multinomialMultiplicity k a :=
        Finset.sum_le_sum fun a ha ↦ (Finset.mem_filter.mp ha).2
  have hgh := eqMultiplicityCount_add_gtMultiplicityCount hk hM
  rw [hsum_split]
  calc
    1 + k * (k - 1) * (M - 2) + gtMultiplicityCount k M
        = 1 + k * (k - 1) * (eqMultiplicityCount k M + gtMultiplicityCount k M) +
            gtMultiplicityCount k M := by rw [hgh]
    _ = 1 + k * (k - 1) * eqMultiplicityCount k M +
          (k * (k - 1) + 1) * gtMultiplicityCount k M := by ring
    _ ≤ (∑ a ∈ Slt, multinomialMultiplicity k a) + (∑ a ∈ Seq, multinomialMultiplicity k a) +
          (∑ a ∈ Sgt, multinomialMultiplicity k a) := by
        rw [heq_sum]
        exact _root_.add_le_add (_root_.add_le_add hlt_ge le_rfl) hgt_ge

/-- Asymptotic upper bound $h_k(M) = O(M^{1/2} (\log M)^{k - 1})$ as $M \to \infty$ for every
fixed $k \ge 2$. -/
theorem isBigO_gtMultiplicityCount {k : ℕ} (hk : 2 ≤ k) :
    (fun M : ℕ ↦ (gtMultiplicityCount k M : ℝ)) =O[Filter.atTop]
      (fun M : ℕ ↦ Real.sqrt M * (Real.log M) ^ (k - 1)) := by
  have hle_ev : ∀ᶠ M : ℕ in Filter.atTop,
      (gtMultiplicityCount k M : ℝ) ≤
        (k.choose 2 : ℝ) + ((nonSingleMajorFinset k M).card : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with M hM
    have hlo := one_add_mul_add_gtMultiplicityCount_le_sum hk hM
    have hhi := sum_Ioc_one_multinomialMultiplicity (k := k) hM
    rw [card_singleMajorFinset] at hhi
    exact_mod_cast (by omega : gtMultiplicityCount k M ≤
      k.choose 2 + (nonSingleMajorFinset k M).card)
  have hconst_O : (fun _ : ℕ ↦ (k.choose 2 : ℝ)) =O[Filter.atTop]
      (fun M : ℕ ↦ Real.sqrt M * (Real.log M) ^ (k - 1)) := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (Real.exp 1)
    refine Asymptotics.IsBigO.of_bound (k.choose 2 : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop (max 1 N₀)] with M hM
    have hlog_ge : (1 : ℝ) ≤ Real.log (M : ℝ) := by
      rw [← Real.log_exp 1]
      refine Real.log_le_log (Real.exp_pos 1) (hN₀.trans ?_)
      exact_mod_cast (le_max_right 1 N₀).trans hM
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (le_max_left 1 N₀).trans hM)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (pow_nonneg (zero_le_one.trans hlog_ge) _))]
    have hone : (1 : ℝ) ≤ Real.sqrt (M : ℝ) * (Real.log (M : ℝ)) ^ (k - 1) := by
      simpa only [one_mul] using mul_le_mul hsqrt_ge (one_le_pow₀ hlog_ge) zero_le_one
        (zero_le_one.trans hsqrt_ge)
    nlinarith [show (0 : ℝ) ≤ (k.choose 2 : ℝ) from Nat.cast_nonneg _]
  rcases (hconst_O.add (isBigO_card_nonSingleMajorFinset hk)).bound with ⟨c, hc⟩
  refine Asymptotics.IsBigO.of_bound c ?_
  filter_upwards [hle_ev, hc] with M hle hb
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hnn : (0 : ℝ) ≤ (k.choose 2 : ℝ) + ((nonSingleMajorFinset k M).card : ℝ) := by positivity
  rw [Real.norm_of_nonneg hnn] at hb
  exact hle.trans hb

/-- Vanishing exceptional proportion $(f_k(M) + h_k(M)) / M \to 0$ as $M \to \infty$ for every
fixed $k \ge 2$. -/
theorem tendsto_lt_add_gtMultiplicityCount_div_zero {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto
      (fun M : ℕ ↦ ((ltMultiplicityCount k M + gtMultiplicityCount k M : ℕ) : ℝ) / (M : ℝ))
      Filter.atTop (nhds 0) := by
  have hgt_o : (fun M : ℕ ↦ (gtMultiplicityCount k M : ℝ)) =o[Filter.atTop]
      (fun M : ℕ ↦ (M : ℝ)) :=
    (isBigO_gtMultiplicityCount hk).trans_isLittleO (isLittleO_sqrt_mul_log_pow_id k)
  have hsum_lim : Filter.Tendsto
      (fun M : ℕ ↦ (1 : ℝ) / (M : ℝ) + (gtMultiplicityCount k M : ℝ) / (M : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [add_zero] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).add hgt_o.tendsto_div_nhds_zero
  refine hsum_lim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with M hM
  rw [Nat.cast_add, ltMultiplicityCount_eq_one hk hM, Nat.cast_one, add_div]

/-- Normal order of $N_k(a)$: for every fixed $k \ge 2$, $N_k(a)$ has normal order $k(k - 1)$
along `Nat.densityOneFilter`. -/
theorem hasNormalOrder_multinomialMultiplicity {k : ℕ} (hk : 2 ≤ k) :
    Nat.HasNormalOrder (fun a : ℕ ↦ (multinomialMultiplicity k a : ℝ))
      (fun _ : ℕ ↦ ((k * (k - 1) : ℕ) : ℝ)) := by
  classical
  refine Nat.HasNormalOrder.of_tendsto_exceptional_div_zero fun ε hε ↦ ?_
  let g0 : ℝ := ((k * (k - 1) : ℕ) : ℝ)
  let exc : ℕ → Finset ℕ := fun M ↦
    (Finset.Icc 1 M).filter (fun a ↦ ε * |g0| < |(multinomialMultiplicity k a : ℝ) - g0|)
  have hlim : Filter.Tendsto
      (fun M : ℕ ↦ (1 : ℝ) / (M : ℝ) +
        ((ltMultiplicityCount k M + gtMultiplicityCount k M : ℕ) : ℝ) / (M : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [add_zero] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).add
        (tendsto_lt_add_gtMultiplicityCount_div_zero hk)
  refine squeeze_zero (fun _ ↦ by positivity) (fun M ↦ ?_) hlim
  have hsub : exc M ⊆ insert 1
      (((Finset.Ioc 1 M).filter (fun a ↦ multinomialMultiplicity k a < k * (k - 1))) ∪
        ((Finset.Ioc 1 M).filter (fun a ↦ k * (k - 1) < multinomialMultiplicity k a))) := by
    intro a ha
    simp only [exc, Finset.mem_filter, Finset.mem_Icc] at ha
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    by_cases ha1 : a = 1
    · exact Or.inl ha1
    · right
      have hne : multinomialMultiplicity k a ≠ k * (k - 1) := by
        intro heq
        have hdiff : |(multinomialMultiplicity k a : ℝ) - g0| = 0 := by
          simp [g0, heq]
        have : 0 ≤ ε * |g0| := by positivity
        linarith [ha.2]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨by omega, ha.1.2⟩, hlt⟩
      · exact Or.inr ⟨⟨by omega, ha.1.2⟩, hgt⟩
  have hcard : (exc M).card ≤ 1 + (ltMultiplicityCount k M + gtMultiplicityCount k M) := by
    calc
      (exc M).card ≤ (insert 1
          (((Finset.Ioc 1 M).filter (fun a ↦ multinomialMultiplicity k a < k * (k - 1))) ∪
            ((Finset.Ioc 1 M).filter (fun a ↦ k * (k - 1) < multinomialMultiplicity k a)))).card :=
        Finset.card_le_card hsub
      _ ≤ 1 + (((Finset.Ioc 1 M).filter (fun a ↦ multinomialMultiplicity k a < k * (k - 1))) ∪
            ((Finset.Ioc 1 M).filter (fun a ↦ k * (k - 1) < multinomialMultiplicity k a))).card :=
        (Finset.card_insert_le _ _).trans_eq (add_comm _ 1)
      _ ≤ 1 + (ltMultiplicityCount k M + gtMultiplicityCount k M) := by
        rw [ltMultiplicityCount_def, gtMultiplicityCount_def]
        exact Nat.add_le_add_left (Finset.card_union_le _ _) 1
  have hreal : ((exc M).card : ℝ) ≤
      (1 : ℝ) + ((ltMultiplicityCount k M + gtMultiplicityCount k M : ℕ) : ℝ) := by
    exact_mod_cast hcard
  exact (div_le_div_of_nonneg_right hreal (Nat.cast_nonneg M)).trans_eq (add_div _ _ _)

/-- **Theorem 1**: for every fixed integer $k \ge 2$, both the average order and
the normal order of $N_k(a)$ are equal to $k(k - 1)$. -/
theorem average_and_normal_order_multinomialMultiplicity {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto
        (fun M : ℕ ↦ (∑ a ∈ Finset.Ioc 1 M, (multinomialMultiplicity k a : ℝ)) / (M : ℝ))
        Filter.atTop (nhds ((k * (k - 1) : ℕ) : ℝ)) ∧
      Nat.HasNormalOrder (fun a : ℕ ↦ (multinomialMultiplicity k a : ℝ))
        (fun _ : ℕ ↦ ((k * (k - 1) : ℕ) : ℝ)) :=
  ⟨tendsto_average_multinomialMultiplicity hk, hasNormalOrder_multinomialMultiplicity hk⟩

end Papers.arxiv_2107_09107
