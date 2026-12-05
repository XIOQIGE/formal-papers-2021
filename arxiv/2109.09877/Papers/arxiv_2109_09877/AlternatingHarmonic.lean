module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guo-Shuai Mao, Zhi-Wei Sun, "Proof of a
   conjectural supercongruence modulo $p^5$", arXiv:2109.09877,
   https://arxiv.org/abs/2109.09877. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Supercongruence.MorleyCongruence
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Multiple Harmonic Sums and Symmetric-Product Identities

This module develops the alternating multiple harmonic sums
$$H(a_1, \dots, a_m; n) = \sum_{1 \le k_1 < \dots < k_m \le n}
  \prod_{i=1}^m \frac{\mathrm{sign}(a_i)^{k_i}}{k_i^{|a_i|}} \in \mathbb{Q}$$
and establishes the algebraic, combinatorial, parity, stuffle, Newton-recurrence, and truncated
prime-product identities required for the proof of Mao and Sun's modulo-$p^5$ supercongruence
(`arXiv:2109.09877`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_09877.altHarmonicSum`, `Papers.arxiv_2109_09877.altHarmonicDepth`,
  `Papers.arxiv_2109_09877.altHarmonicWeight`: alternating multiple harmonic sums over
  $\{1, \dots, n\}$ and their depth and weight invariants.
- `Papers.arxiv_2109_09877.altHarmonicSum_succ_append_singleton`,
  `Papers.arxiv_2109_09877.altHarmonicSum_singleton`,
  `Papers.arxiv_2109_09877.altHarmonicSum_pair`,
  `Papers.arxiv_2109_09877.altHarmonicSum_triple`: upper-endpoint step recurrence and explicit
  iterated-sum formulas at depths $1$, $2$, and $3$.
- `Papers.arxiv_2109_09877.isModIntegral_altHarmonicSum_of_lt`,
  `Papers.arxiv_2109_09877.isModIntegral_pow_altHarmonicSum_of_lt`: $p$-integrality and
  $p^m$-integrality of $H(a_1, \dots, a_r; n)$ whenever $n < p$.
- `Papers.arxiv_2109_09877.altHarmonicSum_singleton_mul_singleton`,
  `Papers.arxiv_2109_09877.two_mul_altHarmonicSum_one_one`,
  `Papers.arxiv_2109_09877.six_mul_altHarmonicSum_one_one_one`: depth-$(1,1)$ stuffle product
  identity and elementary symmetric reductions of $H(1,1; n)$ and $H(1,1,1; n)$.
- `Papers.arxiv_2109_09877.altHarmonicSum_neg_one_two_mul`,
  `Papers.arxiv_2109_09877.altHarmonicSum_neg_two_two_mul`,
  `Papers.arxiv_2109_09877.altHarmonicSum_neg_three_two_mul`,
  `Papers.arxiv_2109_09877.sum_inv_two_mul_sub_one`,
  `Papers.arxiv_2109_09877.sum_inv_two_mul_sub_one_sq`: dyadic parity and odd-denominator
  reciprocal sums.
- `Papers.arxiv_2109_09877.sum_harmonic_two_mul_div`,
  `Papers.arxiv_2109_09877.sum_harmonic_div`,
  `Papers.arxiv_2109_09877.sum_altHarmonicSum_two_two_mul_div`,
  `Papers.arxiv_2109_09877.sum_harmonic_two_mul_div_sq`,
  `Papers.arxiv_2109_09877.sum_harmonic_two_mul_sq_div`: harmonic and even-index harmonic
  summation identities in terms of alternating multiple harmonic sums up to $2n$.
- `Papers.arxiv_2109_09877.prod_one_add_mul_inv_pow`,
  `Papers.arxiv_2109_09877.mul_altHarmonicSum_replicate_eq_sum`,
  `Papers.arxiv_2109_09877.qModEq_prod_one_add_mul_prime_pow_four`,
  `Papers.arxiv_2109_09877.qModEq_prod_one_add_mul_prime_pow_three`: generating-product expansion,
  Newton's identity for homogeneous indices $\{a\}^r$, and third- and fourth-order prime-product
  congruences modulo $p^3$ and $p^4$.

## Source correspondence

- `main.tex`, Section 2 (lines 189--193): `altHarmonicSum`,
  `altHarmonicDepth`, `altHarmonicWeight`, stuffle and homogeneous Newton recurrences.
- `main.tex`, Section 3 (lines 293--519): dyadic odd-reciprocal
  identities, even-index harmonic summation identities, and prime-product expansions.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_09877

/-! ### Core Definitions, Order-Enumeration Recurrence, and Prime Integrality -/

/-- The alternating multiple harmonic sum
$$H(a_1, \dots, a_m; n) = \sum_{1 \le k_1 < \dots < k_m \le n}
  \prod_{i=1}^m \frac{\mathrm{sign}(a_i)^{k_i}}{k_i^{|a_i|}} \in \mathbb{Q}$$
for an integer index list `a` and upper summation bound `n`. -/
def altHarmonicSum (a : List ℤ) (n : ℕ) : ℚ :=
  ∑ s ∈ (Finset.powersetCard a.length (Finset.Icc 1 n)).attach,
    ∏ i : Fin a.length,
      let k : ℕ := s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2 i
      ((a[i.1].sign : ℚ) ^ k) / ((k : ℚ) ^ a[i.1].natAbs)

/-- The depth $m$ of an alternating multiple harmonic index list `a = [a₁, …, aₘ]`. -/
def altHarmonicDepth (a : List ℤ) : ℕ := a.length

/-- The weight $\sum_{i=1}^m |a_i|$ of an alternating multiple harmonic index list
`a = [a₁, …, aₘ]`. -/
def altHarmonicWeight (a : List ℤ) : ℕ := (a.map Int.natAbs).sum

/-- Definitional unfolding of `altHarmonicSum`. -/
theorem altHarmonicSum_def (a : List ℤ) (n : ℕ) :
    altHarmonicSum a n =
      ∑ s ∈ (Finset.powersetCard a.length (Finset.Icc 1 n)).attach,
        ∏ i : Fin a.length,
          let k : ℕ := s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2 i
          ((a[i.1].sign : ℚ) ^ k) / ((k : ℚ) ^ a[i.1].natAbs) := rfl

/-- Definitional unfolding of `altHarmonicDepth`. -/
theorem altHarmonicDepth_def (a : List ℤ) : altHarmonicDepth a = a.length := rfl

/-- Definitional unfolding of `altHarmonicWeight`. -/
theorem altHarmonicWeight_def (a : List ℤ) : altHarmonicWeight a = (a.map Int.natAbs).sum := rfl

/-- At the empty index list `[]`, the alternating multiple harmonic sum equals $1$. -/
@[simp, grind =]
theorem altHarmonicSum_nil (n : ℕ) : altHarmonicSum [] n = 1 := by simp [altHarmonicSum_def]

/-- When the upper bound $n$ is strictly smaller than the depth `a.length`, there are no strictly
increasing tuples $1 \le k_1 < \dots < k_m \le n$, so `altHarmonicSum a n = 0`. -/
theorem altHarmonicSum_of_lt_length {a : List ℤ} {n : ℕ} (h : n < a.length) :
    altHarmonicSum a n = 0 := by
  rw [altHarmonicSum_def]
  have hcard : (Finset.Icc 1 n).card < a.length := by rw [Nat.card_Icc]; omega
  have hemp : Finset.powersetCard a.length (Finset.Icc 1 n) = ∅ :=
    Finset.powersetCard_eq_empty.mpr hcard
  exact Finset.sum_eq_zero fun s _ ↦
    False.elim (by simpa only [hemp, Finset.notMem_empty] using s.2)

/-- For any nonempty index list `a`, the alternating multiple harmonic sum at $n = 0$ vanishes. -/
@[simp, grind =]
theorem altHarmonicSum_zero_of_ne_nil {a : List ℤ} (ha : a ≠ []) : altHarmonicSum a 0 = 0 :=
  altHarmonicSum_of_lt_length (List.length_pos_iff.mpr ha)

private lemma Icc_one_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    (∑ k ∈ Finset.Icc 1 n, f k) = ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

private lemma orderEmbOfFin_insert_gt_Icc {t : Finset ℕ} {r n : ℕ} (ht : t ⊆ Finset.Icc 1 n)
    (hcard : t.card = r) (hnotMem : n + 1 ∉ t) :
    (↑((insert (n + 1) t).orderEmbOfFin
        (by rw [Finset.card_insert_of_notMem hnotMem, hcard])) :
      Fin (r + 1) → ℕ) =
      Fin.snoc (t.orderEmbOfFin hcard) (n + 1) := by
  symm
  refine Finset.orderEmbOfFin_unique _ (fun x ↦ ?_) (fun i j hij ↦ ?_)
  · refine Fin.lastCases ?_ (fun i ↦ ?_) x <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Finset.mem_insert, Finset.orderEmbOfFin_mem,
        true_or, or_true]
  · induction i using Fin.lastCases with
    | last => exact absurd hij (not_lt_of_ge (Fin.le_last j))
    | cast i₀ =>
      induction j using Fin.lastCases with
      | last =>
        simpa only [Fin.snoc_castSucc, Fin.snoc_last] using
          Nat.lt_succ_of_le (Finset.mem_Icc.mp (ht (Finset.orderEmbOfFin_mem t hcard i₀))).2
      | cast j₀ =>
        simpa only [Fin.snoc_castSucc] using
          (t.orderEmbOfFin hcard).strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- Upper-endpoint step recurrence for `altHarmonicSum` on `a ++ [b]`:
$$H(a_1, \dots, a_r, b; n + 1) = H(a_1, \dots, a_r, b; n)
  + H(a_1, \dots, a_r; n) \frac{\mathrm{sign}(b)^{n+1}}{(n+1)^{|b|}}.$$ -/
@[simp]
theorem altHarmonicSum_succ_append_singleton (a : List ℤ) (b : ℤ) (n : ℕ) :
    altHarmonicSum (a ++ [b]) (n + 1) =
      altHarmonicSum (a ++ [b]) n +
        altHarmonicSum a n * (((b.sign : ℚ) ^ (n + 1)) / (((n + 1 : ℕ) : ℚ) ^ b.natAbs)) := by
  have hnotMem : n + 1 ∉ Finset.Icc 1 n := by simp
  let r := a.length
  have hlen : (a ++ [b]).length = r + 1 := by simp [r]
  have hpow : Finset.powersetCard (a ++ [b]).length (Finset.Icc 1 (n + 1)) =
      Finset.powersetCard (a ++ [b]).length (Finset.Icc 1 n) ∪
        (Finset.powersetCard r (Finset.Icc 1 n)).image (insert (n + 1)) := by
    rw [hlen, Icc_one_succ, Finset.powersetCard_succ_insert hnotMem r]
  have hdisj : Disjoint (Finset.powersetCard (a ++ [b]).length (Finset.Icc 1 n))
      ((Finset.powersetCard r (Finset.Icc 1 n)).image (insert (n + 1))) := by
    rw [Finset.disjoint_left]
    rintro s hs₁ hs₂
    rcases Finset.mem_image.mp hs₂ with ⟨t, _, rfl⟩
    exact hnotMem ((Finset.mem_powersetCard.mp hs₁).1 (Finset.mem_insert_self _ _))
  rw [altHarmonicSum_def, altHarmonicSum_def, altHarmonicSum_def]
  let g : Finset ℕ → ℚ := fun s ↦
    if hs : s.card = (a ++ [b]).length then
      ∏ j : Fin (a ++ [b]).length,
        let k : ℕ := s.orderEmbOfFin hs j
        (((a ++ [b])[j.1].sign : ℚ) ^ k) / ((k : ℚ) ^ (a ++ [b])[j.1].natAbs)
    else 0
  have hattach_eq : ∀ I : Finset ℕ,
      (∑ s ∈ (Finset.powersetCard (a ++ [b]).length I).attach,
        ∏ j : Fin (a ++ [b]).length,
          let k : ℕ := s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2 j
          (((a ++ [b])[j.1].sign : ℚ) ^ k) / ((k : ℚ) ^ (a ++ [b])[j.1].natAbs)) =
        ∑ s ∈ Finset.powersetCard (a ++ [b]).length I, g s := fun I ↦ by
    rw [← Finset.sum_attach (Finset.powersetCard (a ++ [b]).length I) g]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp only [g, (Finset.mem_powersetCard.mp s.2).2, dite_true]
  rw [hattach_eq, hattach_eq, hpow, Finset.sum_union hdisj, Finset.sum_mul]
  congr 1
  have hinj : Set.InjOn (insert (n + 1))
      (Finset.powersetCard r (Finset.Icc 1 n) : Set (Finset ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hn₁ : n + 1 ∉ t₁ := fun h ↦ hnotMem ((Finset.mem_powersetCard.mp ht₁).1 h)
    have hn₂ : n + 1 ∉ t₂ := fun h ↦ hnotMem ((Finset.mem_powersetCard.mp ht₂).1 h)
    simpa only [Finset.erase_insert hn₁, Finset.erase_insert hn₂] using
      congr_arg (Finset.erase · (n + 1)) heq
  rw [Finset.sum_image hinj,
    ← Finset.sum_attach (Finset.powersetCard r (Finset.Icc 1 n)) (fun t ↦ g (insert (n + 1) t))]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have ht_sub : t.1 ⊆ Finset.Icc 1 n := (Finset.mem_powersetCard.mp t.2).1
  have ht_card : t.1.card = r := (Finset.mem_powersetCard.mp t.2).2
  have ht_notMem : n + 1 ∉ t.1 := fun h ↦ hnotMem (ht_sub h)
  have hins_card : (insert (n + 1) t.1).card = (a ++ [b]).length := by
    rw [Finset.card_insert_of_notMem ht_notMem, ht_card, hlen]
  simp only [g, hins_card, dite_true]
  let e : Fin (r + 1) ≃ Fin (a ++ [b]).length := finCongr hlen.symm
  rw [← e.prod_comp, Fin.prod_univ_castSucc]
  have hins_r : (insert (n + 1) t.1).card = r + 1 := hlen ▸ hins_card
  have hemb := orderEmbOfFin_insert_gt_Icc ht_sub ht_card ht_notMem
  have horder_eq : ∀ j : Fin (r + 1),
      (insert (n + 1) t.1).orderEmbOfFin hins_card (e j) =
        (insert (n + 1) t.1).orderEmbOfFin hins_r j := by
    intro j
    have he_mono : StrictMono e := fun _ _ h ↦ h
    exact congr_fun (Finset.orderEmbOfFin_unique hins_r
      (fun x ↦ Finset.orderEmbOfFin_mem (insert (n + 1) t.1) hins_card (e x))
      (((insert (n + 1) t.1).orderEmbOfFin hins_card).strictMono.comp he_mono)) j
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hemb_i : (insert (n + 1) t.1).orderEmbOfFin hins_card (e i.castSucc) =
        t.1.orderEmbOfFin ht_card i := by
      rw [horder_eq i.castSucc]
      simpa only [Fin.snoc_castSucc] using congr_fun hemb i.castSucc
    have hget : (a ++ [b])[(e i.castSucc).1] = a[i.1] := List.getElem_append_left i.2
    rw [hemb_i, hget]
  · have hemb_last : (insert (n + 1) t.1).orderEmbOfFin hins_card (e (Fin.last r)) = n + 1 := by
      rw [horder_eq (Fin.last r)]
      simpa only [Fin.snoc_last] using congr_fun hemb (Fin.last r)
    have hget_last : (a ++ [b])[(e (Fin.last r)).1] = b := by
      change (a ++ [b])[a.length] = b
      simp only [List.getElem_append_right (le_refl a.length), Nat.sub_self,
        List.getElem_cons_zero]
    rw [hemb_last, hget_last]

private lemma altHarmonicSum_succ_singleton (b : ℤ) (n : ℕ) :
    altHarmonicSum [b] (n + 1) =
      altHarmonicSum [b] n + ((b.sign : ℚ) ^ (n + 1)) / (((n + 1 : ℕ) : ℚ) ^ b.natAbs) := by
  simpa using altHarmonicSum_succ_append_singleton [] b n

private lemma altHarmonicSum_succ_pair (a b : ℤ) (n : ℕ) :
    altHarmonicSum [a, b] (n + 1) =
      altHarmonicSum [a, b] n +
        altHarmonicSum [a] n * (((b.sign : ℚ) ^ (n + 1)) / (((n + 1 : ℕ) : ℚ) ^ b.natAbs)) :=
  altHarmonicSum_succ_append_singleton [a] b n

private lemma altHarmonicSum_succ_triple (a b c : ℤ) (n : ℕ) :
    altHarmonicSum [a, b, c] (n + 1) =
      altHarmonicSum [a, b, c] n +
        altHarmonicSum [a, b] n * (((c.sign : ℚ) ^ (n + 1)) / (((n + 1 : ℕ) : ℚ) ^ c.natAbs)) :=
  altHarmonicSum_succ_append_singleton [a, b] c n

/-- Depth-$1$ explicit formula:
$$H(b; n) = \sum_{k=1}^n \frac{\mathrm{sign}(b)^k}{k^{|b|}}.$$ -/
theorem altHarmonicSum_singleton (b : ℤ) (n : ℕ) :
    altHarmonicSum [b] n =
      ∑ k ∈ Finset.Icc 1 n, ((b.sign : ℚ) ^ k) / ((k : ℚ) ^ b.natAbs) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altHarmonicSum_succ_singleton, ih, Icc_one_succ, Finset.sum_insert (by simp), add_comm]

/-- At singleton index `[1]`, `altHarmonicSum [1] n` coincides with the classical harmonic number
$H_n$. -/
@[simp, grind =]
theorem altHarmonicSum_one_eq_harmonic (n : ℕ) :
    altHarmonicSum [1] n = harmonic n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altHarmonicSum_succ_singleton, ih, harmonic_succ]
    norm_num [one_div]

/-- At singleton index `[2]`, `altHarmonicSum [2] n` coincides with the quadratic harmonic number
$H_n' = \sum_{k=1}^n \frac{1}{k^2}$. -/
@[simp, grind =]
theorem altHarmonicSum_two_eq_quadraticHarmonic (n : ℕ) :
    altHarmonicSum [2] n = NumberTheory.quadraticHarmonic n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altHarmonicSum_succ_singleton, ih, NumberTheory.quadraticHarmonic_succ,
      show (2 : ℤ).sign = 1 from rfl]
    norm_num [one_div]

/-- Depth-$2$ iterated-sum formula:
$$H(a, b; n) = \sum_{k_2=1}^n H(a; k_2 - 1) \frac{\mathrm{sign}(b)^{k_2}}{k_2^{|b|}}.$$ -/
theorem altHarmonicSum_pair (a b : ℤ) (n : ℕ) :
    altHarmonicSum [a, b] n =
      ∑ k₂ ∈ Finset.Icc 1 n,
        altHarmonicSum [a] (k₂ - 1) * (((b.sign : ℚ) ^ k₂) / ((k₂ : ℚ) ^ b.natAbs)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altHarmonicSum_succ_pair, ih, Icc_one_succ, Finset.sum_insert (by simp),
      Nat.add_sub_cancel, add_comm]

/-- Depth-$3$ iterated-sum formula:
$$H(a, b, c; n) = \sum_{k_3=1}^n H(a, b; k_3 - 1) \frac{\mathrm{sign}(c)^{k_3}}{k_3^{|c|}}.$$ -/
theorem altHarmonicSum_triple (a b c : ℤ) (n : ℕ) :
    altHarmonicSum [a, b, c] n =
      ∑ k₃ ∈ Finset.Icc 1 n,
        altHarmonicSum [a, b] (k₃ - 1) * (((c.sign : ℚ) ^ k₃) / ((k₃ : ℚ) ^ c.natAbs)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altHarmonicSum_succ_triple, ih, Icc_one_succ, Finset.sum_insert (by simp),
      Nat.add_sub_cancel, add_comm]

/-- For any prime $p$ and any $n < p$, every alternating multiple harmonic sum
$H(a_1, \dots, a_r; n)$ is $p$-integral. -/
theorem isModIntegral_altHarmonicSum_of_lt {p n : ℕ} (hp : p.Prime) (hn : n < p) (a : List ℤ) :
    Rat.IsModIntegral p (altHarmonicSum a n) := by
  rw [altHarmonicSum_def]
  refine Rat.isModIntegral_sum _ _ fun s _ ↦ Rat.isModIntegral_prod _ _ fun i _ ↦ ?_
  set k : ℕ := s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2 i
  have hkMem : k ∈ Finset.Icc 1 n :=
    (Finset.mem_powersetCard.mp s.2).1 (Finset.orderEmbOfFin_mem _ _ i)
  have hkBounds := Finset.mem_Icc.mp hkMem
  have hkCop : k.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd
      omega).symm
  have hNum : Rat.IsModIntegral p ((a[i.1].sign : ℚ) ^ k) :=
    (Rat.isModIntegral_intCast p a[i.1].sign).pow k
  have hDen0 : k ^ a[i.1].natAbs ≠ 0 := pow_ne_zero _ (by omega)
  exact (hNum.div_natCast hDen0 (hkCop.pow_left _)).congr (by push_cast; rfl)

/-- For any prime $p$, exponent $m \in \mathbb{N}$, and $n < p$, every alternating multiple
harmonic sum $H(a_1, \dots, a_r; n)$ is $p^m$-integral. -/
theorem isModIntegral_pow_altHarmonicSum_of_lt {p n : ℕ} (hp : p.Prime) (hn : n < p) (m : ℕ)
    (a : List ℤ) :
    Rat.IsModIntegral (p ^ m) (altHarmonicSum a n) :=
  (isModIntegral_altHarmonicSum_of_lt hp hn a).pow_right m

/-! ### Stuffle, Dyadic Parity, and Even-Index Harmonic Summation Identities -/

private lemma sign_eq_one_or_neg_one_of_ne_zero {a : ℤ} (ha : a ≠ 0) :
    a.sign = 1 ∨ a.sign = -1 := by
  rcases lt_trichotomy a 0 with hlt | rfl | hgt
  · exact Or.inr (Int.sign_eq_neg_one_of_neg hlt)
  · exact absurd rfl ha
  · exact Or.inl (Int.sign_eq_one_of_pos hgt)

/-- Depth-$(1,1)$ stuffle product identity for nonzero indices $a, b \ne 0$:
$$H(a; n) H(b; n) = H(a, b; n) + H(b, a; n)
  + H\bigl(\mathrm{sign}(a)\mathrm{sign}(b)(|a| + |b|); n\bigr).$$ -/
theorem altHarmonicSum_singleton_mul_singleton {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) :
    altHarmonicSum [a] n * altHarmonicSum [b] n =
      altHarmonicSum [a, b] n + altHarmonicSum [b, a] n +
        altHarmonicSum [a.sign * b.sign * ((a.natAbs + b.natAbs : ℕ) : ℤ)] n := by
  set c : ℤ := a.sign * b.sign * ((a.natAbs + b.natAbs : ℕ) : ℤ)
  have hPos : 0 < a.natAbs + b.natAbs :=
    Nat.add_pos_left (Int.natAbs_pos.mpr ha) b.natAbs
  have hs : a.sign * b.sign = 1 ∨ a.sign * b.sign = -1 := by
    rcases sign_eq_one_or_neg_one_of_ne_zero ha with ha1 | ha1 <;>
      rcases sign_eq_one_or_neg_one_of_ne_zero hb with hb1 | hb1 <;>
      simp [ha1, hb1]
  have hcAbs : c.natAbs = a.natAbs + b.natAbs := by
    dsimp only [c]
    rcases hs with hs1 | hs1
    · rw [hs1, one_mul, Int.natAbs_natCast]
    · rw [hs1, neg_one_mul, Int.natAbs_neg, Int.natAbs_natCast]
  have hcSign : c.sign = a.sign * b.sign := by
    dsimp only [c]
    have hPosZ : (0 : ℤ) < ((a.natAbs + b.natAbs : ℕ) : ℤ) := Nat.cast_pos.mpr hPos
    rcases hs with hs1 | hs1
    · rw [hs1, one_mul, Int.sign_eq_one_of_pos hPosZ]
    · rw [hs1, neg_one_mul, Int.sign_neg, Int.sign_eq_one_of_pos hPosZ]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altHarmonicSum_succ_singleton, altHarmonicSum_succ_singleton, altHarmonicSum_succ_pair,
      altHarmonicSum_succ_pair, altHarmonicSum_succ_singleton, hcSign, hcAbs]
    have hMul : (((a.sign * b.sign : ℤ) : ℚ) ^ (n + 1)) /
        (((n + 1 : ℕ) : ℚ) ^ (a.natAbs + b.natAbs)) =
        (((a.sign : ℚ) ^ (n + 1)) / (((n + 1 : ℕ) : ℚ) ^ a.natAbs)) *
          (((b.sign : ℚ) ^ (n + 1)) / (((n + 1 : ℕ) : ℚ) ^ b.natAbs)) := by
      rw [Int.cast_mul, mul_pow, pow_add ((n + 1 : ℕ) : ℚ) a.natAbs b.natAbs, div_mul_div_comm]
    rw [hMul]
    linear_combination ih

/-- Symmetric reduction of $H(1, 1; n)$: $2 H(1, 1; n) = H_n^2 - H(2; n)$. -/
theorem two_mul_altHarmonicSum_one_one (n : ℕ) :
    2 * altHarmonicSum [1, 1] n = harmonic n ^ 2 - altHarmonicSum [2] n := by
  have h := altHarmonicSum_singleton_mul_singleton (a := 1) (b := 1) one_ne_zero one_ne_zero n
  norm_num [altHarmonicSum_one_eq_harmonic, altHarmonicSum_two_eq_quadraticHarmonic] at h ⊢
  linarith

/-- Symmetric reduction of $H(1, 1, 1; n)$:
$6 H(1, 1, 1; n) = H_n^3 - 3 H_n H(2; n) + 2 H(3; n)$. -/
theorem six_mul_altHarmonicSum_one_one_one (n : ℕ) :
    6 * altHarmonicSum [1, 1, 1] n =
      harmonic n ^ 3 - 3 * harmonic n * altHarmonicSum [2] n + 2 * altHarmonicSum [3] n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h11 := two_mul_altHarmonicSum_one_one n
    have h2 : altHarmonicSum [2] (n + 1) =
        altHarmonicSum [2] n + (((n + 1 : ℕ) : ℚ)⁻¹) ^ 2 := by
      rw [altHarmonicSum_two_eq_quadraticHarmonic, altHarmonicSum_two_eq_quadraticHarmonic,
        NumberTheory.quadraticHarmonic_succ, inv_pow]
    have h3 : altHarmonicSum [3] (n + 1) =
        altHarmonicSum [3] n + (((n + 1 : ℕ) : ℚ)⁻¹) ^ 3 := by
      rw [altHarmonicSum_succ_singleton, show (3 : ℤ).sign = 1 from rfl]
      norm_num [one_div, inv_pow]
    have h111 : altHarmonicSum [1, 1, 1] (n + 1) =
        altHarmonicSum [1, 1, 1] n + altHarmonicSum [1, 1] n * (((n + 1 : ℕ) : ℚ)⁻¹) := by
      simpa [one_div] using altHarmonicSum_succ_triple 1 1 1 n
    rw [h111, h2, h3, harmonic_succ]
    linear_combination ih + 3 * (((n + 1 : ℕ) : ℚ)⁻¹) * h11

private lemma altHarmonicSum_pos_two_mul_succ {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    altHarmonicSum [(m : ℤ)] (2 * (n + 1)) =
      altHarmonicSum [(m : ℤ)] (2 * n) + 1 / ((2 * ((n + 1 : ℕ) : ℚ) - 1) ^ m) +
        1 / ((2 * ((n + 1 : ℕ) : ℚ)) ^ m) := by
  have hSign : (m : ℤ).sign = 1 := Int.sign_eq_one_of_pos (Nat.cast_pos.mpr hm)
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, altHarmonicSum_succ_singleton,
    altHarmonicSum_succ_singleton, hSign]
  simp only [Int.cast_one, one_pow, Int.natAbs_natCast]
  rw [show ((2 * n + 1 : ℕ) : ℚ) = 2 * ((n + 1 : ℕ) : ℚ) - 1 by push_cast; ring,
    show ((2 * n + 1 + 1 : ℕ) : ℚ) = 2 * ((n + 1 : ℕ) : ℚ) by push_cast; ring, add_assoc]

private lemma altHarmonicSum_neg_two_mul_succ {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    altHarmonicSum [-(m : ℤ)] (2 * (n + 1)) =
      altHarmonicSum [-(m : ℤ)] (2 * n) - 1 / ((2 * ((n + 1 : ℕ) : ℚ) - 1) ^ m) +
        1 / ((2 * ((n + 1 : ℕ) : ℚ)) ^ m) := by
  have hSign : (-(m : ℤ)).sign = -1 := by
    rw [Int.sign_neg, Int.sign_eq_one_of_pos (Nat.cast_pos.mpr hm)]
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, altHarmonicSum_succ_singleton,
    altHarmonicSum_succ_singleton, hSign]
  simp only [Int.cast_neg, Int.cast_one, Int.natAbs_neg, Int.natAbs_natCast]
  have hPowOdd : (-1 : ℚ) ^ (2 * n + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  have hPowEven : (-1 : ℚ) ^ (2 * n + 1 + 1) = 1 := by
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, pow_mul, neg_one_sq, one_pow]
  rw [hPowOdd, hPowEven,
    show ((2 * n + 1 : ℕ) : ℚ) = 2 * ((n + 1 : ℕ) : ℚ) - 1 by push_cast; ring,
    show ((2 * n + 1 + 1 : ℕ) : ℚ) = 2 * ((n + 1 : ℕ) : ℚ) by push_cast; ring]
  ring

private lemma altHarmonicSum_neg_natCast_two_mul {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    altHarmonicSum [-(m : ℤ)] (2 * n) =
      (2 / (2 : ℚ) ^ m) * altHarmonicSum [(m : ℤ)] n - altHarmonicSum [(m : ℤ)] (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hStepN : altHarmonicSum [(m : ℤ)] (n + 1) =
        altHarmonicSum [(m : ℤ)] n + 1 / (((n + 1 : ℕ) : ℚ) ^ m) := by
      rw [altHarmonicSum_succ_singleton, Int.sign_eq_one_of_pos (Nat.cast_pos.mpr hm)]
      simp
    rw [altHarmonicSum_neg_two_mul_succ hm n, altHarmonicSum_pos_two_mul_succ hm n, hStepN, ih,
      mul_pow]
    set u : ℚ := (2 : ℚ) ^ m
    set v : ℚ := ((n + 1 : ℕ) : ℚ) ^ m
    have hu : u ≠ 0 := pow_ne_zero m two_ne_zero
    have hv : v ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hHalf : (2 / u) * (1 / v) - 1 / (u * v) = 1 / (u * v) := by field_simp [hu, hv]; ring
    linear_combination hHalf

/-- Dyadic parity identity at weight $1$: $H(-1; 2n) = H_n - H_{2n}$. -/
theorem altHarmonicSum_neg_one_two_mul (n : ℕ) :
    altHarmonicSum [-1] (2 * n) = harmonic n - harmonic (2 * n) := by
  simpa using altHarmonicSum_neg_natCast_two_mul (le_refl 1) n

/-- Dyadic parity identity at weight $2$: $H(-2; 2n) = \frac{1}{2} H(2; n) - H(2; 2n)$. -/
theorem altHarmonicSum_neg_two_two_mul (n : ℕ) :
    altHarmonicSum [-2] (2 * n) =
      (1 / 2 : ℚ) * altHarmonicSum [2] n - altHarmonicSum [2] (2 * n) := by
  have h := altHarmonicSum_neg_natCast_two_mul (m := 2) (by decide) n
  norm_num [altHarmonicSum_two_eq_quadraticHarmonic] at h ⊢
  exact h

/-- Dyadic parity identity at weight $3$: $H(-3; 2n) = \frac{1}{4} H(3; n) - H(3; 2n)$. -/
theorem altHarmonicSum_neg_three_two_mul (n : ℕ) :
    altHarmonicSum [-3] (2 * n) =
      (1 / 4 : ℚ) * altHarmonicSum [3] n - altHarmonicSum [3] (2 * n) := by
  have h := altHarmonicSum_neg_natCast_two_mul (m := 3) (by decide) n
  norm_num at h ⊢
  exact h

private lemma sum_inv_two_mul_sub_one_pow {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (2 * (k : ℚ) - 1) ^ m) =
      altHarmonicSum [(m : ℤ)] (2 * n) - (1 / (2 : ℚ) ^ m) * altHarmonicSum [(m : ℤ)] n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hStepN : altHarmonicSum [(m : ℤ)] (n + 1) =
        altHarmonicSum [(m : ℤ)] n + 1 / (((n + 1 : ℕ) : ℚ) ^ m) := by
      rw [altHarmonicSum_succ_singleton, Int.sign_eq_one_of_pos (Nat.cast_pos.mpr hm)]
      simp
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih, altHarmonicSum_pos_two_mul_succ hm n,
      hStepN, mul_pow, ← one_div_mul_one_div]
    ring

/-- Odd-denominator reciprocal sum: $\sum_{k=1}^n \frac{1}{2k - 1} = H_{2n} - \frac{1}{2} H_n$. -/
theorem sum_inv_two_mul_sub_one (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (2 * (k : ℚ) - 1)) =
      harmonic (2 * n) - (1 / 2 : ℚ) * harmonic n := by
  simpa using sum_inv_two_mul_sub_one_pow (le_refl 1) n

/-- Odd-denominator quadratic reciprocal sum:
$\sum_{k=1}^n \frac{1}{(2k - 1)^2} = H(2; 2n) - \frac{1}{4} H(2; n)$. -/
theorem sum_inv_two_mul_sub_one_sq (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (2 * (k : ℚ) - 1) ^ 2) =
      altHarmonicSum [2] (2 * n) - (1 / 4 : ℚ) * altHarmonicSum [2] n := by
  have h := sum_inv_two_mul_sub_one_pow (m := 2) (by decide) n
  norm_num [altHarmonicSum_two_eq_quadraticHarmonic] at h ⊢
  exact h

private lemma altHarmonicSum_append_pos_add_neg_two_mul_succ (a : List ℤ) {b : ℕ} (hb : 1 ≤ b)
    (n : ℕ) :
    (altHarmonicSum (a ++ [(b : ℤ)]) (2 * (n + 1)) +
      altHarmonicSum (a ++ [-(b : ℤ)]) (2 * (n + 1))) =
      (altHarmonicSum (a ++ [(b : ℤ)]) (2 * n) + altHarmonicSum (a ++ [-(b : ℤ)]) (2 * n)) +
        2 * altHarmonicSum a (2 * n + 1) / ((2 * ((n + 1 : ℕ) : ℚ)) ^ b) := by
  have hbZ : (0 : ℤ) < (b : ℤ) := Nat.cast_pos.mpr hb
  have hSignPos : (b : ℤ).sign = 1 := Int.sign_eq_one_of_pos hbZ
  have hSignNeg : (-(b : ℤ)).sign = -1 := by rw [Int.sign_neg, Int.sign_eq_one_of_pos hbZ]
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, altHarmonicSum_succ_append_singleton,
    altHarmonicSum_succ_append_singleton, altHarmonicSum_succ_append_singleton,
    altHarmonicSum_succ_append_singleton, hSignPos, hSignNeg]
  simp only [Int.cast_one, Int.cast_neg, one_pow, Int.natAbs_natCast, Int.natAbs_neg]
  have hPowOdd : (-1 : ℚ) ^ (2 * n + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  have hPowEven : (-1 : ℚ) ^ (2 * n + 1 + 1) = 1 := by
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, pow_mul, neg_one_sq, one_pow]
  rw [hPowOdd, hPowEven, show ((2 * n + 1 + 1 : ℕ) : ℚ) = 2 * ((n + 1 : ℕ) : ℚ) by push_cast; ring]
  ring

/-- Even-index harmonic sum divided by $k$:
$$\sum_{k=1}^n \frac{H_{2k}}{k} = H(1, 1; 2n) + H(1, -1; 2n) + \frac{1}{2} H(2; n).$$ -/
theorem sum_harmonic_two_mul_div (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, harmonic (2 * k) / (k : ℚ)) =
      altHarmonicSum [1, 1] (2 * n) + altHarmonicSum [1, -1] (2 * n) +
        (1 / 2 : ℚ) * altHarmonicSum [2] n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hPair := altHarmonicSum_append_pos_add_neg_two_mul_succ [1] (le_refl 1) n
    simp only [List.singleton_append, Nat.cast_one, pow_one] at hPair
    have hH2 : harmonic (2 * (n + 1)) =
        harmonic (2 * n + 1) + 1 / (2 * ((n + 1 : ℕ) : ℚ)) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, harmonic_succ,
        show ((2 * n + 1 + 1 : ℕ) : ℚ) = 2 * ((n + 1 : ℕ) : ℚ) by push_cast; ring, one_div]
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih]
    simp only [altHarmonicSum_two_eq_quadraticHarmonic, NumberTheory.quadraticHarmonic_succ] at *
    simp only [altHarmonicSum_one_eq_harmonic] at hPair
    rw [hH2]
    set m : ℚ := ((n + 1 : ℕ) : ℚ)
    have hm0 : m ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hAlg : (harmonic (2 * n + 1) + 1 / (2 * m)) / m =
        2 * harmonic (2 * n + 1) / (2 * m) + (1 / 2 : ℚ) * (m ^ 2)⁻¹ := by
      field_simp [hm0]
    linear_combination hAlg - hPair

/-- Harmonic sum divided by $k$: $\sum_{k=1}^n \frac{H_k}{k} = H(1, 1; n) + H(2; n)$. -/
theorem sum_harmonic_div (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, harmonic k / (k : ℚ)) =
      altHarmonicSum [1, 1] n + altHarmonicSum [2] n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h11 : altHarmonicSum [1, 1] (n + 1) =
        altHarmonicSum [1, 1] n + harmonic n * (((n + 1 : ℕ) : ℚ)⁻¹) := by
      simpa [one_div] using altHarmonicSum_succ_pair 1 1 n
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih, h11, harmonic_succ]
    simp only [altHarmonicSum_two_eq_quadraticHarmonic, NumberTheory.quadraticHarmonic_succ]
    have hm0 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hm0]
    ring

/-- Even-index quadratic harmonic sum divided by $k$:
$$\sum_{k=1}^n \frac{H(2; 2k)}{k} = H(2, 1; 2n) + H(2, -1; 2n) + H(3; 2n) + H(-3; 2n).$$ -/
theorem sum_altHarmonicSum_two_two_mul_div (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, altHarmonicSum [2] (2 * k) / (k : ℚ)) =
      altHarmonicSum [2, 1] (2 * n) + altHarmonicSum [2, -1] (2 * n) +
        altHarmonicSum [3] (2 * n) + altHarmonicSum [-3] (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hPair21 := altHarmonicSum_append_pos_add_neg_two_mul_succ [2] (le_refl 1) n
    have hPair3 := altHarmonicSum_append_pos_add_neg_two_mul_succ [] (b := 3) (by decide) n
    simp only [List.singleton_append, List.nil_append, altHarmonicSum_nil, Nat.cast_one,
      Nat.cast_ofNat, pow_one, mul_one] at hPair21 hPair3
    have hQ2 : altHarmonicSum [2] (2 * (n + 1)) =
        altHarmonicSum [2] (2 * n + 1) + 1 / ((2 * ((n + 1 : ℕ) : ℚ)) ^ 2) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
      simp [show ((2 * n + 1 + 1 : ℕ) : ℚ) = 2 * ((n + 1 : ℕ) : ℚ) by push_cast; ring]
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih, hQ2]
    simp only [altHarmonicSum_two_eq_quadraticHarmonic] at hPair21 ⊢
    set m : ℚ := ((n + 1 : ℕ) : ℚ)
    have hm0 : m ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hAlg : (NumberTheory.quadraticHarmonic (2 * n + 1) + 1 / (2 * m) ^ 2) / m =
        2 * NumberTheory.quadraticHarmonic (2 * n + 1) / (2 * m) + 2 / (2 * m) ^ 3 := by
      field_simp [hm0]
    linear_combination hAlg - hPair21 - hPair3

/-- Even-index harmonic sum divided by $k^2$:
$$\sum_{k=1}^n \frac{H_{2k}}{k^2}
  = 2\bigl(H(1, 2; 2n) + H(1, -2; 2n) + H(3; 2n) + H(-3; 2n)\bigr).$$ -/
theorem sum_harmonic_two_mul_div_sq (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, harmonic (2 * k) / ((k : ℚ) ^ 2)) =
      2 * (altHarmonicSum [1, 2] (2 * n) + altHarmonicSum [1, -2] (2 * n) +
        altHarmonicSum [3] (2 * n) + altHarmonicSum [-3] (2 * n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hPair12 := altHarmonicSum_append_pos_add_neg_two_mul_succ [1] (b := 2) (by decide) n
    have hPair3 := altHarmonicSum_append_pos_add_neg_two_mul_succ [] (b := 3) (by decide) n
    simp only [List.singleton_append, List.nil_append, altHarmonicSum_nil,
      altHarmonicSum_one_eq_harmonic, Nat.cast_ofNat, mul_one] at hPair12 hPair3
    have hH2 : harmonic (2 * (n + 1)) =
        harmonic (2 * n + 1) + 1 / (2 * ((n + 1 : ℕ) : ℚ)) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, harmonic_succ,
        show ((2 * n + 1 + 1 : ℕ) : ℚ) = 2 * ((n + 1 : ℕ) : ℚ) by push_cast; ring, one_div]
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih, hH2]
    set m : ℚ := ((n + 1 : ℕ) : ℚ)
    have hm0 : m ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hAlg : (harmonic (2 * n + 1) + 1 / (2 * m)) / m ^ 2 =
        2 * (2 * harmonic (2 * n + 1) / (2 * m) ^ 2 + 2 / (2 * m) ^ 3) := by
      field_simp [hm0]
    linear_combination hAlg - 2 * hPair12 - 2 * hPair3

/-- Even-index squared harmonic sum divided by $k$:
$$\sum_{k=1}^n \frac{H_{2k}^2}{k}
  = 2 H(1, 1, 1; 2n) + 2 H(1, 1, -1; 2n) + H(2, 1; 2n) + H(2, -1; 2n)
    + 2 H(1, 2; 2n) + 2 H(1, -2; 2n) + H(3; 2n) + H(-3; 2n).$$ -/
theorem sum_harmonic_two_mul_sq_div (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, harmonic (2 * k) ^ 2 / (k : ℚ)) =
      2 * altHarmonicSum [1, 1, 1] (2 * n) + 2 * altHarmonicSum [1, 1, -1] (2 * n) +
        altHarmonicSum [2, 1] (2 * n) + altHarmonicSum [2, -1] (2 * n) +
        2 * altHarmonicSum [1, 2] (2 * n) + 2 * altHarmonicSum [1, -2] (2 * n) +
        altHarmonicSum [3] (2 * n) + altHarmonicSum [-3] (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hP111 := altHarmonicSum_append_pos_add_neg_two_mul_succ [1, 1] (le_refl 1) n
    have hP21 := altHarmonicSum_append_pos_add_neg_two_mul_succ [2] (le_refl 1) n
    have hP12 := altHarmonicSum_append_pos_add_neg_two_mul_succ [1] (b := 2) (by decide) n
    have hP3 := altHarmonicSum_append_pos_add_neg_two_mul_succ [] (b := 3) (by decide) n
    simp only [List.cons_append, List.nil_append, altHarmonicSum_nil,
      altHarmonicSum_one_eq_harmonic, altHarmonicSum_two_eq_quadraticHarmonic, Nat.cast_one,
      Nat.cast_ofNat, pow_one, mul_one] at hP111 hP21 hP12 hP3
    have hSq := two_mul_altHarmonicSum_one_one (2 * (n + 1))
    have h11Step : altHarmonicSum [1, 1] (2 * (n + 1)) =
        altHarmonicSum [1, 1] (2 * n + 1) + harmonic (2 * n + 1) / (2 * ((n + 1 : ℕ) : ℚ)) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, altHarmonicSum_succ_pair]
      simp only [altHarmonicSum_one_eq_harmonic, Int.sign_one, Int.cast_one, one_pow,
        Int.natAbs_one, pow_one]
      rw [show ((2 * n + 1 + 1 : ℕ) : ℚ) = 2 * ((n + 1 : ℕ) : ℚ) by push_cast; ring]
      ring
    have hQ2Step : NumberTheory.quadraticHarmonic (2 * (n + 1)) =
        NumberTheory.quadraticHarmonic (2 * n + 1) + 1 / ((2 * ((n + 1 : ℕ) : ℚ)) ^ 2) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, NumberTheory.quadraticHarmonic_succ,
        show ((2 * n + 1 + 1 : ℕ) : ℚ) = 2 * ((n + 1 : ℕ) : ℚ) by push_cast; ring, one_div]
    simp only [altHarmonicSum_two_eq_quadraticHarmonic] at hSq
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih]
    set m : ℚ := ((n + 1 : ℕ) : ℚ)
    have hm0 : m ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hSqEq : harmonic (2 * (n + 1)) ^ 2 =
        2 * altHarmonicSum [1, 1] (2 * n + 1) + 2 * harmonic (2 * n + 1) / (2 * m) +
          NumberTheory.quadraticHarmonic (2 * n + 1) + 1 / (2 * m) ^ 2 := by
      rw [h11Step, hQ2Step] at hSq
      linear_combination -hSq
    rw [hSqEq]
    have hAlg : (2 * altHarmonicSum [1, 1] (2 * n + 1) + 2 * harmonic (2 * n + 1) / (2 * m) +
          NumberTheory.quadraticHarmonic (2 * n + 1) + 1 / (2 * m) ^ 2) / m =
        2 * (2 * altHarmonicSum [1, 1] (2 * n + 1) / (2 * m)) +
          2 * NumberTheory.quadraticHarmonic (2 * n + 1) / (2 * m) +
          2 * (2 * harmonic (2 * n + 1) / (2 * m) ^ 2) + 2 / (2 * m) ^ 3 := by
      field_simp [hm0]
      ring
    linear_combination hAlg - 2 * hP111 - hP21 - 2 * hP12 - hP3

/-! ### Generating Product, Newton's Recurrence, and Fourth-Order Prime Product Congruence -/

private lemma replicate_succ_append {α : Type*} (r : ℕ) (x : α) :
    List.replicate (r + 1) x = List.replicate r x ++ [x] := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg (x :: ·) ih

private lemma altHarmonicSum_replicate_succ_pos {a : ℕ} (ha : 1 ≤ a) (r n : ℕ) :
    altHarmonicSum (List.replicate (r + 1) (a : ℤ)) (n + 1) =
      altHarmonicSum (List.replicate (r + 1) (a : ℤ)) n +
        altHarmonicSum (List.replicate r (a : ℤ)) n / (((n + 1 : ℕ) : ℚ) ^ a) := by
  have haZ : (0 : ℤ) < (a : ℤ) := Nat.cast_pos.mpr ha
  rw [replicate_succ_append, altHarmonicSum_succ_append_singleton, Int.sign_eq_one_of_pos haZ]
  simp [div_eq_mul_inv]

/-- Elementary symmetric generating-product identity for homogeneous positive indices $\{a\}^r$
($a \ge 1$):
$$\prod_{k=1}^n \left(1 + \frac{X}{k^a}\right) = \sum_{r=0}^n H(\{a\}^r; n)\, X^r.$$ -/
theorem prod_one_add_mul_inv_pow {a : ℕ} (ha : 1 ≤ a) (n : ℕ) (X : ℚ) :
    (∏ k ∈ Finset.Icc 1 n, (1 + X / ((k : ℚ) ^ a))) =
      ∑ r ∈ Finset.range (n + 1), altHarmonicSum (List.replicate r ((a : ℕ) : ℤ)) n * X ^ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Icc_one_succ, Finset.prod_insert (by simp), mul_comm _ (∏ k ∈ Finset.Icc 1 n, _), ih]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [List.replicate_zero, altHarmonicSum_nil, pow_zero, mul_one]
    have hStep : (∑ k ∈ Finset.range (n + 1),
        altHarmonicSum (List.replicate (k + 1) (a : ℤ)) (n + 1) * X ^ (k + 1)) =
        (∑ k ∈ Finset.range (n + 1),
          altHarmonicSum (List.replicate (k + 1) (a : ℤ)) n * X ^ (k + 1)) +
        (∑ k ∈ Finset.range (n + 1),
          altHarmonicSum (List.replicate k (a : ℤ)) n * X ^ k) *
            (X / (((n + 1 : ℕ) : ℚ) ^ a)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [altHarmonicSum_replicate_succ_pos ha k n]
      ring
    rw [hStep]
    have hShift : (∑ k ∈ Finset.range (n + 1),
        altHarmonicSum (List.replicate (k + 1) (a : ℤ)) n * X ^ (k + 1)) + 1 =
        ∑ r ∈ Finset.range (n + 1), altHarmonicSum (List.replicate r (a : ℤ)) n * X ^ r := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [List.replicate_zero, altHarmonicSum_nil, pow_zero, mul_one]
      rw [Finset.sum_range_succ, altHarmonicSum_of_lt_length (by simp), zero_mul, add_zero]
    linear_combination -hShift

private lemma sum_range_sub_add_last {α : Type*} [AddCommGroup α] (m : ℕ) (g : ℕ → α) :
    (∑ i ∈ Finset.range m, (g i - g (i + 1))) + g m = g 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, add_assoc, sub_add_cancel, ih]

/-- **Newton's symmetric-sum recurrence** for homogeneous alternating multiple harmonic sums
$H(\{a\}^r; n)$ ($a \ge 1$, $r \ge 1$):
$$r\, H(\{a\}^r; n) = \sum_{j=1}^r (-1)^{j-1} H(\{a\}^{r-j}; n)\, H(aj; n).$$ -/
theorem mul_altHarmonicSum_replicate_eq_sum {a r : ℕ} (ha : 1 ≤ a) (hr : 1 ≤ r) (n : ℕ) :
    (r : ℚ) * altHarmonicSum (List.replicate r (a : ℤ)) n =
      ∑ j ∈ Finset.Icc 1 r,
        (-1 : ℚ) ^ (j - 1) * altHarmonicSum (List.replicate (r - j) (a : ℤ)) n *
          altHarmonicSum [((a * j : ℕ) : ℤ)] n := by
  induction n generalizing r with
  | zero =>
    have hrNe : List.replicate r (a : ℤ) ≠ [] := by simp [Nat.ne_of_gt hr]
    rw [altHarmonicSum_zero_of_ne_nil hrNe, mul_zero]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [altHarmonicSum_zero_of_ne_nil (List.cons_ne_nil _ []), mul_zero]
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    set x : ℚ := 1 / (((n + 1 : ℕ) : ℚ) ^ a)
    have hRepStep : ∀ k : ℕ,
        altHarmonicSum (List.replicate (k + 1) (a : ℤ)) (n + 1) =
          altHarmonicSum (List.replicate (k + 1) (a : ℤ)) n +
            altHarmonicSum (List.replicate k (a : ℤ)) n * x := by
      intro k
      rw [altHarmonicSum_replicate_succ_pos ha k n]
      dsimp only [x]
      rw [div_eq_mul_one_div]
    have hPowerStep : ∀ j : ℕ, 1 ≤ j →
        altHarmonicSum [((a * j : ℕ) : ℤ)] (n + 1) =
          altHarmonicSum [((a * j : ℕ) : ℤ)] n + x ^ j := by
      intro j hj
      have hajZ : (0 : ℤ) < ((a * j : ℕ) : ℤ) := Nat.cast_pos.mpr (Nat.mul_pos ha hj)
      rw [altHarmonicSum_succ_singleton, Int.sign_eq_one_of_pos hajZ]
      simp only [Int.cast_one, one_pow, Int.natAbs_natCast]
      dsimp only [x]
      rw [one_div_pow, one_div, pow_mul, inv_eq_one_div]
    rw [sum_Icc_one_eq_sum_range]
    have hRangeStep : ∀ i ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ (i + 1 - 1) *
            altHarmonicSum (List.replicate (m + 1 - (i + 1)) (a : ℤ)) (n + 1) *
            altHarmonicSum [((a * (i + 1) : ℕ) : ℤ)] (n + 1) =
          (-1 : ℚ) ^ i * altHarmonicSum (List.replicate (m - i) (a : ℤ)) (n + 1) *
            (altHarmonicSum [((a * (i + 1) : ℕ) : ℤ)] n + x ^ (i + 1)) := by
      intro i _
      rw [Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub, hPowerStep (i + 1) (Nat.succ_pos i)]
    rw [Finset.sum_congr rfl hRangeStep]
    have hSplitSum : (∑ i ∈ Finset.range (m + 1),
          (-1 : ℚ) ^ i * altHarmonicSum (List.replicate (m - i) (a : ℤ)) (n + 1) *
            (altHarmonicSum [((a * (i + 1) : ℕ) : ℤ)] n + x ^ (i + 1))) =
        (∑ i ∈ Finset.range (m + 1),
          (-1 : ℚ) ^ i * altHarmonicSum (List.replicate (m - i) (a : ℤ)) (n + 1) *
            altHarmonicSum [((a * (i + 1) : ℕ) : ℤ)] n) +
        (∑ i ∈ Finset.range (m + 1),
          (-1 : ℚ) ^ i * altHarmonicSum (List.replicate (m - i) (a : ℤ)) (n + 1) *
            x ^ (i + 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hSplitSum]
    let g : ℕ → ℚ := fun i ↦
      (-1 : ℚ) ^ i * altHarmonicSum (List.replicate (m - i) (a : ℤ)) n * x ^ (i + 1)
    have hTelescope : (∑ i ∈ Finset.range (m + 1),
          (-1 : ℚ) ^ i * altHarmonicSum (List.replicate (m - i) (a : ℤ)) (n + 1) * x ^ (i + 1)) =
        altHarmonicSum (List.replicate m (a : ℤ)) n * x := by
      rw [Finset.sum_range_succ, Nat.sub_self, List.replicate_zero, altHarmonicSum_nil]
      have hSubTerms : (∑ i ∈ Finset.range m,
          (-1 : ℚ) ^ i * altHarmonicSum (List.replicate (m - i) (a : ℤ)) (n + 1) * x ^ (i + 1)) =
          ∑ i ∈ Finset.range m, (g i - g (i + 1)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiLt : i < m := Finset.mem_range.mp hi
        have hSubSucc : m - i = (m - (i + 1)) + 1 := by omega
        dsimp only [g]
        rw [hSubSucc, hRepStep (m - (i + 1)), pow_succ (-1 : ℚ) i, pow_succ x (i + 1)]; ring
      have hgm : (-1 : ℚ) ^ m * 1 * x ^ (m + 1) = g m := by
        dsimp only [g]; rw [Nat.sub_self, List.replicate_zero, altHarmonicSum_nil]
      rw [hSubTerms, hgm, sum_range_sub_add_last]; dsimp only [g]; simp
    have hRecTerms : (∑ i ∈ Finset.range (m + 1),
          (-1 : ℚ) ^ i * altHarmonicSum (List.replicate (m - i) (a : ℤ)) (n + 1) *
            altHarmonicSum [((a * (i + 1) : ℕ) : ℤ)] n) =
        ((m + 1 : ℕ) : ℚ) * altHarmonicSum (List.replicate (m + 1) (a : ℤ)) n +
          (m : ℚ) * altHarmonicSum (List.replicate m (a : ℤ)) n * x := by
      have hIH_m1 := ih (r := m + 1) (Nat.succ_pos m)
      rw [sum_Icc_one_eq_sum_range] at hIH_m1
      have hSplitTop : (∑ i ∈ Finset.range (m + 1),
            (-1 : ℚ) ^ i * altHarmonicSum (List.replicate (m - i) (a : ℤ)) (n + 1) *
              altHarmonicSum [((a * (i + 1) : ℕ) : ℤ)] n) =
          (∑ i ∈ Finset.range (m + 1),
            (-1 : ℚ) ^ (i + 1 - 1) *
              altHarmonicSum (List.replicate (m + 1 - (i + 1)) (a : ℤ)) n *
              altHarmonicSum [((a * (i + 1) : ℕ) : ℤ)] n) +
          x * ∑ i ∈ Finset.range m,
            (-1 : ℚ) ^ i * altHarmonicSum (List.replicate (m - (i + 1)) (a : ℤ)) n *
              altHarmonicSum [((a * (i + 1) : ℕ) : ℤ)] n := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.mul_sum]
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_self, Nat.sub_zero,
          List.replicate_zero, altHarmonicSum_nil]
        have hHead : (∑ i ∈ Finset.range m,
            (-1 : ℚ) ^ i * altHarmonicSum (List.replicate (m - i) (a : ℤ)) (n + 1) *
              altHarmonicSum [((a * (i + 1) : ℕ) : ℤ)] n) =
            (∑ i ∈ Finset.range m,
              (-1 : ℚ) ^ i * altHarmonicSum (List.replicate (m - i) (a : ℤ)) n *
                altHarmonicSum [((a * (i + 1) : ℕ) : ℤ)] n) +
            ∑ i ∈ Finset.range m,
              x * ((-1 : ℚ) ^ i * altHarmonicSum (List.replicate (m - (i + 1)) (a : ℤ)) n *
                altHarmonicSum [((a * (i + 1) : ℕ) : ℤ)] n) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiLt : i < m := Finset.mem_range.mp hi
          have hSubSucc : m - i = (m - (i + 1)) + 1 := by omega
          rw [hSubSucc, hRepStep (m - (i + 1))]; ring
        rw [hHead]; ring
      rw [hSplitTop, ← hIH_m1]
      rcases m with _ | m'
      · simp
      · have hIH_m := ih (r := m' + 1) (Nat.succ_pos m')
        rw [sum_Icc_one_eq_sum_range] at hIH_m
        have hSumM : (∑ i ∈ Finset.range (m' + 1),
            (-1 : ℚ) ^ i * altHarmonicSum (List.replicate (m' + 1 - (i + 1)) (a : ℤ)) n *
              altHarmonicSum [((a * (i + 1) : ℕ) : ℤ)] n) =
            ((m' + 1 : ℕ) : ℚ) * altHarmonicSum (List.replicate (m' + 1) (a : ℤ)) n := by
          rw [hIH_m]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_sub_cancel]
        rw [hSumM]; ring
    rw [hRecTerms, hTelescope, hRepStep m, Nat.cast_add, Nat.cast_one]; ring

/-- **Fourth-order prime-product expansion**: for any prime $p$, integer $m < p$, and $p$-integral
rational $c \in \mathbb{Q}$,
$$\prod_{k=1}^m \left(1 + \frac{c p}{k}\right)
  \equiv 1 + c p H(1; m) + c^2 p^2 H(1, 1; m) + c^3 p^3 H(1, 1, 1; m) \pmod{p^4}.$$ -/
theorem qModEq_prod_one_add_mul_prime_pow_four {p m : ℕ} (hp : p.Prime) (hm : m < p) (c : ℚ)
    (hc : Rat.IsModIntegral p c) :
    Rat.QModEq (p ^ 4)
      (∏ k ∈ Finset.Icc 1 m, (1 + c * (p : ℚ) / (k : ℚ)))
      (1 + c * (p : ℚ) * altHarmonicSum [1] m +
        c ^ 2 * (p : ℚ) ^ 2 * altHarmonicSum [1, 1] m +
        c ^ 3 * (p : ℚ) ^ 3 * altHarmonicSum [1, 1, 1] m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmLt : m < p := by omega
    have hCop : (m + 1).Coprime p :=
      (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
        have := Nat.le_of_dvd (by omega) hd; omega).symm
    set invM : ℚ := (((m + 1 : ℕ) : ℚ))⁻¹
    have hInvInt : Rat.IsModIntegral p invM :=
      ((Rat.isModIntegral_one p).div_natCast (by omega) hCop).congr (one_div _)
    have hFactorInt : Rat.IsModIntegral (p ^ 4) (1 + c * (p : ℚ) / ((m + 1 : ℕ) : ℚ)) := by
      have hTermInt : Rat.IsModIntegral p (c * (p : ℚ) * invM) :=
        (hc.mul (Rat.isModIntegral_natCast p p)).mul hInvInt
      exact ((Rat.isModIntegral_one (p ^ 4)).add (hTermInt.pow_right 4)).congr
        (by dsimp only [invM]; ring)
    rw [Icc_one_succ, Finset.prod_insert (by simp), mul_comm _ (∏ k ∈ Finset.Icc 1 m, _)]
    refine ((ih hmLt).mul_right hFactorInt).trans ?_
    have hH3Int : Rat.IsModIntegral p (altHarmonicSum [1, 1, 1] m) :=
      isModIntegral_altHarmonicSum_of_lt hp hmLt [1, 1, 1]
    have hRemInt : Rat.IsModIntegral p (c ^ 4 * altHarmonicSum [1, 1, 1] m * invM) :=
      ((hc.pow 4).mul hH3Int).mul hInvInt
    have hStep1 : altHarmonicSum [1] (m + 1) = altHarmonicSum [1] m + invM := by simp [invM]
    have hStep2 : altHarmonicSum [1, 1] (m + 1) =
        altHarmonicSum [1, 1] m + altHarmonicSum [1] m * invM := by
      simpa [invM, one_div] using altHarmonicSum_succ_pair 1 1 m
    have hStep3 : altHarmonicSum [1, 1, 1] (m + 1) =
        altHarmonicSum [1, 1, 1] m + altHarmonicSum [1, 1] m * invM := by
      simpa [invM, one_div] using altHarmonicSum_succ_triple 1 1 1 m
    rw [hStep1, hStep2, hStep3]
    exact ((Rat.QModEq.refl (p ^ 4)
      (1 + c * (p : ℚ) * (altHarmonicSum [1] m + invM) +
        c ^ 2 * (p : ℚ) ^ 2 * (altHarmonicSum [1, 1] m + altHarmonicSum [1] m * invM) +
        c ^ 3 * (p : ℚ) ^ 3 *
          (altHarmonicSum [1, 1, 1] m + altHarmonicSum [1, 1] m * invM))).add
      (Rat.qModEq_mul_prime_pow_zero hRemInt (le_refl 4))).congr
      (by dsimp only [invM]; ring) (by ring)

/-- **Third-order prime-product expansion**: for any prime $p$, integer $m < p$, and $p$-integral
rational $c \in \mathbb{Q}$,
$$\prod_{k=1}^m \left(1 + \frac{c p}{k}\right)
  \equiv 1 + c p H(1; m) + c^2 p^2 H(1, 1; m) \pmod{p^3}.$$ -/
theorem qModEq_prod_one_add_mul_prime_pow_three {p m : ℕ} (hp : p.Prime) (hm : m < p) (c : ℚ)
    (hc : Rat.IsModIntegral p c) :
    Rat.QModEq (p ^ 3)
      (∏ k ∈ Finset.Icc 1 m, (1 + c * (p : ℚ) / (k : ℚ)))
      (1 + c * (p : ℚ) * altHarmonicSum [1] m +
        c ^ 2 * (p : ℚ) ^ 2 * altHarmonicSum [1, 1] m) := by
  have h4 := (qModEq_prod_one_add_mul_prime_pow_four hp hm c hc).of_dvd
    (Nat.pow_dvd_pow p (by decide : 3 ≤ 4))
  have hTailInt : Rat.IsModIntegral p (c ^ 3 * altHarmonicSum [1, 1, 1] m) :=
    (hc.pow 3).mul (isModIntegral_altHarmonicSum_of_lt hp hm [1, 1, 1])
  have hTail0 : Rat.QModEq (p ^ 3) ((p : ℚ) ^ 3 * (c ^ 3 * altHarmonicSum [1, 1, 1] m)) 0 :=
    Rat.qModEq_mul_prime_pow_zero hTailInt (le_refl 3)
  exact h4.trans (((Rat.QModEq.refl (p ^ 3)
    (1 + c * (p : ℚ) * altHarmonicSum [1] m +
      c ^ 2 * (p : ℚ) ^ 2 * altHarmonicSum [1, 1] m)).add hTail0).congr (by ring) (by ring))

end Papers.arxiv_2109_09877
