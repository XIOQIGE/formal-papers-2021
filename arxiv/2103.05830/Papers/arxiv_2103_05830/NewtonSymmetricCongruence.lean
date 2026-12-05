module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Zhang, "Three supercongruences for
   Apéry numbers or Franel numbers", arXiv:2103.05830, https://arxiv.org/abs/2103.05830. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_05830.BinomialCongruences

import PaperLib.NumberTheory.ArithmeticFunction.MinkowskiNumber.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prime-Power Harmonic Sums, Newton's Identity, and Elementary Symmetric Congruences

This module establishes the prime-power harmonic and elementary symmetric polynomial congruences
underlying Lemma 2.2 (`\label{l2}`, `\label{tfangc14}`) of Yong Zhang, *Three supercongruences
for Apéry numbers or Franel numbers* (`arXiv:2103.05830`):

1. **Prime-power block decomposition and harmonic/power-sum congruences**
   (`Papers.«arxiv-2103.05830».sum_Icc_mul_prime_pow_pred_biUnion`,
   `Papers.«arxiv-2103.05830».sum_Icc_mul_prime_pow_pred_inv_modEq_zero_of_three`,
   `Papers.«arxiv-2103.05830».sum_Icc_mul_prime_pow_pred_inv_modEq_zero_of_two`,
   `Papers.«arxiv-2103.05830».sum_Icc_mul_prime_pow_pred_sq_inv_modEq_zero`,
   `Papers.«arxiv-2103.05830».sum_Icc_mul_prime_pow_pred_pow_inv_modEq_zero_small`):
   modular congruences for $\sum_{1 \le j < b p^s,\, p \nmid j} j^{-m}$ across $p = 2$, $p = 3$,
   and primes $p \ge 5$.
2. **Newton's identity and higher-order elementary symmetric sum congruences**
   (`Papers.«arxiv-2103.05830».esymm`, `Papers.«arxiv-2103.05830».powerSum`,
   `Papers.«arxiv-2103.05830».two_mul_sum_card_two_eq`,
   `Papers.«arxiv-2103.05830».natCast_mul_esymm_eq`,
   `Papers.«arxiv-2103.05830».prime_pow_mul_esymm_inv_modEq_zero`):
   Newton's recurrence $k\,e_k = \sum_{j=1}^k (-1)^{j-1} e_{k-j} P_j$ on finite sets and the
   $p$-adic divisibility of $p^{kr} e_k(1/j)$ for all $k \ge 3$ and $r, s \ge 1$.

## Main declarations

- `Papers.«arxiv-2103.05830».esymm`
- `Papers.«arxiv-2103.05830».powerSum`
- `Papers.«arxiv-2103.05830».two_mul_sum_card_two_eq`
- `Papers.«arxiv-2103.05830».natCast_mul_esymm_eq`
- `Papers.«arxiv-2103.05830».prime_pow_mul_esymm_inv_modEq_zero`

## Source correspondence

- `main.tex` (`arXiv:2103.05830`), Section 2, Lemma 2.2
  (`\label{l2}`, `\label{tfangc14}`, lines 162--166).
-/

@[expose] public section

namespace Papers.arxiv_2103_05830

open NumberTheory

/-! ### 1. Elementary Symmetric Sums, Power Sums, and Newton's Identity -/

/-- The $k$-th elementary symmetric polynomial $e_k(S, g) = \sum_{T \subseteq S, |T| = k}
\prod_{j \in T} g(j)$ over a finite set $S$. -/
def esymm {ι : Type*} (S : Finset ι) (g : ι → ℚ) (k : ℕ) : ℚ :=
  ∑ t ∈ S.powerset.filter (fun t ↦ t.card = k), ∏ j ∈ t, g j

/-- Definitional unfolding of `esymm`. -/
theorem esymm_def {ι : Type*} (S : Finset ι) (g : ι → ℚ) (k : ℕ) :
    esymm S g k = ∑ t ∈ S.powerset.filter (fun t ↦ t.card = k), ∏ j ∈ t, g j := rfl

/-- The $m$-th power sum $P_m(S, g) = \sum_{j \in S} g(j)^m$ over a finite set $S$. -/
def powerSum {ι : Type*} (S : Finset ι) (g : ι → ℚ) (m : ℕ) : ℚ :=
  ∑ j ∈ S, g j ^ m

/-- Definitional unfolding of `powerSum`. -/
theorem powerSum_def {ι : Type*} (S : Finset ι) (g : ι → ℚ) (m : ℕ) :
    powerSum S g m = ∑ j ∈ S, g j ^ m := rfl

/-- Quadratic elementary symmetric identity $2 e_2(S, f) = P_1(S, f)^2 - P_2(S, f)$. -/
theorem two_mul_sum_card_two_eq {ι : Type*} (S : Finset ι) (f : ι → ℚ) :
    2 * ∑ t ∈ S.powerset.filter (fun t ↦ t.card = 2), ∏ j ∈ t, f j =
      (∑ j ∈ S, f j) ^ 2 - ∑ j ∈ S, f j ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Finset.filter_singleton]
  | @insert x S hx ih =>
    have hPow : (insert x S).powerset.filter (fun t ↦ t.card = 2) =
        S.powerset.filter (fun t ↦ t.card = 2) ∪
          (S.powerset.filter (fun t ↦ t.card = 1)).image (insert x) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨htSub, htCard⟩
        by_cases hxt : x ∈ t
        · right
          refine ⟨t.erase x, ⟨?_, ?_⟩, Finset.insert_erase hxt⟩
          · intro y hy
            have hy' := Finset.mem_of_mem_erase hy
            rcases Finset.mem_insert.mp (htSub hy') with hxEq | hyS
            · exact absurd (hxEq ▸ hy) (Finset.notMem_erase x t)
            · exact hyS
          · rw [Finset.card_erase_of_mem hxt, htCard]
        · left
          refine ⟨fun y hy ↦ ?_, htCard⟩
          rcases Finset.mem_insert.mp (htSub hy) with hxEq | hyS
          · exact absurd (hxEq ▸ hy) hxt
          · exact hyS
      · rintro (⟨htSub, htCard⟩ | ⟨u, ⟨huSub, huCard⟩, rfl⟩)
        · exact ⟨Finset.Subset.trans htSub (Finset.subset_insert x S), htCard⟩
        · have hxu : x ∉ u := fun hmem ↦ hx (huSub hmem)
          exact ⟨Finset.insert_subset_insert x huSub,
            by rw [Finset.card_insert_of_notMem hxu, huCard]⟩
    have hDisj : Disjoint (S.powerset.filter (fun t ↦ t.card = 2))
        ((S.powerset.filter (fun t ↦ t.card = 1)).image (insert x)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_filter, Finset.mem_powerset] at ht1
      rw [Finset.mem_image] at ht2
      obtain ⟨u, _, rfl⟩ := ht2
      exact hx (ht1.1 (Finset.mem_insert_self x u))
    have hInj : ∀ u₁ ∈ S.powerset.filter (fun t ↦ t.card = 1),
        ∀ u₂ ∈ S.powerset.filter (fun t ↦ t.card = 1), insert x u₁ = insert x u₂ → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ hEq
      rw [Finset.mem_filter, Finset.mem_powerset] at hu₁ hu₂
      have hxu₁ : x ∉ u₁ := fun h ↦ hx (hu₁.1 h)
      have hxu₂ : x ∉ u₂ := fun h ↦ hx (hu₂.1 h)
      calc
        u₁ = (insert x u₁).erase x := (Finset.erase_insert hxu₁).symm
        _ = (insert x u₂).erase x := by rw [hEq]
        _ = u₂ := Finset.erase_insert hxu₂
    have hCardOne : ∑ t ∈ S.powerset.filter (fun t ↦ t.card = 1), ∏ j ∈ t, f j =
        ∑ j ∈ S, f j := by
      have hEq : S.powerset.filter (fun t ↦ t.card = 1) = S.image (fun j ↦ ({j} : Finset ι)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, Finset.card_eq_one]
        constructor
        · rintro ⟨htSub, y, rfl⟩
          exact ⟨y, htSub (Finset.mem_singleton_self y), rfl⟩
        · rintro ⟨y, hyS, rfl⟩
          exact ⟨Finset.singleton_subset_iff.mpr hyS, y, rfl⟩
      rw [hEq, Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.prod_singleton f j
    rw [hPow, Finset.sum_union hDisj, Finset.sum_image hInj]
    have hImgProd : ∑ u ∈ S.powerset.filter (fun t ↦ t.card = 1), ∏ j ∈ insert x u, f j =
        f x * ∑ u ∈ S.powerset.filter (fun t ↦ t.card = 1), ∏ j ∈ u, f j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_filter, Finset.mem_powerset] at hu
      exact Finset.prod_insert (fun h ↦ hx (hu.1 h))
    rw [hImgProd, hCardOne, Finset.sum_insert hx, Finset.sum_insert hx]
    linear_combination ih

private def sumCardPow {ι : Type*} (S : Finset ι) (g : ι → ℚ) (k m : ℕ) : ℚ :=
  ∑ t ∈ S.powerset.filter (fun t ↦ t.card = k), (∏ i ∈ t, g i) * ∑ j ∈ t, g j ^ m

private lemma sumCardPow_succ {ι : Type*} (S : Finset ι) (g : ι → ℚ) (k m : ℕ) :
    sumCardPow S g (k + 1) m =
      esymm S g k * powerSum S g (m + 1) - sumCardPow S g k (m + 1) := by
  classical
  dsimp only [sumCardPow, esymm, powerSum]
  have hLhs :
      ∑ t ∈ S.powerset.filter (fun t ↦ t.card = k + 1), (∏ i ∈ t, g i) * ∑ j ∈ t, g j ^ m =
        ∑ p ∈ (S.powerset.filter (fun t ↦ t.card = k + 1)).sigma (fun t ↦ t),
          (∏ i ∈ p.1, g i) * g p.2 ^ m := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]
  have hRhs :
      (∑ u ∈ S.powerset.filter (fun u ↦ u.card = k), ∏ i ∈ u, g i) * (∑ j ∈ S, g j ^ (m + 1)) -
        ∑ u ∈ S.powerset.filter (fun u ↦ u.card = k), (∏ i ∈ u, g i) * ∑ j ∈ u, g j ^ (m + 1) =
        ∑ p ∈ (S.powerset.filter (fun u ↦ u.card = k)).sigma (fun u ↦ S \ u),
          (∏ i ∈ p.1, g i) * g p.2 ^ (m + 1) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hu
    rw [← mul_sub, ← Finset.sum_sdiff hu.1, add_sub_cancel_right, Finset.mul_sum]
  rw [hLhs, hRhs]
  refine Finset.sum_nbij'
    (fun p ↦ ⟨p.1.erase p.2, p.2⟩)
    (fun q ↦ ⟨insert q.2 q.1, q.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hp
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset, Finset.mem_sdiff]
    refine ⟨⟨Finset.Subset.trans (Finset.erase_subset p.2 p.1) hp.1.1, ?_⟩,
      hp.1.1 hp.2, Finset.notMem_erase p.2 p.1⟩
    rw [Finset.card_erase_of_mem hp.2, hp.1.2]
    rfl
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset, Finset.mem_sdiff] at hq
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨⟨Finset.insert_subset hq.2.1 hq.1.1, ?_⟩, Finset.mem_insert_self q.2 q.1⟩
    rw [Finset.card_insert_of_notMem hq.2.2, hq.1.2]
  · intro p hp
    rw [Finset.mem_sigma] at hp
    exact Sigma.ext (Finset.insert_erase hp.2) (heq_of_eq rfl)
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_sdiff] at hq
    exact Sigma.ext (Finset.erase_insert hq.2.2) (heq_of_eq rfl)
  · intro p hp
    rw [Finset.mem_sigma] at hp
    have hProd := Finset.mul_prod_erase p.1 g hp.2
    calc
      (∏ i ∈ p.1, g i) * g p.2 ^ m =
          (g p.2 * ∏ i ∈ p.1.erase p.2, g i) * g p.2 ^ m := by rw [← hProd]
      _ = (∏ i ∈ p.1.erase p.2, g i) * g p.2 ^ (m + 1) := by rw [pow_succ]; ring

/-- **Newton's identity** on finite sets: for any $k \ge 1$,
$$k\,e_k(S, g) = \sum_{j=1}^{k} (-1)^{j-1} e_{k-j}(S, g)\,P_j(S, g).$$ -/
theorem natCast_mul_esymm_eq {ι : Type*} (S : Finset ι) (g : ι → ℚ) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℚ) * esymm S g k =
      ∑ j ∈ Finset.Icc 1 k, (-1 : ℚ) ^ (j - 1) * esymm S g (k - j) * powerSum S g j := by
  have hGeneral : ∀ d : ℕ, ∀ m : ℕ, d ≤ k → 1 ≤ d →
      sumCardPow S g d m =
        ∑ j ∈ Finset.Icc 1 d, (-1 : ℚ) ^ (j - 1) * esymm S g (d - j) * powerSum S g (m + j) := by
    intro d
    induction d with
    | zero => intro _ _ hd0; omega
    | succ d ih =>
      intro m _ _
      rw [sumCardPow_succ]
      rcases eq_or_ne d 0 with rfl | hd0
      · have h0 : sumCardPow S g 0 (m + 1) = 0 := by
          dsimp only [sumCardPow]
          refine Finset.sum_eq_zero fun t ht ↦ ?_
          rw [Finset.mem_filter] at ht
          rw [Finset.card_eq_zero.mp ht.2, Finset.sum_empty, mul_zero]
        simp [h0, Finset.Icc_self]
      · rw [ih (m + 1) (by omega) (by omega)]
        have hIcc : Finset.Icc 1 (d + 1) = insert 1 (Finset.Icc 2 (d + 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hShift : ∑ j ∈ Finset.Icc 2 (d + 1),
            (-1 : ℚ) ^ (j - 1) * esymm S g (d + 1 - j) * powerSum S g (m + j) =
            - ∑ j ∈ Finset.Icc 1 d,
              (-1 : ℚ) ^ (j - 1) * esymm S g (d - j) * powerSum S g (m + 1 + j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_nbij' (fun j ↦ j - 1) (fun j ↦ j + 1) ?_ ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
          · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
          · intro j hj; rw [Finset.mem_Icc] at hj; omega
          · intro j _; omega
          · intro j hj
            rw [Finset.mem_Icc] at hj
            have hExp : j - 1 = (j - 1 - 1) + 1 := by omega
            have hSub : d + 1 - j = d - (j - 1) := by omega
            have hPow : m + j = m + 1 + (j - 1) := by omega
            conv_lhs => rw [hExp, pow_succ]
            rw [hSub, hPow]
            ring
        rw [hShift]
        simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel]
        ring
  have h0 := hGeneral k 0 (le_refl k) hk
  have hCard : sumCardPow S g k 0 = (k : ℚ) * esymm S g k := by
    dsimp only [sumCardPow, esymm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_filter] at ht
    simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, ht.2]
    ring
  rw [← hCard, h0]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [zero_add]

/-! ### 2. Prime-Power Block Decomposition and Power-Sum Congruences -/

/-- Block decomposition of $\{1 \le j < b p^s : p \nmid j\}$ into $b$ intervals of length $p^s$. -/
theorem sum_Icc_mul_prime_pow_pred_biUnion {α : Type*} [AddCommMonoid α] {p s : ℕ}
    [hp : Fact p.Prime] (b : ℕ) (f : ℕ → α) :
    ∑ j ∈ (Finset.Icc 1 (b * p ^ s - 1)).filter (fun j ↦ ¬ p ∣ j), f j =
      ∑ l ∈ Finset.range b,
        ∑ j ∈ (Finset.Ico (l * p ^ s) ((l + 1) * p ^ s)).filter (fun j ↦ ¬ p ∣ j), f j := by
  have hPartition : (Finset.Icc 1 (b * p ^ s - 1)).filter (fun j ↦ ¬ p ∣ j) =
      (Finset.range b).biUnion
        (fun l ↦ (Finset.Ico (l * p ^ s) ((l + 1) * p ^ s)).filter (fun j ↦ ¬ p ∣ j)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hnd⟩
      have hps : 0 < p ^ s := Nat.pow_pos hp.out.pos
      refine ⟨j / p ^ s, (Nat.div_lt_iff_lt_mul hps).mpr (by omega),
        ⟨Nat.div_mul_le_self j (p ^ s), ?_⟩, hnd⟩
      rw [Nat.succ_mul]
      exact lt_of_lt_of_le (Nat.lt_div_mul_add hps) (by omega)
    · rintro ⟨l, hl, ⟨hj1, hj2⟩, hnd⟩
      have hj0 : j ≠ 0 := fun h0 ↦ hnd (h0 ▸ dvd_zero p)
      have hMul : (l + 1) * p ^ s ≤ b * p ^ s := Nat.mul_le_mul_right _ (by omega)
      exact ⟨⟨by omega, by omega⟩, hnd⟩
  rw [hPartition, Finset.sum_biUnion]
  intro l₁ _ l₂ _ hNe
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
  have h1 : j / p ^ s = l₁ := by
    apply Nat.div_eq_of_lt_le hj₁.1.1
    rw [Nat.succ_mul] at hj₁
    exact by linarith [hj₁.1.2]
  have h2 : j / p ^ s = l₂ := by
    apply Nat.div_eq_of_lt_le hj₂.1.1
    rw [Nat.succ_mul] at hj₂
    exact by linarith [hj₂.1.2]
  exact hNe (h1.symm.trans h2)

/-- For any prime $p$, $s \ge 1$, and $m \in \mathbb{N}$,
$\sum_{1 \le j < p^s,\, p \nmid j} j^{-m} \equiv 0 \pmod{p^{s-1}}$. -/
theorem sum_Icc_coprime_pow_inv_modEq_zero_all_prime {p s m : ℕ} [hp : Fact p.Prime]
    (hs : 1 ≤ s) :
    Rat.QModEq (p ^ (s - 1))
      (∑ j ∈ (Finset.Icc 1 (p ^ s - 1)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ m)⁻¹)) 0 := by
  induction s, hs using Nat.le_induction with
  | base => simp [Rat.qModEq_iff]
  | succ k hk ih =>
    have hSumBlocks :
        Rat.QModEq (p ^ k)
          (∑ j ∈ (Finset.Icc 1 (p ^ (k + 1) - 1)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ m)⁻¹))
          ((p : ℚ) *
            ∑ j ∈ (Finset.Icc 1 (p ^ k - 1)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ m)⁻¹)) := by
      have hPow : p ^ (k + 1) = p * p ^ k := by rw [pow_succ']
      rw [hPow, sum_Icc_mul_prime_pow_pred_biUnion (p := p) (s := k) p]
      have hConst : (p : ℚ) *
          ∑ j ∈ (Finset.Icc 1 (p ^ k - 1)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ m)⁻¹) =
          ∑ _u ∈ Finset.range p,
            ∑ j ∈ (Finset.Icc 1 (p ^ k - 1)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ m)⁻¹) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hConst]
      refine Rat.QModEq.sum _ fun u _ ↦ ?_
      rw [sum_Ico_mul_prime_pow_filter_not_dvd hk u (fun j ↦ (((j : ℚ) ^ m)⁻¹))]
      refine Rat.QModEq.sum _ fun j hj ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hMp : p ∣ p ^ k := dvd_pow_self p (by omega)
      have hNotL : ¬ p ∣ (u * p ^ k + j) :=
        fun hd ↦ hj.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right hMp u)).mp hd)
      have hCop1 := ((hp.out.coprime_iff_not_dvd.mpr hNotL).symm.pow_right k).pow_left m
      have hCop2 := ((hp.out.coprime_iff_not_dvd.mpr hj.2).symm.pow_right k).pow_left m
      have hInt1 : Rat.IsModIntegral (p ^ k) ((((u * p ^ k + j : ℕ) : ℚ) ^ m)⁻¹) := by
        simpa [Nat.cast_pow] using (Rat.isModIntegral_one _).div_natCast
          (pow_ne_zero m (by omega)) hCop1
      have hInt2 : Rat.IsModIntegral (p ^ k) (((j : ℚ) ^ m)⁻¹) := by
        simpa [Nat.cast_pow] using (Rat.isModIntegral_one _).div_natCast
          (pow_ne_zero m (by omega)) hCop2
      rw [Rat.qModEq_iff_zmodOf_eq hInt1 hInt2,
        show (((u * p ^ k + j : ℕ) : ℚ) ^ m)⁻¹ = ((((u * p ^ k + j) ^ m : ℕ) : ℚ))⁻¹ by
          push_cast; rfl,
        show (((j : ℚ) ^ m)⁻¹) = (((j ^ m : ℕ) : ℚ))⁻¹ by push_cast; rfl,
        Rat.zmodOf_natCast_inv (pow_ne_zero m (by omega)) hCop1,
        Rat.zmodOf_natCast_inv (pow_ne_zero m (by omega)) hCop2]
      congr 1
      push_cast
      have hZero : ((p : ZMod (p ^ k)) ^ k) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [hZero]
      ring
    rw [Nat.add_sub_cancel]
    rcases eq_or_ne k 1 with rfl | hk2
    · refine hSumBlocks.trans ?_
      have hInt1 : Rat.IsModIntegral p
          (∑ j ∈ (Finset.Icc 1 (p ^ 1 - 1)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ m)⁻¹)) := by
        refine Rat.isModIntegral_sum _ _ fun j hj ↦ ?_
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        have hCop := ((hp.out.coprime_iff_not_dvd.mpr hj.2).symm).pow_left m
        simpa [Nat.cast_pow] using (Rat.isModIntegral_one p).div_natCast
          (pow_ne_zero m (by omega)) hCop
      simpa using Rat.qModEq_mul_prime_pow_zero (p := p) (k := 1) (m := 1) hInt1 (le_refl 1)
    · have hLift := ih.mul_prime_pow_modulus (p := p) (k := 1) (m := k - 1) (by omega)
      rw [show 1 + (k - 1) = k by omega, pow_one] at hLift
      exact hSumBlocks.trans (hLift.congr rfl (mul_zero _))

/-- For $p = 3$ and $s \ge 1$, $\sum_{1 \le j < b \cdot 3^s,\, 3 \nmid j} 1/j \equiv 0
\pmod{3^{2s-1}}$. -/
theorem sum_Icc_mul_prime_pow_pred_inv_modEq_zero_of_three {s b : ℕ} (hs : 1 ≤ s) :
    Rat.QModEq (3 ^ (2 * s - 1))
      (∑ j ∈ (Finset.Icc 1 (b * 3 ^ s - 1)).filter (fun j ↦ ¬ 3 ∣ j), ((j : ℚ)⁻¹)) 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [sum_Icc_mul_prime_pow_pred_biUnion (p := 3) (s := s) b, ← Finset.sum_const_zero]
  refine Rat.QModEq.sum _ fun l _ ↦ ?_
  rcases eq_or_ne s 1 with rfl | hs2
  · simpa using sum_Ico_coprime_inv_modEq_zero_of_odd (p := 3) (r := 1) (by decide) (le_refl 1) l
  · rw [sum_Ico_mul_prime_pow_filter_not_dvd (p := 3) hs l (fun j ↦ ((j : ℚ)⁻¹))]
    set M := 3 ^ s
    have hOdd : M % 2 = 1 := by dsimp only [M]; rw [Nat.pow_mod]; norm_num
    have hHalf : 2 * ((M - 1) / 2) = M - 1 := by omega
    have hMp : 3 ∣ M := dvd_pow_self 3 (by omega)
    have hSplit : (Finset.Icc (1 : ℕ) (M - 1)).filter (fun j ↦ ¬ 3 ∣ j) =
        (Finset.Icc (1 : ℕ) ((M - 1) / 2)).filter (fun j ↦ ¬ 3 ∣ j) ∪
          (Finset.Icc ((M - 1) / 2 + 1) (M - 1)).filter (fun j ↦ ¬ 3 ∣ j) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]; omega
    have hDisj : Disjoint ((Finset.Icc (1 : ℕ) ((M - 1) / 2)).filter (fun j ↦ ¬ 3 ∣ j))
        ((Finset.Icc ((M - 1) / 2 + 1) (M - 1)).filter (fun j ↦ ¬ 3 ∣ j)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; rw [Finset.mem_filter, Finset.mem_Icc] at h1 h2
      omega
    rw [hSplit, Finset.sum_union hDisj]
    have hRefl : ∑ j ∈ (Finset.Icc ((M - 1) / 2 + 1) (M - 1)).filter (fun j ↦ ¬ 3 ∣ j),
        (((l * M + j : ℕ) : ℚ)⁻¹) =
        ∑ j ∈ (Finset.Icc (1 : ℕ) ((M - 1) / 2)).filter (fun j ↦ ¬ 3 ∣ j),
          (((l * M + (M - j) : ℕ) : ℚ)⁻¹) := by
      refine Finset.sum_nbij' (fun j ↦ M - j) (fun j ↦ M - j) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        refine ⟨⟨by omega, by omega⟩, fun hd ↦ hj.2 ?_⟩
        exact (Nat.dvd_add_right hd).mp (by rwa [Nat.sub_add_cancel (by omega)])
      · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        refine ⟨⟨by omega, by omega⟩, fun hd ↦ hj.2 ?_⟩
        exact (Nat.dvd_add_right hd).mp (by rwa [Nat.sub_add_cancel (by omega)])
      · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj; omega
      · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj; omega
      · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj; congr 2; omega
    rw [hRefl, ← Finset.sum_add_distrib]
    have hPair : ∑ j ∈ (Finset.Icc (1 : ℕ) ((M - 1) / 2)).filter (fun j ↦ ¬ 3 ∣ j),
        ((((l * M + j : ℕ) : ℚ)⁻¹) + (((l * M + (M - j) : ℕ) : ℚ)⁻¹)) =
        (3 : ℚ) ^ s * ((2 * (l : ℚ) + 1) *
          ∑ j ∈ (Finset.Icc (1 : ℕ) ((M - 1) / 2)).filter (fun j ↦ ¬ 3 ∣ j),
            ((((l * M + j) * (l * M + (M - j)) : ℕ) : ℚ)⁻¹)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hA0 : ((l * M + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hB0 : ((l * M + (M - j) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hSumNat : (l * M + j) + (l * M + (M - j)) = (2 * l + 1) * M := by
        have hjM : j ≤ M := by omega
        zify [hjM]
        ring
      have hSumQ : ((l * M + j : ℕ) : ℚ) + ((l * M + (M - j) : ℕ) : ℚ) =
          (3 : ℚ) ^ s * (2 * (l : ℚ) + 1) := by
        have hC := congrArg (Nat.cast : ℕ → ℚ) hSumNat
        rw [Nat.cast_add] at hC; rw [hC]; dsimp only [M]; push_cast; ring
      rw [Nat.cast_mul]; field_simp [hA0, hB0]; linear_combination hSumQ
    rw [hPair, show 2 * s - 1 = s + (s - 1) by omega]
    have hHalfSq : Rat.QModEq (3 ^ (s - 1))
        (∑ j ∈ (Finset.Icc (1 : ℕ) ((M - 1) / 2)).filter (fun j ↦ ¬ 3 ∣ j),
          (((j : ℚ) ^ 2)⁻¹)) 0 := by
      have hFull := sum_Icc_coprime_pow_inv_modEq_zero_all_prime (p := 3) (m := 2) hs
      have hReflSq :
          ∑ j ∈ (Finset.Icc ((M - 1) / 2 + 1) (M - 1)).filter (fun j ↦ ¬ 3 ∣ j),
            (((j : ℚ) ^ 2)⁻¹) =
          ∑ j ∈ (Finset.Icc (1 : ℕ) ((M - 1) / 2)).filter (fun j ↦ ¬ 3 ∣ j),
            ((((M - j : ℕ) : ℚ) ^ 2)⁻¹) := by
        refine Finset.sum_nbij' (fun j ↦ M - j) (fun j ↦ M - j) ?_ ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
          refine ⟨⟨by omega, by omega⟩, fun hd ↦ hj.2 ?_⟩
          exact (Nat.dvd_add_right hd).mp (by rwa [Nat.sub_add_cancel (by omega)])
        · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
          refine ⟨⟨by omega, by omega⟩, fun hd ↦ hj.2 ?_⟩
          exact (Nat.dvd_add_right hd).mp (by rwa [Nat.sub_add_cancel (by omega)])
        · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj; omega
        · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj; omega
        · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj
          have hSub : M - (M - j) = j := by omega
          rw [hSub]
      have hSym : Rat.QModEq (3 ^ (s - 1))
          (∑ j ∈ (Finset.Icc (1 : ℕ) ((M - 1) / 2)).filter (fun j ↦ ¬ 3 ∣ j),
            ((((M - j : ℕ) : ℚ) ^ 2)⁻¹))
          (∑ j ∈ (Finset.Icc (1 : ℕ) ((M - 1) / 2)).filter (fun j ↦ ¬ 3 ∣ j),
            (((j : ℚ) ^ 2)⁻¹)) := by
        refine Rat.QModEq.sum _ fun j hj ↦ ?_
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        have hNotM : ¬ 3 ∣ (M - j) := fun hd ↦
          hj.2 ((Nat.dvd_add_right hd).mp (by rwa [Nat.sub_add_cancel (by omega)]))
        have hCop1 := ((Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr hNotM).symm.pow_right
          (s - 1)).pow_left 2
        have hCop2 := ((Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr hj.2).symm.pow_right
          (s - 1)).pow_left 2
        have hInt1 : Rat.IsModIntegral (3 ^ (s - 1)) ((((M - j : ℕ) : ℚ) ^ 2)⁻¹) := by
          simpa [Nat.cast_pow] using (Rat.isModIntegral_one _).div_natCast
            (pow_ne_zero 2 (by omega)) hCop1
        have hInt2 : Rat.IsModIntegral (3 ^ (s - 1)) (((j : ℚ) ^ 2)⁻¹) := by
          simpa [Nat.cast_pow] using (Rat.isModIntegral_one _).div_natCast
            (pow_ne_zero 2 (by omega)) hCop2
        rw [Rat.qModEq_iff_zmodOf_eq hInt1 hInt2,
          show (((M - j : ℕ) : ℚ) ^ 2)⁻¹ = ((((M - j) ^ 2 : ℕ) : ℚ))⁻¹ by push_cast; rfl,
          show (((j : ℚ) ^ 2)⁻¹) = (((j ^ 2 : ℕ) : ℚ))⁻¹ by push_cast; rfl,
          Rat.zmodOf_natCast_inv (pow_ne_zero 2 (by omega)) hCop1,
          Rat.zmodOf_natCast_inv (pow_ne_zero 2 (by omega)) hCop2]
        congr 1
        have hMZero : ((M : ℕ) : ZMod (3 ^ (s - 1))) = 0 := by
          dsimp only [M]
          rw [show 3 ^ s = 3 ^ (s - 1) * 3 by rw [← pow_succ, Nat.sub_add_cancel hs],
            Nat.cast_mul, ZMod.natCast_self, zero_mul]
        push_cast; rw [Nat.cast_sub (by omega), hMZero]; ring
      have hTwo : Rat.QModEq (3 ^ (s - 1))
          (2 * ∑ j ∈ (Finset.Icc (1 : ℕ) ((M - 1) / 2)).filter (fun j ↦ ¬ 3 ∣ j),
            (((j : ℚ) ^ 2)⁻¹)) 0 := by
        have hSumEq := (Rat.QModEq.refl (3 ^ (s - 1))
          (∑ j ∈ (Finset.Icc (1 : ℕ) ((M - 1) / 2)).filter (fun j ↦ ¬ 3 ∣ j),
            (((j : ℚ) ^ 2)⁻¹))).add hSym.symm
        rw [hSplit, Finset.sum_union hDisj, hReflSq] at hFull
        exact (hSumEq.trans hFull).congr (by ring) rfl
      have hHalf3 : Rat.IsModIntegral (3 ^ (s - 1)) (1 / 2 : ℚ) :=
        (Rat.isModIntegral_div_two_pow (M := 3 ^ (s - 1)) (k := 1) 1
          ((Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr (by decide)).symm.pow_right
            (s - 1))).congr (by norm_num)
      exact (hTwo.mul_left hHalf3).congr (by ring) (mul_zero _)
    have hInnerMod : Rat.QModEq (3 ^ (s - 1))
        (∑ j ∈ (Finset.Icc (1 : ℕ) ((M - 1) / 2)).filter (fun j ↦ ¬ 3 ∣ j),
          ((((l * M + j) * (l * M + (M - j)) : ℕ) : ℚ)⁻¹))
        (-∑ j ∈ (Finset.Icc (1 : ℕ) ((M - 1) / 2)).filter (fun j ↦ ¬ 3 ∣ j),
          (((j : ℚ) ^ 2)⁻¹)) := by
      rw [← Finset.sum_neg_distrib]
      refine Rat.QModEq.sum _ fun j hj ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hNotA : ¬ 3 ∣ (l * M + j) :=
        fun hd ↦ hj.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right hMp l)).mp hd)
      have hNotB : ¬ 3 ∣ (l * M + (M - j)) := fun hd ↦ by
        have hd' := (Nat.dvd_add_right (dvd_mul_of_dvd_right hMp l)).mp hd
        exact hj.2 ((Nat.dvd_add_right hd').mp (by rwa [Nat.sub_add_cancel (by omega)]))
      have hCopAB : ((l * M + j) * (l * M + (M - j))).Coprime 3 :=
        (Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr hNotA).symm.mul_left
          (Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr hNotB).symm
      have hCopJ2 := ((Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr hj.2).symm.pow_right
        (s - 1)).pow_left 2
      have hInt1 : Rat.IsModIntegral (3 ^ (s - 1))
          ((((l * M + j) * (l * M + (M - j)) : ℕ) : ℚ)⁻¹) := by
        simpa using (Rat.isModIntegral_one _).div_natCast
          (Nat.mul_ne_zero (by omega) (by omega)) (hCopAB.pow_right (s - 1))
      have hIntJ2 : Rat.IsModIntegral (3 ^ (s - 1)) (((j : ℚ) ^ 2)⁻¹) := by
        simpa [Nat.cast_pow] using (Rat.isModIntegral_one _).div_natCast
          (pow_ne_zero 2 (by omega)) hCopJ2
      rw [Rat.qModEq_iff_zmodOf_eq hInt1 hIntJ2.neg,
        Rat.zmodOf_natCast_inv (Nat.mul_ne_zero (by omega) (by omega)) (hCopAB.pow_right (s - 1)),
        Rat.zmodOf_eq_intCast_mul_inv_of_eq_div (pow_ne_zero 2 (by omega)) hCopJ2 (a := -1)
          (by push_cast; ring),
        Int.cast_neg, Int.cast_one, Nat.cast_pow]
      have hDenEq : ((((l * M + j) * (l * M + (M - j)) : ℕ) : ZMod (3 ^ (s - 1)))) =
          -((j : ZMod (3 ^ (s - 1))) ^ 2) := by
        have hMZero : ((M : ℕ) : ZMod (3 ^ (s - 1))) = 0 := by
          dsimp only [M]
          rw [show 3 ^ s = 3 ^ (s - 1) * 3 by rw [← pow_succ, Nat.sub_add_cancel hs],
            Nat.cast_mul, ZMod.natCast_self, zero_mul]
        push_cast; rw [Nat.cast_sub (by omega), hMZero]; ring
      rw [hDenEq]
      refine ZMod.inv_eq_of_mul_eq_one _ _ _ ?_
      have hu : IsUnit ((j : ZMod (3 ^ (s - 1))) ^ 2) := by
        simpa using (ZMod.isUnit_iff_coprime (j ^ 2) (3 ^ (s - 1))).mpr hCopJ2
      calc
        (-((j : ZMod (3 ^ (s - 1))) ^ 2)) * (-1 * ((j : ZMod (3 ^ (s - 1))) ^ 2)⁻¹) =
            ((j : ZMod (3 ^ (s - 1))) ^ 2) * ((j : ZMod (3 ^ (s - 1))) ^ 2)⁻¹ := by ring
        _ = 1 := ZMod.mul_inv_of_unit _ hu
    have hTot := (hInnerMod.trans hHalfSq.neg).mul_left
      ((Rat.isModIntegral_natCast (3 ^ (s - 1)) 2).mul
        (Rat.isModIntegral_natCast (3 ^ (s - 1)) l) |>.add (Rat.isModIntegral_one _))
    have hTot0 : Rat.QModEq (3 ^ (s - 1))
        ((2 * (l : ℚ) + 1) *
          ∑ j ∈ (Finset.Icc (1 : ℕ) ((M - 1) / 2)).filter (fun j ↦ ¬ 3 ∣ j),
            ((((l * M + j) * (l * M + (M - j)) : ℕ) : ℚ)⁻¹)) 0 :=
      hTot.congr rfl (by ring)
    have hLift := hTot0.mul_prime_pow_modulus (p := 3) (k := s) (m := s - 1) (by omega)
    exact hLift.congr rfl (mul_zero _)

/-- For $p = 2$ and $s \ge 2$, $\sum_{1 \le j < b \cdot 2^s,\, 2 \nmid j} 1/j \equiv 0
\pmod{2^{2s-2}}$. -/
theorem sum_Icc_mul_prime_pow_pred_inv_modEq_zero_of_two {s b : ℕ} (hs : 2 ≤ s) :
    Rat.QModEq (2 ^ (2 * s - 2))
      (∑ j ∈ (Finset.Icc 1 (b * 2 ^ s - 1)).filter (fun j ↦ ¬ 2 ∣ j), ((j : ℚ)⁻¹)) 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [sum_Icc_mul_prime_pow_pred_biUnion (p := 2) (s := s) b, ← Finset.sum_const_zero]
  refine Rat.QModEq.sum _ fun l _ ↦ ?_
  rw [sum_Ico_mul_prime_pow_filter_not_dvd (p := 2) (by omega) l (fun j ↦ ((j : ℚ)⁻¹))]
  set M := 2 ^ s
  set H := 2 ^ (s - 1)
  have hHalf : 2 * H = M := by
    dsimp only [H, M]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hHalfPos : 1 ≤ H := Nat.one_le_pow (s - 1) 2 (by decide)
  have hMPos : 2 ≤ M := by omega
  have h2M : 2 ∣ M := dvd_pow_self 2 (by omega)
  have h2H : 2 ∣ H := dvd_pow_self 2 (by omega)
  have hSplit : (Finset.Icc (1 : ℕ) (M - 1)).filter (fun j ↦ ¬ 2 ∣ j) =
      (Finset.Icc (1 : ℕ) H).filter (fun j ↦ ¬ 2 ∣ j) ∪
        (Finset.Icc (H + 1) (M - 1)).filter (fun j ↦ ¬ 2 ∣ j) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]; omega
  have hDisj : Disjoint ((Finset.Icc (1 : ℕ) H).filter (fun j ↦ ¬ 2 ∣ j))
      ((Finset.Icc (H + 1) (M - 1)).filter (fun j ↦ ¬ 2 ∣ j)) := by
    rw [Finset.disjoint_left]; intro j h1 h2; rw [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
  rw [hSplit, Finset.sum_union hDisj]
  have hRefl : ∑ j ∈ (Finset.Icc (H + 1) (M - 1)).filter (fun j ↦ ¬ 2 ∣ j),
      (((l * M + j : ℕ) : ℚ)⁻¹) =
      ∑ j ∈ (Finset.Icc (1 : ℕ) H).filter (fun j ↦ ¬ 2 ∣ j),
        (((l * M + (M - j) : ℕ) : ℚ)⁻¹) := by
    refine Finset.sum_nbij' (fun j ↦ M - j) (fun j ↦ M - j) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      refine ⟨⟨by omega, by omega⟩, fun hd ↦ hj.2 ?_⟩
      exact (Nat.dvd_add_right hd).mp (by rwa [Nat.sub_add_cancel (by omega)])
    · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      have hjNeH : j ≠ H := fun hEq ↦ hj.2 (hEq ▸ h2H)
      refine ⟨⟨by omega, by omega⟩, fun hd ↦ hj.2 ?_⟩
      exact (Nat.dvd_add_right hd).mp (by rwa [Nat.sub_add_cancel (by omega)])
    · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj; omega
    · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj; omega
    · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj; congr 2; omega
  rw [hRefl, ← Finset.sum_add_distrib]
  have hPair : ∑ j ∈ (Finset.Icc (1 : ℕ) H).filter (fun j ↦ ¬ 2 ∣ j),
      ((((l * M + j : ℕ) : ℚ)⁻¹) + (((l * M + (M - j) : ℕ) : ℚ)⁻¹)) =
      (2 : ℚ) ^ s * ((2 * (l : ℚ) + 1) *
        ∑ j ∈ (Finset.Icc (1 : ℕ) H).filter (fun j ↦ ¬ 2 ∣ j),
          ((((l * M + j) * (l * M + (M - j)) : ℕ) : ℚ)⁻¹)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    have hA0 : ((l * M + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hB0 : ((l * M + (M - j) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hSumNat : (l * M + j) + (l * M + (M - j)) = (2 * l + 1) * M := by
      have hjM : j ≤ M := by omega
      zify [hjM]
      ring
    have hSumQ : ((l * M + j : ℕ) : ℚ) + ((l * M + (M - j) : ℕ) : ℚ) =
        (2 : ℚ) ^ s * (2 * (l : ℚ) + 1) := by
      have hC := congrArg (Nat.cast : ℕ → ℚ) hSumNat
      rw [Nat.cast_add] at hC; rw [hC]; dsimp only [M]; push_cast; ring
    rw [Nat.cast_mul]; field_simp [hA0, hB0]; linear_combination hSumQ
  rw [hPair]
  have hHalfSq : Rat.QModEq (2 ^ (s - 2))
      (∑ j ∈ (Finset.Icc (1 : ℕ) H).filter (fun j ↦ ¬ 2 ∣ j),
        (((j : ℚ) ^ 2)⁻¹)) 0 := by
    have hFull := sum_Icc_coprime_pow_inv_modEq_zero_all_prime (p := 2) (m := 2) (by omega : 1 ≤ s)
    have hReflSq :
        ∑ j ∈ (Finset.Icc (H + 1) (M - 1)).filter (fun j ↦ ¬ 2 ∣ j),
          (((j : ℚ) ^ 2)⁻¹) =
        ∑ j ∈ (Finset.Icc (1 : ℕ) H).filter (fun j ↦ ¬ 2 ∣ j),
          ((((M - j : ℕ) : ℚ) ^ 2)⁻¹) := by
      refine Finset.sum_nbij' (fun j ↦ M - j) (fun j ↦ M - j) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        refine ⟨⟨by omega, by omega⟩, fun hd ↦ hj.2 ?_⟩
        exact (Nat.dvd_add_right hd).mp (by rwa [Nat.sub_add_cancel (by omega)])
      · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        have hjNeH : j ≠ H := fun hEq ↦ hj.2 (hEq ▸ h2H)
        refine ⟨⟨by omega, by omega⟩, fun hd ↦ hj.2 ?_⟩
        exact (Nat.dvd_add_right hd).mp (by rwa [Nat.sub_add_cancel (by omega)])
      · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj; omega
      · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj; omega
      · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj
        have hSub : M - (M - j) = j := by omega
        rw [hSub]
    have hSym : Rat.QModEq H
        (∑ j ∈ (Finset.Icc (1 : ℕ) H).filter (fun j ↦ ¬ 2 ∣ j),
          ((((M - j : ℕ) : ℚ) ^ 2)⁻¹))
        (∑ j ∈ (Finset.Icc (1 : ℕ) H).filter (fun j ↦ ¬ 2 ∣ j),
          (((j : ℚ) ^ 2)⁻¹)) := by
      refine Rat.QModEq.sum _ fun j hj ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hNotM : ¬ 2 ∣ (M - j) := fun hd ↦
        hj.2 ((Nat.dvd_add_right hd).mp (by rwa [Nat.sub_add_cancel (by omega)]))
      have hCop1 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hNotM).symm.pow_right
        (s - 1)).pow_left 2
      have hCop2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hj.2).symm.pow_right
        (s - 1)).pow_left 2
      have hInt1 : Rat.IsModIntegral H ((((M - j : ℕ) : ℚ) ^ 2)⁻¹) := by
        simpa [H, Nat.cast_pow] using (Rat.isModIntegral_one _).div_natCast
          (pow_ne_zero 2 (by omega)) hCop1
      have hInt2 : Rat.IsModIntegral H (((j : ℚ) ^ 2)⁻¹) := by
        simpa [H, Nat.cast_pow] using (Rat.isModIntegral_one _).div_natCast
          (pow_ne_zero 2 (by omega)) hCop2
      rw [Rat.qModEq_iff_zmodOf_eq hInt1 hInt2,
        show (((M - j : ℕ) : ℚ) ^ 2)⁻¹ = ((((M - j) ^ 2 : ℕ) : ℚ))⁻¹ by push_cast; rfl,
        show (((j : ℚ) ^ 2)⁻¹) = (((j ^ 2 : ℕ) : ℚ))⁻¹ by push_cast; rfl,
        Rat.zmodOf_natCast_inv (pow_ne_zero 2 (by omega)) hCop1,
        Rat.zmodOf_natCast_inv (pow_ne_zero 2 (by omega)) hCop2]
      congr 1
      have hMZero : ((M : ℕ) : ZMod H) = 0 := by
        dsimp only [H, M]
        rw [show 2 ^ s = 2 ^ (s - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
          Nat.cast_mul, ZMod.natCast_self, zero_mul]
      push_cast; rw [Nat.cast_sub (by omega), hMZero]; ring
    have hTwo : Rat.QModEq H
        (((2 : ℕ) : ℚ) * ∑ j ∈ (Finset.Icc (1 : ℕ) H).filter (fun j ↦ ¬ 2 ∣ j),
          (((j : ℚ) ^ 2)⁻¹)) 0 := by
      have hSumEq := (Rat.QModEq.refl H
        (∑ j ∈ (Finset.Icc (1 : ℕ) H).filter (fun j ↦ ¬ 2 ∣ j),
          (((j : ℚ) ^ 2)⁻¹))).add hSym.symm
      rw [hSplit, Finset.sum_union hDisj, hReflSq] at hFull
      exact (hSumEq.trans hFull).congr (by push_cast; ring) rfl
    have hDvd2 : 2 * 2 ^ (s - 2) ∣ H := by
      dsimp only [H]
      rw [← pow_succ', show s - 2 + 1 = s - 1 by omega]
    have hDvd2' : 2 ^ (s - 2) ∣ H := pow_dvd_pow 2 (by omega)
    have hHalfInt : Rat.IsModIntegral (2 ^ (s - 2))
        (∑ j ∈ (Finset.Icc (1 : ℕ) H).filter (fun j ↦ ¬ 2 ∣ j),
          (((j : ℚ) ^ 2)⁻¹)) := by
      refine Rat.isModIntegral_sum _ _ fun j hj ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hCop := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hj.2).symm.pow_right
        (s - 1)).pow_left 2
      simpa [Nat.cast_pow] using (Rat.isModIntegral_one _).div_natCast
        (pow_ne_zero 2 (by omega)) (hCop.coprime_dvd_right hDvd2')
    have hTwo' : Rat.QModEq (2 * 2 ^ (s - 2))
        (((2 : ℕ) : ℚ) * ∑ j ∈ (Finset.Icc (1 : ℕ) H).filter (fun j ↦ ¬ 2 ∣ j),
          (((j : ℚ) ^ 2)⁻¹)) (((2 : ℕ) : ℚ) * 0) :=
      (hTwo.of_dvd hDvd2).congr rfl (by ring)
    exact hTwo'.cancel_natCast_modulus two_ne_zero hHalfInt (Rat.isModIntegral_zero _)
  have hInnerMod : Rat.QModEq (2 ^ (s - 2))
      (∑ j ∈ (Finset.Icc (1 : ℕ) H).filter (fun j ↦ ¬ 2 ∣ j),
        ((((l * M + j) * (l * M + (M - j)) : ℕ) : ℚ)⁻¹))
      (-∑ j ∈ (Finset.Icc (1 : ℕ) H).filter (fun j ↦ ¬ 2 ∣ j),
        (((j : ℚ) ^ 2)⁻¹)) := by
    rw [← Finset.sum_neg_distrib]
    refine Rat.QModEq.sum _ fun j hj ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    have hNotA : ¬ 2 ∣ (l * M + j) :=
      fun hd ↦ hj.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right h2M l)).mp hd)
    have hNotB : ¬ 2 ∣ (l * M + (M - j)) := fun hd ↦ by
      have hd' := (Nat.dvd_add_right (dvd_mul_of_dvd_right h2M l)).mp hd
      exact hj.2 ((Nat.dvd_add_right hd').mp (by rwa [Nat.sub_add_cancel (by omega)]))
    have hCopAB : ((l * M + j) * (l * M + (M - j))).Coprime 2 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hNotA).symm.mul_left
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hNotB).symm
    have hCopJ2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hj.2).symm.pow_right
      (s - 2)).pow_left 2
    have hInt1 : Rat.IsModIntegral (2 ^ (s - 2))
        ((((l * M + j) * (l * M + (M - j)) : ℕ) : ℚ)⁻¹) := by
      simpa using (Rat.isModIntegral_one _).div_natCast
        (Nat.mul_ne_zero (by omega) (by omega)) (hCopAB.pow_right (s - 2))
    have hIntJ2 : Rat.IsModIntegral (2 ^ (s - 2)) (((j : ℚ) ^ 2)⁻¹) := by
      simpa [Nat.cast_pow] using (Rat.isModIntegral_one _).div_natCast
        (pow_ne_zero 2 (by omega)) hCopJ2
    rw [Rat.qModEq_iff_zmodOf_eq hInt1 hIntJ2.neg,
      Rat.zmodOf_natCast_inv (Nat.mul_ne_zero (by omega) (by omega)) (hCopAB.pow_right (s - 2)),
      Rat.zmodOf_eq_intCast_mul_inv_of_eq_div (pow_ne_zero 2 (by omega)) hCopJ2 (a := -1)
        (by push_cast; ring),
      Int.cast_neg, Int.cast_one, Nat.cast_pow]
    have hDenEq : ((((l * M + j) * (l * M + (M - j)) : ℕ) : ZMod (2 ^ (s - 2)))) =
        -((j : ZMod (2 ^ (s - 2))) ^ 2) := by
      have hMZero : ((M : ℕ) : ZMod (2 ^ (s - 2))) = 0 := by
        dsimp only [M]
        have hExp : 2 ^ s = 2 ^ (s - 2) * 4 := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show s - 2 + 2 = s by omega]
        rw [hExp, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      push_cast; rw [Nat.cast_sub (by omega), hMZero]; ring
    rw [hDenEq]
    refine ZMod.inv_eq_of_mul_eq_one _ _ _ ?_
    have hu : IsUnit ((j : ZMod (2 ^ (s - 2))) ^ 2) := by
      simpa using (ZMod.isUnit_iff_coprime (j ^ 2) (2 ^ (s - 2))).mpr hCopJ2
    calc
      (-((j : ZMod (2 ^ (s - 2))) ^ 2)) * (-1 * ((j : ZMod (2 ^ (s - 2))) ^ 2)⁻¹) =
          ((j : ZMod (2 ^ (s - 2))) ^ 2) * ((j : ZMod (2 ^ (s - 2))) ^ 2)⁻¹ := by ring
      _ = 1 := ZMod.mul_inv_of_unit _ hu
  have hTot := (hInnerMod.trans hHalfSq.neg).mul_left
    ((Rat.isModIntegral_natCast (2 ^ (s - 2)) 2).mul
      (Rat.isModIntegral_natCast (2 ^ (s - 2)) l) |>.add (Rat.isModIntegral_one _))
  have hTot0 : Rat.QModEq (2 ^ (s - 2))
      ((2 * (l : ℚ) + 1) *
        ∑ j ∈ (Finset.Icc (1 : ℕ) H).filter (fun j ↦ ¬ 2 ∣ j),
          ((((l * M + j) * (l * M + (M - j)) : ℕ) : ℚ)⁻¹)) 0 :=
    hTot.congr rfl (by ring)
  rcases eq_or_ne s 2 with rfl | hs3
  · have hSumInt : Rat.IsModIntegral 2
        ((2 * (l : ℚ) + 1) *
          ∑ j ∈ (Finset.Icc (1 : ℕ) H).filter (fun j ↦ ¬ 2 ∣ j),
            ((((l * M + j) * (l * M + (M - j)) : ℕ) : ℚ)⁻¹)) := by
      refine ((Rat.isModIntegral_natCast 2 2).mul (Rat.isModIntegral_natCast 2 l) |>.add
        (Rat.isModIntegral_one 2)).mul ?_
      refine Rat.isModIntegral_sum _ _ fun j hj ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hNotA : ¬ 2 ∣ (l * M + j) :=
        fun hd ↦ hj.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right h2M l)).mp hd)
      have hNotB : ¬ 2 ∣ (l * M + (M - j)) := fun hd ↦ by
        have hd' := (Nat.dvd_add_right (dvd_mul_of_dvd_right h2M l)).mp hd
        exact hj.2 ((Nat.dvd_add_right hd').mp (by rwa [Nat.sub_add_cancel (by omega)]))
      have hCopAB : ((l * M + j) * (l * M + (M - j))).Coprime 2 :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hNotA).symm.mul_left
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hNotB).symm
      simpa using (Rat.isModIntegral_one 2).div_natCast
        (Nat.mul_ne_zero (by omega) (by omega)) hCopAB
    exact Rat.qModEq_mul_prime_pow_zero hSumInt (le_refl 2)
  · rw [show 2 * s - 2 = s + (s - 2) by omega]
    have hLift := hTot0.mul_prime_pow_modulus (p := 2) (k := s) (m := s - 2) (by omega)
    exact hLift.congr rfl (mul_zero _)

/-- For primes $p \ge 5$ and $s \ge 1$,
$\sum_{1 \le j < b p^s,\, p \nmid j} 1/j^2 \equiv 0 \pmod{p^s}$. -/
theorem sum_Icc_mul_prime_pow_pred_sq_inv_modEq_zero {p s b : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) (hs : 1 ≤ s) :
    Rat.QModEq (p ^ s)
      (∑ j ∈ (Finset.Icc 1 (b * p ^ s - 1)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹)) 0 := by
  rw [sum_Icc_mul_prime_pow_pred_biUnion (p := p) (s := s) b, ← Finset.sum_const_zero]
  refine Rat.QModEq.sum _ fun l _ ↦ ?_
  rw [sum_Ico_mul_prime_pow_filter_not_dvd hs l (fun j ↦ (((j : ℚ) ^ 2)⁻¹))]
  have hShift : Rat.QModEq (p ^ s)
      (∑ j ∈ (Finset.Icc 1 (p ^ s - 1)).filter (fun j ↦ ¬ p ∣ j),
        ((((l * p ^ s + j : ℕ) : ℚ) ^ 2)⁻¹))
      (∑ j ∈ (Finset.Icc 1 (p ^ s - 1)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹)) := by
    refine Rat.QModEq.sum _ fun j hj ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    have hMp : p ∣ p ^ s := dvd_pow_self p (by omega)
    have hNotL : ¬ p ∣ (l * p ^ s + j) :=
      fun hd ↦ hj.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right hMp l)).mp hd)
    have hCop1 := ((hp.out.coprime_iff_not_dvd.mpr hNotL).symm.pow_right s).pow_left 2
    have hCop2 := ((hp.out.coprime_iff_not_dvd.mpr hj.2).symm.pow_right s).pow_left 2
    have hInt1 : Rat.IsModIntegral (p ^ s) ((((l * p ^ s + j : ℕ) : ℚ) ^ 2)⁻¹) := by
      simpa [Nat.cast_pow] using (Rat.isModIntegral_one _).div_natCast
        (pow_ne_zero 2 (by omega)) hCop1
    have hInt2 : Rat.IsModIntegral (p ^ s) (((j : ℚ) ^ 2)⁻¹) := by
      simpa [Nat.cast_pow] using (Rat.isModIntegral_one _).div_natCast
        (pow_ne_zero 2 (by omega)) hCop2
    rw [Rat.qModEq_iff_zmodOf_eq hInt1 hInt2,
      show (((l * p ^ s + j : ℕ) : ℚ) ^ 2)⁻¹ = ((((l * p ^ s + j) ^ 2 : ℕ) : ℚ))⁻¹ by
        push_cast; rfl,
      show (((j : ℚ) ^ 2)⁻¹) = (((j ^ 2 : ℕ) : ℚ))⁻¹ by push_cast; rfl,
      Rat.zmodOf_natCast_inv (pow_ne_zero 2 (by omega)) hCop1,
      Rat.zmodOf_natCast_inv (pow_ne_zero 2 (by omega)) hCop2]
    congr 1
    push_cast
    have hZero : ((p : ZMod (p ^ s)) ^ s) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [hZero]; ring
  exact hShift.trans (sum_Icc_coprime_sq_inv_modEq_zero (p := p) (r := s) hp5)

/-- For any prime $p$, $s \ge 1$, and $m \in \mathbb{N}$,
$\sum_{1 \le j < b p^s,\, p \nmid j} j^{-m} \equiv 0 \pmod{p^{s-1}}$. -/
theorem sum_Icc_mul_prime_pow_pred_pow_inv_modEq_zero_small {p s b m : ℕ} [hp : Fact p.Prime]
    (hs : 1 ≤ s) :
    Rat.QModEq (p ^ (s - 1))
      (∑ j ∈ (Finset.Icc 1 (b * p ^ s - 1)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ m)⁻¹)) 0 := by
  rw [sum_Icc_mul_prime_pow_pred_biUnion (p := p) (s := s) b, ← Finset.sum_const_zero]
  refine Rat.QModEq.sum _ fun l _ ↦ ?_
  rw [sum_Ico_mul_prime_pow_filter_not_dvd hs l (fun j ↦ (((j : ℚ) ^ m)⁻¹))]
  have hShift : Rat.QModEq (p ^ (s - 1))
      (∑ j ∈ (Finset.Icc 1 (p ^ s - 1)).filter (fun j ↦ ¬ p ∣ j),
        ((((l * p ^ s + j : ℕ) : ℚ) ^ m)⁻¹))
      (∑ j ∈ (Finset.Icc 1 (p ^ s - 1)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ m)⁻¹)) := by
    refine Rat.QModEq.sum _ fun j hj ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    have hMp : p ∣ p ^ s := dvd_pow_self p (by omega)
    have hNotL : ¬ p ∣ (l * p ^ s + j) :=
      fun hd ↦ hj.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right hMp l)).mp hd)
    have hCop1 := ((hp.out.coprime_iff_not_dvd.mpr hNotL).symm.pow_right (s - 1)).pow_left m
    have hCop2 := ((hp.out.coprime_iff_not_dvd.mpr hj.2).symm.pow_right (s - 1)).pow_left m
    have hInt1 : Rat.IsModIntegral (p ^ (s - 1)) ((((l * p ^ s + j : ℕ) : ℚ) ^ m)⁻¹) := by
      simpa [Nat.cast_pow] using (Rat.isModIntegral_one _).div_natCast
        (pow_ne_zero m (by omega)) hCop1
    have hInt2 : Rat.IsModIntegral (p ^ (s - 1)) (((j : ℚ) ^ m)⁻¹) := by
      simpa [Nat.cast_pow] using (Rat.isModIntegral_one _).div_natCast
        (pow_ne_zero m (by omega)) hCop2
    rw [Rat.qModEq_iff_zmodOf_eq hInt1 hInt2,
      show (((l * p ^ s + j : ℕ) : ℚ) ^ m)⁻¹ = ((((l * p ^ s + j) ^ m : ℕ) : ℚ))⁻¹ by
        push_cast; rfl,
      show (((j : ℚ) ^ m)⁻¹) = (((j ^ m : ℕ) : ℚ))⁻¹ by push_cast; rfl,
      Rat.zmodOf_natCast_inv (pow_ne_zero m (by omega)) hCop1,
      Rat.zmodOf_natCast_inv (pow_ne_zero m (by omega)) hCop2]
    congr 1
    have hZero : ((p ^ s : ℕ) : ZMod (p ^ (s - 1))) = 0 := by
      rw [show p ^ s = p ^ (s - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hs],
        Nat.cast_mul, ZMod.natCast_self, zero_mul]
    push_cast
    have hZero' : ((p : ZMod (p ^ (s - 1))) ^ s) = 0 := by exact_mod_cast hZero
    rw [hZero']; ring
  exact hShift.trans (sum_Icc_coprime_pow_inv_modEq_zero_all_prime (p := p) hs)

/-- Product of two prime-power congruences to zero. -/
theorem qModEq_prime_pow_mul_zero {p a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {x y : ℚ} (hx : Rat.QModEq (p ^ a) x 0) (hy : Rat.QModEq (p ^ b) y 0) :
    Rat.QModEq (p ^ (a + b)) (x * y) 0 := by
  rw [Rat.qModEq_iff, sub_zero] at hx hy
  obtain ⟨u, hu⟩ := hx.2
  obtain ⟨v, hv⟩ := hy.2
  have hCopX : x.den.Coprime p :=
    Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega)) hx.1
  have hCopY : y.den.Coprime p :=
    Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega)) hy.1
  have hCopXY : (x.den * y.den).Coprime (p ^ (a + b)) :=
    (hCopX.mul_left hCopY).pow_right (a + b)
  have hEq : x * y = ((((p ^ (a + b) : ℕ) : ℤ) * (u * v) : ℤ) : ℚ) /
      ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y, hu, hv]
    push_cast
    ring
  have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div
    (Nat.mul_ne_zero x.den_ne_zero y.den_ne_zero) hCopXY hEq
  rw [Rat.qModEq_iff, sub_zero]
  exact ⟨hPair.1, hPair.2 (dvd_mul_right _ _)⟩

/-- Higher-order elementary symmetric sum congruence: for any prime $p$, $r, s \ge 1$, and
$k \ge 3$,
$$p^{kr} e_k\bigl(\{1 \le j < b p^s : p \nmid j\}, j^{-1}\bigr)
  \equiv 0 \pmod{p^{r + s + \min\{r, s\} - \delta_{p,3} - 2\delta_{p,2}}}.$$ -/
theorem prime_pow_mul_esymm_inv_modEq_zero {p r s b k : ℕ} [hp : Fact p.Prime]
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hk : 3 ≤ k) :
    Rat.QModEq (p ^ (r + s + min r s - kroneckerDelta p 3 - 2 * kroneckerDelta p 2))
      ((p : ℚ) ^ (k * r) *
        esymm ((Finset.Icc 1 (b * p ^ s - 1)).filter (fun j ↦ ¬ p ∣ j))
          (fun j ↦ ((j : ℚ)⁻¹)) k) 0 := by
  set S := (Finset.Icc 1 (b * p ^ s - 1)).filter (fun j ↦ ¬ p ∣ j)
  set g : ℕ → ℚ := fun j ↦ ((j : ℚ)⁻¹)
  set E := r + s + min r s - kroneckerDelta p 3 - 2 * kroneckerDelta p 2
  have hGInt : ∀ j ∈ S, Rat.IsModIntegral p (g j) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    have hCop := (hp.out.coprime_iff_not_dvd.mpr hj.2).symm
    simpa [g] using (Rat.isModIntegral_one p).div_natCast (by omega) hCop
  have hEsymmInt : ∀ m : ℕ, Rat.IsModIntegral p (esymm S g m) := by
    intro m
    refine Rat.isModIntegral_sum _ _ fun t ht ↦ ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at ht
    exact Rat.isModIntegral_prod _ _ fun j hj ↦ hGInt j (ht.1 hj)
  by_cases hELe : E ≤ k * r
  · exact Rat.qModEq_mul_prime_pow_zero (hEsymmInt k) hELe
  · have hLt : k * r < E := by omega
    have hrLtS : r < s := by
      by_contra hGe
      have hMin : min r s = s := min_eq_right (by omega)
      have hLe3 : E ≤ 3 * r := by dsimp only [E]; rw [hMin]; omega
      nlinarith
    have hMinR : min r s = r := min_eq_left (by omega)
    have hFactBound : ∀ m : ℕ, 3 ≤ m → m ≤ k → padicValNat p m.factorial ≤ s - 1 := by
      intro m hm3 hmk
      have hLeg : padicValNat p m.factorial ≤ (m - 1) / (p - 1) := by
        have hFacDvd : p ^ padicValNat p m.factorial ∣ m.factorial := by
          rw [Nat.padicValNat_def]
          exact pow_multiplicity_dvd p m.factorial
        have hLeFac : padicValNat p m.factorial ≤ m.factorial.factorization p :=
          (hp.out.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero m)).mp hFacDvd
        have hFacVal : m.factorial.factorization p = ∑ d ∈ Finset.Icc 1 m, m / p ^ d :=
          Nat.factorization_factorial (b := m + 1) hp.out
            (Nat.lt_of_le_of_lt (Nat.log_le_self p m) (by omega))
        have hSumLt : (p - 1) * ∑ d ∈ Finset.Icc 1 m, m / p ^ d < m := by
          have hQ : (((p - 1) * ∑ d ∈ Finset.Icc 1 m, m / p ^ d : ℕ) : ℚ) < (m : ℚ) := by
            have hp1 : 1 ≤ p := hp.out.one_lt.le
            have hpQ : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.one_lt
            have hSubQ : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
              rw [Nat.cast_sub hp1, Nat.cast_one]
            rw [Nat.cast_mul, hSubQ, Nat.cast_sum]
            have hTermLe : ∑ d ∈ Finset.Icc 1 m, ((m / p ^ d : ℕ) : ℚ) ≤
                ∑ d ∈ Finset.Icc 1 m, (m : ℚ) / (p : ℚ) ^ d := by
              refine Finset.sum_le_sum fun d _ ↦ ?_
              rw [le_div_iff₀ (pow_pos (by positivity : (0 : ℚ) < p) d)]
              exact_mod_cast Nat.div_mul_le_self m (p ^ d)
            have hTel : ((p : ℚ) - 1) * ∑ d ∈ Finset.Icc 1 m, (m : ℚ) / (p : ℚ) ^ d =
                (m : ℚ) * (1 - 1 / (p : ℚ) ^ m) := by
              have hIccRange :
                  ∑ d ∈ Finset.Icc 1 m, (m : ℚ) / (p : ℚ) ^ d =
                    ∑ i ∈ Finset.range m, (m : ℚ) / (p : ℚ) ^ (i + 1) := by
                refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
                · intro d hd; rw [Finset.mem_Icc] at hd; rw [Finset.mem_range]; omega
                · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
                · intro d hd; rw [Finset.mem_Icc] at hd; omega
                · intro _ _; omega
                · intro d hd; rw [Finset.mem_Icc] at hd; rw [Nat.sub_add_cancel hd.1]
              rw [hIccRange, Finset.mul_sum]
              have hStep : ∑ i ∈ Finset.range m, ((p : ℚ) - 1) * ((m : ℚ) / (p : ℚ) ^ (i + 1)) =
                  (m : ℚ) * ∑ i ∈ Finset.range m,
                    (1 / (p : ℚ) ^ i - 1 / (p : ℚ) ^ (i + 1)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hp0 : (p : ℚ) ≠ 0 := by linarith
                rw [pow_succ']
                field_simp [hp0]
              rw [hStep, Finset.sum_range_sub' (fun i ↦ 1 / (p : ℚ) ^ i) m, pow_zero, div_one]
            have hMulLe := mul_le_mul_of_nonneg_left hTermLe (by linarith : (0 : ℚ) ≤ (p : ℚ) - 1)
            have hmPosQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
            have hPmPos : (0 : ℚ) < 1 / (p : ℚ) ^ m :=
              div_pos one_pos (pow_pos (by linarith) m)
            linarith [hMulLe, hTel, mul_lt_mul_of_pos_left (by linarith : 1 - 1 / (p : ℚ) ^ m < 1)
              hmPosQ]
          exact_mod_cast hQ
        have hDivLe : ∑ d ∈ Finset.Icc 1 m, m / p ^ d ≤ (m - 1) / (p - 1) := by
          have hp2 : 2 ≤ p := hp.out.two_le
          rw [Nat.le_div_iff_mul_le (by omega : 0 < p - 1), mul_comm]
          omega
        exact hLeFac.trans (hFacVal ▸ hDivLe)
      have hKR : k + 3 * r ≤ k * r + 3 := by nlinarith
      rcases lt_trichotomy p 3 with hp2 | rfl | hp3Gt
      · have hpEq2 : p = 2 := by have := hp.out.two_le; omega
        subst hpEq2
        have hd23 : kroneckerDelta 2 3 = 0 := by decide
        have hd22 : kroneckerDelta 2 2 = 1 := by decide
        have hES : E = 2 * r + s - 2 := by dsimp only [E]; rw [hMinR, hd23, hd22]; omega
        omega
      · have hd33 : kroneckerDelta 3 3 = 1 := by decide
        have hd32 : kroneckerDelta 3 2 = 0 := by decide
        have hES : E = 2 * r + s - 1 := by dsimp only [E]; rw [hMinR, hd33, hd32]; omega
        omega
      · have hp5 : 5 ≤ p := by
          rcases eq_or_ne p 4 with rfl | _
          · exact absurd hp.out (by decide)
          · omega
        have hdp3 : kroneckerDelta p 3 = 0 := kroneckerDelta_of_ne (by omega)
        have hdp2 : kroneckerDelta p 2 = 0 := kroneckerDelta_of_ne (by omega)
        have hES : E = 2 * r + s := by dsimp only [E]; rw [hMinR, hdp3, hdp2]; omega
        have hDivLe : (m - 1) / (p - 1) ≤ (m - 1) / 4 := Nat.div_le_div_left (by omega) (by decide)
        omega
    have hSingleBound : ∀ m : ℕ, 3 ≤ m → E + padicValNat p m ≤ m * r + (s - 1) := by
      intro m hm3
      have hELe2rs : E ≤ 2 * r + s := by dsimp only [E]; rw [hMinR]; omega
      rcases eq_or_ne m 3 with rfl | hm4
      · by_cases hp3 : p = 3
        · subst hp3
          have hd33 : kroneckerDelta 3 3 = 1 := by decide
          have hd32 : kroneckerDelta 3 2 = 0 := by decide
          have hES : E = 2 * r + s - 1 := by dsimp only [E]; rw [hMinR, hd33, hd32]; omega
          have hv3 : padicValNat 3 3 = 1 := by
            rw [Nat.padicValNat_def]
            exact Nat.multiplicity_self (by decide : 1 < 3)
          omega
        · have hv3 : padicValNat p 3 = 0 := by
            rw [Nat.padicValNat_def]
            refine multiplicity_eq_zero_of_not_dvd fun hd ↦ ?_
            have hEq3 : p = 3 := ((Nat.Prime.dvd_iff_eq (by decide) hp.out.ne_one).mp hd).symm
            exact hp3 hEq3
          omega
      · rcases eq_or_ne m 4 with rfl | hm5
        · by_cases hp2 : p = 2
          · subst hp2
            have hd23 : kroneckerDelta 2 3 = 0 := by decide
            have hd22 : kroneckerDelta 2 2 = 1 := by decide
            have hES : E = 2 * r + s - 2 := by dsimp only [E]; rw [hMinR, hd23, hd22]; omega
            have hv2 : padicValNat 2 4 = 2 := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.padicValNat_def]
              exact Nat.multiplicity_prime_pow (p := 2) 2
            omega
          · have hv4 : padicValNat p 4 = 0 := by
              rw [Nat.padicValNat_def]
              refine multiplicity_eq_zero_of_not_dvd fun hd ↦ ?_
              have hEq2 : p = 2 := ((Nat.Prime.dvd_iff_eq (by decide) hp.out.ne_one).mp
                (hp.out.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hd))).symm
              exact hp2 hEq2
            omega
        · have hPow2 : m < 2 ^ (m - 2) := by
            have hInd : ∀ n : ℕ, 5 ≤ n → n < 2 ^ (n - 2) := by
              intro n hn5
              induction n, hn5 using Nat.le_induction with
              | base => decide
              | succ t ht iht =>
                rw [show t + 1 - 2 = (t - 2) + 1 by omega, pow_succ]
                omega
            exact hInd m (by omega)
          have hPowP : p ^ padicValNat p m ≤ m := by
            refine Nat.le_of_dvd (by omega) ?_
            rw [Nat.padicValNat_def]
            exact pow_multiplicity_dvd p m
          have hPow2Le : 2 ^ padicValNat p m ≤ p ^ padicValNat p m :=
            Nat.pow_le_pow_left hp.out.two_le _
          have hvLt : padicValNat p m + 1 ≤ m - 2 := by
            by_contra hGe
            have : 2 ^ (m - 2) ≤ 2 ^ padicValNat p m := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hMrGe : (m - 2) * r + 2 * r = m * r := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have hMrLow : (padicValNat p m + 1) * 1 ≤ (m - 2) * r :=
            Nat.mul_le_mul hvLt hr
          omega
    have hPowSumMod : ∀ j : ℕ, 1 ≤ j →
        Rat.QModEq (p ^ (j * r + (s - 1))) ((p : ℚ) ^ (j * r) * powerSum S g j) 0 := by
      intro j _
      have hBase : Rat.QModEq (p ^ (s - 1)) (powerSum S g j) 0 := by
        simpa [S, g, powerSum, inv_pow] using
          sum_Icc_mul_prime_pow_pred_pow_inv_modEq_zero_small (p := p) (s := s) (b := b) (m := j) hs
      have hLift := hBase.mul_prime_pow_modulus (p := p) (k := j * r) (m := s - 1) (by omega)
      exact hLift.congr rfl (mul_zero _)
    have hStrong : ∀ m : ℕ, 3 ≤ m → m ≤ k →
        Rat.QModEq (p ^ (E + padicValNat p m.factorial))
          ((m.factorial : ℚ) * ((p : ℚ) ^ (m * r) * esymm S g m)) 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm3 hmk
        have hNewt := natCast_mul_esymm_eq S g (by omega : 1 ≤ m)
        have hFactM : (m.factorial : ℚ) = ((m - 1).factorial : ℚ) * (m : ℚ) := by
          have hNat : m.factorial = (m - 1).factorial * m := by
            have hmSucc : m = (m - 1) + 1 := by omega
            conv_lhs => rw [hmSucc, Nat.factorial_succ, mul_comm, ← hmSucc]
          exact_mod_cast hNat
        have hExpand : (m.factorial : ℚ) * ((p : ℚ) ^ (m * r) * esymm S g m) =
            ∑ j ∈ Finset.Icc 1 m,
              (-1 : ℚ) ^ (j - 1) *
                (((m - 1).factorial / (m - j).factorial : ℕ) : ℚ) *
                (((m - j).factorial : ℚ) * ((p : ℚ) ^ ((m - j) * r) * esymm S g (m - j))) *
                ((p : ℚ) ^ (j * r) * powerSum S g j) := by
          rw [hFactM, mul_assoc ((m - 1).factorial : ℚ), mul_left_comm (m : ℚ), hNewt,
            Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          have hDvdF : (m - j).factorial ∣ (m - 1).factorial :=
            Nat.factorial_dvd_factorial (by omega)
          have hQuotF : ((m - 1).factorial : ℚ) =
              (((m - 1).factorial / (m - j).factorial : ℕ) : ℚ) * ((m - j).factorial : ℚ) := by
            have hNat := (Nat.div_mul_cancel hDvdF).symm
            exact_mod_cast hNat
          have hPowM : (p : ℚ) ^ (m * r) = (p : ℚ) ^ ((m - j) * r) * (p : ℚ) ^ (j * r) := by
            rw [← pow_add, show (m - j) * r + j * r = m * r by
              rw [← Nat.add_mul, Nat.sub_add_cancel hj.2]]
          rw [hQuotF, hPowM]
          ring
        rw [hExpand, ← Finset.sum_const_zero]
        refine Rat.QModEq.sum _ fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hSignInt : Rat.IsModIntegral (p ^ (E + padicValNat p m.factorial))
            ((-1 : ℚ) ^ (j - 1) * (((m - 1).factorial / (m - j).factorial : ℕ) : ℚ)) :=
          (((Rat.isModIntegral_one _).neg).pow _).mul (Rat.isModIntegral_natCast _ _)
        rcases eq_or_ne j m with hjmEq | hjm
        · subst j
          have hEs0 : esymm S g 0 = 1 := by
            dsimp only [esymm]
            have hEq0 : S.powerset.filter (fun t ↦ t.card = 0) = {∅} := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
              exact ⟨fun ⟨_, h0⟩ ↦ Finset.card_eq_zero.mp h0,
                fun h ↦ h ▸ ⟨Finset.empty_subset S, Finset.card_empty⟩⟩
            rw [hEq0, Finset.sum_singleton, Finset.prod_empty]
          simp only [Nat.sub_self, Nat.factorial_zero, Nat.div_one, Nat.cast_one, zero_mul,
            pow_zero, hEs0, mul_one]
          have hPS := hPowSumMod m (by omega)
          have hValFact : padicValNat p m.factorial =
              padicValNat p m + padicValNat p (m - 1).factorial := by
            have hNatF : m.factorial = m * (m - 1).factorial := by
              have hmSucc : m = (m - 1) + 1 := by omega
              conv_lhs => rw [hmSucc, Nat.factorial_succ, ← hmSucc]
            rw [hNatF, Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
              multiplicity_mul hp.out.prime]
            exact FiniteMultiplicity.of_prime_left hp.out.prime
              (Nat.mul_ne_zero (by omega) (Nat.factorial_ne_zero _))
          have hExpLe : E + padicValNat p m.factorial ≤
              padicValNat p (m - 1).factorial + (m * r + (s - 1)) := by
            have hS1 := hSingleBound m hm3
            rw [hValFact]
            omega
          set v := padicValNat p (m - 1).factorial
          set u := Nat.divMaxPow (m - 1).factorial p
          have hFactSplit : (m - 1).factorial = u * p ^ v :=
            (Nat.divMaxPow_mul_pow_padicValNat p (m - 1).factorial).symm
          have hLiftV := (hPS.mul_prime_pow_modulus (p := p) (k := v) (m := m * r + (s - 1))
            (by omega)).congr rfl (mul_zero _)
          have hDropV := hLiftV.of_dvd (pow_dvd_pow p hExpLe)
          have hScalInt : Rat.IsModIntegral (p ^ (E + padicValNat p m.factorial))
              ((-1 : ℚ) ^ (m - 1) * (u : ℚ)) :=
            (((Rat.isModIntegral_one _).neg).pow _).mul (Rat.isModIntegral_natCast _ u)
          refine (hDropV.mul_left hScalInt).congr ?_ (mul_zero _)
          have hCastF : ((m - 1).factorial : ℚ) = (u : ℚ) * (p : ℚ) ^ v := by
            exact_mod_cast hFactSplit
          rw [hCastF]
          ring
        · have hPS := hPowSumMod j hj.1
          have hTermProd : Rat.QModEq (p ^ (E + padicValNat p m.factorial))
              ((((m - j).factorial : ℚ) * ((p : ℚ) ^ ((m - j) * r) * esymm S g (m - j))) *
                ((p : ℚ) ^ (j * r) * powerSum S g j)) 0 := by
            by_cases hmj3 : 3 ≤ m - j
            · have hIH := ih (m - j) (by omega) hmj3 (by omega)
              have hProd := qModEq_prime_pow_mul_zero
                (by omega : 1 ≤ E + padicValNat p (m - j).factorial)
                (by omega : 1 ≤ j * r + (s - 1)) hIH hPS
              have hExpLe : E + padicValNat p m.factorial ≤
                  (E + padicValNat p (m - j).factorial) + (j * r + (s - 1)) := by
                have hFB := hFactBound m hm3 hmk
                omega
              exact hProd.of_dvd (pow_dvd_pow p hExpLe)
            · have hBSmall : Rat.QModEq (p ^ ((m - j) * r + (s - 1)))
                  (((m - j).factorial : ℚ) * ((p : ℚ) ^ ((m - j) * r) * esymm S g (m - j))) 0 := by
                rcases eq_or_ne (m - j) 1 with h1 | h2
                · rw [h1]
                  have hEs1 : esymm S g 1 = powerSum S g 1 := by
                    dsimp only [esymm, powerSum]
                    have hEq1 : S.powerset.filter (fun t ↦ t.card = 1) =
                        S.image (fun i ↦ ({i} : Finset ℕ)) := by
                      ext t
                      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
                        Finset.card_eq_one]
                      constructor
                      · rintro ⟨htS, y, rfl⟩; exact ⟨y, htS (Finset.mem_singleton_self y), rfl⟩
                      · rintro ⟨y, hyS, rfl⟩; exact ⟨Finset.singleton_subset_iff.mpr hyS, y, rfl⟩
                    rw [hEq1, Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [Finset.prod_singleton, pow_one]
                  rw [hEs1]
                  simpa using hPowSumMod 1 (le_refl 1)
                · have hmj2 : m - j = 2 := by omega
                  rw [hmj2]
                  have hEs2 : ((2 : ℕ).factorial : ℚ) * ((p : ℚ) ^ (2 * r) * esymm S g 2) =
                      ((p : ℚ) ^ r * powerSum S g 1) ^ 2 - (p : ℚ) ^ (2 * r) * powerSum S g 2 := by
                    have hTwo := two_mul_sum_card_two_eq S g
                    dsimp only [esymm, powerSum]
                    simp only [pow_one]
                    have hTwo' : (2 : ℚ) * ((p : ℚ) ^ (2 * r) *
                        ∑ t ∈ S.powerset.filter (fun t ↦ t.card = 2), ∏ i ∈ t, g i) =
                        ((p : ℚ) ^ r) ^ 2 * ((∑ i ∈ S, g i) ^ 2 - ∑ i ∈ S, g i ^ 2) := by
                      rw [show (2 : ℚ) * ((p : ℚ) ^ (2 * r) *
                          ∑ t ∈ S.powerset.filter (fun t ↦ t.card = 2), ∏ i ∈ t, g i) =
                          (p : ℚ) ^ (2 * r) * (2 * ∑ t ∈ S.powerset.filter (fun t ↦ t.card = 2),
                            ∏ i ∈ t, g i) by ring, hTwo, ← pow_mul, Nat.mul_comm r 2]
                    calc
                      ((2 : ℕ).factorial : ℚ) * ((p : ℚ) ^ (2 * r) *
                          ∑ t ∈ S.powerset.filter (fun t ↦ t.card = 2), ∏ i ∈ t, g i) =
                        (2 : ℚ) * ((p : ℚ) ^ (2 * r) *
                          ∑ t ∈ S.powerset.filter (fun t ↦ t.card = 2), ∏ i ∈ t, g i) := by
                          norm_num
                      _ = ((p : ℚ) ^ r) ^ 2 * ((∑ i ∈ S, g i) ^ 2 - ∑ i ∈ S, g i ^ 2) := hTwo'
                      _ = ((p : ℚ) ^ r * ∑ i ∈ S, g i) ^ 2 -
                            (p : ℚ) ^ (2 * r) * ∑ i ∈ S, g i ^ 2 := by
                          rw [← pow_mul, Nat.mul_comm r 2]; ring
                  rw [hEs2]
                  have hSq1 : Rat.QModEq (p ^ (2 * r + (s - 1)))
                      (((p : ℚ) ^ r * powerSum S g 1) ^ 2) 0 := by
                    have hP1 := hPowSumMod 1 (le_refl 1)
                    rw [one_mul] at hP1
                    have hSq := qModEq_prime_pow_mul_zero (by omega) (by omega) hP1 hP1
                    rw [← sq] at hSq
                    exact hSq.of_dvd (pow_dvd_pow p (by omega))
                  exact (hSq1.sub (hPowSumMod 2 (by decide))).congr rfl (sub_zero _)
              have hProd := qModEq_prime_pow_mul_zero (by omega : 1 ≤ (m - j) * r + (s - 1))
                (by omega : 1 ≤ j * r + (s - 1)) hBSmall hPS
              have hExpLe : E + padicValNat p m.factorial ≤
                  ((m - j) * r + (s - 1)) + (j * r + (s - 1)) := by
                have hS1 := hSingleBound m hm3
                have hFB := hFactBound m hm3 hmk
                have hSumR : (m - j) * r + j * r = m * r := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel hj.2]
                omega
              exact hProd.of_dvd (pow_dvd_pow p hExpLe)
          exact ((hTermProd.mul_left hSignInt).congr (by ring) (mul_zero _))
    have hKFull := hStrong k hk (le_refl k)
    set d := padicValNat p k.factorial
    set q := Nat.divMaxPow k.factorial p
    have hFactSplit : k.factorial = q * p ^ d :=
      (Nat.divMaxPow_mul_pow_padicValNat p k.factorial).symm
    have hNotDvdQ : ¬ p ∣ q := Nat.not_dvd_divMaxPow hp.out.one_lt (Nat.factorial_ne_zero k)
    have hCopQ : q.Coprime (p ^ (E + d)) :=
      (hp.out.coprime_iff_not_dvd.mpr hNotDvdQ).symm.pow_right (E + d)
    have hQ0 : q ≠ 0 := fun h0 ↦ hNotDvdQ (h0 ▸ dvd_zero p)
    have hInvQInt : Rat.IsModIntegral (p ^ (E + d)) ((q : ℚ)⁻¹) := by
      simpa using (Rat.isModIntegral_one _).div_natCast hQ0 hCopQ
    have hCancelQ : Rat.QModEq (p ^ d * p ^ E)
        (((p ^ d : ℕ) : ℚ) * ((p : ℚ) ^ (k * r) * esymm S g k)) (((p ^ d : ℕ) : ℚ) * 0) := by
      have hMulQ := hKFull.mul_left hInvQInt
      rw [pow_add, mul_comm (p ^ E)] at hMulQ
      refine hMulQ.congr ?_ (by ring)
      have hCastF : (k.factorial : ℚ) = (q : ℚ) * ((p ^ d : ℕ) : ℚ) := by exact_mod_cast hFactSplit
      have hCastQ0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQ0
      rw [hCastF]
      field_simp [hCastQ0]
    have hXInt : Rat.IsModIntegral (p ^ E) ((p : ℚ) ^ (k * r) * esymm S g k) := by
      have hPowInt : Rat.IsModIntegral (p ^ E) ((p : ℚ) ^ (k * r)) :=
        (Rat.isModIntegral_natCast _ p).pow _
      have hEsInt : Rat.IsModIntegral (p ^ E) (esymm S g k) := (hEsymmInt k).pow_right E
      exact hPowInt.mul hEsInt
    exact hCancelQ.cancel_natCast_modulus (pow_ne_zero d hp.out.ne_zero) hXInt
      (Rat.isModIntegral_zero _)

end Papers.arxiv_2103_05830
