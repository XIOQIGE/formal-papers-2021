module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Burton, "Entropy, Derivation
   Operators and Huffman Trees", arXiv:2107.11208 (v1), https://arxiv.org/abs/2107.11208.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11208.DyadicHuffman
public import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Section 5: Shannon–Kraft Upper Bound and Asymptotic Huffman Entropy Limit

This module formalizes Section 5 ("Final thoughts", lines 586–600) of Simon Burton,
*Entropy, Derivation Operators and Huffman Trees* (`arXiv:2107.11208v1`), proving the universal
Shannon–Kraft–Huffman upper bound $W(X) \le w(X) + |X|$ for every multiset $X \in \mathbb{N}[A]$
and the asymptotic limit
$$\lim_{n \to \infty} \frac{W(X^n)}{n |X|^{n-1}} = w(X)$$
for every non-zero multiset $X \in \mathbb{N}[A]$.

## Main results

* `Papers.arxiv_2107_11208.huffmanWeight_le_multisetEntropy_add_norm`: for any multiset $X$,
  $W(X) \le w(X) + |X|$.
* `Papers.arxiv_2107_11208.huffmanWeight_iteratedMultisetPow_div_bounds`: for any non-zero
  multiset $X$ and $n \ge 1$,
  $$w(X) \le \frac{W(X^n)}{n |X|^{n-1}} \le w(X) + \frac{|X|}{n}.$$
* `Papers.arxiv_2107_11208.tendsto_huffmanWeight_iteratedMultisetPow_div`: for any non-zero
  multiset $X$,
  $$\lim_{n \to \infty} \frac{W(X^n)}{n |X|^{n-1}} = w(X).$$
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2107_11208

/-! ## Dyadic Kraft exponent completion and template tree transfer -/

/-- If a nonempty finite set $S$ has natural-number exponents $r : A \to \mathbb{N}$ satisfying
$\sum_{a \in S} 2^{r(a)} \le 2^k$, then $r$ can be increased on $S$ to $e : A \to \mathbb{N}$
such that $r(a) \le e(a) \le k$ for all $a \in S$ and $\sum_{a \in S} 2^{e(a)} = 2^k$. -/
private lemma exists_dyadic_exponents_of_sum_two_pow_le {A : Type*}
    {S : Finset A} (hS : S.Nonempty) {k : ℕ} :
    ∀ {r : A → ℕ}, (∑ a ∈ S, 2 ^ r a) ≤ 2 ^ k →
      ∃ e : A → ℕ, (∀ a ∈ S, r a ≤ e a ∧ e a ≤ k) ∧ (∑ a ∈ S, 2 ^ e a) = 2 ^ k := by
  classical
  intro r hle
  generalize hgap : 2 ^ k - (∑ a ∈ S, 2 ^ r a) = gap
  induction gap using Nat.strong_induction_on generalizing r with
  | ind gap ih =>
    by_cases hzero : gap = 0
    · subst hzero
      have hsum_eq : (∑ a ∈ S, 2 ^ r a) = 2 ^ k := by omega
      refine ⟨r, fun a ha => ⟨le_refl _, ?_⟩, hsum_eq⟩
      have hle_sum : 2 ^ r a ≤ ∑ b ∈ S, 2 ^ r b :=
        Finset.single_le_sum (f := fun b => 2 ^ r b) (fun b _ => Nat.zero_le _) ha
      rw [hsum_eq] at hle_sum
      exact (Nat.pow_le_pow_iff_right one_lt_two).mp hle_sum
    · have hlt : (∑ a ∈ S, 2 ^ r a) < 2 ^ k := by omega
      obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image S r hS
      have hra₀_lt : r a₀ < k := by
        have hle_sum : 2 ^ r a₀ ≤ ∑ b ∈ S, 2 ^ r b :=
          Finset.single_le_sum (f := fun b => 2 ^ r b) (fun b _ => Nat.zero_le _) ha₀
        exact (Nat.pow_lt_pow_iff_right one_lt_two).mp (lt_of_le_of_lt hle_sum hlt)
      have hdvd_sum : 2 ^ r a₀ ∣ ∑ a ∈ S, 2 ^ r a :=
        Finset.dvd_sum (fun a ha => Nat.pow_dvd_pow 2 (hmin a ha))
      have hdvd_2k : 2 ^ r a₀ ∣ 2 ^ k := Nat.pow_dvd_pow 2 hra₀_lt.le
      have hdvd_gap : 2 ^ r a₀ ∣ 2 ^ k - ∑ a ∈ S, 2 ^ r a :=
        Nat.dvd_sub hdvd_2k hdvd_sum
      have hpow_le_gap : 2 ^ r a₀ ≤ gap := by
        rw [← hgap]
        exact Nat.le_of_dvd (by omega) hdvd_gap
      let r' : A → ℕ := Function.update r a₀ (r a₀ + 1)
      have hr'_sum : (∑ a ∈ S, 2 ^ r' a) = (∑ a ∈ S, 2 ^ r a) + 2 ^ r a₀ := by
        rw [← Finset.add_sum_erase S (fun a => 2 ^ r' a) ha₀,
          ← Finset.add_sum_erase S (fun a => 2 ^ r a) ha₀]
        have h_erase : ∑ a ∈ S.erase a₀, 2 ^ r' a = ∑ a ∈ S.erase a₀, 2 ^ r a := by
          refine Finset.sum_congr rfl (fun a ha => ?_)
          have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
          simp [r', hne]
        have h_at : 2 ^ r' a₀ = 2 ^ r a₀ + 2 ^ r a₀ := by
          simp only [r', Function.update_self, pow_succ]
          omega
        omega
      have hr'_le : (∑ a ∈ S, 2 ^ r' a) ≤ 2 ^ k := by omega
      have hpow_pos : 0 < 2 ^ r a₀ := pow_pos two_pos (r a₀)
      have hgap' : 2 ^ k - (∑ a ∈ S, 2 ^ r' a) < gap := by omega
      obtain ⟨e, he_le, he_sum⟩ :=
        ih (2 ^ k - ∑ a ∈ S, 2 ^ r' a) hgap' hr'_le rfl
      refine ⟨e, fun a ha => ?_, he_sum⟩
      obtain ⟨h1, h2⟩ := he_le a ha
      refine ⟨?_, h2⟩
      by_cases ha_eq : a = a₀
      · subst ha_eq
        simp only [r', Function.update_self] at h1
        omega
      · simp only [r', Function.update_of_ne ha_eq] at h1
        exact h1

/-- Given an equi-norm monomial tree $\Delta_D$ over a dyadic multiset $D$ with $|D| = 2^k$ and
$D(a) = 2^{e(a)}$ ($e(a) \le k$) on $D.\mathrm{support}$, any multiset $Y$ with the same support
$Y.\mathrm{support} = D.\mathrm{support}$ admits a monomial tree $\Delta_Y$ over $Y$ of weight
$$W(\Delta_Y) = \sum_{a \in Y.\mathrm{support}} (k - e(a)) Y(a).$$ -/
private lemma exists_monomialTree_weight_eq_of_isEquiNormTree {A : Type*}
    {Δ_D : Tree A} {D : A →₀ ℕ} (hΔ : IsEquiNormTree Δ_D D) :
    ∀ {Y : A →₀ ℕ} {e : A → ℕ} {k : ℕ},
      Y.support = D.support →
      multisetNorm D = 2 ^ k →
      (∀ a ∈ D.support, D a = 2 ^ e a ∧ e a ≤ k) →
      ∃ Δ_Y : Tree A,
        IsMonomialTree Δ_Y Y ∧
        treeWeight Δ_Y = ∑ a ∈ Y.support, (k - e a) * Y a := by
  induction hΔ with
  | @single D hm =>
    intro Y e k hsupp hk he
    have hY_mono : IsMonomial Y := by
      rw [isMonomial_iff_card_support, hsupp]
      exact isMonomial_iff_card_support.mp hm
    rcases isMonomial_iff_exists_single.mp hm with ⟨a₀, n₀, hn₀, rfl⟩
    have hsupp_D : (Finsupp.single a₀ n₀).support = {a₀} :=
      support_single_of_pos a₀ hn₀
    have ha₀_mem : a₀ ∈ (Finsupp.single a₀ n₀).support := by
      rw [hsupp_D]; exact Finset.mem_singleton_self a₀
    obtain ⟨hDa₀, _⟩ := he a₀ ha₀_mem
    simp only [Finsupp.single_eq_same] at hDa₀
    rw [multisetNorm_single, hDa₀] at hk
    have he_eq_k : e a₀ = k := Nat.pow_right_injective (by decide : 2 ≤ 2) hk
    refine ⟨Tree.single Y, IsMonomialTree.single hY_mono, ?_⟩
    rw [treeWeight_single, hsupp, hsupp_D, Finset.sum_singleton, he_eq_k, Nat.sub_self, zero_mul]
  | @pair Δ₁ _ D₁ D₂ h₁₂ hnorm h₁ _ ih₁ ih₂ =>
    intro Y e k hsupp hk he
    classical
    have _hD₁_pos : 0 < multisetNorm D₁ := h₁.isMonomialTree.multisetNorm_pos
    have hnorm_sum : multisetNorm D₁ + multisetNorm D₂ = 2 ^ k := by
      rw [← multisetNorm_add, hk]
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk_zero : k = 0 := by omega
      subst hk_zero
      omega
    have hk_pred : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
      omega
    have hnorm₁ : multisetNorm D₁ = 2 ^ (k - 1) := by omega
    have hnorm₂ : multisetNorm D₂ = 2 ^ (k - 1) := by omega
    have hdisj_D : Disjoint D₁.support D₂.support :=
      areDisjoint_iff_disjoint_support.mp h₁₂
    have hsupp_D : (D₁ + D₂).support = D₁.support ∪ D₂.support :=
      support_add_eq_union D₁ D₂
    have he₁ : ∀ a ∈ D₁.support, D₁ a = 2 ^ e a ∧ e a ≤ k - 1 := by
      intro a ha
      have ha_union : a ∈ (D₁ + D₂).support := by
        rw [hsupp_D]; exact Finset.mem_union_left _ ha
      have ha_not₂ : a ∉ D₂.support := Finset.disjoint_left.mp hdisj_D ha
      have hD₂a : D₂ a = 0 := Finsupp.notMem_support_iff.mp ha_not₂
      obtain ⟨hDa, _⟩ := he a ha_union
      simp only [Finsupp.coe_add, Pi.add_apply, hD₂a, add_zero] at hDa
      have hle_norm : 2 ^ e a ≤ 2 ^ (k - 1) := by
        rw [← hDa, ← hnorm₁, multisetNorm_def]
        exact Finset.single_le_sum (fun b _ => Nat.zero_le _) ha
      exact ⟨hDa, (Nat.pow_le_pow_iff_right one_lt_two).mp hle_norm⟩
    have he₂ : ∀ a ∈ D₂.support, D₂ a = 2 ^ e a ∧ e a ≤ k - 1 := by
      intro a ha
      have ha_union : a ∈ (D₁ + D₂).support := by
        rw [hsupp_D]; exact Finset.mem_union_right _ ha
      have ha_not₁ : a ∉ D₁.support := Finset.disjoint_right.mp hdisj_D ha
      have hD₁a : D₁ a = 0 := Finsupp.notMem_support_iff.mp ha_not₁
      obtain ⟨hDa, _⟩ := he a ha_union
      simp only [Finsupp.coe_add, Pi.add_apply, hD₁a, zero_add] at hDa
      have hle_norm : 2 ^ e a ≤ 2 ^ (k - 1) := by
        rw [← hDa, ← hnorm₂, multisetNorm_def]
        exact Finset.single_le_sum (fun b _ => Nat.zero_le _) ha
      exact ⟨hDa, (Nat.pow_le_pow_iff_right one_lt_two).mp hle_norm⟩
    let Y₁ : A →₀ ℕ := Finsupp.onFinset D₁.support (fun a => if a ∈ D₁.support then Y a else 0)
      (fun a ha => by by_contra hnot; simp [hnot] at ha)
    let Y₂ : A →₀ ℕ := Finsupp.onFinset D₂.support (fun a => if a ∈ D₂.support then Y a else 0)
      (fun a ha => by by_contra hnot; simp [hnot] at ha)
    have hY₁_apply : ∀ a : A, Y₁ a = if a ∈ D₁.support then Y a else 0 := fun _ => rfl
    have hY₂_apply : ∀ a : A, Y₂ a = if a ∈ D₂.support then Y a else 0 := fun _ => rfl
    have hsupp_Y₁ : Y₁.support = D₁.support := by
      ext a
      rw [Finsupp.mem_support_iff, hY₁_apply]
      constructor
      · intro h
        by_contra ha
        simp [ha] at h
      · intro ha
        have haY : a ∈ Y.support := by
          rw [hsupp, hsupp_D]; exact Finset.mem_union_left _ ha
        simpa [ha] using Finsupp.mem_support_iff.mp haY
    have hsupp_Y₂ : Y₂.support = D₂.support := by
      ext a
      rw [Finsupp.mem_support_iff, hY₂_apply]
      constructor
      · intro h
        by_contra ha
        simp [ha] at h
      · intro ha
        have haY : a ∈ Y.support := by
          rw [hsupp, hsupp_D]; exact Finset.mem_union_right _ ha
        simpa [ha] using Finsupp.mem_support_iff.mp haY
    have hdisj_Y : AreDisjoint Y₁ Y₂ := by
      rw [areDisjoint_iff_disjoint_support, hsupp_Y₁, hsupp_Y₂]
      exact hdisj_D
    have hY_sum : Y₁ + Y₂ = Y := by
      ext a
      simp only [Finsupp.coe_add, Pi.add_apply, hY₁_apply, hY₂_apply]
      by_cases ha₁ : a ∈ D₁.support
      · have ha₂ : a ∉ D₂.support := Finset.disjoint_left.mp hdisj_D ha₁
        simp [ha₁, ha₂]
      · by_cases ha₂ : a ∈ D₂.support
        · simp [ha₁, ha₂]
        · have haY : a ∉ Y.support := by
            rw [hsupp, hsupp_D, Finset.mem_union]
            tauto
          simp [ha₁, ha₂, Finsupp.notMem_support_iff.mp haY]
    obtain ⟨Δ_Y₁, hmono₁, hwt₁⟩ := ih₁ hsupp_Y₁ hnorm₁ he₁
    obtain ⟨Δ_Y₂, hmono₂, hwt₂⟩ := ih₂ hsupp_Y₂ hnorm₂ he₂
    refine ⟨Tree.pair Δ_Y₁ Δ_Y₂, ?_, ?_⟩
    · rw [← hY_sum]
      exact IsMonomialTree.pair hdisj_Y hmono₁ hmono₂
    · have hcomm : ∀ a b c d : ℕ, a + b + c + d = (a + c) + (b + d) := by intros; omega
      rw [treeWeight_pair hdisj_Y hmono₁.isTreeOver hmono₂.isTreeOver,
        hwt₁, hwt₂, multisetNorm_def, multisetNorm_def, hcomm,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hsum₁ :
          ∑ a ∈ Y₁.support, ((k - 1 - e a) * Y₁ a + Y₁ a) =
            ∑ a ∈ D₁.support, (k - e a) * Y a := by
        rw [hsupp_Y₁]
        refine Finset.sum_congr rfl (fun a ha => ?_)
        have hY₁a : Y₁ a = Y a := by simp [hY₁_apply, ha]
        have hea : e a ≤ k - 1 := (he₁ a ha).2
        have hsub : k - 1 - e a + 1 = k - e a := by omega
        rw [hY₁a, ← add_one_mul, hsub]
      have hsum₂ :
          ∑ a ∈ Y₂.support, ((k - 1 - e a) * Y₂ a + Y₂ a) =
            ∑ a ∈ D₂.support, (k - e a) * Y a := by
        rw [hsupp_Y₂]
        refine Finset.sum_congr rfl (fun a ha => ?_)
        have hY₂a : Y₂ a = Y a := by simp [hY₂_apply, ha]
        have hea : e a ≤ k - 1 := (he₂ a ha).2
        have hsub : k - 1 - e a + 1 = k - e a := by omega
        rw [hY₂a, ← add_one_mul, hsub]
      rw [hsum₁, hsum₂, ← Finset.sum_union hdisj_D, ← hsupp_D, ← hsupp]

/-! ## Universal Shannon–Kraft–Huffman upper bound $W(X) \le w(X) + |X|$ -/

private lemma exists_pow_two_mul_ge (Y : ℕ) {y : ℕ} (hy : 0 < y) :
    ∃ l : ℕ, Y ≤ 2 ^ l * y := by
  refine ⟨Y, ?_⟩
  have h1 : Y ≤ 2 ^ Y := Nat.lt_pow_self one_lt_two |>.le
  have h2 : 2 ^ Y * 1 ≤ 2 ^ Y * y := Nat.mul_le_mul_left (2 ^ Y) hy
  omega

private lemma logBase_two_two_pow_mul {m : ℕ} {y : ℝ} (hy : 0 < y) :
    logBase 2 ((2 : ℝ) ^ m * y) = (m : ℝ) + logBase 2 y := by
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos zero_lt_two m
  simp only [logBase_def, Real.logb]
  rw [Real.log_mul hpow_pos.ne' hy.ne', Real.log_pow, add_div,
    mul_div_cancel_right₀ (m : ℝ) hlog2]

private lemma logBase_two_le_logBase_two {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    logBase 2 u ≤ logBase 2 v := by
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  simp only [logBase_def, Real.logb]
  exact div_le_div_of_nonneg_right (Real.log_le_log hu huv) hlog2

/-- Universal Shannon–Kraft–Huffman upper bound: for any multiset $X \in \mathbb{N}[A]$,
the optimal Huffman weight $W(X)$ exceeds the un-normalized entropy $w(X)$ by at most $|X|$:
$$W(X) \le w(X) + |X|.$$
Source: `entropy.tex`, lines 497–514 and 594–598. -/
theorem huffmanWeight_le_multisetEntropy_add_norm {A : Type*} (X : A →₀ ℕ) :
    (huffmanWeight X : ℝ) ≤ multisetEntropy X + (multisetNorm X : ℝ) := by
  classical
  by_cases hX : X = 0
  · subst hX; simp
  have hS : X.support.Nonempty := Finsupp.support_nonempty_iff.mpr hX
  have hnorm_pos : 0 < multisetNorm X := multisetNorm_pos_iff.mpr hX
  let l : A → ℕ := fun a =>
    if ha : 0 < X a then Nat.find (exists_pow_two_mul_ge (multisetNorm X) ha) else 0
  have hl_spec : ∀ a ∈ X.support, multisetNorm X ≤ 2 ^ (l a) * X a := by
    intro a ha
    have hpos : 0 < X a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
    simp only [l, hpos, ↓reduceDIte]
    exact Nat.find_spec (exists_pow_two_mul_ge (multisetNorm X) hpos)
  have hl_bound : ∀ a ∈ X.support,
      (l a : ℝ) * (X a : ℝ) ≤
        (X a : ℝ) * logBase 2 (multisetNorm X : ℝ) -
          mulLogBase 2 (X a : ℝ) + (X a : ℝ) := by
    intro a ha
    have hpos : 0 < X a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
    have hpos_real : (0 : ℝ) < (X a : ℝ) := Nat.cast_pos.mpr hpos
    have hle_norm : X a ≤ multisetNorm X := by
      rw [multisetNorm_def]
      exact Finset.single_le_sum (fun b _ => Nat.zero_le _) ha
    rcases eq_zero_or_pos (l a) with hl0 | hl_pos
    · rw [hl0, Nat.cast_zero, zero_mul, mulLogBase_def]
      have hlog_le : logBase 2 (X a : ℝ) ≤ logBase 2 (multisetNorm X : ℝ) :=
        logBase_two_le_logBase_two hpos_real (Nat.cast_le.mpr hle_norm)
      have hdiff_nonneg :
          0 ≤ (X a : ℝ) * (logBase 2 (multisetNorm X : ℝ) - logBase 2 (X a : ℝ)) :=
        mul_nonneg hpos_real.le (sub_nonneg.mpr hlog_le)
      linarith
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, l a = m + 1 := Nat.exists_eq_succ_of_ne_zero hl_pos.ne'
      have hm_lt : m < Nat.find (exists_pow_two_mul_ge (multisetNorm X) hpos) := by
        have hl_eq : l a = Nat.find (exists_pow_two_mul_ge (multisetNorm X) hpos) := by
          simp [l, hpos]
        omega
      have hnot : ¬(multisetNorm X ≤ 2 ^ m * X a) :=
        Nat.find_min (exists_pow_two_mul_ge (multisetNorm X) hpos) hm_lt
      have hlt_norm : (2 : ℝ) ^ m * (X a : ℝ) ≤ (multisetNorm X : ℝ) := by
        exact_mod_cast (not_le.mp hnot).le
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m * (X a : ℝ) :=
        mul_pos (pow_pos zero_lt_two m) hpos_real
      have hlog_le : logBase 2 ((2 : ℝ) ^ m * (X a : ℝ)) ≤ logBase 2 (multisetNorm X : ℝ) :=
        logBase_two_le_logBase_two hpow_pos hlt_norm
      rw [logBase_two_two_pow_mul hpos_real] at hlog_le
      have hmul_le := mul_le_mul_of_nonneg_left hlog_le hpos_real.le
      rw [hm, Nat.cast_add, Nat.cast_one, mulLogBase_def]
      linarith
  let k : ℕ := X.support.sup l
  have hl_le_k : ∀ a ∈ X.support, l a ≤ k :=
    fun a ha => Finset.le_sup ha
  let r : A → ℕ := fun a => k - l a
  have hr_kraft : (∑ a ∈ X.support, 2 ^ r a) ≤ 2 ^ k := by
    have hmul : (∑ a ∈ X.support, 2 ^ r a) * multisetNorm X ≤ 2 ^ k * multisetNorm X := by
      conv_rhs => rw [multisetNorm_def, Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun a ha => ?_)
      have hlk : r a + l a = k := Nat.sub_add_cancel (hl_le_k a ha)
      have hspec := Nat.mul_le_mul_left (2 ^ r a) (hl_spec a ha)
      rw [← mul_assoc, ← pow_add, hlk] at hspec
      exact hspec
    exact Nat.le_of_mul_le_mul_right hmul hnorm_pos
  obtain ⟨e, he_bounds, he_sum⟩ :=
    exists_dyadic_exponents_of_sum_two_pow_le hS hr_kraft
  let D : A →₀ ℕ := Finsupp.onFinset X.support (fun a => if a ∈ X.support then 2 ^ e a else 0)
    (fun a ha => by by_contra hnot; simp [hnot] at ha)
  have hD_apply : ∀ a : A, D a = if a ∈ X.support then 2 ^ e a else 0 :=
    fun a => rfl
  have hD_supp : D.support = X.support := by
    ext a
    rw [Finsupp.mem_support_iff, hD_apply]
    by_cases ha : a ∈ X.support
    · simp [ha]
    · simp [ha]
  have hD_norm : multisetNorm D = 2 ^ k := by
    rw [multisetNorm_def, hD_supp, ← he_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    simp [hD_apply, ha]
  have hD_dyad : IsDyadicMultiset D := by
    rw [isDyadicMultiset_def]
    refine ⟨?_, ⟨k, hD_norm⟩⟩
    intro a ha
    rw [hD_supp] at ha
    exact ⟨e a, by simp [hD_apply, ha]⟩
  obtain ⟨Δ_D, hΔ_D⟩ := hD_dyad.exists_isEquiNormTree
  have he_D : ∀ a ∈ D.support, D a = 2 ^ e a ∧ e a ≤ k := by
    intro a ha
    rw [hD_supp] at ha
    exact ⟨by simp [hD_apply, ha], (he_bounds a ha).2⟩
  obtain ⟨Δ_X, hmono_X, hwt_X⟩ :=
    exists_monomialTree_weight_eq_of_isEquiNormTree hΔ_D hD_supp.symm hD_norm he_D
  have hle_wt : (huffmanWeight X : ℝ) ≤ (treeWeight Δ_X : ℝ) :=
    Nat.cast_le.mpr (huffmanWeight_le_treeWeight hmono_X)
  have hwt_le_l : (treeWeight Δ_X : ℝ) ≤ ∑ a ∈ X.support, (l a : ℝ) * (X a : ℝ) := by
    rw [hwt_X, Nat.cast_sum]
    refine Finset.sum_le_sum (fun a ha => ?_)
    rw [Nat.cast_mul]
    have hre : k - l a ≤ e a := (he_bounds a ha).1
    have hke : k - e a ≤ l a := by omega
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hke) (Nat.cast_nonneg _)
  have hl_sum_le :
      (∑ a ∈ X.support, (l a : ℝ) * (X a : ℝ)) ≤
        multisetEntropy X + (multisetNorm X : ℝ) := by
    have hsum := Finset.sum_le_sum hl_bound
    have hcast_norm : (∑ a ∈ X.support, (X a : ℝ)) = (multisetNorm X : ℝ) := by
      rw [multisetNorm_def, Nat.cast_sum]
    have hrhs :
        (∑ a ∈ X.support,
          ((X a : ℝ) * logBase 2 (multisetNorm X : ℝ) -
            mulLogBase 2 (X a : ℝ) + (X a : ℝ))) =
          multisetEntropy X + (multisetNorm X : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hcast_norm, multisetEntropy_eq, mulLogBase_def]
    linarith
  linarith

/-! ## Section 5: Asymptotic limit $\lim_{n \to \infty} \frac{W(X^n)}{n |X|^{n-1}} = w(X)$ -/

@[simp]
theorem iteratedMultisetPow_zero_of_pos (A : Type*) {n : ℕ} (hn : 1 ≤ n) :
    iteratedMultisetPow (0 : A →₀ ℕ) n = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  rw [iteratedMultisetPow_succ]
  exact multisetProd_zero_right _

/-- For any non-zero multiset $X$ and any $n \ge 1$, the normalized Huffman weight of $X^n$
satisfies the sandwich inequality
$$w(X) \le \frac{W(X^n)}{n |X|^{n-1}} \le w(X) + \frac{|X|}{n}.$$
Source: `entropy.tex`, lines 594–598. -/
theorem huffmanWeight_iteratedMultisetPow_div_bounds {A : Type*} {X : A →₀ ℕ}
    (hX : X ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    multisetEntropy X ≤
      (huffmanWeight (iteratedMultisetPow X n) : ℝ) /
        ((n : ℝ) * (multisetNorm X : ℝ) ^ (n - 1)) ∧
    (huffmanWeight (iteratedMultisetPow X n) : ℝ) /
        ((n : ℝ) * (multisetNorm X : ℝ) ^ (n - 1)) ≤
      multisetEntropy X + (multisetNorm X : ℝ) / (n : ℝ) := by
  have hnorm_pos : (0 : ℝ) < (multisetNorm X : ℝ) :=
    Nat.cast_pos.mpr (multisetNorm_pos_iff.mpr hX)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_pos : (0 : ℝ) < (multisetNorm X : ℝ) ^ (n - 1) :=
    pow_pos hnorm_pos (n - 1)
  have hden_pos : (0 : ℝ) < (n : ℝ) * (multisetNorm X : ℝ) ^ (n - 1) :=
    mul_pos hn_pos hpow_pos
  have hlow := multisetEntropy_le_huffmanWeight (iteratedMultisetPow X n)
  have hhigh := huffmanWeight_le_multisetEntropy_add_norm (iteratedMultisetPow X n)
  rw [multisetEntropy_iteratedMultisetPow] at hlow hhigh
  rw [multisetNorm_iteratedMultisetPow, Nat.cast_pow] at hhigh
  have hpow_split : (multisetNorm X : ℝ) ^ n =
      (multisetNorm X : ℝ) ^ (n - 1) * (multisetNorm X : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  constructor
  · rw [le_div_iff₀ hden_pos]
    linarith
  · rw [div_le_iff₀ hden_pos]
    have hterm :
        (multisetEntropy X + (multisetNorm X : ℝ) / (n : ℝ)) *
          ((n : ℝ) * (multisetNorm X : ℝ) ^ (n - 1)) =
        (n : ℝ) * (multisetNorm X : ℝ) ^ (n - 1) * multisetEntropy X +
          (multisetNorm X : ℝ) ^ n := by
      rw [hpow_split, add_mul]
      have hdiv_cancel :
          (multisetNorm X : ℝ) / (n : ℝ) * ((n : ℝ) * (multisetNorm X : ℝ) ^ (n - 1)) =
            (multisetNorm X : ℝ) ^ (n - 1) * (multisetNorm X : ℝ) := by
        field_simp [hn_pos.ne']
      rw [hdiv_cancel]
      ring
    rw [hterm]
    exact hhigh

/-- Section 5 asymptotic limit: for any non-zero multiset $X \in \mathbb{N}[A]$,
$$\lim_{n \to \infty} \frac{W(X^n)}{n |X|^{n-1}} = w(X).$$
Source: `entropy.tex`, lines 594–598. -/
theorem tendsto_huffmanWeight_iteratedMultisetPow_div {A : Type*} {X : A →₀ ℕ} (hX : X ≠ 0) :
    Filter.Tendsto
      (fun n : ℕ =>
        (huffmanWeight (iteratedMultisetPow X n) : ℝ) /
          ((n : ℝ) * (multisetNorm X : ℝ) ^ (n - 1)))
      Filter.atTop
      (nhds (multisetEntropy X)) := by
  have hupper_tendsto :
      Filter.Tendsto
        (fun n : ℕ => multisetEntropy X + (multisetNorm X : ℝ) / (n : ℝ))
        Filter.atTop
        (nhds (multisetEntropy X)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_div_atTop_nhds_zero_nat (multisetNorm X : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (huffmanWeight_iteratedMultisetPow_div_bounds hX hn).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (huffmanWeight_iteratedMultisetPow_div_bounds hX hn).2

/-! ## Verification that Figure 5 (`pic_huffman.pdf`) is a Huffman tree of weight $46$ -/

private lemma pair_le_add_singleton' {α : Type*} {U V P : α} {Ω : Multiset α}
    (h : {U} + {V} ≤ Ω + {P}) :
    {U} + {V} ≤ Ω ∨ (U = P ∧ V ∈ Ω) ∨ (V = P ∧ U ∈ Ω) := by
  classical
  rcases Multiset.le_iff_exists_add.mp h with ⟨R, hR⟩
  by_cases hPR : P ∈ R
  · left
    have hR_eq : R = R.erase P + {P} := by
      rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hPR]
    have hΩ : Ω + {P} = ({U} + {V} + R.erase P) + {P} :=
      calc Ω + {P} = {U} + {V} + R := hR
        _ = {U} + {V} + (R.erase P + {P}) := by rw [← hR_eq]
        _ = ({U} + {V} + R.erase P) + {P} := by ac_rfl
    exact Multiset.le_iff_exists_add.mpr ⟨R.erase P, add_right_cancel hΩ⟩
  · have hmem : P ∈ ({U} + {V}) + R := by
      rw [← hR]
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self P))
    rcases (Multiset.mem_add.mp hmem).resolve_right hPR |> Multiset.mem_add.mp with hU | hV
    · rw [Multiset.mem_singleton] at hU
      subst hU
      right; left
      have hΩ : Ω + {P} = ({V} + R) + {P} := by rw [hR]; ac_rfl
      have hΩ_eq : Ω = {V} + R := add_right_cancel hΩ
      refine ⟨rfl, ?_⟩
      rw [hΩ_eq]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self V))
    · rw [Multiset.mem_singleton] at hV
      subst hV
      right; right
      have hΩ : Ω + {P} = ({U} + R) + {P} := by rw [hR]; ac_rfl
      have hΩ_eq : Ω = {U} + R := add_right_cancel hΩ
      refine ⟨rfl, ?_⟩
      rw [hΩ_eq]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self U))

private lemma le_pair_norm_of_unique_min {A : Type*}
    {Ω : Multiset (Tree A)} {Δ₁ Δ₂ : Tree A} {m₁ m₂ : ℕ}
    (hm : m₂ ≤ m₁)
    (h₁ : multisetNorm Δ₁.root = m₁)
    (h₂ : multisetNorm Δ₂.root = m₂)
    (hΩ : ∀ T ∈ Ω, m₁ ≤ multisetNorm T.root)
    {Δ₁' Δ₂' : Tree A} (hle : {Δ₁'} + {Δ₂'} ≤ Ω + ({Δ₁} + {Δ₂})) :
    multisetNorm (Δ₁.root + Δ₂.root) ≤ multisetNorm (Δ₁'.root + Δ₂'.root) := by
  have hle' : {Δ₁'} + {Δ₂'} ≤ (Ω + {Δ₁}) + {Δ₂} := by
    simpa [add_assoc] using hle
  have hR : ∀ T ∈ Ω + {Δ₁}, m₁ ≤ multisetNorm T.root := by
    intro T hT
    rcases Multiset.mem_add.mp hT with hTΩ | hT₁
    · exact hΩ T hTΩ
    · rw [Multiset.mem_singleton.mp hT₁, h₁]
  rw [multisetNorm_add, multisetNorm_add, h₁, h₂]
  rcases pair_le_add_singleton' hle' with hboth | ⟨rfl, h₂'⟩ | ⟨rfl, h₁'⟩
  · have hmem₁ : Δ₁' ∈ Ω + {Δ₁} :=
      Multiset.mem_of_le ((Multiset.le_add_right _ _).trans hboth) (Multiset.mem_singleton_self _)
    have hmem₂ : Δ₂' ∈ Ω + {Δ₁} :=
      Multiset.mem_of_le ((Multiset.le_add_left _ _).trans hboth) (Multiset.mem_singleton_self _)
    have hb₁ := hR Δ₁' hmem₁
    have hb₂ := hR Δ₂' hmem₂
    omega
  · have hb₂ := hR Δ₂' h₂'
    omega
  · have hb₁ := hR Δ₁' h₁'
    omega

private noncomputable abbrev fh0 : Tree (Fin 5) := Tree.single (Finsupp.single 0 5)
private noncomputable abbrev fh1 : Tree (Fin 5) := Tree.single (Finsupp.single 1 5)
private noncomputable abbrev fh2 : Tree (Fin 5) := Tree.single (Finsupp.single 2 4)
private noncomputable abbrev fh3 : Tree (Fin 5) := Tree.single (Finsupp.single 3 3)
private noncomputable abbrev fh4 : Tree (Fin 5) := Tree.single (Finsupp.single 4 3)

/-- The multiset $5a + 5b + 4c + 3d + 3e \in \mathbb{N}[\mathrm{Fin}\ 5]$ from Section 4
(`pic_huffman.pdf`).
Source: `entropy.tex`, lines 488–491 (`pic_huffman.pdf`). -/
noncomputable def figHuffmanMultiset : Fin 5 →₀ ℕ :=
  Finsupp.single 0 5 + Finsupp.single 1 5 + Finsupp.single 2 4 +
    Finsupp.single 3 3 + Finsupp.single 4 3

/-- The Huffman tree depicted in `pic_huffman.pdf` for $5a + 5b + 4c + 3d + 3e$:
$\mathrm{Tree}(((3d + 3e) + 5b) + (5a + 4c))$.
Source: `entropy.tex`, lines 488–491 (`pic_huffman.pdf`). -/
noncomputable def figHuffmanTree : Tree (Fin 5) :=
  Tree.pair
    (Tree.pair
      (Tree.pair (Tree.single (Finsupp.single 3 3)) (Tree.single (Finsupp.single 4 3)))
      (Tree.single (Finsupp.single 1 5)))
    (Tree.pair (Tree.single (Finsupp.single 0 5)) (Tree.single (Finsupp.single 2 4)))

/-- The tree `figHuffmanTree` depicted in Figure 5 (`pic_huffman.pdf`) is a Huffman tree over
`figHuffmanMultiset` ($5a + 5b + 4c + 3d + 3e$).
Source: `entropy.tex`, lines 488–491 (`pic_huffman.pdf`). -/
theorem isHuffmanTree_figHuffmanTree :
    IsHuffmanTree figHuffmanTree figHuffmanMultiset := by
  have hsupp : figHuffmanMultiset.support = {0, 1, 2, 3, 4} := by
    ext i
    fin_cases i <;> simp [figHuffmanMultiset]
  have h0 : figHuffmanMultiset 0 = 5 := by simp [figHuffmanMultiset]
  have h1 : figHuffmanMultiset 1 = 5 := by simp [figHuffmanMultiset]
  have h2 : figHuffmanMultiset 2 = 4 := by simp [figHuffmanMultiset]
  have h3 : figHuffmanMultiset 3 = 3 := by simp [figHuffmanMultiset]
  have h4 : figHuffmanMultiset 4 = 3 := by simp [figHuffmanMultiset]
  have hinit : initialForest figHuffmanMultiset =
      ({fh0} + {fh1} + {fh2} : Multiset (Tree (Fin 5))) + ({fh3} + {fh4}) := by
    rw [initialForest_def, hsupp]
    change Multiset.map (fun a => Tree.single (Finsupp.single a (figHuffmanMultiset a)))
        (0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ {4}) = _
    simp only [Multiset.map_cons, Multiset.map_singleton, h0, h1, h2, h3, h4]
    simp only [← Multiset.singleton_add]
    ac_rfl
  rw [isHuffmanTree_def, hinit]
  refine HuffmanReduces.step
    (fun _ _ hle => le_pair_norm_of_unique_min (m₁ := 3) (m₂ := 3) (le_refl 3)
      (by simp) (by simp)
      (fun T hT => by
        simp only [Multiset.mem_add, Multiset.mem_singleton] at hT
        rcases hT with (rfl | rfl) | rfl <;> simp) hle) ?_
  have hstep2 :
      ({fh0} + {fh1} + {fh2} : Multiset (Tree (Fin 5))) + {Tree.pair fh3 fh4} =
      ({fh1} + {Tree.pair fh3 fh4}) + ({fh0} + {fh2}) := by
    ac_rfl
  rw [hstep2]
  refine HuffmanReduces.step
    (fun _ _ hle => le_pair_norm_of_unique_min (m₁ := 5) (m₂ := 4) (by decide)
      (by simp) (by simp)
      (fun T hT => by
        simp only [Multiset.mem_add, Multiset.mem_singleton] at hT
        rcases hT with rfl | rfl <;> simp) hle) ?_
  have hstep3 :
      ({fh1} + {Tree.pair fh3 fh4} : Multiset (Tree (Fin 5))) + {Tree.pair fh0 fh2} =
      {Tree.pair fh0 fh2} + ({Tree.pair fh3 fh4} + {fh1}) := by
    ac_rfl
  rw [hstep3]
  refine HuffmanReduces.step
    (fun _ _ hle => le_pair_norm_of_unique_min (m₁ := 6) (m₂ := 5) (by decide)
      (by simp) (by simp)
      (fun T hT => by
        rw [Multiset.mem_singleton.mp hT]
        simp) hle) ?_
  have hstep4 :
      ({Tree.pair fh0 fh2} : Multiset (Tree (Fin 5))) +
        {Tree.pair (Tree.pair fh3 fh4) fh1} =
      0 + ({Tree.pair (Tree.pair fh3 fh4) fh1} + {Tree.pair fh0 fh2}) := by
    ac_rfl
  rw [hstep4]
  refine HuffmanReduces.step
    (fun _ _ hle => le_pair_norm_of_unique_min (m₁ := 11) (m₂ := 9) (by decide)
      (by simp) (by simp) (fun _ hT => by simp at hT) hle) ?_
  rw [zero_add]
  exact HuffmanReduces.done figHuffmanTree

theorem isMonomialTree_figHuffmanTree :
    IsMonomialTree figHuffmanTree figHuffmanMultiset :=
  isHuffmanTree_figHuffmanTree.isMonomialTree

/-- The Huffman tree in Figure 5 (`pic_huffman.pdf`) has weight
$3 \cdot 3 + 3 \cdot 3 + 2 \cdot 5 + 2 \cdot 5 + 2 \cdot 4 = 46$.
Source: `entropy.tex`, lines 488–491 (`pic_huffman.pdf`). -/
theorem treeWeight_figHuffmanTree :
    treeWeight figHuffmanTree = 46 := by
  have h34 : AreDisjoint (Finsupp.single (3 : Fin 5) 3) (Finsupp.single 4 3) :=
    areDisjoint_single_single (by decide) 3 3
  have h34_1 : AreDisjoint (Finsupp.single (3 : Fin 5) 3 + Finsupp.single 4 3)
      (Finsupp.single 1 5) := by
    rw [areDisjoint_add_left]
    exact ⟨areDisjoint_single_single (by decide) 3 5,
      areDisjoint_single_single (by decide) 3 5⟩
  have h02 : AreDisjoint (Finsupp.single (0 : Fin 5) 5) (Finsupp.single 2 4) :=
    areDisjoint_single_single (by decide) 5 4
  have htop : AreDisjoint
      ((Finsupp.single (3 : Fin 5) 3 + Finsupp.single 4 3) + Finsupp.single 1 5)
      (Finsupp.single 0 5 + Finsupp.single 2 4) := by
    rw [areDisjoint_add_left, areDisjoint_add_left, areDisjoint_add_right,
      areDisjoint_add_right, areDisjoint_add_right]
    exact ⟨⟨⟨areDisjoint_single_single (by decide) 3 5,
          areDisjoint_single_single (by decide) 3 4⟩,
        ⟨areDisjoint_single_single (by decide) 3 5,
          areDisjoint_single_single (by decide) 3 4⟩⟩,
      ⟨areDisjoint_single_single (by decide) 5 5,
        areDisjoint_single_single (by decide) 5 4⟩⟩
  have ht34 : IsTreeOver (Tree.pair fh3 fh4)
      (Finsupp.single 3 3 + Finsupp.single 4 3) :=
    IsTreeOver.pair h34 (isTreeOver_single _) (isTreeOver_single _)
  have ht34_1 : IsTreeOver (Tree.pair (Tree.pair fh3 fh4) fh1)
      ((Finsupp.single 3 3 + Finsupp.single 4 3) + Finsupp.single 1 5) :=
    IsTreeOver.pair h34_1 ht34 (isTreeOver_single _)
  have ht02 : IsTreeOver (Tree.pair fh0 fh2)
      (Finsupp.single 0 5 + Finsupp.single 2 4) :=
    IsTreeOver.pair h02 (isTreeOver_single _) (isTreeOver_single _)
  rw [figHuffmanTree,
    treeWeight_pair htop ht34_1 ht02,
    treeWeight_pair h34_1 ht34 (isTreeOver_single _),
    treeWeight_pair h34 (isTreeOver_single _) (isTreeOver_single _),
    treeWeight_pair h02 (isTreeOver_single _) (isTreeOver_single _)]
  simp

end Papers.arxiv_2107_11208
