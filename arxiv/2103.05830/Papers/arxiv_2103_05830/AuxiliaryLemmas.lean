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

public import PaperLib.NumberTheory.Supercongruence.Wolstenholme

import Mathlib.Order.Interval.Finset.Nat

/-!
# Harmonic and Binomial Auxiliary Congruences for Apéry and Franel Supercongruences

This module formalizes the prime-power harmonic sum congruences and truncated binomial product
expansions from Sections 2 and 3 of Yong Zhang, *Three supercongruences for Apéry numbers or
Franel numbers* (`arXiv:2103.05830`):

1. **Prime-power quadratic and cubic reciprocal sums**
   (`Papers.«arxiv-2103.05830».sum_Icc_coprime_sq_inv_modEq_zero`,
   `Papers.«arxiv-2103.05830».sum_Icc_coprime_sq_inv_modEq_two_mul_half`,
   `Papers.«arxiv-2103.05830».two_mul_sum_Icc_half_coprime_sq_inv_modEq_zero`,
   `Papers.«arxiv-2103.05830».sum_Icc_half_coprime_sq_inv_modEq_zero`,
   `Papers.«arxiv-2103.05830».sum_Icc_coprime_cube_inv_modEq_zero`):
   full- and half-interval congruences modulo $p^r$ for $\sum_{p \nmid k} k^{-2}$ ($p \ge 5$) and
   $\sum_{p \nmid k} k^{-3}$ ($p > 2$).
2. **Quotient-interval `Finset` bridges and Beukers's shifted harmonic congruence**
   (`Papers.«arxiv-2103.05830».mem_Ico_mul_prime_pow_iff`,
   `Papers.«arxiv-2103.05830».sum_Ico_mul_prime_pow_filter_not_dvd`,
   `Papers.«arxiv-2103.05830».sum_Ico_coprime_inv_modEq_zero_of_odd`,
   `Papers.«arxiv-2103.05830».sum_Ico_coprime_inv_modEq_zero`):
   identifying $\{k \in \mathbb{N} : \lfloor k / p^r \rfloor = l\}$ with
   `Finset.Ico (l * p ^ r) ((l + 1) * p ^ r)` and proving
   $\sum_{\lfloor k / p^r \rfloor = l,\, p \nmid k} k^{-1} \equiv 0 \pmod{p^{2r}}$ for primes
   $p \ge 5$ and $r \ge 1$.
3. **Shifted odd, unit-shifted, and iterated quadratic harmonic congruences**
   (`Papers.«arxiv-2103.05830».sum_Ico_odd_coprime_inv_modEq_zero`,
   `Papers.«arxiv-2103.05830».sum_Ico_add_one_coprime_inv_modEq_zero`,
   `Papers.«arxiv-2103.05830».sum_Icc_mul_prime_pow_pred_coprime_sq_inv_modEq`,
   `Papers.«arxiv-2103.05830».sum_range_sum_Icc_mul_prime_pow_pred_sq_inv_modEq`,
   `Papers.«arxiv-2103.05830».sum_Icc_sum_Icc_shifted_sq_inv_modEq`,
   `Papers.«arxiv-2103.05830».sum_Icc_sum_Icc_shifted_sq_inv_modEq_zero`,
   `Papers.«arxiv-2103.05830».sum_Ico_sum_Icc_coprime_sq_inv_modEq_zero`):
   modulo-$p^{2r}$ vanishing of the shifted odd reciprocal sum, unit-shifted reciprocal sum, and
   block-summed partial quadratic harmonic numbers.
4. **Prime-power binomial product congruences and half/full block quadratic sums**
   (`Papers.«arxiv-2103.05830».choose_sub_one_mul_choose_add_modEq`,
   `Papers.«arxiv-2103.05830».choose_sub_one_mul_choose_add_sq_modEq`,
   `Papers.«arxiv-2103.05830».sum_Icc_mul_pow_add_half_coprime_sq_inv_modEq_zero`,
   `Papers.«arxiv-2103.05830».sum_Icc_mul_pow_add_pred_coprime_sq_inv_modEq_zero`):
   modulo-$p^{4t}$ reduction of $\binom{p^t m - 1}{k}\binom{p^t m + k}{k}$ and its square for all
   primes $p$, $t \ge 1$, $m \ge 1$, and $k \in \mathbb{N}$, together with modulo-$p^s$ vanishing
   of partial quadratic harmonic sums up to $l p^s + (p^s - 1)/2$ and $l p^s + p^s - 1$.

## Main declarations

- `Papers.«arxiv-2103.05830».sum_Icc_coprime_sq_inv_modEq_zero`,
  `Papers.«arxiv-2103.05830».sum_Icc_coprime_sq_inv_modEq_two_mul_half`,
  `Papers.«arxiv-2103.05830».two_mul_sum_Icc_half_coprime_sq_inv_modEq_zero`,
  `Papers.«arxiv-2103.05830».sum_Icc_half_coprime_sq_inv_modEq_zero`,
  `Papers.«arxiv-2103.05830».sum_Icc_coprime_cube_inv_modEq_zero`: prime-power quadratic and cubic
  reciprocal congruences modulo $p^r$.
- `Papers.«arxiv-2103.05830».mem_Ico_mul_prime_pow_iff`,
  `Papers.«arxiv-2103.05830».sum_Ico_mul_prime_pow_filter_not_dvd`,
  `Papers.«arxiv-2103.05830».sum_Ico_coprime_inv_modEq_zero_of_odd`,
  `Papers.«arxiv-2103.05830».sum_Ico_coprime_inv_modEq_zero`: quotient-interval characterization and
  Beukers's modulo-$p^{2r}$ reciprocal block congruence.
- `Papers.«arxiv-2103.05830».sum_Ico_odd_coprime_inv_modEq_zero`,
  `Papers.«arxiv-2103.05830».sum_Ico_add_one_coprime_inv_modEq_zero`,
  `Papers.«arxiv-2103.05830».sum_Icc_mul_prime_pow_pred_coprime_sq_inv_modEq`,
  `Papers.«arxiv-2103.05830».sum_range_sum_Icc_mul_prime_pow_pred_sq_inv_modEq`,
  `Papers.«arxiv-2103.05830».sum_Icc_sum_Icc_shifted_sq_inv_modEq`,
  `Papers.«arxiv-2103.05830».sum_Icc_sum_Icc_shifted_sq_inv_modEq_zero`,
  `Papers.«arxiv-2103.05830».sum_Ico_sum_Icc_coprime_sq_inv_modEq_zero`: shifted odd, unit-shifted,
  and iterated quadratic harmonic congruences modulo $p^{2r}$.
- `Papers.«arxiv-2103.05830».choose_sub_one_mul_choose_add_modEq`,
  `Papers.«arxiv-2103.05830».choose_sub_one_mul_choose_add_sq_modEq`,
  `Papers.«arxiv-2103.05830».sum_Icc_mul_pow_add_half_coprime_sq_inv_modEq_zero`,
  `Papers.«arxiv-2103.05830».sum_Icc_mul_pow_add_pred_coprime_sq_inv_modEq_zero`: modulo-$p^{4t}$
  binomial product supercongruences and modulo-$p^s$ block quadratic harmonic congruences.

## Source correspondence

- `main.tex` (`arXiv:2103.05830`), Lemma 2.3 (`\label{fangc24}` at
  $n = -3$) and equation `(2.8)` (`\label{tfangc9}`):
  `Papers.«arxiv-2103.05830».sum_Icc_coprime_sq_inv_modEq_zero`,
  `Papers.«arxiv-2103.05830».sum_Icc_coprime_sq_inv_modEq_two_mul_half`,
  `Papers.«arxiv-2103.05830».two_mul_sum_Icc_half_coprime_sq_inv_modEq_zero`,
  `Papers.«arxiv-2103.05830».sum_Icc_half_coprime_sq_inv_modEq_zero`,
  `Papers.«arxiv-2103.05830».sum_Icc_coprime_cube_inv_modEq_zero`.
- `main.tex` (`arXiv:2103.05830`), equation `(2.9)`
  (`\label{tfangc10}`):
  `Papers.«arxiv-2103.05830».mem_Ico_mul_prime_pow_iff`,
  `Papers.«arxiv-2103.05830».sum_Ico_coprime_inv_modEq_zero`.
- `main.tex` (`arXiv:2103.05830`), Lemma 2.4 (`\label{l4}`:
  `\label{fangc20}`, `\label{fangc35}`, `\label{fangc44}`, `\label{tfangc8}`, `\label{tfangc7}`):
  `Papers.«arxiv-2103.05830».sum_Ico_odd_coprime_inv_modEq_zero`,
  `Papers.«arxiv-2103.05830».sum_Ico_add_one_coprime_inv_modEq_zero`,
  `Papers.«arxiv-2103.05830».sum_range_sum_Icc_mul_prime_pow_pred_sq_inv_modEq`,
  `Papers.«arxiv-2103.05830».sum_Icc_sum_Icc_shifted_sq_inv_modEq`,
  `Papers.«arxiv-2103.05830».sum_Icc_sum_Icc_shifted_sq_inv_modEq_zero`,
  `Papers.«arxiv-2103.05830».sum_Ico_sum_Icc_coprime_sq_inv_modEq_zero`.
- `main.tex` (`arXiv:2103.05830`), Section 3 equations `(3.3)`
  (`\label{fangc23}`), `(3.6)` (`\label{fangc26}`), and `(3.20)` (`\label{fangc38}`):
  `Papers.«arxiv-2103.05830».choose_sub_one_mul_choose_add_modEq`,
  `Papers.«arxiv-2103.05830».choose_sub_one_mul_choose_add_sq_modEq`,
  `Papers.«arxiv-2103.05830».sum_Icc_mul_pow_add_half_coprime_sq_inv_modEq_zero`,
  `Papers.«arxiv-2103.05830».sum_Icc_mul_pow_add_pred_coprime_sq_inv_modEq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2103_05830

open NumberTheory

/-! ### Private Arithmetic and `ZMod` Helpers -/

private lemma coprime_prime_pow_of_not_dvd {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : ¬ p ∣ k) (m : ℕ) :
    k.Coprime (p ^ m) :=
  (hp.coprime_iff_not_dvd.mpr hk).symm.pow_right m

private lemma coprime_small_prime_pow {p a : ℕ} (hp : p.Prime) (ha0 : 0 < a) (hap : a < p)
    (m : ℕ) : a.Coprime (p ^ m) :=
  coprime_prime_pow_of_not_dvd hp (fun hd ↦ by have := Nat.le_of_dvd ha0 hd; omega) m

private lemma isModIntegral_natCast_pow_inv {M k e : ℕ} (hk0 : k ≠ 0) (hkC : k.Coprime M) :
    Rat.IsModIntegral M (((k : ℚ) ^ e)⁻¹) := by
  rw [show (((k : ℚ) ^ e)⁻¹) = (1 : ℚ) / (((k ^ e : ℕ) : ℚ)) by push_cast; ring]
  exact (Rat.isModIntegral_one M).div_natCast (pow_ne_zero e hk0) (hkC.pow_left e)

private lemma zmodOf_natCast_pow_inv {M k e : ℕ} (hk0 : k ≠ 0) (hkC : k.Coprime M) :
    Rat.zmodOf M (((k : ℚ) ^ e)⁻¹) = (((k : ZMod M) ^ e)⁻¹) := by
  rw [show (((k : ℚ) ^ e)⁻¹) = (((k ^ e : ℕ) : ℚ))⁻¹ by push_cast; rfl,
    Rat.zmodOf_natCast_inv (pow_ne_zero e hk0) (hkC.pow_left e), Nat.cast_pow]

private lemma isUnit_natCast_zmod_of_coprime {M a : ℕ} (ha : a.Coprime M) :
    IsUnit (a : ZMod M) := by
  rw [← ZMod.coe_unitOfCoprime a ha]
  exact Units.isUnit _

private lemma zmod_inv_neg {M : ℕ} {x : ZMod M} (hx : IsUnit x) : (-x)⁻¹ = -x⁻¹ := by
  have hnx : IsUnit (-x) := hx.neg
  apply hnx.mul_left_cancel
  rw [ZMod.mul_inv_of_unit (-x) hnx, neg_mul_neg, ZMod.mul_inv_of_unit x hx]

private lemma odd_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (r : ℕ) :
    p ^ r % 2 = 1 := by
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  exact Nat.odd_iff.mp hpOdd.pow

private lemma not_dvd_sub_of_dvd {p M k : ℕ} (hM : p ∣ M) (hkM : k ≤ M) (hk : ¬ p ∣ k) :
    ¬ p ∣ (M - k) := fun hd ↦
  hk ((Nat.dvd_add_right hd).mp (by rwa [Nat.sub_add_cancel hkM]))

private lemma isModIntegral_sum_coprime_pow_inv {p : ℕ} (hp : p.Prime) (m n e : ℕ) :
    Rat.IsModIntegral (p ^ m)
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ ¬ p ∣ k), (((k : ℚ) ^ e)⁻¹)) := by
  refine Rat.isModIntegral_sum _ _ fun k hk ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hk
  exact isModIntegral_natCast_pow_inv (by omega) (coprime_prime_pow_of_not_dvd hp hk.2 m)

private lemma sum_Icc_coprime_split_half {α : Type*} [AddCommMonoid α] {p r : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hr : 1 ≤ r) (f : ℕ → α) :
    ∑ k ∈ (Finset.Icc 1 (p ^ r - 1)).filter (fun k ↦ ¬ p ∣ k), f k =
      ∑ k ∈ (Finset.Icc 1 ((p ^ r - 1) / 2)).filter (fun k ↦ ¬ p ∣ k),
        (f k + f (p ^ r - k)) := by
  set M := p ^ r
  set H := (M - 1) / 2
  have hOdd : M % 2 = 1 := odd_prime_pow hp hp2 r
  have hMp : p ∣ M := dvd_pow_self p (by omega)
  have hDisj : Disjoint ((Finset.Icc 1 H).filter (fun k ↦ ¬ p ∣ k))
      ((Finset.Icc (H + 1) (M - 1)).filter (fun k ↦ ¬ p ∣ k)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
    omega
  have hUnion : (Finset.Icc 1 (M - 1)).filter (fun k ↦ ¬ p ∣ k) =
      (Finset.Icc 1 H).filter (fun k ↦ ¬ p ∣ k) ∪
        (Finset.Icc (H + 1) (M - 1)).filter (fun k ↦ ¬ p ∣ k) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
    omega
  rw [hUnion, Finset.sum_union hDisj]
  have hRefl : ∑ k ∈ (Finset.Icc (H + 1) (M - 1)).filter (fun k ↦ ¬ p ∣ k), f k =
      ∑ k ∈ (Finset.Icc 1 H).filter (fun k ↦ ¬ p ∣ k), f (M - k) := by
    refine (Finset.sum_nbij' (fun k ↦ M - k) (fun k ↦ M - k) ?_ ?_ ?_ ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨by omega, by omega⟩, not_dvd_sub_of_dvd hMp (by omega) hk.2⟩
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨by omega, by omega⟩, not_dvd_sub_of_dvd hMp (by omega) hk.2⟩
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      omega
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      omega
    · intro _ _; rfl
  rw [hRefl, Finset.sum_add_distrib]

/-! ### Prime-Power Quadratic and Cubic Reciprocal Sums Modulo $p^r$ -/

/-- For any prime $p \ge 5$ and any $r \in \mathbb{N}$,
$$\sum_{\substack{1 \le k \le p^r - 1 \\ p \nmid k}} \frac{1}{k^2} \equiv 0 \pmod{p^r}.$$ -/
theorem sum_Icc_coprime_sq_inv_modEq_zero {p r : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    Rat.QModEq (p ^ r)
      (∑ k ∈ (Finset.Icc 1 (p ^ r - 1)).filter (fun k ↦ ¬ p ∣ k), (((k : ℚ) ^ 2)⁻¹)) 0 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [Rat.qModEq_iff]
  · set M := p ^ r
    set S := (Finset.Icc 1 (M - 1)).filter (fun k ↦ ¬ p ∣ k)
    have hOdd : M % 2 = 1 := odd_prime_pow hp.out (by omega) r
    have hMp : p ∣ M := dvd_pow_self p (by omega)
    have hInt : Rat.IsModIntegral M (∑ k ∈ S, (((k : ℚ) ^ 2)⁻¹)) :=
      isModIntegral_sum_coprime_pow_inv hp.out r (M - 1) 2
    rw [Rat.qModEq_iff_zmodOf_eq hInt (Rat.isModIntegral_zero M),
      show (0 : ℚ) = ((0 : ℕ) : ℚ) by rfl, Rat.zmodOf_natCast, Nat.cast_zero, Rat.zmodOf_sum]
    · have hTerm : ∀ k ∈ S, Rat.zmodOf M (((k : ℚ) ^ 2)⁻¹) = (((k : ZMod M) ^ 2)⁻¹) := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        exact zmodOf_natCast_pow_inv (by omega) (coprime_prime_pow_of_not_dvd hp.out hk.2 r)
      rw [Finset.sum_congr rfl hTerm]
      set Z : ZMod M := ∑ k ∈ S, (((k : ZMod M) ^ 2)⁻¹)
      have hCop2 : (2 : ℕ).Coprime M := coprime_small_prime_pow hp.out (by omega) (by omega) r
      have hCop3 : (3 : ℕ).Coprime M := coprime_small_prime_pow hp.out (by omega) (by omega) r
      have hu2 : IsUnit (2 : ZMod M) := isUnit_natCast_zmod_of_coprime hCop2
      have hu4 : IsUnit (4 : ZMod M) := by
        rw [show (4 : ZMod M) = (2 : ZMod M) * (2 : ZMod M) by ring]
        exact hu2.mul hu2
      have hu3 : IsUnit (3 : ZMod M) := isUnit_natCast_zmod_of_coprime hCop3
      have hPerm : Z = (4 : ZMod M)⁻¹ * Z := by
        dsimp only [Z]
        rw [Finset.mul_sum]
        refine (Finset.sum_nbij' (fun k ↦ (2 * k) % M)
          (fun y ↦ if y % 2 = 0 then y / 2 else (y + M) / 2) ?_ ?_ ?_ ?_ ?_).symm
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          have hNotDvd2k : ¬ p ∣ 2 * k := fun hd ↦
            (hp.out.dvd_mul.mp hd).elim (fun h2 ↦ by have := Nat.le_of_dvd (by omega) h2; omega)
              hk.2
          have hNotDvdMod : ¬ p ∣ (2 * k) % M := fun hd ↦
            hNotDvd2k ((Nat.dvd_mod_iff hMp).mp hd)
          have hNe0 : (2 * k) % M ≠ 0 := fun h0 ↦ hNotDvdMod (h0 ▸ dvd_zero p)
          have hLt : (2 * k) % M < M := Nat.mod_lt _ (pow_pos hp.out.pos r)
          exact ⟨⟨by omega, by omega⟩, hNotDvdMod⟩
        · intro y hy
          rw [Finset.mem_filter, Finset.mem_Icc] at hy ⊢
          split_ifs with hEven
          · refine ⟨⟨by omega, by omega⟩, fun hd ↦ hy.2 ?_⟩
            have h2y : 2 * (y / 2) = y := by omega
            exact h2y ▸ dvd_mul_of_dvd_right hd 2
          · refine ⟨⟨by omega, by omega⟩, fun hd ↦ hy.2 ?_⟩
            have h2y : 2 * ((y + M) / 2) = y + M := by omega
            have hdSum : p ∣ y + M := h2y ▸ dvd_mul_of_dvd_right hd 2
            exact (Nat.dvd_add_left hMp).mp hdSum
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_Icc] at hk
          rcases (show 2 * k < M ∨ M ≤ 2 * k by omega) with hLt | hGe
          · have hMod : (2 * k) % M = 2 * k := Nat.mod_eq_of_lt hLt
            rw [hMod]
            split_ifs <;> omega
          · have hMod : (2 * k) % M = 2 * k - M := by
              have hSubLt : 2 * k - M < M := by omega
              have hEq : 2 * k = M * 1 + (2 * k - M) := by omega
              conv_lhs => rw [hEq]
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hSubLt]
            rw [hMod]
            split_ifs <;> omega
        · intro y hy
          rw [Finset.mem_filter, Finset.mem_Icc] at hy
          split_ifs with hEven
          · rw [show 2 * (y / 2) = y by omega]
            exact Nat.mod_eq_of_lt (by omega)
          · rw [show 2 * ((y + M) / 2) = M * 1 + y by omega, Nat.mul_add_mod]
            exact Nat.mod_eq_of_lt (by omega)
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_Icc] at hk
          have huK : IsUnit (k : ZMod M) :=
            isUnit_natCast_zmod_of_coprime (coprime_prime_pow_of_not_dvd hp.out hk.2 r)
          have huK2 : IsUnit ((k : ZMod M) ^ 2) := huK.pow 2
          rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat]
          apply (hu4.mul huK2).mul_left_cancel
          have hProdUnit : IsUnit (((2 : ZMod M) * (k : ZMod M)) ^ 2) := (hu2.mul huK).pow 2
          have hL : (4 : ZMod M) * (k : ZMod M) ^ 2 *
              (((2 : ZMod M) * (k : ZMod M)) ^ 2)⁻¹ = 1 := by
            rw [show (4 : ZMod M) * (k : ZMod M) ^ 2 = ((2 : ZMod M) * (k : ZMod M)) ^ 2 by ring]
            exact ZMod.mul_inv_of_unit _ hProdUnit
          have hR : (4 : ZMod M) * (k : ZMod M) ^ 2 *
              ((4 : ZMod M)⁻¹ * ((k : ZMod M) ^ 2)⁻¹) = 1 := by
            calc (4 : ZMod M) * (k : ZMod M) ^ 2 * ((4 : ZMod M)⁻¹ * ((k : ZMod M) ^ 2)⁻¹)
                = ((4 : ZMod M) * (4 : ZMod M)⁻¹) *
                    ((k : ZMod M) ^ 2 * ((k : ZMod M) ^ 2)⁻¹) := by ring
              _ = 1 := by rw [ZMod.mul_inv_of_unit _ hu4, ZMod.mul_inv_of_unit _ huK2, mul_one]
          exact hR.trans hL.symm
      have hFourZ : (4 : ZMod M) * Z = Z := by
        conv_lhs => rw [hPerm, ← mul_assoc, ZMod.mul_inv_of_unit _ hu4, one_mul]
      have hThreeZ : (3 : ZMod M) * Z = 0 := by linear_combination hFourZ
      exact hu3.mul_left_cancel (by rw [hThreeZ, mul_zero])
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      exact isModIntegral_natCast_pow_inv (by omega) (coprime_prime_pow_of_not_dvd hp.out hk.2 r)

/-- For any odd prime $p > 2$ and any $r \in \mathbb{N}$, reflection $k \mapsto p^r - k$ yields
$$\sum_{\substack{1 \le k \le p^r - 1 \\ p \nmid k}} \frac{1}{k^2} \equiv
  2 \sum_{\substack{1 \le k \le (p^r - 1)/2 \\ p \nmid k}} \frac{1}{k^2} \pmod{p^r}.$$ -/
theorem sum_Icc_coprime_sq_inv_modEq_two_mul_half {p r : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) :
    Rat.QModEq (p ^ r)
      (∑ k ∈ (Finset.Icc 1 (p ^ r - 1)).filter (fun k ↦ ¬ p ∣ k), (((k : ℚ) ^ 2)⁻¹))
      (2 * ∑ k ∈ (Finset.Icc 1 ((p ^ r - 1) / 2)).filter (fun k ↦ ¬ p ∣ k), (((k : ℚ) ^ 2)⁻¹)) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [Rat.qModEq_iff]
  · have hr : 1 ≤ r := by omega
    rw [sum_Icc_coprime_split_half hp.out hp2 hr (fun k ↦ (((k : ℚ) ^ 2)⁻¹)), two_mul,
      ← Finset.sum_add_distrib]
    refine Rat.QModEq.sum _ fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    set M := p ^ r
    have hOdd : M % 2 = 1 := odd_prime_pow hp.out hp2 r
    have hMp : p ∣ M := dvd_pow_self p hr0
    have hkSub : 1 ≤ M - k := by omega
    have hCop1 : (M - k).Coprime M :=
      coprime_prime_pow_of_not_dvd hp.out (not_dvd_sub_of_dvd hMp (by omega) hk.2) r
    have hCop2 : k.Coprime M := coprime_prime_pow_of_not_dvd hp.out hk.2 r
    refine (Rat.QModEq.refl M (((k : ℚ) ^ 2)⁻¹)).add ?_
    rw [Rat.qModEq_iff_zmodOf_eq (isModIntegral_natCast_pow_inv (by omega) hCop1)
      (isModIntegral_natCast_pow_inv (by omega) hCop2),
      zmodOf_natCast_pow_inv (by omega) hCop1, zmodOf_natCast_pow_inv (by omega) hCop2]
    congr 1
    rw [Nat.cast_sub (by omega), CharP.cast_eq_zero (ZMod M) M, zero_sub, neg_sq]

/-- For any prime $p \ge 5$ and any $r \in \mathbb{N}$,
$$2 \sum_{\substack{1 \le k \le (p^r - 1)/2 \\ p \nmid k}} \frac{1}{k^2} \equiv 0 \pmod{p^r}.$$ -/
theorem two_mul_sum_Icc_half_coprime_sq_inv_modEq_zero {p r : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) :
    Rat.QModEq (p ^ r)
      (2 * ∑ k ∈ (Finset.Icc 1 ((p ^ r - 1) / 2)).filter (fun k ↦ ¬ p ∣ k), (((k : ℚ) ^ 2)⁻¹))
      0 :=
  (sum_Icc_coprime_sq_inv_modEq_two_mul_half (by omega)).symm.trans
    (sum_Icc_coprime_sq_inv_modEq_zero hp5)

/-- For any prime $p \ge 5$ and any $r \in \mathbb{N}$,
$$\sum_{\substack{1 \le k \le (p^r - 1)/2 \\ p \nmid k}} \frac{1}{k^2} \equiv 0 \pmod{p^r}.$$ -/
theorem sum_Icc_half_coprime_sq_inv_modEq_zero {p r : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    Rat.QModEq (p ^ r)
      (∑ k ∈ (Finset.Icc 1 ((p ^ r - 1) / 2)).filter (fun k ↦ ¬ p ∣ k), (((k : ℚ) ^ 2)⁻¹)) 0 := by
  have hCop2 : (2 : ℕ).Coprime (p ^ r) :=
    coprime_small_prime_pow hp.out (by omega) (by omega) r
  have hHalf : Rat.IsModIntegral (p ^ r) (1 / 2 : ℚ) :=
    (Rat.isModIntegral_div_two_pow (M := p ^ r) (k := 1) 1 hCop2).congr (by norm_num)
  exact ((two_mul_sum_Icc_half_coprime_sq_inv_modEq_zero (r := r) hp5).mul_left hHalf).congr
    (by ring) (by ring)

/-- For any odd prime $p > 2$ and any $r \in \mathbb{N}$, pairing $k$ with $p^r - k$ yields
$$\sum_{\substack{1 \le k \le p^r - 1 \\ p \nmid k}} \frac{1}{k^3} \equiv 0 \pmod{p^r}.$$ -/
theorem sum_Icc_coprime_cube_inv_modEq_zero {p r : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) :
    Rat.QModEq (p ^ r)
      (∑ k ∈ (Finset.Icc 1 (p ^ r - 1)).filter (fun k ↦ ¬ p ∣ k), (((k : ℚ) ^ 3)⁻¹)) 0 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [Rat.qModEq_iff]
  · have hr : 1 ≤ r := by omega
    rw [sum_Icc_coprime_split_half hp.out hp2 hr (fun k ↦ (((k : ℚ) ^ 3)⁻¹))]
    have hZeroSum :
        ∑ k ∈ (Finset.Icc 1 ((p ^ r - 1) / 2)).filter (fun k ↦ ¬ p ∣ k), (0 : ℚ) = 0 := by
      simp
    rw [← hZeroSum]
    refine Rat.QModEq.sum _ fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    set M := p ^ r
    have hOdd : M % 2 = 1 := odd_prime_pow hp.out hp2 r
    have hMp : p ∣ M := dvd_pow_self p hr0
    have hCop1 : (M - k).Coprime M :=
      coprime_prime_pow_of_not_dvd hp.out (not_dvd_sub_of_dvd hMp (by omega) hk.2) r
    have hCop2 : k.Coprime M := coprime_prime_pow_of_not_dvd hp.out hk.2 r
    have hInt1 : Rat.IsModIntegral M ((((M - k : ℕ) : ℚ) ^ 3)⁻¹) :=
      isModIntegral_natCast_pow_inv (by omega) hCop1
    have hInt2 : Rat.IsModIntegral M (((k : ℚ) ^ 3)⁻¹) :=
      isModIntegral_natCast_pow_inv (by omega) hCop2
    rw [Rat.qModEq_iff_zmodOf_eq (hInt2.add hInt1) (Rat.isModIntegral_zero M),
      Rat.zmodOf_add hInt2 hInt1, zmodOf_natCast_pow_inv (by omega) hCop2,
      zmodOf_natCast_pow_inv (by omega) hCop1,
      show (0 : ℚ) = ((0 : ℕ) : ℚ) by rfl, Rat.zmodOf_natCast, Nat.cast_zero,
      Nat.cast_sub (by omega), CharP.cast_eq_zero (ZMod M) M, zero_sub,
      show (-(k : ZMod M)) ^ 3 = -((k : ZMod M) ^ 3) by ring,
      zmod_inv_neg ((isUnit_natCast_zmod_of_coprime hCop2).pow 3), add_neg_cancel]

/-! ### Quotient-Interval Bridges and Beukers's Shifted Harmonic Congruence -/

/-- For any prime $p$ and $r, l, k \in \mathbb{N}$, $k$ lies in the half-open block
`Finset.Ico (l * p ^ r) ((l + 1) * p ^ r)` if and only if $\lfloor k / p^r \rfloor = l$. -/
theorem mem_Ico_mul_prime_pow_iff {p r l k : ℕ} [hp : Fact p.Prime] :
    k ∈ Finset.Ico (l * p ^ r) ((l + 1) * p ^ r) ↔ k / p ^ r = l := by
  have hPos : 0 < p ^ r := pow_pos hp.out.pos r
  rw [Finset.mem_Ico]
  refine ⟨fun ⟨hLo, hHi⟩ ↦ ?_, fun hDiv ↦ ?_⟩
  · exact le_antisymm
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hPos).mpr hHi))
      ((Nat.le_div_iff_mul_le hPos).mpr hLo)
  · subst hDiv
    exact ⟨Nat.div_mul_le_self k (p ^ r), (Nat.div_lt_iff_lt_mul hPos).mp (Nat.lt_succ_self _)⟩

/-- Reindexing a coprime sum over the quotient block `Finset.Ico (l * p ^ r) ((l + 1) * p ^ r)` to
the canonical residue interval `Finset.Icc 1 (p ^ r - 1)` when $r \ge 1$. -/
theorem sum_Ico_mul_prime_pow_filter_not_dvd {α : Type*} [AddCommMonoid α] {p r : ℕ}
    [hp : Fact p.Prime] (hr : 1 ≤ r) (l : ℕ) (f : ℕ → α) :
    ∑ k ∈ (Finset.Ico (l * p ^ r) ((l + 1) * p ^ r)).filter (fun k ↦ ¬ p ∣ k), f k =
      ∑ j ∈ (Finset.Icc 1 (p ^ r - 1)).filter (fun j ↦ ¬ p ∣ j), f (l * p ^ r + j) := by
  have hMp : p ∣ l * p ^ r := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) l
  have hPos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.out.pos
  refine (Finset.sum_nbij' (fun j ↦ l * p ^ r + j) (fun k ↦ k - l * p ^ r) ?_ ?_ ?_ ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by rw [Nat.succ_mul]; omega⟩,
      fun hd ↦ hj.2 ((Nat.dvd_add_right hMp).mp hd)⟩
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ico] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hkNe : k ≠ l * p ^ r := fun hEq ↦ hk.2 (hEq ▸ hMp)
    have hkHi : k < l * p ^ r + p ^ r := by rw [← Nat.succ_mul]; exact hk.1.2
    exact ⟨⟨by omega, by omega⟩,
      fun hd ↦ hk.2 (by rw [show k = l * p ^ r + (k - l * p ^ r) by omega]; exact dvd_add hMp hd)⟩
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ico] at hk
    omega
  · intro _ _; rfl

private lemma sum_Ico_coprime_inv_eq_mul_sum_half {p r : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (hr : 1 ≤ r) (l : ℕ) :
    ∑ k ∈ (Finset.Ico (l * p ^ r) ((l + 1) * p ^ r)).filter (fun k ↦ ¬ p ∣ k), ((k : ℚ)⁻¹) =
      (p : ℚ) ^ r * ((2 * (l : ℚ) + 1) *
        ∑ j ∈ (Finset.Icc 1 ((p ^ r - 1) / 2)).filter (fun j ↦ ¬ p ∣ j),
          ((((l * p ^ r + j) * (l * p ^ r + (p ^ r - j)) : ℕ) : ℚ)⁻¹)) := by
  rw [sum_Ico_mul_prime_pow_filter_not_dvd hr l (fun k ↦ ((k : ℚ)⁻¹)),
    sum_Icc_coprime_split_half hp.out hp2 hr (fun j ↦ (((l * p ^ r + j : ℕ) : ℚ)⁻¹)),
    ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hj
  have hOdd : p ^ r % 2 = 1 := odd_prime_pow hp.out hp2 r
  have h2l : (2 * l + 1) * p ^ r = 2 * (l * p ^ r) + p ^ r := by ring
  have hjLe : j ≤ p ^ r := by omega
  have hA0 : ((l * p ^ r + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB0 : ((l * p ^ r + (p ^ r - j) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSumNat : (l * p ^ r + j) + (l * p ^ r + (p ^ r - j)) = (2 * l + 1) * p ^ r := by omega
  have hSumQ : ((l * p ^ r + j : ℕ) : ℚ) + ((l * p ^ r + (p ^ r - j) : ℕ) : ℚ) =
      (p : ℚ) ^ r * (2 * (l : ℚ) + 1) := by
    have hCast := congrArg (Nat.cast : ℕ → ℚ) hSumNat
    rw [Nat.cast_add] at hCast
    rw [hCast]
    push_cast
    ring
  rw [Nat.cast_mul]
  field_simp [hA0, hB0]
  linear_combination hSumQ

/-- For any odd prime $p > 2$, $r \ge 1$, and $l \in \mathbb{N}$, pairing $j$ with $p^r - j$ gives
$$\sum_{\substack{l p^r \le k < (l + 1) p^r \\ p \nmid k}} \frac{1}{k} \equiv 0 \pmod{p^r}.$$ -/
theorem sum_Ico_coprime_inv_modEq_zero_of_odd {p r : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (hr : 1 ≤ r) (l : ℕ) :
    Rat.QModEq (p ^ r)
      (∑ k ∈ (Finset.Ico (l * p ^ r) ((l + 1) * p ^ r)).filter (fun k ↦ ¬ p ∣ k), ((k : ℚ)⁻¹))
      0 := by
  rw [sum_Ico_coprime_inv_eq_mul_sum_half hp2 hr l]
  refine Rat.qModEq_mul_prime_pow_zero ?_ (le_refl r)
  refine ((Rat.isModIntegral_natCast p 2).mul (Rat.isModIntegral_natCast p l) |>.add
    (Rat.isModIntegral_one p)).mul ?_
  refine Rat.isModIntegral_sum _ _ fun j hj ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hj
  have hOdd : p ^ r % 2 = 1 := odd_prime_pow hp.out hp2 r
  have hPr : p ∣ p ^ r := dvd_pow_self p (by omega)
  have hMl : p ∣ l * p ^ r := dvd_mul_of_dvd_right hPr l
  have hNotA : ¬ p ∣ (l * p ^ r + j) := fun hd ↦ hj.2 ((Nat.dvd_add_right hMl).mp hd)
  have hNotB : ¬ p ∣ (l * p ^ r + (p ^ r - j)) := fun hd ↦
    not_dvd_sub_of_dvd hPr (by omega) hj.2 ((Nat.dvd_add_right hMl).mp hd)
  have hCopAB : ((l * p ^ r + j) * (l * p ^ r + (p ^ r - j))).Coprime p :=
    (hp.out.coprime_iff_not_dvd.mpr hNotA).symm.mul_left
      (hp.out.coprime_iff_not_dvd.mpr hNotB).symm
  simpa using (Rat.isModIntegral_one p).div_natCast (Nat.mul_ne_zero (by omega) (by omega)) hCopAB

/-- **Beukers's shifted harmonic congruence**: for any prime $p \ge 5$, $r \ge 1$, and
$l \in \mathbb{N}$,
$$\sum_{\substack{l p^r \le k < (l + 1) p^r \\ p \nmid k}} \frac{1}{k} \equiv 0 \pmod{p^{2r}}.$$ -/
theorem sum_Ico_coprime_inv_modEq_zero {p r : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hr : 1 ≤ r)
    (l : ℕ) :
    Rat.QModEq (p ^ (2 * r))
      (∑ k ∈ (Finset.Ico (l * p ^ r) ((l + 1) * p ^ r)).filter (fun k ↦ ¬ p ∣ k), ((k : ℚ)⁻¹))
      0 := by
  rw [sum_Ico_coprime_inv_eq_mul_sum_half (by omega) hr l]
  set M := p ^ r
  have hOdd : M % 2 = 1 := odd_prime_pow hp.out (by omega) r
  have hPr : p ∣ M := dvd_pow_self p (by omega)
  have hMl : p ∣ l * M := dvd_mul_of_dvd_right hPr l
  have hInner : Rat.QModEq M
      (∑ j ∈ (Finset.Icc 1 ((M - 1) / 2)).filter (fun j ↦ ¬ p ∣ j),
        ((((l * M + j) * (l * M + (M - j)) : ℕ) : ℚ)⁻¹))
      (-∑ j ∈ (Finset.Icc 1 ((M - 1) / 2)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹)) := by
    rw [← Finset.sum_neg_distrib]
    refine Rat.QModEq.sum _ fun j hj ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    set A := l * M + j
    set B := l * M + (M - j)
    have hNotA : ¬ p ∣ A := fun hd ↦ hj.2 ((Nat.dvd_add_right hMl).mp hd)
    have hNotB : ¬ p ∣ B := fun hd ↦
      not_dvd_sub_of_dvd hPr (by omega) hj.2 ((Nat.dvd_add_right hMl).mp hd)
    have hCopAB : (A * B).Coprime M :=
      (coprime_prime_pow_of_not_dvd hp.out hNotA r).mul_left
        (coprime_prime_pow_of_not_dvd hp.out hNotB r)
    have hCopJ : j.Coprime M := coprime_prime_pow_of_not_dvd hp.out hj.2 r
    have hNeAB : A * B ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hIntL : Rat.IsModIntegral M (((A * B : ℕ) : ℚ)⁻¹) := by
      simpa using (Rat.isModIntegral_one M).div_natCast hNeAB hCopAB
    have hIntPosR : Rat.IsModIntegral M (((j : ℚ) ^ 2)⁻¹) :=
      isModIntegral_natCast_pow_inv (by omega) hCopJ
    rw [Rat.qModEq_iff_zmodOf_eq hIntL hIntPosR.neg, Rat.zmodOf_natCast_inv hNeAB hCopAB]
    have hNegZ : Rat.zmodOf M (-(((j : ℚ) ^ 2)⁻¹)) = -(((j : ZMod M) ^ 2)⁻¹) := by
      have hAdd0 := (Rat.zmodOf_add hIntPosR.neg hIntPosR).symm
      rw [neg_add_cancel, show (0 : ℚ) = ((0 : ℕ) : ℚ) by rfl, Rat.zmodOf_natCast, Nat.cast_zero,
        zmodOf_natCast_pow_inv (by omega) hCopJ] at hAdd0
      exact eq_neg_of_add_eq_zero_left hAdd0
    rw [hNegZ]
    have hAZ : (A : ZMod M) = (j : ZMod M) := by
      dsimp only [A]
      rw [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero (ZMod M) M, mul_zero, zero_add]
    have hBZ : (B : ZMod M) = -(j : ZMod M) := by
      dsimp only [B]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), CharP.cast_eq_zero (ZMod M) M,
        mul_zero, zero_add, zero_sub]
    rw [Nat.cast_mul, hAZ, hBZ, mul_neg, ← sq,
      zmod_inv_neg ((isUnit_natCast_zmod_of_coprime hCopJ).pow 2)]
  have hInner0 : Rat.QModEq M
      (∑ j ∈ (Finset.Icc 1 ((M - 1) / 2)).filter (fun j ↦ ¬ p ∣ j),
        ((((l * M + j) * (l * M + (M - j)) : ℕ) : ℚ)⁻¹)) 0 :=
    hInner.trans ((sum_Icc_half_coprime_sq_inv_modEq_zero hp5).neg.congr rfl (by ring))
  have hCoefInt : Rat.IsModIntegral M (2 * (l : ℚ) + 1) := by
    have hEq : 2 * (l : ℚ) + 1 = ((2 * l + 1 : ℕ) : ℚ) := by push_cast; ring
    exact (Rat.isModIntegral_natCast M (2 * l + 1)).congr hEq.symm
  have hMulCoef : Rat.QModEq M
      ((2 * (l : ℚ) + 1) * ∑ j ∈ (Finset.Icc 1 ((M - 1) / 2)).filter (fun j ↦ ¬ p ∣ j),
        ((((l * M + j) * (l * M + (M - j)) : ℕ) : ℚ)⁻¹)) 0 :=
    (hInner0.mul_left hCoefInt).congr rfl (mul_zero _)
  have hScaled := hMulCoef.mul_prime_pow_modulus (k := r) (m := r) hr
  exact (show r + r = 2 * r by omega) ▸ hScaled.congr rfl (mul_zero _)

/-! ### Shifted Odd, Unit-Shifted, and Iterated Quadratic Harmonic Congruences -/

private lemma sum_Ico_odd_coprime_inv_eq_mul_sum_half {p r : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (hr : 1 ≤ r) (l : ℕ) :
    ∑ k ∈ (Finset.Ico (l * p ^ r) ((l + 1) * p ^ r)).filter (fun k ↦ ¬ p ∣ (2 * k + 1)),
      ((2 * k + 1 : ℚ)⁻¹) =
      (p : ℚ) ^ r * ((2 * (2 * (l : ℚ) + 1)) *
        ∑ j ∈ (Finset.Icc 1 ((p ^ r - 1) / 2)).filter (fun j ↦ ¬ p ∣ j),
          (((((2 * l + 1) * p ^ r - 2 * j) * ((2 * l + 1) * p ^ r + 2 * j) : ℕ) : ℚ)⁻¹)) := by
  set M := p ^ r
  set H := (M - 1) / 2
  have hOdd : M % 2 = 1 := odd_prime_pow hp.out hp2 r
  have hMH : 2 * H + 1 = M := by dsimp only [H]; omega
  have hl1M : (l + 1) * M = l * M + M := by ring
  have h2lM : (2 * l + 1) * M = 2 * (l * M) + M := by ring
  have h4lM : 2 * (2 * l + 1) * M = 2 * ((2 * l + 1) * M) := by ring
  have hPr : p ∣ M := dvd_pow_self p (by omega)
  have h2not : ¬ p ∣ 2 := fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega
  set S_lo := (Finset.Ico (l * M) (l * M + H)).filter (fun k ↦ ¬ p ∣ (2 * k + 1))
  set S_hi := (Finset.Ico (l * M + H + 1) ((l + 1) * M)).filter (fun k ↦ ¬ p ∣ (2 * k + 1))
  have hMidDvd : p ∣ 2 * (l * M + H) + 1 := by
    rw [show 2 * (l * M + H) + 1 = (2 * l + 1) * M by omega]
    exact dvd_mul_of_dvd_right hPr (2 * l + 1)
  have hDisj : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_filter, Finset.mem_Ico] at hk1 hk2
    omega
  have hUnion : (Finset.Ico (l * M) ((l + 1) * M)).filter (fun k ↦ ¬ p ∣ (2 * k + 1)) =
      S_lo ∪ S_hi := by
    ext k
    simp only [S_lo, S_hi, Finset.mem_filter, Finset.mem_union, Finset.mem_Ico]
    refine ⟨fun ⟨⟨h1, h2⟩, hnd⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hkNe : k ≠ l * M + H := fun hEq ↦ hnd (hEq ▸ hMidDvd)
      rcases (show k < l * M + H ∨ l * M + H + 1 ≤ k by omega) with hL | hR
      · exact Or.inl ⟨⟨h1, hL⟩, hnd⟩
      · exact Or.inr ⟨⟨hR, h2⟩, hnd⟩
    · rcases h with ⟨⟨h1, h2⟩, hnd⟩ | ⟨⟨h1, h2⟩, hnd⟩
      · exact ⟨⟨h1, by omega⟩, hnd⟩
      · exact ⟨⟨by omega, h2⟩, hnd⟩
  have hLoSum : ∑ k ∈ S_lo, ((2 * k + 1 : ℚ)⁻¹) =
      ∑ j ∈ (Finset.Icc 1 H).filter (fun j ↦ ¬ p ∣ j),
        ((((2 * l + 1) * M - 2 * j : ℕ) : ℚ)⁻¹) := by
    refine (Finset.sum_nbij' (fun j ↦ l * M + H - j) (fun k ↦ l * M + H - k) ?_ ?_ ?_ ?_ ?_).symm
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      rw [Finset.mem_filter, Finset.mem_Ico]
      have hVal : 2 * (l * M + H - j) + 1 = (2 * l + 1) * M - 2 * j := by omega
      refine ⟨⟨by omega, by omega⟩, fun hd ↦ ?_⟩
      rw [hVal] at hd
      have hd2j : p ∣ 2 * j :=
        (Nat.dvd_add_right hd).mp
          (by rw [Nat.sub_add_cancel (by omega)]; exact dvd_mul_of_dvd_right hPr _)
      exact (hp.out.dvd_mul.mp hd2j).elim h2not hj.2
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Ico] at hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, fun hd ↦ hk.2 ?_⟩
      have hEq : 2 * k + 1 + 2 * (l * M + H - k) = (2 * l + 1) * M := by omega
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_right hd 2)).mp
        (hEq ▸ dvd_mul_of_dvd_right hPr _)
    · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj; omega
    · intro k hk; rw [Finset.mem_filter, Finset.mem_Ico] at hk; omega
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hEqNat : ((2 * (l * M + H - j) + 1 : ℕ) : ℚ) =
          (((2 * l + 1) * M - 2 * j : ℕ) : ℚ) := by
        congr 1; omega
      rw [← hEqNat]; push_cast; rfl
  have hHiSum : ∑ k ∈ S_hi, ((2 * k + 1 : ℚ)⁻¹) =
      ∑ j ∈ (Finset.Icc 1 H).filter (fun j ↦ ¬ p ∣ j),
        ((((2 * l + 1) * M + 2 * j : ℕ) : ℚ)⁻¹) := by
    refine (Finset.sum_nbij' (fun j ↦ l * M + H + j) (fun k ↦ k - (l * M + H)) ?_ ?_ ?_ ?_
      ?_).symm
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      rw [Finset.mem_filter, Finset.mem_Ico]
      have hVal : 2 * (l * M + H + j) + 1 = (2 * l + 1) * M + 2 * j := by omega
      refine ⟨⟨by omega, by omega⟩, fun hd ↦ ?_⟩
      rw [hVal] at hd
      have hd2j : p ∣ 2 * j := (Nat.dvd_add_right (dvd_mul_of_dvd_right hPr _)).mp hd
      exact (hp.out.dvd_mul.mp hd2j).elim h2not hj.2
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Ico] at hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, fun hd ↦ hk.2 ?_⟩
      have hEq : 2 * k + 1 = (2 * l + 1) * M + 2 * (k - (l * M + H)) := by omega
      rw [hEq]
      exact dvd_add (dvd_mul_of_dvd_right hPr _) (dvd_mul_of_dvd_right hd 2)
    · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj; omega
    · intro k hk; rw [Finset.mem_filter, Finset.mem_Ico] at hk; omega
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hEqNat : ((2 * (l * M + H + j) + 1 : ℕ) : ℚ) =
          (((2 * l + 1) * M + 2 * j : ℕ) : ℚ) := by
        congr 1; omega
      rw [← hEqNat]; push_cast; rfl
  rw [hUnion, Finset.sum_union hDisj, hLoSum, hHiSum, ← Finset.sum_add_distrib, ← mul_assoc,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hj
  have hA0 : (((2 * l + 1) * M - 2 * j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB0 : (((2 * l + 1) * M + 2 * j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSumNat : ((2 * l + 1) * M - 2 * j) + ((2 * l + 1) * M + 2 * j) =
      2 * (2 * l + 1) * M := by omega
  have hSumQ : (((2 * l + 1) * M - 2 * j : ℕ) : ℚ) + (((2 * l + 1) * M + 2 * j : ℕ) : ℚ) =
      (p : ℚ) ^ r * (2 * (2 * (l : ℚ) + 1)) := by
    have hCast := congrArg (Nat.cast : ℕ → ℚ) hSumNat
    rw [Nat.cast_add] at hCast
    rw [hCast]
    dsimp only [M]
    push_cast
    ring
  rw [Nat.cast_mul]
  field_simp [hA0, hB0]
  linear_combination hSumQ

/-- For any prime $p \ge 5$, $r \ge 1$, and $l \in \mathbb{N}$,
$$\sum_{\substack{l p^r \le k < (l + 1) p^r \\ p \nmid (2k + 1)}} \frac{1}{2k + 1}
  \equiv 0 \pmod{p^{2r}}.$$ -/
theorem sum_Ico_odd_coprime_inv_modEq_zero {p r : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hr : 1 ≤ r)
    (l : ℕ) :
    Rat.QModEq (p ^ (2 * r))
      (∑ k ∈ (Finset.Ico (l * p ^ r) ((l + 1) * p ^ r)).filter (fun k ↦ ¬ p ∣ (2 * k + 1)),
        ((2 * k + 1 : ℚ)⁻¹))
      0 := by
  rw [sum_Ico_odd_coprime_inv_eq_mul_sum_half (by omega) hr l]
  set M := p ^ r
  set H := (M - 1) / 2
  have hOdd : M % 2 = 1 := odd_prime_pow hp.out (by omega) r
  have hMH : 2 * H + 1 = M := by dsimp only [H]; omega
  have h2lM : (2 * l + 1) * M = 2 * (l * M) + M := by ring
  have hPr : p ∣ M := dvd_pow_self p (by omega)
  have h2not : ¬ p ∣ 2 := fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega
  have hCop2 : (2 : ℕ).Coprime M := coprime_small_prime_pow hp.out (by omega) (by omega) r
  have hu2 : IsUnit (2 : ZMod M) := isUnit_natCast_zmod_of_coprime hCop2
  have hu4 : IsUnit (4 : ZMod M) := by
    rw [show (4 : ZMod M) = (2 : ZMod M) * (2 : ZMod M) by ring]; exact hu2.mul hu2
  have hInner : Rat.QModEq M
      (∑ j ∈ (Finset.Icc 1 H).filter (fun j ↦ ¬ p ∣ j),
        (((((2 * l + 1) * M - 2 * j) * ((2 * l + 1) * M + 2 * j) : ℕ) : ℚ)⁻¹))
      (-(1 / 4 : ℚ) * ∑ j ∈ (Finset.Icc 1 H).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹)) := by
    rw [Finset.mul_sum]
    refine Rat.QModEq.sum _ fun j hj ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    set A := (2 * l + 1) * M - 2 * j
    set B := (2 * l + 1) * M + 2 * j
    have hNot2j : ¬ p ∣ 2 * j := fun hd ↦ (hp.out.dvd_mul.mp hd).elim h2not hj.2
    have hNotA : ¬ p ∣ A :=
      not_dvd_sub_of_dvd (dvd_mul_of_dvd_right hPr (2 * l + 1)) (by omega) hNot2j
    have hNotB : ¬ p ∣ B := fun hd ↦
      hNot2j ((Nat.dvd_add_right (dvd_mul_of_dvd_right hPr (2 * l + 1))).mp hd)
    have hCopAB : (A * B).Coprime M :=
      (coprime_prime_pow_of_not_dvd hp.out hNotA r).mul_left
        (coprime_prime_pow_of_not_dvd hp.out hNotB r)
    have hCopJ : j.Coprime M := coprime_prime_pow_of_not_dvd hp.out hj.2 r
    have hCop4J : (4 * j ^ 2).Coprime M := (hCop2.pow_left 2).mul_left (hCopJ.pow_left 2)
    have hNeAB : A * B ≠ 0 :=
      Nat.mul_ne_zero (by dsimp only [A]; omega) (by dsimp only [B]; omega)
    have hNe4J : 4 * j ^ 2 ≠ 0 := Nat.mul_ne_zero (by omega) (pow_ne_zero 2 (by omega))
    have hIntL : Rat.IsModIntegral M (((A * B : ℕ) : ℚ)⁻¹) := by
      simpa using (Rat.isModIntegral_one M).div_natCast hNeAB hCopAB
    have hEqR : -(1 / 4 : ℚ) * (((j : ℚ) ^ 2)⁻¹) =
        ((-1 : ℤ) : ℚ) / ((4 * j ^ 2 : ℕ) : ℚ) := by push_cast; ring
    have hIntR : Rat.IsModIntegral M (-(1 / 4 : ℚ) * (((j : ℚ) ^ 2)⁻¹)) :=
      (Rat.isModIntegral_and_dvd_num_of_eq_div hNe4J hCop4J hEqR).1
    rw [Rat.qModEq_iff_zmodOf_eq hIntL hIntR, Rat.zmodOf_natCast_inv hNeAB hCopAB,
      Rat.zmodOf_eq_intCast_mul_inv_of_eq_div hNe4J hCop4J hEqR]
    have hAZ : (A : ZMod M) = -(2 : ZMod M) * (j : ZMod M) := by
      dsimp only [A]
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_mul,
        CharP.cast_eq_zero (ZMod M) M, mul_zero, zero_sub, Nat.cast_ofNat, neg_mul]
    have hBZ : (B : ZMod M) = (2 : ZMod M) * (j : ZMod M) := by
      dsimp only [B]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        CharP.cast_eq_zero (ZMod M) M, mul_zero, zero_add, Nat.cast_ofNat]
    have hu4J2 : IsUnit ((4 : ZMod M) * (j : ZMod M) ^ 2) :=
      hu4.mul ((isUnit_natCast_zmod_of_coprime hCopJ).pow 2)
    rw [Nat.cast_mul, hAZ, hBZ, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Int.cast_neg,
      Int.cast_one, neg_one_mul,
      show (-(2 : ZMod M) * (j : ZMod M)) * ((2 : ZMod M) * (j : ZMod M)) =
        -((4 : ZMod M) * (j : ZMod M) ^ 2) by ring,
      zmod_inv_neg hu4J2]
  have hQInt : Rat.IsModIntegral M (-(1 / 4 : ℚ)) :=
    (Rat.isModIntegral_div_two_pow (M := M) (k := 2) (-1) hCop2).congr (by norm_num)
  have hInner0 : Rat.QModEq M
      (∑ j ∈ (Finset.Icc 1 H).filter (fun j ↦ ¬ p ∣ j),
        (((((2 * l + 1) * M - 2 * j) * ((2 * l + 1) * M + 2 * j) : ℕ) : ℚ)⁻¹)) 0 :=
    hInner.trans (((sum_Icc_half_coprime_sq_inv_modEq_zero hp5).mul_left hQInt).congr
      rfl (mul_zero _))
  have hCoefInt : Rat.IsModIntegral M (2 * (2 * (l : ℚ) + 1)) := by
    have hEq : 2 * (2 * (l : ℚ) + 1) = ((2 * (2 * l + 1) : ℕ) : ℚ) := by push_cast; ring
    exact (Rat.isModIntegral_natCast M _).congr hEq.symm
  have hMulCoef := (hInner0.mul_left hCoefInt).congr rfl (mul_zero _)
  have hScaled := hMulCoef.mul_prime_pow_modulus (k := r) (m := r) hr
  exact (show r + r = 2 * r by omega) ▸ hScaled.congr rfl (mul_zero _)

/-- For any prime $p \ge 5$, $r \ge 1$, and $l \in \mathbb{N}$,
$$\sum_{\substack{l p^r \le k < (l + 1) p^r \\ p \nmid (k + 1)}} \frac{1}{k + 1}
  \equiv 0 \pmod{p^{2r}}.$$ -/
theorem sum_Ico_add_one_coprime_inv_modEq_zero {p r : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (l : ℕ) :
    Rat.QModEq (p ^ (2 * r))
      (∑ k ∈ (Finset.Ico (l * p ^ r) ((l + 1) * p ^ r)).filter (fun k ↦ ¬ p ∣ (k + 1)),
        ((k + 1 : ℚ)⁻¹))
      0 := by
  have hPr : p ∣ p ^ r := dvd_pow_self p (by omega)
  have hShiftEq :
      ∑ k ∈ (Finset.Ico (l * p ^ r) ((l + 1) * p ^ r)).filter (fun k ↦ ¬ p ∣ (k + 1)),
        ((k + 1 : ℚ)⁻¹) =
      ∑ j ∈ (Finset.Ico (l * p ^ r) ((l + 1) * p ^ r)).filter (fun j ↦ ¬ p ∣ j), ((j : ℚ)⁻¹) := by
    refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      have hNeTop : k + 1 ≠ (l + 1) * p ^ r := fun hEq ↦
        hk.2 (hEq ▸ dvd_mul_of_dvd_right hPr (l + 1))
      exact ⟨⟨by omega, by omega⟩, hk.2⟩
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
      have hNeBot : j ≠ l * p ^ r := fun hEq ↦
        hj.2 (hEq ▸ dvd_mul_of_dvd_right hPr l)
      have hj1 : j - 1 + 1 = j := by omega
      exact ⟨⟨by omega, by omega⟩, hj1 ▸ hj.2⟩
    · intro _ _; omega
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Ico] at hj
      have hNe0 : j ≠ 0 := fun h0 ↦ hj.2 (h0 ▸ dvd_zero p)
      omega
    · intro k _; push_cast; rfl
  rw [hShiftEq]
  exact sum_Ico_coprime_inv_modEq_zero hp5 hr l

private lemma sum_Icc_mul_prime_pow_add_filter_not_dvd {α : Type*} [AddCommMonoid α] {p s : ℕ}
    (hs : 1 ≤ s) (l u : ℕ) (f : ℕ → α) :
    ∑ j ∈ (Finset.Icc 1 (l * p ^ s + u)).filter (fun j ↦ ¬ p ∣ j), f j =
      (∑ j ∈ (Finset.Icc 1 (l * p ^ s - 1)).filter (fun j ↦ ¬ p ∣ j), f j) +
        (∑ j ∈ (Finset.Icc 1 u).filter (fun j ↦ ¬ p ∣ j), f (l * p ^ s + j)) := by
  set M := p ^ s
  have hPs : p ∣ M := dvd_pow_self p (by omega)
  have hDisj : Disjoint ((Finset.Icc 1 (l * M - 1)).filter (fun j ↦ ¬ p ∣ j))
      ((Finset.Icc (l * M + 1) (l * M + u)).filter (fun j ↦ ¬ p ∣ j)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_filter, Finset.mem_Icc] at hj1 hj2
    omega
  have hUnion : (Finset.Icc 1 (l * M + u)).filter (fun j ↦ ¬ p ∣ j) =
      (Finset.Icc 1 (l * M - 1)).filter (fun j ↦ ¬ p ∣ j) ∪
        (Finset.Icc (l * M + 1) (l * M + u)).filter (fun j ↦ ¬ p ∣ j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
    refine ⟨fun ⟨⟨h1, h2⟩, hnd⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hjNe : j ≠ l * M := fun hEq ↦ hnd (hEq ▸ dvd_mul_of_dvd_right hPs l)
      rcases (show j ≤ l * M - 1 ∨ l * M + 1 ≤ j by omega) with hL | hR
      · exact Or.inl ⟨⟨h1, hL⟩, hnd⟩
      · exact Or.inr ⟨⟨hR, h2⟩, hnd⟩
    · rcases h with ⟨⟨h1, h2⟩, hnd⟩ | ⟨⟨h1, h2⟩, hnd⟩
      · exact ⟨⟨h1, by omega⟩, hnd⟩
      · exact ⟨⟨by omega, h2⟩, hnd⟩
  rw [hUnion, Finset.sum_union hDisj]
  congr 1
  refine (Finset.sum_nbij' (fun j ↦ l * M + j) (fun k ↦ k - l * M) ?_ ?_ ?_ ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    exact ⟨⟨by omega, by omega⟩,
      fun hd ↦ hj.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right hPs l)).mp hd)⟩
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    exact ⟨⟨by omega, by omega⟩,
      fun hd ↦ hk.2 (by
        rw [show k = l * M + (k - l * M) by omega]
        exact dvd_add (dvd_mul_of_dvd_right hPs l) hd)⟩
  · intro _ _; omega
  · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk; omega
  · intro _ _; rfl

private lemma sum_Icc_shift_coprime_sq_inv_modEq {p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s)
    (l u : ℕ) :
    Rat.QModEq (p ^ s)
      (∑ j ∈ (Finset.Icc 1 u).filter (fun j ↦ ¬ p ∣ j), ((((l * p ^ s + j : ℕ) : ℚ) ^ 2)⁻¹))
      (∑ j ∈ (Finset.Icc 1 u).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹)) := by
  set M := p ^ s
  have hPs : p ∣ M := dvd_pow_self p (by omega)
  refine Rat.QModEq.sum _ fun j hj ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hj
  have hNotShift : ¬ p ∣ (l * M + j) := fun hd ↦
    hj.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right hPs l)).mp hd)
  have hCop1 : (l * M + j).Coprime M := coprime_prime_pow_of_not_dvd hp hNotShift s
  have hCop2 : j.Coprime M := coprime_prime_pow_of_not_dvd hp hj.2 s
  rw [Rat.qModEq_iff_zmodOf_eq (isModIntegral_natCast_pow_inv (by omega) hCop1)
    (isModIntegral_natCast_pow_inv (by omega) hCop2),
    zmodOf_natCast_pow_inv (by omega) hCop1, zmodOf_natCast_pow_inv (by omega) hCop2]
  congr 1
  rw [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero (ZMod M) M, mul_zero, zero_add]

/-- For any prime $p$, $s \ge 1$, and $l \in \mathbb{N}$, decomposing $\{1, \dots, l p^s - 1\}$ into
$l$ blocks of length $p^s$ yields
$$\sum_{\substack{1 \le j \le l p^s - 1 \\ p \nmid j}} \frac{1}{j^2} \equiv
  l \sum_{\substack{1 \le j \le p^s - 1 \\ p \nmid j}} \frac{1}{j^2} \pmod{p^s}.$$ -/
theorem sum_Icc_mul_prime_pow_pred_coprime_sq_inv_modEq {p s : ℕ} [hp : Fact p.Prime] (hs : 1 ≤ s)
    (l : ℕ) :
    Rat.QModEq (p ^ s)
      (∑ j ∈ (Finset.Icc 1 (l * p ^ s - 1)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹))
      ((l : ℚ) * ∑ j ∈ (Finset.Icc 1 (p ^ s - 1)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹)) := by
  set M := p ^ s
  have hPosM : 1 ≤ M := Nat.one_le_pow s p hp.out.pos
  induction l with
  | zero => simp [Rat.qModEq_iff]
  | succ l ih =>
    have hTopEq : (l + 1) * M - 1 = l * M + (M - 1) := by rw [Nat.succ_mul]; omega
    rw [hTopEq, sum_Icc_mul_prime_pow_add_filter_not_dvd hs l (M - 1)
      (fun j ↦ (((j : ℚ) ^ 2)⁻¹))]
    exact (ih.add (sum_Icc_shift_coprime_sq_inv_modEq hp.out hs l (M - 1))).congr rfl
      (by push_cast; ring)

/-- Block-prefix sum congruence modulo $p^{2r}$: for any prime $p$, $r \ge 1$, and
$l \in \mathbb{N}$,
$$\sum_{k=0}^{p^r - 1} \sum_{\substack{1 \le j \le p^r l - 1 \\ p \nmid j}} \frac{1}{j^2} \equiv
  p^r l \sum_{\substack{1 \le j \le p^r - 1 \\ p \nmid j}} \frac{1}{j^2} \pmod{p^{2r}}.$$ -/
theorem sum_range_sum_Icc_mul_prime_pow_pred_sq_inv_modEq {p r : ℕ} [hp : Fact p.Prime]
    (hr : 1 ≤ r) (l : ℕ) :
    Rat.QModEq (p ^ (2 * r))
      (∑ _ ∈ Finset.range (p ^ r),
        ∑ j ∈ (Finset.Icc 1 (p ^ r * l - 1)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹))
      ((p : ℚ) ^ r * (l : ℚ) *
        ∑ j ∈ (Finset.Icc 1 (p ^ r - 1)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹)) := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.mul_comm (p ^ r) l]
  have hScaled := (sum_Icc_mul_prime_pow_pred_coprime_sq_inv_modEq (p := p) hr l
    |>.mul_prime_pow_modulus (k := r) (m := r) hr)
  exact (show r + r = 2 * r by omega) ▸ hScaled.congr rfl (by ring)

private lemma sum_Icc_sum_Icc_filter_eq {P : ℕ → Prop} [DecidablePred P] (n : ℕ) (g : ℕ → ℚ) :
    ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ (Finset.Icc 1 k).filter P, g j =
      ∑ j ∈ (Finset.Icc 1 n).filter P, ((n + 1 - j : ℕ) : ℚ) * g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hDisjTop : Disjoint (Finset.Icc 1 n) {n + 1} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
    have hDisjFilt : Disjoint ((Finset.Icc 1 n).filter P) (({n + 1} : Finset ℕ).filter P) :=
      hDisjTop.mono (Finset.filter_subset P _) (Finset.filter_subset P _)
    have hIccSucc : Finset.Icc 1 (n + 1) = Finset.Icc 1 n ∪ {n + 1} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hIccSucc, Finset.sum_union hDisjTop, Finset.sum_singleton, ih, hIccSucc,
      Finset.filter_union, Finset.sum_union hDisjFilt, Finset.sum_union hDisjFilt,
      ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hSub : ((n + 1 + 1 - j : ℕ) : ℚ) = ((n + 1 - j : ℕ) : ℚ) + 1 := by
        exact_mod_cast (by omega : n + 1 + 1 - j = (n + 1 - j) + 1)
      rw [hSub]; ring
    · by_cases hPn : P (n + 1)
      · simp [Finset.filter_singleton, hPn]
      · simp [Finset.filter_singleton, hPn]

private lemma sum_Icc_coprime_inv_modEq_zero {p r : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) :
    Rat.QModEq (p ^ (2 * r))
      (∑ j ∈ (Finset.Icc 1 (p ^ r - 1)).filter (fun j ↦ ¬ p ∣ j), ((j : ℚ)⁻¹)) 0 := by
  have h0 := sum_Ico_coprime_inv_modEq_zero hp5 hr 0
  have hSetEq : (Finset.Icc 1 (p ^ r - 1)).filter (fun j ↦ ¬ p ∣ j) =
      (Finset.Ico (0 * p ^ r) ((0 + 1) * p ^ r)).filter (fun j ↦ ¬ p ∣ j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, zero_mul, zero_add, one_mul]
    refine ⟨fun ⟨⟨ha, hb⟩, hnd⟩ ↦ ⟨⟨by omega, by omega⟩, hnd⟩,
      fun ⟨⟨_, hb⟩, hnd⟩ ↦ ⟨⟨?_, by omega⟩, hnd⟩⟩
    rcases eq_or_ne j 0 with rfl | hj0
    · exact absurd (dvd_zero p) hnd
    · omega
  rwa [hSetEq]

/-- For any prime $p \ge 5$, $r \ge 1$, and $l \in \mathbb{N}$, the shifted triangular double sum of
inverse squares vanishes modulo $p^{2r}$:
$$\sum_{k=1}^{p^r - 1} \sum_{\substack{1 \le j \le k \\ p \nmid j}} \frac{1}{(p^r l + j)^2}
  \equiv 0 \pmod{p^{2r}}.$$ -/
theorem sum_Icc_sum_Icc_shifted_sq_inv_modEq_zero {p r : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (l : ℕ) :
    Rat.QModEq (p ^ (2 * r))
      (∑ k ∈ Finset.Icc 1 (p ^ r - 1),
        ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j),
          ((((p : ℚ) ^ r * (l : ℚ) + (j : ℚ)) ^ 2)⁻¹))
      0 := by
  set M := p ^ r
  have hPosM : 1 ≤ M := Nat.one_le_pow r p hp.out.pos
  have hPr : p ∣ M := dvd_pow_self p (by omega)
  have hTermApprox : ∀ k ∈ Finset.Icc 1 (M - 1),
      ∀ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j),
        Rat.QModEq (p ^ (2 * r))
          ((((p : ℚ) ^ r * (l : ℚ) + (j : ℚ)) ^ 2)⁻¹)
          ((((j : ℚ) ^ 2)⁻¹) - 2 * (p : ℚ) ^ r * (l : ℚ) * (((j : ℚ) ^ 3)⁻¹)) := by
    intro k _ j hj
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    set X : ℚ := (p : ℚ) ^ r * (l : ℚ)
    have hShiftNat : X + (j : ℚ) = ((M * l + j : ℕ) : ℚ) := by
      dsimp only [X, M]; push_cast; ring
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hShift0 : X + (j : ℚ) ≠ 0 := by rw [hShiftNat]; exact Nat.cast_ne_zero.mpr (by omega)
    have hAlg : ((X + (j : ℚ)) ^ 2)⁻¹ -
        ((((j : ℚ) ^ 2)⁻¹) - 2 * X * (((j : ℚ) ^ 3)⁻¹)) =
        (p : ℚ) ^ (2 * r) *
          ((l : ℚ) ^ 2 * (3 * (j : ℚ) + 2 * X) *
            (((X + (j : ℚ)) ^ 2)⁻¹) * (((j : ℚ) ^ 3)⁻¹)) := by
      have hPow2 : X ^ 2 = (p : ℚ) ^ (2 * r) * (l : ℚ) ^ 2 := by
        dsimp only [X]; rw [mul_pow, ← pow_mul, Nat.mul_comm r 2]
      field_simp [hj0, hShift0]
      linear_combination (3 * (j : ℚ) + 2 * X) * hPow2
    have hNotShift : ¬ p ∣ (M * l + j) := fun hd ↦
      hj.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_left hPr l)).mp hd)
    have hCopShift : (M * l + j).Coprime p := (hp.out.coprime_iff_not_dvd.mpr hNotShift).symm
    have hCopJ : j.Coprime p := (hp.out.coprime_iff_not_dvd.mpr hj.2).symm
    have hIntRem : Rat.IsModIntegral p
        ((l : ℚ) ^ 2 * (3 * (j : ℚ) + 2 * X) *
          (((X + (j : ℚ)) ^ 2)⁻¹) * (((j : ℚ) ^ 3)⁻¹)) := by
      have hInt1 : Rat.IsModIntegral p ((l : ℚ) ^ 2 * (3 * (j : ℚ) + 2 * X)) := by
        have hEqNat : (l : ℚ) ^ 2 * (3 * (j : ℚ) + 2 * X) =
            ((l ^ 2 * (3 * j + 2 * (p ^ r * l)) : ℕ) : ℚ) := by
          dsimp only [X]; push_cast; ring
        exact (Rat.isModIntegral_natCast p _).congr hEqNat.symm
      have hInt2 : Rat.IsModIntegral p (((X + (j : ℚ)) ^ 2)⁻¹) := by
        rw [hShiftNat]
        exact isModIntegral_natCast_pow_inv (M := p) (by omega) (by simpa using hCopShift)
      have hInt3 : Rat.IsModIntegral p (((j : ℚ) ^ 3)⁻¹) :=
        isModIntegral_natCast_pow_inv (M := p) (by omega) (by simpa using hCopJ)
      exact (hInt1.mul hInt2).mul hInt3
    have hZero := Rat.qModEq_mul_prime_pow_zero hIntRem (le_refl (2 * r))
    exact ((hZero.add (Rat.QModEq.refl (p ^ (2 * r))
      ((((j : ℚ) ^ 2)⁻¹) - 2 * X * (((j : ℚ) ^ 3)⁻¹)))).congr
      (by linear_combination -hAlg) (by ring))
  refine (Rat.QModEq.sum _ fun k hk ↦ Rat.QModEq.sum _ (hTermApprox k hk)).trans ?_
  rw [sum_Icc_sum_Icc_filter_eq (M - 1) _, Nat.sub_add_cancel hPosM]
  set S := (Finset.Icc 1 (M - 1)).filter (fun j ↦ ¬ p ∣ j)
  have hExpand : ∑ j ∈ S,
      ((M - j : ℕ) : ℚ) * ((((j : ℚ) ^ 2)⁻¹) - 2 * (p : ℚ) ^ r * (l : ℚ) * (((j : ℚ) ^ 3)⁻¹)) =
      (p : ℚ) ^ r * ((1 + 2 * (l : ℚ)) * ∑ j ∈ S, (((j : ℚ) ^ 2)⁻¹)) -
        (∑ j ∈ S, ((j : ℚ)⁻¹)) -
        (p : ℚ) ^ (2 * r) * (2 * (l : ℚ) * ∑ j ∈ S, (((j : ℚ) ^ 3)⁻¹)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hSubCast : ((M - j : ℕ) : ℚ) = (p : ℚ) ^ r - (j : ℚ) := by
      have hNat : (M - j) + j = M := by omega
      have hQ := congrArg (Nat.cast : ℕ → ℚ) hNat
      dsimp only [M] at hQ
      push_cast at hQ
      linarith
    rw [hSubCast, show (p : ℚ) ^ (2 * r) = (p : ℚ) ^ r * (p : ℚ) ^ r by
      rw [← pow_add, show r + r = 2 * r by omega]]
    field_simp [hj0]
    ring
  rw [hExpand]
  have hPart1 : Rat.QModEq (p ^ (2 * r))
      ((p : ℚ) ^ r * ((1 + 2 * (l : ℚ)) * ∑ j ∈ S, (((j : ℚ) ^ 2)⁻¹))) 0 := by
    have hCoef : Rat.IsModIntegral M (1 + 2 * (l : ℚ)) := by
      have hEq : 1 + 2 * (l : ℚ) = ((1 + 2 * l : ℕ) : ℚ) := by push_cast; ring
      exact (Rat.isModIntegral_natCast M _).congr hEq.symm
    have hBase := ((sum_Icc_coprime_sq_inv_modEq_zero (r := r) hp5).mul_left hCoef).congr
      rfl (mul_zero _)
    have hScaled := hBase.mul_prime_pow_modulus (k := r) (m := r) hr
    exact (show r + r = 2 * r by omega) ▸ hScaled.congr rfl (mul_zero _)
  have hPart2 : Rat.QModEq (p ^ (2 * r)) (∑ j ∈ S, ((j : ℚ)⁻¹)) 0 :=
    sum_Icc_coprime_inv_modEq_zero hp5 hr
  have hPart3 : Rat.QModEq (p ^ (2 * r))
      ((p : ℚ) ^ (2 * r) * (2 * (l : ℚ) * ∑ j ∈ S, (((j : ℚ) ^ 3)⁻¹))) 0 := by
    refine Rat.qModEq_mul_prime_pow_zero ?_ (le_refl (2 * r))
    have hSumInt : Rat.IsModIntegral p (∑ j ∈ S, (((j : ℚ) ^ 3)⁻¹)) := by
      simpa using isModIntegral_sum_coprime_pow_inv hp.out 1 (M - 1) 3
    have h2l : Rat.IsModIntegral p (2 * (l : ℚ)) :=
      (Rat.isModIntegral_natCast p (2 * l)).congr (by push_cast; rfl)
    exact h2l.mul hSumInt
  exact ((hPart1.sub hPart2).sub hPart3).congr rfl (by ring)

/-- Intermediate shifted triangular double-sum congruence modulo $p^{2r}$: for any prime $p \ge 5$,
$r \ge 1$, and $l \in \mathbb{N}$,
$$\sum_{k=1}^{p^r - 1} \sum_{\substack{1 \le j \le k \\ p \nmid j}} \frac{1}{(p^r l + j)^2}
  \equiv p^r \sum_{\substack{1 \le j \le p^r - 1 \\ p \nmid j}} \frac{1}{j^2}
    - \sum_{\substack{1 \le j \le p^r - 1 \\ p \nmid j}} \frac{1}{j}
    + \sum_{\substack{1 \le j \le p^r - 1 \\ p \nmid j}} \frac{2 p^r l}{j^3}
  \pmod{p^{2r}}.$$ -/
theorem sum_Icc_sum_Icc_shifted_sq_inv_modEq {p r : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (l : ℕ) :
    Rat.QModEq (p ^ (2 * r))
      (∑ k ∈ Finset.Icc 1 (p ^ r - 1),
        ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j),
          ((((p : ℚ) ^ r * (l : ℚ) + (j : ℚ)) ^ 2)⁻¹))
      ((p : ℚ) ^ r *
          (∑ j ∈ (Finset.Icc 1 (p ^ r - 1)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹)) -
        (∑ j ∈ (Finset.Icc 1 (p ^ r - 1)).filter (fun j ↦ ¬ p ∣ j), ((j : ℚ)⁻¹)) +
        (∑ j ∈ (Finset.Icc 1 (p ^ r - 1)).filter (fun j ↦ ¬ p ∣ j),
          (2 * (p : ℚ) ^ r * (l : ℚ) / (j : ℚ) ^ 3))) := by
  refine (sum_Icc_sum_Icc_shifted_sq_inv_modEq_zero hp5 hr l).trans ?_
  symm
  set S := (Finset.Icc 1 (p ^ r - 1)).filter (fun j ↦ ¬ p ∣ j)
  have h1 : Rat.QModEq (p ^ (2 * r)) ((p : ℚ) ^ r * ∑ j ∈ S, (((j : ℚ) ^ 2)⁻¹)) 0 := by
    have hScaled := (sum_Icc_coprime_sq_inv_modEq_zero (r := r) hp5).mul_prime_pow_modulus
      (k := r) (m := r) hr
    exact (show r + r = 2 * r by omega) ▸ hScaled.congr rfl (mul_zero _)
  have h2 : Rat.QModEq (p ^ (2 * r)) (∑ j ∈ S, ((j : ℚ)⁻¹)) 0 :=
    sum_Icc_coprime_inv_modEq_zero hp5 hr
  have h3 : Rat.QModEq (p ^ (2 * r))
      (∑ j ∈ S, (2 * (p : ℚ) ^ r * (l : ℚ) / (j : ℚ) ^ 3)) 0 := by
    have hPull : ∑ j ∈ S, (2 * (p : ℚ) ^ r * (l : ℚ) / (j : ℚ) ^ 3) =
        (p : ℚ) ^ r * (2 * (l : ℚ) * ∑ j ∈ S, (((j : ℚ) ^ 3)⁻¹)) := by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hPull]
    have hCoef : Rat.IsModIntegral (p ^ r) (2 * (l : ℚ)) :=
      (Rat.isModIntegral_natCast (p ^ r) (2 * l)).congr (by push_cast; rfl)
    have hBase := ((sum_Icc_coprime_cube_inv_modEq_zero (r := r) (by omega)).mul_left hCoef).congr
      rfl (mul_zero _)
    have hScaled := hBase.mul_prime_pow_modulus (k := r) (m := r) hr
    exact (show r + r = 2 * r by omega) ▸ hScaled.congr rfl (mul_zero _)
  exact ((h1.sub h2).add h3).congr rfl (by ring)

/-- For any prime $p \ge 5$, $r \ge 1$, and $l \in \mathbb{N}$, the block sum of partial quadratic
harmonic numbers vanishes modulo $p^{2r}$:
$$\sum_{l p^r \le k < (l + 1) p^r} \sum_{\substack{1 \le j \le k \\ p \nmid j}} \frac{1}{j^2}
  \equiv 0 \pmod{p^{2r}}.$$ -/
theorem sum_Ico_sum_Icc_coprime_sq_inv_modEq_zero {p r : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (l : ℕ) :
    Rat.QModEq (p ^ (2 * r))
      (∑ k ∈ Finset.Ico (l * p ^ r) ((l + 1) * p ^ r),
        ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹))
      0 := by
  set M := p ^ r
  have hPosM : 1 ≤ M := Nat.one_le_pow r p hp.out.pos
  have hSplitEq :
      ∑ k ∈ Finset.Ico (l * M) ((l + 1) * M),
        ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹) =
      (∑ _ ∈ Finset.range M,
        ∑ j ∈ (Finset.Icc 1 (M * l - 1)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹)) +
      (∑ i ∈ Finset.Icc 1 (M - 1),
        ∑ j ∈ (Finset.Icc 1 i).filter (fun j ↦ ¬ p ∣ j),
          ((((p : ℚ) ^ r * (l : ℚ) + (j : ℚ)) ^ 2)⁻¹)) := by
    have hReidx :
        ∑ k ∈ Finset.Ico (l * M) ((l + 1) * M),
          ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹) =
        ∑ i ∈ Finset.range M,
          ∑ j ∈ (Finset.Icc 1 (l * M + i)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹) := by
      refine (Finset.sum_nbij' (fun i ↦ l * M + i) (fun k ↦ k - l * M) ?_ ?_ ?_ ?_ ?_).symm
      · intro i hi
        rw [Finset.mem_range] at hi
        rw [Finset.mem_Ico]
        exact ⟨by omega, by rw [Nat.succ_mul]; omega⟩
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_range]
        have hkHi : k < l * M + M := by rw [← Nat.succ_mul]; exact hk.2
        omega
      · intro _ _; omega
      · intro k hk; rw [Finset.mem_Ico] at hk; omega
      · intro _ _; rfl
    rw [hReidx]
    have hInnerSplit : ∀ i ∈ Finset.range M,
        ∑ j ∈ (Finset.Icc 1 (l * M + i)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹) =
        (∑ j ∈ (Finset.Icc 1 (M * l - 1)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹)) +
          (∑ j ∈ (Finset.Icc 1 i).filter (fun j ↦ ¬ p ∣ j),
            ((((p : ℚ) ^ r * (l : ℚ) + (j : ℚ)) ^ 2)⁻¹)) := by
      intro i _
      rw [Nat.mul_comm M l,
        sum_Icc_mul_prime_pow_add_filter_not_dvd hr l i (fun j ↦ (((j : ℚ) ^ 2)⁻¹))]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; ring
    rw [Finset.sum_congr rfl hInnerSplit, Finset.sum_add_distrib]
    congr 1
    rcases M with _ | m
    · omega
    · rw [Finset.sum_range_succ', Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.filter_empty,
        Finset.sum_empty, add_zero, Nat.add_sub_cancel]
      refine (Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_)
      · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega
      · intro x hx; rw [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega
      · intro _ _; omega
      · intro x hx; rw [Finset.mem_Icc] at hx; omega
      · intro _ _; rfl
  rw [hSplitEq]
  have hFirst0 : Rat.QModEq (p ^ (2 * r))
      (∑ _ ∈ Finset.range M,
        ∑ j ∈ (Finset.Icc 1 (M * l - 1)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹)) 0 := by
    refine (sum_range_sum_Icc_mul_prime_pow_pred_sq_inv_modEq hr l).trans ?_
    have hCoef : Rat.IsModIntegral M (l : ℚ) := Rat.isModIntegral_natCast M l
    have hBase := ((sum_Icc_coprime_sq_inv_modEq_zero (r := r) hp5).mul_left hCoef).congr
      rfl (mul_zero _)
    have hScaled := hBase.mul_prime_pow_modulus (k := r) (m := r) hr
    exact (show r + r = 2 * r by omega) ▸ hScaled.congr (by ring) (mul_zero _)
  exact (hFirst0.add (sum_Icc_sum_Icc_shifted_sq_inv_modEq_zero hp5 hr l)).congr rfl (by ring)

/-! ### Prime-Power Binomial Product Congruences and Block Quadratic Sums -/

private lemma choose_sub_one_mul_choose_add_eq_prod {N k : ℕ} (hk : k < N) :
    (((N - 1).choose k : ℕ) : ℚ) * (((N + k).choose k : ℕ) : ℚ) =
      (-1 : ℚ) ^ k * ∏ j ∈ Finset.Icc 1 k, (1 - (N : ℚ) ^ 2 / (j : ℚ) ^ 2) := by
  rw [choose_sub_one_eq_neg_one_pow_mul_prod hk, choose_add_eq_prod_range N k, mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
  · intro _ _; omega
  · intro j hj; rw [Finset.mem_Icc] at hj; omega
  · intro i _
    have hi0 : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hi0]
    ring

/-- **Prime-power binomial product congruence**: for any prime $p$, $t \ge 1$, $m \ge 1$, and any
$k \in \mathbb{N}$,
$$\binom{p^t m - 1}{k}\binom{p^t m + k}{k} \equiv
  \binom{p^{t-1} m - 1}{\lfloor k / p \rfloor}
  \binom{p^{t-1} m + \lfloor k / p \rfloor}{\lfloor k / p \rfloor}
  (-1)^{k - \lfloor k / p \rfloor}
  \left(1 - \sum_{\substack{1 \le j \le k \\ p \nmid j}} \frac{p^{2t} m^2}{j^2}\right)
  \pmod{p^{4t}}.$$ -/
theorem choose_sub_one_mul_choose_add_modEq {p t m : ℕ} [hp : Fact p.Prime] (ht : 1 ≤ t)
    (hm : 1 ≤ m) (k : ℕ) :
    Rat.QModEq (p ^ (4 * t))
      ((((p ^ t * m - 1).choose k : ℕ) : ℚ) * (((p ^ t * m + k).choose k : ℕ) : ℚ))
      (((((p ^ (t - 1) * m - 1).choose (k / p) : ℕ) : ℚ) *
          (((p ^ (t - 1) * m + k / p).choose (k / p) : ℕ) : ℚ)) *
        (-1 : ℚ) ^ (k - k / p) *
        (1 - ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j),
          ((p : ℚ) ^ (2 * t) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2))) := by
  set N := p ^ t * m
  set N' := p ^ (t - 1) * m
  have hNN' : N = N' * p := by
    dsimp only [N, N']
    rw [show p ^ t = p ^ (t - 1) * p by rw [← pow_succ, Nat.sub_add_cancel ht]]
    ring
  have hPosN' : 1 ≤ N' := Nat.mul_pos (Nat.one_le_pow _ p hp.out.pos) hm
  have hPosN : 1 ≤ N := by rw [hNN']; exact Nat.mul_pos hPosN' hp.out.pos
  rcases lt_or_ge k N with hkLt | hkGe
  · have hkDivLt : k / p < N' := (Nat.div_lt_iff_lt_mul hp.out.pos).mpr (hNN' ▸ hkLt)
    have hDvdProd : ∏ j ∈ (Finset.Icc 1 k).filter (fun j ↦ p ∣ j),
        (1 - (N : ℚ) ^ 2 / (j : ℚ) ^ 2) =
        ∏ l ∈ Finset.Icc 1 (k / p), (1 - (N' : ℚ) ^ 2 / (l : ℚ) ^ 2) := by
      refine (Finset.prod_nbij' (fun l ↦ p * l) (fun j ↦ j / p) ?_ ?_ ?_ ?_ ?_).symm
      · intro l hl
        rw [Finset.mem_Icc] at hl
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hMulLe : p * l ≤ k := by
          rw [Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le hp.out.pos).mp hl.2
        exact ⟨⟨Nat.mul_pos hp.out.pos hl.1, hMulLe⟩, dvd_mul_right p l⟩
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        rw [Finset.mem_Icc]
        obtain ⟨q, rfl⟩ := hj.2
        have hq1 : 1 ≤ q := by
          rcases eq_or_ne q 0 with rfl | hq0
          · simp at hj
          · omega
        rw [Nat.mul_div_cancel_left q hp.out.pos]
        exact ⟨hq1, (Nat.le_div_iff_mul_le hp.out.pos).mpr (by linarith [hj.1.2])⟩
      · intro l _; exact Nat.mul_div_cancel_left l hp.out.pos
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact Nat.mul_div_cancel' hj.2
      · intro l hl
        rw [Finset.mem_Icc] at hl
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        have hl0 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hNN', Nat.cast_mul (N') p, Nat.cast_mul p l]
        field_simp [hp0, hl0]
    have hExact : (((N - 1).choose k : ℕ) : ℚ) * (((N + k).choose k : ℕ) : ℚ) =
        ((((N' - 1).choose (k / p) : ℕ) : ℚ) * (((N' + k / p).choose (k / p) : ℕ) : ℚ)) *
          (-1 : ℚ) ^ (k - k / p) *
          ∏ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j),
            (1 - (p : ℚ) ^ (2 * t) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2) := by
      rw [choose_sub_one_mul_choose_add_eq_prod hkLt,
        choose_sub_one_mul_choose_add_eq_prod hkDivLt,
        ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 k) (fun j ↦ p ∣ j), hDvdProd]
      have hkSplit : k = k / p + (k - k / p) := (Nat.add_sub_cancel' (Nat.div_le_self k p)).symm
      have hSign : (-1 : ℚ) ^ k = (-1 : ℚ) ^ (k / p) * (-1 : ℚ) ^ (k - k / p) := by
        conv_lhs => rw [hkSplit, pow_add]
      have hNSq : (N : ℚ) ^ 2 = (p : ℚ) ^ (2 * t) * (m : ℚ) ^ 2 := by
        dsimp only [N]
        rw [Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul, Nat.mul_comm t 2]
      rw [hSign]
      have hCoprimeProd : ∏ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j),
          (1 - (N : ℚ) ^ 2 / (j : ℚ) ^ 2) =
          ∏ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j),
            (1 - (p : ℚ) ^ (2 * t) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2) := by
        refine Finset.prod_congr rfl fun _ _ ↦ by rw [hNSq]
      rw [hCoprimeProd]
      ring
    rw [hExact]
    set S := (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j)
    have hRewriteProd : ∏ j ∈ S, (1 - (p : ℚ) ^ (2 * t) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2) =
        ∏ j ∈ S, (1 + ((p ^ (2 * t) : ℕ) : ℚ) * (-(m : ℚ) ^ 2 * (((j : ℚ) ^ 2)⁻¹))) := by
      refine Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
    rw [hRewriteProd]
    have haInt : ∀ j ∈ S,
        Rat.IsModIntegral (p ^ (2 * t)) (-(m : ℚ) ^ 2 * (((j : ℚ) ^ 2)⁻¹)) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      exact ((Rat.isModIntegral_natCast (p ^ (2 * t)) m).pow 2).neg.mul
        (isModIntegral_natCast_pow_inv (by omega)
          (coprime_prime_pow_of_not_dvd hp.out hj.2 (2 * t)))
    have hProdMod := Rat.qModEq_prod_one_add_mul_prime_sq S _ haInt
    have hPowEq : (p ^ (2 * t)) ^ 2 = p ^ (4 * t) := by
      rw [← pow_mul, show 2 * t * 2 = 4 * t by omega]
    rw [hPowEq] at hProdMod
    have hPreInt : Rat.IsModIntegral (p ^ (4 * t))
        (((((N' - 1).choose (k / p) : ℕ) : ℚ) * (((N' + k / p).choose (k / p) : ℕ) : ℚ)) *
          (-1 : ℚ) ^ (k - k / p)) :=
      ((Rat.isModIntegral_natCast _ _).mul (Rat.isModIntegral_natCast _ _)).mul
        ((Rat.isModIntegral_one _).neg.pow _)
    have hMul := hProdMod.mul_left hPreInt
    have hSumEq : ((p ^ (2 * t) : ℕ) : ℚ) * (∑ j ∈ S, (-(m : ℚ) ^ 2 * (((j : ℚ) ^ 2)⁻¹))) =
        -∑ j ∈ S, ((p : ℚ) ^ (2 * t) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    exact hMul.congr rfl (by rw [hSumEq]; ring)
  · have hDivGe : N' ≤ k / p := (Nat.le_div_iff_mul_le hp.out.pos).mpr (hNN' ▸ hkGe)
    rw [Nat.choose_eq_zero_of_lt (show N - 1 < k by omega),
      Nat.choose_eq_zero_of_lt (show N' - 1 < k / p by omega)]
    simp [Rat.qModEq_iff]

/-- **Squared prime-power binomial product congruence**: for any prime $p$, $t \ge 1$, $m \ge 1$,
and any $k \in \mathbb{N}$,
$$\binom{p^t m - 1}{k}^2 \binom{p^t m + k}{k}^2 \equiv
  \binom{p^{t-1} m - 1}{\lfloor k / p \rfloor}^2
  \binom{p^{t-1} m + \lfloor k / p \rfloor}{\lfloor k / p \rfloor}^2
  \left(1 - 2 \sum_{\substack{1 \le j \le k \\ p \nmid j}} \frac{p^{2t} m^2}{j^2}\right)
  \pmod{p^{4t}}.$$ -/
theorem choose_sub_one_mul_choose_add_sq_modEq {p t m : ℕ} [hp : Fact p.Prime] (ht : 1 ≤ t)
    (hm : 1 ≤ m) (k : ℕ) :
    Rat.QModEq (p ^ (4 * t))
      (((((p ^ t * m - 1).choose k : ℕ) : ℚ) ^ 2) * ((((p ^ t * m + k).choose k : ℕ) : ℚ) ^ 2))
      ((((((p ^ (t - 1) * m - 1).choose (k / p) : ℕ) : ℚ) ^ 2) *
          ((((p ^ (t - 1) * m + k / p).choose (k / p) : ℕ) : ℚ) ^ 2)) *
        (1 - 2 * ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j),
          ((p : ℚ) ^ (2 * t) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2))) := by
  have hBase := choose_sub_one_mul_choose_add_modEq (p := p) ht hm k
  have hLInt : Rat.IsModIntegral (p ^ (4 * t))
      ((((p ^ t * m - 1).choose k : ℕ) : ℚ) * (((p ^ t * m + k).choose k : ℕ) : ℚ)) :=
    (Rat.isModIntegral_natCast _ _).mul (Rat.isModIntegral_natCast _ _)
  have hSq := hBase.pow hLInt 2
  refine (hSq.congr (by ring) rfl).trans ?_
  set C : ℚ := (((p ^ (t - 1) * m - 1).choose (k / p) : ℕ) : ℚ) *
    (((p ^ (t - 1) * m + k / p).choose (k / p) : ℕ) : ℚ)
  set S := (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j)
  set T : ℚ := ∑ j ∈ S, ((m : ℚ) ^ 2 * (((j : ℚ) ^ 2)⁻¹))
  have hSumPull : ∑ j ∈ S, ((p : ℚ) ^ (2 * t) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2) =
      (p : ℚ) ^ (2 * t) * T := by
    dsimp only [T]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hSignSq : ((-1 : ℚ) ^ (k - k / p)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hCInt : Rat.IsModIntegral p C :=
    (Rat.isModIntegral_natCast p _).mul (Rat.isModIntegral_natCast p _)
  have hTInt : Rat.IsModIntegral p T := by
    refine Rat.isModIntegral_sum S _ fun j hj ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    exact ((Rat.isModIntegral_natCast p m).pow 2).mul
      (isModIntegral_natCast_pow_inv (M := p) (by omega)
        (by simpa using (hp.out.coprime_iff_not_dvd.mpr hj.2).symm))
  have hRem0 : Rat.QModEq (p ^ (4 * t)) ((p : ℚ) ^ (4 * t) * (C ^ 2 * T ^ 2)) 0 :=
    Rat.qModEq_mul_prime_pow_zero ((hCInt.pow 2).mul (hTInt.pow 2)) (le_refl (4 * t))
  have hPow4t : ((p : ℚ) ^ (2 * t)) ^ 2 = (p : ℚ) ^ (4 * t) := by
    rw [← pow_mul, show 2 * t * 2 = 4 * t by omega]
  have hTarget : Rat.QModEq (p ^ (4 * t))
      (C ^ 2 * (1 - 2 * ((p : ℚ) ^ (2 * t) * T)) + (p : ℚ) ^ (4 * t) * (C ^ 2 * T ^ 2))
      (C ^ 2 * (1 - 2 * ((p : ℚ) ^ (2 * t) * T))) :=
    ((Rat.QModEq.refl (p ^ (4 * t)) (C ^ 2 * (1 - 2 * ((p : ℚ) ^ (2 * t) * T)))).add hRem0).congr
      rfl (by ring)
  rw [hSumPull]
  refine hTarget.congr ?_ (by dsimp only [C]; ring)
  symm
  calc (C * (-1 : ℚ) ^ (k - k / p) * (1 - (p : ℚ) ^ (2 * t) * T)) ^ 2
      = C ^ 2 * ((-1 : ℚ) ^ (k - k / p)) ^ 2 *
          (1 - 2 * ((p : ℚ) ^ (2 * t) * T) + ((p : ℚ) ^ (2 * t)) ^ 2 * T ^ 2) := by ring
    _ = C ^ 2 * (1 - 2 * ((p : ℚ) ^ (2 * t) * T)) + (p : ℚ) ^ (4 * t) * (C ^ 2 * T ^ 2) := by
          rw [hSignSq, hPow4t]; ring

/-- Half-block partial quadratic harmonic congruence modulo $p^s$: for any prime $p \ge 5$,
$s \ge 1$, and $l \in \mathbb{N}$,
$$\sum_{\substack{1 \le j \le l p^s + (p^s - 1)/2 \\ p \nmid j}} \frac{1}{j^2}
  \equiv 0 \pmod{p^s}.$$ -/
theorem sum_Icc_mul_pow_add_half_coprime_sq_inv_modEq_zero {p s : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) (hs : 1 ≤ s) (l : ℕ) :
    Rat.QModEq (p ^ s)
      (∑ j ∈ (Finset.Icc 1 (l * p ^ s + (p ^ s - 1) / 2)).filter (fun j ↦ ¬ p ∣ j),
        (((j : ℚ) ^ 2)⁻¹))
      0 := by
  set M := p ^ s
  set H := (M - 1) / 2
  rw [sum_Icc_mul_prime_pow_add_filter_not_dvd hs l H (fun j ↦ (((j : ℚ) ^ 2)⁻¹))]
  have hFirst0 : Rat.QModEq M
      (∑ j ∈ (Finset.Icc 1 (l * M - 1)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹)) 0 := by
    refine (sum_Icc_mul_prime_pow_pred_coprime_sq_inv_modEq hs l).trans ?_
    exact ((sum_Icc_coprime_sq_inv_modEq_zero (r := s) hp5).mul_left
      (Rat.isModIntegral_natCast M l)).congr rfl (mul_zero _)
  have hSecond0 : Rat.QModEq M
      (∑ j ∈ (Finset.Icc 1 H).filter (fun j ↦ ¬ p ∣ j), ((((l * M + j : ℕ) : ℚ) ^ 2)⁻¹)) 0 :=
    (sum_Icc_shift_coprime_sq_inv_modEq hp.out hs l H).trans
      (sum_Icc_half_coprime_sq_inv_modEq_zero hp5)
  exact (hFirst0.add hSecond0).congr rfl (by ring)

/-- Full-block partial quadratic harmonic congruence modulo $p^s$: for any prime $p \ge 5$,
$s \ge 1$, and $l \in \mathbb{N}$,
$$\sum_{\substack{1 \le j \le l p^s + p^s - 1 \\ p \nmid j}} \frac{1}{j^2}
  \equiv 0 \pmod{p^s}.$$ -/
theorem sum_Icc_mul_pow_add_pred_coprime_sq_inv_modEq_zero {p s : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) (hs : 1 ≤ s) (l : ℕ) :
    Rat.QModEq (p ^ s)
      (∑ j ∈ (Finset.Icc 1 (l * p ^ s + p ^ s - 1)).filter (fun j ↦ ¬ p ∣ j),
        (((j : ℚ) ^ 2)⁻¹))
      0 := by
  have hIdx : l * p ^ s + p ^ s - 1 = (l + 1) * p ^ s - 1 := by
    rw [Nat.add_mul, one_mul]
  rw [hIdx]
  refine (sum_Icc_mul_prime_pow_pred_coprime_sq_inv_modEq hs (l + 1)).trans ?_
  exact ((sum_Icc_coprime_sq_inv_modEq_zero (r := s) hp5).mul_left
    (Rat.isModIntegral_natCast (p ^ s) (l + 1))).congr rfl (mul_zero _)

end Papers.arxiv_2103_05830
