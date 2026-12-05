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

public import Papers.arxiv_2103_05830.AuxiliaryLemmas

import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2 Indicator Notation, Beukers's Congruence, and Power-Sum Congruences

This module formalizes the Iverson bracket, Kronecker delta, Lemma 2.1, and Lemma 2.3 from
Section 2 of Yong Zhang, *Three supercongruences for Apéry numbers or Franel numbers*
(`arXiv:2103.05830`):

1. **Iverson bracket and Kronecker delta**
   (`Papers.«arxiv-2103.05830».iverson`, `Papers.«arxiv-2103.05830».kroneckerDelta`):
   indicator notation $[A]$ and $\delta_{m,n} = [m = n]$.
2. **Beukers's truncated binomial congruence**
   (`Papers.«arxiv-2103.05830».beukers_choose_sub_one_modEq`, Lemma 2.1 / `\label{l1}`):
   $$\binom{p^r n - 1}{k} \equiv \binom{p^{r-1} n - 1}{\lfloor k / p \rfloor}
     (-1)^{k - \lfloor k / p \rfloor}
     \left(1 - n p^r \sum_{\substack{1 \le j \le k \\ p \nmid j}} \frac{1}{j}\right)
     \pmod{p^{2r}}.$$
3. **Osburn--Sahu--Straub prime-power power-sum congruences**
   (`Papers.«arxiv-2103.05830».osburn_sahu_straub_sum_zpow_modEq_zero` and
   `Papers.«arxiv-2103.05830».osburn_sahu_straub_sum_half_inv_pow_modEq_zero`,
   Lemma 2.3 / `\label{l3}`):
   $\sum_{1 \le k \le p^r - 1,\, p \nmid k} k^n \equiv 0 \pmod{p^r}$ for $(p - 1) \nmid n$, and
   $\sum_{1 \le k \le (p^r - 1)/2,\, p \nmid k} k^{-n} \equiv 0 \pmod{p^r}$ for even $n$ with
   $(p - 1) \nmid n$ and primes $p \ge 5$.

## Main declarations

- `Papers.«arxiv-2103.05830».iverson`, `Papers.«arxiv-2103.05830».kroneckerDelta`
- `Papers.«arxiv-2103.05830».beukers_choose_sub_one_modEq`
- `Papers.«arxiv-2103.05830».osburn_sahu_straub_sum_zpow_modEq_zero`,
  `Papers.«arxiv-2103.05830».osburn_sahu_straub_sum_half_inv_pow_modEq_zero`

## Source correspondence

- `main.tex` (`arXiv:2103.05830`), Section 2 (lines 150--153):
  `Papers.«arxiv-2103.05830».iverson`, `Papers.«arxiv-2103.05830».kroneckerDelta`.
- `main.tex` (`arXiv:2103.05830`), Lemma 2.1 (`\label{l1}`,
  `\label{fangc15}`, lines 154--160): `Papers.«arxiv-2103.05830».beukers_choose_sub_one_modEq`.
- `main.tex` (`arXiv:2103.05830`), Lemma 2.3 (`\label{l3}`,
  `\label{fangc24}`, `\label{fangc25}`, lines 171--179):
  `Papers.«arxiv-2103.05830».osburn_sahu_straub_sum_zpow_modEq_zero`,
  `Papers.«arxiv-2103.05830».osburn_sahu_straub_sum_half_inv_pow_modEq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2103_05830

open NumberTheory

/-! ### 1. Iverson Bracket and Kronecker Delta -/

/-- The Iverson bracket $[P] \in \{0, 1\}$, equal to $1$ if $P$ holds and $0$ otherwise. -/
def iverson (P : Prop) [Decidable P] : ℕ :=
  if P then 1 else 0

/-- Definitional unfolding of `Papers.«arxiv-2103.05830».iverson`. -/
theorem iverson_def (P : Prop) [Decidable P] : iverson P = if P then 1 else 0 :=
  rfl

@[simp, grind =]
theorem iverson_true {P : Prop} [Decidable P] (h : P) : iverson P = 1 := by
  simp [iverson_def, h]

@[simp, grind =]
theorem iverson_false {P : Prop} [Decidable P] (h : ¬ P) : iverson P = 0 := by
  simp [iverson_def, h]

/-- The Kronecker delta $\delta_{m, n} \in \{0, 1\}$, equal to $1$ when $m = n$ and $0$
otherwise. -/
def kroneckerDelta (m n : ℕ) : ℕ :=
  if m = n then 1 else 0

/-- Definitional unfolding of `Papers.«arxiv-2103.05830».kroneckerDelta`. -/
theorem kroneckerDelta_def (m n : ℕ) : kroneckerDelta m n = if m = n then 1 else 0 :=
  rfl

@[simp, grind =]
theorem kroneckerDelta_self (n : ℕ) : kroneckerDelta n n = 1 := by
  simp [kroneckerDelta_def]

@[simp, grind =]
theorem kroneckerDelta_of_ne {m n : ℕ} (h : m ≠ n) : kroneckerDelta m n = 0 := by
  simp [kroneckerDelta_def, h]

/-- Coincidence $\delta_{m, n} = [m = n]$ between the Kronecker delta and the Iverson bracket. -/
theorem kroneckerDelta_eq_iverson (m n : ℕ) : kroneckerDelta m n = iverson (m = n) :=
  rfl

/-! ### 2. Private Arithmetic and `ZMod` Helpers -/

private lemma coprime_pow_of_not_dvd {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : ¬ p ∣ k) (m : ℕ) :
    k.Coprime (p ^ m) :=
  (hp.coprime_iff_not_dvd.mpr hk).symm.pow_right m

private lemma isModIntegral_pow_inv {M k e : ℕ} (hk0 : k ≠ 0) (hkC : k.Coprime M) :
    Rat.IsModIntegral M (((k : ℚ) ^ e)⁻¹) := by
  rw [show (((k : ℚ) ^ e)⁻¹) = (1 : ℚ) / (((k ^ e : ℕ) : ℚ)) by push_cast; ring]
  exact (Rat.isModIntegral_one M).div_natCast (pow_ne_zero e hk0) (hkC.pow_left e)

private lemma zmodOf_pow_inv {M k e : ℕ} (hk0 : k ≠ 0) (hkC : k.Coprime M) :
    Rat.zmodOf M (((k : ℚ) ^ e)⁻¹) = (((k : ZMod M) ^ e)⁻¹) := by
  rw [show (((k : ℚ) ^ e)⁻¹) = (((k ^ e : ℕ) : ℚ))⁻¹ by push_cast; rfl,
    Rat.zmodOf_natCast_inv (pow_ne_zero e hk0) (hkC.pow_left e), Nat.cast_pow]

private lemma not_dvd_sub_of_dvd' {p M k : ℕ} (hM : p ∣ M) (hkM : k ≤ M) (hk : ¬ p ∣ k) :
    ¬ p ∣ (M - k) := fun hd ↦
  hk ((Nat.dvd_add_right hd).mp (by rwa [Nat.sub_add_cancel hkM]))

private lemma coe_units_inv_zmod {M : ℕ} (v : (ZMod M)ˣ) :
    ((v⁻¹ : (ZMod M)ˣ) : ZMod M) = ((v : ZMod M))⁻¹ := by
  apply (Units.isUnit v).mul_left_cancel
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, ZMod.mul_inv_of_unit _ (Units.isUnit v)]

/-! ### 3. Lemma 2.1: Beukers's Truncated Binomial Congruence -/

/-- **Beukers's binomial congruence** (Lemma 2.1): for any prime $p$, positive integers
$r, n \ge 1$, and $k \in \mathbb{N}$,
$$\binom{p^r n - 1}{k} \equiv
  \binom{p^{r-1} n - 1}{\lfloor k / p \rfloor} (-1)^{k - \lfloor k / p \rfloor}
  \left(1 - n p^r \sum_{\substack{1 \le j \le k \\ p \nmid j}} \frac{1}{j}\right)
  \pmod{p^{2r}}.$$ -/
theorem beukers_choose_sub_one_modEq {p r n k : ℕ} [hp : Fact p.Prime]
    (hr : 1 ≤ r) (hn : 1 ≤ n) :
    Rat.QModEq (p ^ (2 * r))
      (((p ^ r * n - 1).choose k : ℕ) : ℚ)
      ((((p ^ (r - 1) * n - 1).choose (k / p) : ℕ) : ℚ) *
        (-1 : ℚ) ^ (k - k / p) *
        (1 - (n : ℚ) * (p : ℚ) ^ r *
          ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j), ((j : ℚ)⁻¹))) := by
  set N := p ^ r * n
  set N' := p ^ (r - 1) * n
  have hNN' : N = p * N' := by
    dsimp only [N, N']
    rw [show p ^ r = p * p ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel hr]]
    ring
  have hPosN' : 1 ≤ N' := Nat.mul_pos (Nat.one_le_pow _ p hp.out.pos) hn
  have hPosN : 1 ≤ N := by rw [hNN']; exact Nat.mul_pos hp.out.pos hPosN'
  rcases lt_or_ge k N with hkLt | hkGe
  · have hkDivLt : k / p < N' := by
      have hkLt' : k < N' * p := by rw [hNN', Nat.mul_comm] at hkLt; exact hkLt
      exact (Nat.div_lt_iff_lt_mul hp.out.pos).mpr hkLt'
    have hDvdProd : ∏ j ∈ (Finset.Icc 1 k).filter (fun j ↦ p ∣ j),
        (1 - (N : ℚ) * ((j : ℚ)⁻¹)) =
        ∏ l ∈ Finset.Icc 1 (k / p), (1 - (N' : ℚ) * ((l : ℚ)⁻¹)) := by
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
        rw [hNN', Nat.cast_mul p N', Nat.cast_mul p l]
        field_simp [hp0, hl0]
    have hChooseProd : ∀ (M m : ℕ), m < M →
        (((M - 1).choose m : ℕ) : ℚ) =
          (-1 : ℚ) ^ m * ∏ j ∈ Finset.Icc 1 m, (1 - (M : ℚ) * ((j : ℚ)⁻¹)) := by
      intro M m hmM
      rw [choose_sub_one_eq_neg_one_pow_mul_prod hmM]
      congr 1
      refine Finset.prod_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro _ _; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; omega
      · intro _ _; rfl
    have hExact : (((N - 1).choose k : ℕ) : ℚ) =
        (((N' - 1).choose (k / p) : ℕ) : ℚ) * (-1 : ℚ) ^ (k - k / p) *
          ∏ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j),
            (1 + ((p ^ r : ℕ) : ℚ) * (-(n : ℚ) * ((j : ℚ)⁻¹))) := by
      rw [hChooseProd N k hkLt, hChooseProd N' (k / p) hkDivLt,
        ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 k) (fun j ↦ p ∣ j), hDvdProd]
      have hkSplit : k = k / p + (k - k / p) := (Nat.add_sub_cancel' (Nat.div_le_self k p)).symm
      have hSign : (-1 : ℚ) ^ k = (-1 : ℚ) ^ (k / p) * (-1 : ℚ) ^ (k - k / p) := by
        conv_lhs => rw [hkSplit, pow_add]
      have hCopProd : ∏ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j),
          (1 - (N : ℚ) * ((j : ℚ)⁻¹)) =
          ∏ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j),
            (1 + ((p ^ r : ℕ) : ℚ) * (-(n : ℚ) * ((j : ℚ)⁻¹))) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [N]
        push_cast
        ring
      rw [hSign, hCopProd]
      ring
    rw [hExact]
    set S := (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j)
    have haInt : ∀ j ∈ S, Rat.IsModIntegral (p ^ r) (-(n : ℚ) * ((j : ℚ)⁻¹)) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hInv := isModIntegral_pow_inv (M := p ^ r) (e := 1) (by omega)
        (coprime_pow_of_not_dvd hp.out hj.2 r)
      simp only [pow_one] at hInv
      exact (Rat.isModIntegral_natCast (p ^ r) n).neg.mul hInv
    have hProdMod := Rat.qModEq_prod_one_add_mul_prime_sq S _ haInt
    have hPow2r : (p ^ r) ^ 2 = p ^ (2 * r) := by
      rw [← pow_mul, Nat.mul_comm r 2]
    rw [hPow2r] at hProdMod
    have hPreInt : Rat.IsModIntegral (p ^ (2 * r))
        ((((N' - 1).choose (k / p) : ℕ) : ℚ) * (-1 : ℚ) ^ (k - k / p)) :=
      (Rat.isModIntegral_natCast _ _).mul ((Rat.isModIntegral_one _).neg.pow _)
    have hMul := hProdMod.mul_left hPreInt
    have hSumEq : ((p ^ r : ℕ) : ℚ) * (∑ j ∈ S, (-(n : ℚ) * ((j : ℚ)⁻¹))) =
        -((n : ℚ) * (p : ℚ) ^ r * ∑ j ∈ S, ((j : ℚ)⁻¹)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    exact hMul.congr rfl (by rw [hSumEq]; ring)
  · have hDivGe : N' ≤ k / p := by
      have hkGe' : N' * p ≤ k := by rw [hNN', Nat.mul_comm] at hkGe; exact hkGe
      exact (Nat.le_div_iff_mul_le hp.out.pos).mpr hkGe'
    rw [Nat.choose_eq_zero_of_lt (show N - 1 < k by omega),
      Nat.choose_eq_zero_of_lt (show N' - 1 < k / p by omega)]
    simp [Rat.qModEq_iff]

/-! ### 4. Lemma 2.3: Osburn--Sahu--Straub Power-Sum Congruences -/

/-- **Osburn--Sahu--Straub prime-power power-sum congruence** (Lemma 2.3, equation `(2.3)`):
for any prime $p$, any integer $n \in \mathbb{Z}$ with $(p - 1) \nmid n$, and any
$r \in \mathbb{N}$,
$$\sum_{\substack{1 \le k \le p^r - 1 \\ p \nmid k}} k^n \equiv 0 \pmod{p^r}.$$ -/
theorem osburn_sahu_straub_sum_zpow_modEq_zero {p : ℕ} [hp : Fact p.Prime] {n : ℤ}
    (hn : ¬ ((p - 1 : ℤ) ∣ n)) (r : ℕ) :
    Rat.QModEq (p ^ r)
      (∑ k ∈ (Finset.Icc 1 (p ^ r - 1)).filter (fun k ↦ ¬ p ∣ k), ((k : ℚ) ^ n)) 0 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [Rat.qModEq_iff]
  · set M := p ^ r
    set S := (Finset.Icc 1 (M - 1)).filter (fun k ↦ ¬ p ∣ k)
    have hInt : Rat.IsModIntegral M (∑ k ∈ S, ((k : ℚ) ^ n)) := by
      refine Rat.isModIntegral_sum _ _ fun k hk ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hCop := coprime_pow_of_not_dvd hp.out hk.2 r
      cases n with
      | ofNat m =>
        exact (Rat.isModIntegral_natCast M k).pow m
      | negSucc m =>
        rw [zpow_negSucc]
        exact isModIntegral_pow_inv (M := M) (e := m + 1) (by omega) hCop
    rw [Rat.qModEq_iff_zmodOf_eq hInt (Rat.isModIntegral_zero M),
      show (0 : ℚ) = ((0 : ℕ) : ℚ) by rfl, Rat.zmodOf_natCast, Nat.cast_zero, Rat.zmodOf_sum]
    · have hTerm : ∀ k ∈ S, Rat.zmodOf M ((k : ℚ) ^ n) =
          (((if h : ¬ (p ∣ k) then
              ZMod.unitOfCoprime k (coprime_pow_of_not_dvd hp.out h r)
            else 1) ^ n : (ZMod M)ˣ) : ZMod M) := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        simp only [hk.2, not_false_eq_true, ↓reduceDIte]
        have hCop := coprime_pow_of_not_dvd hp.out hk.2 r
        cases n with
        | ofNat m =>
          rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
            ZMod.coe_unitOfCoprime,
            show ((k : ℚ) ^ m) = ((k ^ m : ℕ) : ℚ) by push_cast; rfl,
            Rat.zmodOf_natCast, Nat.cast_pow]
        | negSucc m =>
          rw [zpow_negSucc, zpow_negSucc, coe_units_inv_zmod, Units.val_pow_eq_pow_val,
            ZMod.coe_unitOfCoprime]
          exact zmodOf_pow_inv (by omega) hCop
      rw [Finset.sum_congr rfl hTerm]
      have : NeZero M := ⟨pow_ne_zero r hp.out.ne_zero⟩
      have hBij : ∑ k ∈ S,
            (((if h : ¬ (p ∣ k) then
                ZMod.unitOfCoprime k (coprime_pow_of_not_dvd hp.out h r)
              else 1) ^ n : (ZMod M)ˣ) : ZMod M) =
          ∑ u : (ZMod M)ˣ, ((u ^ n : (ZMod M)ˣ) : ZMod M) := by
        refine Finset.sum_nbij'
          (fun k ↦ if h : ¬ (p ∣ k) then
            ZMod.unitOfCoprime k (coprime_pow_of_not_dvd hp.out h r)
          else 1)
          (fun u ↦ (u : ZMod M).val) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro u _
          rw [Finset.mem_filter, Finset.mem_Icc]
          have hCopVal : (u : ZMod M).val.Coprime M := by
            rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
            exact Units.isUnit u
          have hNotP : ¬ p ∣ (u : ZMod M).val := fun hd ↦ by
            have hDvd : p ∣ Nat.gcd (u : ZMod M).val M :=
              Nat.dvd_gcd hd (dvd_pow_self p hr0)
            rw [hCopVal] at hDvd
            exact hp.out.not_dvd_one hDvd
          have hValNe0 : (u : ZMod M).val ≠ 0 := fun h0 ↦ hNotP (h0 ▸ dvd_zero p)
          exact ⟨⟨by omega, by have := ZMod.val_lt (u : ZMod M); omega⟩, hNotP⟩
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_Icc] at hk
          simp only [hk.2, not_false_eq_true, ↓reduceDIte, ZMod.coe_unitOfCoprime]
          exact ZMod.val_natCast_of_lt (by omega)
        · intro u _
          have hCopVal : (u : ZMod M).val.Coprime M := by
            rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
            exact Units.isUnit u
          have hNotP : ¬ p ∣ (u : ZMod M).val := fun hd ↦ by
            have hDvd : p ∣ Nat.gcd (u : ZMod M).val M :=
              Nat.dvd_gcd hd (dvd_pow_self p hr0)
            rw [hCopVal] at hDvd
            exact hp.out.not_dvd_one hDvd
          simp only [hNotP, not_false_eq_true, ↓reduceDIte]
          ext
          rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
        · intro k hk
          rw [Finset.mem_filter] at hk
      rw [hBij]
      obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hg0Ord : (orderOf g0 : ℤ) = (p - 1 : ℤ) := by
        have hCard : orderOf g0 = p - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg0, Nat.card_eq_fintype_card,
            ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
        have hp1 : 1 ≤ p := hp.out.one_lt.le
        omega
      have hg0Cop : (g0 : ZMod p).val.Coprime M := by
        have hNotP : ¬ p ∣ (g0 : ZMod p).val := fun hd ↦ by
          have hZero : ((g0 : ZMod p).val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
          rw [ZMod.natCast_zmod_val] at hZero
          exact Units.ne_zero g0 hZero
        exact coprime_pow_of_not_dvd hp.out hNotP r
      set u : (ZMod M)ˣ := ZMod.unitOfCoprime (g0 : ZMod p).val hg0Cop
      set Z : ZMod M := ∑ x : (ZMod M)ˣ, ((x ^ n : (ZMod M)ˣ) : ZMod M)
      have hShift : ((u ^ n : (ZMod M)ˣ) : ZMod M) * Z = Z := by
        dsimp only [Z]
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun x ↦ u * x) (fun x ↦ u⁻¹ * x)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ ↦ inv_mul_cancel_left u _) (fun _ _ ↦ mul_inv_cancel_left u _) ?_
        intro x _
        rw [mul_zpow, Units.val_mul]
      have huDiffUnit : IsUnit (((u ^ n : (ZMod M)ˣ) : ZMod M) - 1) := by
        rw [← ZMod.natCast_zmod_val (((u ^ n : (ZMod M)ˣ) : ZMod M) - 1),
          ZMod.isUnit_iff_coprime]
        have hRed : ZMod.castHom (dvd_pow_self p hr0) (ZMod p)
            (((u ^ n : (ZMod M)ˣ) : ZMod M) - 1) =
            ((g0 ^ n : (ZMod p)ˣ) : ZMod p) - 1 := by
          have huCast :
              ZMod.castHom (dvd_pow_self p hr0) (ZMod p) (u : ZMod M) = (g0 : ZMod p) := by
            dsimp only [u]
            rw [ZMod.coe_unitOfCoprime, map_natCast, ZMod.natCast_zmod_val]
          have hUnitMap : Units.map (ZMod.castHom (dvd_pow_self p hr0) (ZMod p)).toMonoidHom u =
              g0 := by
            ext; exact huCast
          rw [map_sub, map_one]
          congr 1
          exact (Units.coe_map (ZMod.castHom (dvd_pow_self p hr0) (ZMod p)).toMonoidHom
            (u ^ n)).symm.trans (by rw [map_zpow, hUnitMap])
        have hNe1 : g0 ^ n ≠ 1 := by
          rw [← hg0Ord, orderOf_dvd_iff_zpow_eq_one] at hn
          exact hn
        have hNotP : ¬ p ∣ (((u ^ n : (ZMod M)ˣ) : ZMod M) - 1).val := by
          intro hd
          have hZeroM : ((((u ^ n : (ZMod M)ˣ) : ZMod M) - 1).val : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ p).mpr hd
          have hCastEq : ((((u ^ n : (ZMod M)ˣ) : ZMod M) - 1).val : ZMod p) =
              ZMod.castHom (dvd_pow_self p hr0) (ZMod p) (((u ^ n : (ZMod M)ˣ) : ZMod M) - 1) := by
            have := congrArg (ZMod.castHom (dvd_pow_self p hr0) (ZMod p))
              (ZMod.natCast_zmod_val (((u ^ n : (ZMod M)ˣ) : ZMod M) - 1))
            rw [map_natCast] at this
            exact this
          rw [hCastEq, hRed, sub_eq_zero] at hZeroM
          exact hNe1 (Units.ext hZeroM)
        exact coprime_pow_of_not_dvd hp.out hNotP r
      have hMulZero : (((u ^ n : (ZMod M)ˣ) : ZMod M) - 1) * Z = 0 := by
        linear_combination hShift
      exact huDiffUnit.mul_left_cancel (by rw [hMulZero, mul_zero])
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hCop := coprime_pow_of_not_dvd hp.out hk.2 r
      cases n with
      | ofNat m =>
        exact (Rat.isModIntegral_natCast M k).pow m
      | negSucc m =>
        rw [zpow_negSucc]
        exact isModIntegral_pow_inv (M := M) (e := m + 1) (by omega) hCop

/-- **Osburn--Sahu--Straub half-interval inverse power-sum congruence** (Lemma 2.3,
equation `(2.4)`): for any prime $p \ge 5$, any even integer $n \in \mathbb{Z}$ with
$(p - 1) \nmid n$, and any $r \in \mathbb{N}$,
$$\sum_{\substack{1 \le k \le (p^r - 1)/2 \\ p \nmid k}} \frac{1}{k^n} \equiv 0 \pmod{p^r}.$$ -/
theorem osburn_sahu_straub_sum_half_inv_pow_modEq_zero {p : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) {n : ℤ} (hnEven : Even n) (hn : ¬ ((p - 1 : ℤ) ∣ n)) (r : ℕ) :
    Rat.QModEq (p ^ r)
      (∑ k ∈ (Finset.Icc 1 ((p ^ r - 1) / 2)).filter (fun k ↦ ¬ p ∣ k), (((k : ℚ) ^ n)⁻¹)) 0 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [Rat.qModEq_iff]
  · set M := p ^ r
    set H := (M - 1) / 2
    have hOdd : M % 2 = 1 := by
      have hO : Odd M := (hp.out.odd_of_ne_two (by omega)).pow
      exact Nat.odd_iff.mp hO
    have hMp : p ∣ M := dvd_pow_self p hr0
    have hNegDiv : ¬ ((p - 1 : ℤ) ∣ -n) := fun hd ↦ hn (dvd_neg.mp hd)
    have hFull := osburn_sahu_straub_sum_zpow_modEq_zero (p := p) (n := -n) hNegDiv r
    have hSplit :
        (Finset.Icc 1 (M - 1)).filter (fun k ↦ ¬ p ∣ k) =
          (Finset.Icc 1 H).filter (fun k ↦ ¬ p ∣ k) ∪
            (Finset.Icc (H + 1) (M - 1)).filter (fun k ↦ ¬ p ∣ k) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
      omega
    have hDisj : Disjoint ((Finset.Icc 1 H).filter (fun k ↦ ¬ p ∣ k))
        ((Finset.Icc (H + 1) (M - 1)).filter (fun k ↦ ¬ p ∣ k)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
      omega
    have hFullEq :
        ∑ k ∈ (Finset.Icc 1 (M - 1)).filter (fun k ↦ ¬ p ∣ k), ((k : ℚ) ^ (-n)) =
          (∑ k ∈ (Finset.Icc 1 H).filter (fun k ↦ ¬ p ∣ k), (((k : ℚ) ^ n)⁻¹)) +
            ∑ k ∈ (Finset.Icc 1 H).filter (fun k ↦ ¬ p ∣ k), ((((M - k : ℕ) : ℚ) ^ n)⁻¹) := by
      rw [hSplit, Finset.sum_union hDisj]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ zpow_neg (k : ℚ) n
      · refine (Finset.sum_nbij' (fun k ↦ M - k) (fun k ↦ M - k) ?_ ?_ ?_ ?_ ?_).symm
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          exact ⟨⟨by omega, by omega⟩, not_dvd_sub_of_dvd' hMp (by omega) hk.2⟩
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          exact ⟨⟨by omega, by omega⟩, not_dvd_sub_of_dvd' hMp (by omega) hk.2⟩
        · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk; omega
        · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk; omega
        · intro k _; exact (zpow_neg ((M - k : ℕ) : ℚ) n).symm
    rw [hFullEq] at hFull
    have hReflMod : Rat.QModEq M
        (∑ k ∈ (Finset.Icc 1 H).filter (fun k ↦ ¬ p ∣ k), ((((M - k : ℕ) : ℚ) ^ n)⁻¹))
        (∑ k ∈ (Finset.Icc 1 H).filter (fun k ↦ ¬ p ∣ k), (((k : ℚ) ^ n)⁻¹)) := by
      refine Rat.QModEq.sum _ fun k hk ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hCop1 := coprime_pow_of_not_dvd hp.out (not_dvd_sub_of_dvd' hMp (by omega) hk.2) r
      have hCop2 := coprime_pow_of_not_dvd hp.out hk.2 r
      have hIntFun : ∀ (a : ℕ), a ≠ 0 → a.Coprime M → Rat.IsModIntegral M (((a : ℚ) ^ n)⁻¹) := by
        intro a ha0 haC
        cases n with
        | ofNat m =>
          rw [Int.ofNat_eq_natCast, zpow_natCast]; exact isModIntegral_pow_inv ha0 haC
        | negSucc m =>
          rw [zpow_negSucc, inv_inv]; exact (Rat.isModIntegral_natCast M a).pow (m + 1)
      have hZmodFun : ∀ (a : ℕ) (_ha0 : a ≠ 0) (haC : a.Coprime M),
          Rat.zmodOf M (((a : ℚ) ^ n)⁻¹) =
            (((ZMod.unitOfCoprime a haC) ^ (-n) : (ZMod M)ˣ) : ZMod M) := by
        intro a ha0 haC
        cases n with
        | ofNat m =>
          rcases m with _ | m'
          · simpa using Rat.zmodOf_natCast M 1
          · have hNeg : -Int.ofNat (m' + 1) = Int.negSucc m' := rfl
            rw [hNeg, Int.ofNat_eq_natCast, zpow_natCast, zpow_negSucc,
              coe_units_inv_zmod, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
            exact zmodOf_pow_inv ha0 haC
        | negSucc m =>
          have hNeg : -Int.negSucc m = ((m + 1 : ℕ) : ℤ) := rfl
          rw [zpow_negSucc, inv_inv, hNeg, zpow_natCast, Units.val_pow_eq_pow_val,
            ZMod.coe_unitOfCoprime,
            show ((a : ℚ) ^ (m + 1)) = ((a ^ (m + 1) : ℕ) : ℚ) by push_cast; rfl,
            Rat.zmodOf_natCast, Nat.cast_pow]
      rw [Rat.qModEq_iff_zmodOf_eq (hIntFun (M - k) (by omega) hCop1) (hIntFun k (by omega) hCop2),
        hZmodFun (M - k) (by omega) hCop1, hZmodFun k (by omega) hCop2]
      have hNegUnit : ZMod.unitOfCoprime (M - k) hCop1 = -(ZMod.unitOfCoprime k hCop2) := by
        ext
        rw [Units.val_neg, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
          Nat.cast_sub (by omega), CharP.cast_eq_zero (ZMod M) M, zero_sub]
      rw [hNegUnit, (Even.neg hnEven).neg_zpow]
    have hTwoMod : Rat.QModEq M
        (2 * ∑ k ∈ (Finset.Icc 1 H).filter (fun k ↦ ¬ p ∣ k), (((k : ℚ) ^ n)⁻¹)) 0 := by
      have hSym := (Rat.QModEq.refl M
        (∑ k ∈ (Finset.Icc 1 H).filter (fun k ↦ ¬ p ∣ k), (((k : ℚ) ^ n)⁻¹))).add hReflMod.symm
      exact (hSym.trans hFull).congr (by ring) rfl
    have hCop2 : (2 : ℕ).Coprime M :=
      ((hp.out.coprime_iff_not_dvd.mpr
        (fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_right r
    have hHalf : Rat.IsModIntegral M (1 / 2 : ℚ) :=
      (Rat.isModIntegral_div_two_pow (M := M) (k := 1) 1 hCop2).congr (by norm_num)
    exact (hTwoMod.mul_left hHalf).congr (by ring) (mul_zero _)

end Papers.arxiv_2103_05830
