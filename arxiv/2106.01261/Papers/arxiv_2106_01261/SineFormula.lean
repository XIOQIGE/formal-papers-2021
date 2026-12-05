module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "Integral mixed circulant graph", arXiv:2106.01261, https://arxiv.org/abs/2106.01261. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.DirectFactor
public import Papers.arxiv_2106_01261.Basic

import Papers.arxiv_2106_01261.Sufficient

/-!
# Closed-Form Formula for Ramanujan-Type Sine Sums via Cohen Inversion

Formalization of the second part of Section 6 of Monu Kadyan and Bikash Bhattacharjya,
*Integral mixed circulant graphs* (`arXiv:2106.01261`), establishing the Möbius-sum formula for
the Ramanujan-type sine sum $s_n(t)$ when $4 \mid n$ and $D_n^3 = \emptyset$:

1. **Classical Möbius and Cohen direct-factor bridges**: the powers-of-two / odd-integer direct
   factor pair `(powTwoSet, oddSet)`, classical Möbius divisor orthogonality
   $\sum_{d \mid n} \mu(d) = \delta(n)$, Cohen's orthogonality and generalized Möbius inversion
   bridges, and the closed-form evaluation and multiplicativity of $\mu_P$ for $P = \{2^k\}$.
2. **Auxiliary geometric sine sum $f_n(t)$**: `auxSineSum`, its closed-form evaluation via a
   geometric progression with ratio $-w_n^{2t}$, and its decomposition
   $f_n(t) = \sum_{d \in D_n^1} s_{n/d}(t)$ when $D_n^3 = \emptyset$.
3. **Closed-form formula for $s_n(t)$ and corollaries**: the main Möbius inversion formula
   expressing $s_n(t)$ in terms of $\delta_t = \gcd(n/4, t)$, $n_t = n / (4\delta_t)$, and
   $\mu_P$, together with its specializations to $\gcd(n/4, t) = 1$ and $n = 4m$ with $m$ odd
   (connecting directly to the classical Ramanujan sum $c_m(t)$), plus concrete numerical
   evaluations at $n = 4, 20, 40$.

## Main declarations

- `Papers.arxiv_2106_01261.powTwoSet`, `Papers.arxiv_2106_01261.oddSet`,
  `Papers.arxiv_2106_01261.isDirectFactorPair_powTwoSet_oddSet`
- `Papers.arxiv_2106_01261.sum_divisors_moebius`
- `Papers.arxiv_2106_01261.sum_divisors_mem_directMoebius_bridge`
- `Papers.arxiv_2106_01261.cohen_moebius_inversion_bridge`
- `Papers.arxiv_2106_01261.directMoebius_powTwo_eval`,
  `Papers.arxiv_2106_01261.directMoebius_powTwo_mul`
- `Papers.arxiv_2106_01261.auxSineSum`,
  `Papers.arxiv_2106_01261.auxSineSum_eval`,
  `Papers.arxiv_2106_01261.auxSineSum_eq_sum_orientRamanujanSum`
- `Papers.arxiv_2106_01261.orientRamanujanSum_eq_sum_moebius`
- `Papers.arxiv_2106_01261.orientRamanujanSum_of_coprime_div_four`
- `Papers.arxiv_2106_01261.orientRamanujanSum_four_mul_odd`
- `Papers.arxiv_2106_01261.orientRamanujanSum_four_one`,
  `Papers.arxiv_2106_01261.orientRamanujanSum_twenty_one`,
  `Papers.arxiv_2106_01261.orientRamanujanSum_twenty_two`,
  `Papers.arxiv_2106_01261.orientRamanujanSum_twenty_three`,
  `Papers.arxiv_2106_01261.orientRamanujanSum_twenty_five`,
  `Papers.arxiv_2106_01261.orientRamanujanSum_forty_ten`

## Source correspondence

- `Mixed_circulant_20May.tex` (Section 6, lines 708–824,
  `arXiv:2106.01261`):
  - Classical Möbius orthogonality (line 721): `sum_divisors_moebius`.
  - Cohen direct-factor orthogonality (line 729): `sum_divisors_mem_directMoebius_bridge`.
  - `\label{iocg31}` (line 732): `cohen_moebius_inversion_bridge`.
  - `\label{MuValueOnOddEven}` (line 738): `powTwoSet`, `oddSet`,
    `isDirectFactorPair_powTwoSet_oddSet`, `directMoebius_powTwo_eval`.
  - Auxiliary sum $f_n(t)$ (lines 750–768): `auxSineSum`, `auxSineSum_eval`,
    `auxSineSum_eq_sum_orientRamanujanSum`.
  - `\label{sumformula}` (line 746): `orientRamanujanSum_eq_sum_moebius`.
  - Coprime specialization corollary (line 792): `orientRamanujanSum_of_coprime_div_four`.
  - Odd-quotient Ramanujan-sum corollary (line 802): `orientRamanujanSum_four_mul_odd`.

## Formalization Notes

None for the results formalized in this module.
-/

public section

namespace Papers.arxiv_2106_01261

open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-! ### 1. Classical Möbius and Cohen Direct-Factor Bridges -/

section DirectFactorBridges

/-- The direct factor set `P = {2^k : k ≥ 0}` of powers of two in `ℕ`. -/
def powTwoSet : Set ℕ :=
  {m : ℕ | ∃ k : ℕ, m = 2 ^ k}

/-- Definitional unfolding of `powTwoSet`. -/
theorem powTwoSet_def : powTwoSet = {m : ℕ | ∃ k : ℕ, m = 2 ^ k} := by
  unfold powTwoSet; rfl

/-- Membership characterization for `powTwoSet`. -/
@[simp, grind =]
theorem mem_powTwoSet {m : ℕ} : m ∈ powTwoSet ↔ ∃ k : ℕ, m = 2 ^ k := by
  rw [powTwoSet_def]; rfl

/-- The conjugate direct factor set `Q = {m : ℕ | Odd m}` of odd natural numbers. -/
def oddSet : Set ℕ :=
  {m : ℕ | Odd m}

/-- Definitional unfolding of `oddSet`. -/
theorem oddSet_def : oddSet = {m : ℕ | Odd m} := by
  unfold oddSet; rfl

/-- Membership characterization for `oddSet`. -/
@[simp, grind =]
theorem mem_oddSet {m : ℕ} : m ∈ oddSet ↔ Odd m := by
  rw [oddSet_def]; rfl

/-- The sets `powTwoSet` and `oddSet` form a direct factor pair of `ℕ₊`. -/
theorem isDirectFactorPair_powTwoSet_oddSet : Nat.IsDirectFactorPair powTwoSet oddSet := by
  rw [powTwoSet_def, oddSet_def]
  exact Nat.isDirectFactorPair_powTwo_odd

/-- Classical Möbius divisor orthogonality: `∑_{d ∣ n} μ(d) = 1` if `n = 1` and `0` otherwise. -/
theorem sum_divisors_moebius (n : ℕ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = if n = 1 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.one_apply, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal
      (f := fun a b ↦ (ArithmeticFunction.moebius a : ℤ) * ((ζ : ArithmeticFunction ℤ) b))] at h
  rw [← h]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hnd_ne : n / d ≠ 0 := by
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    exact right_ne_zero_of_mul (hmul ▸ hn)
  simp [ArithmeticFunction.zeta_apply_ne hnd_ne]

/-- Cohen's direct-factor Möbius orthogonality: for any direct factor pair `(P, Q)` and `n : ℕ`,
`∑_{d ∣ n, d ∈ Q} μ_P(n / d) = 1` if `n = 1` and `0` otherwise. -/
theorem sum_divisors_mem_directMoebius_bridge (P Q : Set ℕ) [Nat.IsDirectFactorPair P Q]
    (n : ℕ) [DecidablePred (· ∈ Q)] :
    ∑ d ∈ n.divisors with d ∈ Q, ArithmeticFunction.directMoebius P (n / d) =
      if n = 1 then 1 else 0 :=
  ArithmeticFunction.sum_divisors_mem_directMoebius P Q n

/-- Cohen's generalized Möbius inversion for arbitrary sequences `f, g : ℕ → R` over a commutative
ring `R` and any direct factor pair `(P, Q)`. -/
theorem cohen_moebius_inversion_bridge {R : Type*} [CommRing R]
    (P Q : Set ℕ) [Nat.IsDirectFactorPair P Q] [DecidablePred (· ∈ Q)] (f g : ℕ → R) :
    (∀ n : ℕ, 0 < n → f n = ∑ d ∈ n.divisors with d ∈ Q, g (n / d)) ↔
      (∀ n : ℕ, 0 < n →
        g n = ∑ d ∈ n.divisors, f d * (ArithmeticFunction.directMoebius P (n / d) : R)) :=
  ArithmeticFunction.forall_sum_divisors_mem_iff_directMoebius P Q f g

/-- Evaluation of Cohen's generalized Möbius function `μ_P` for `P = powTwoSet`: `μ_P(n) = 0` for
even `n`, and `μ_P(n) = μ(n)` for odd `n`. -/
theorem directMoebius_powTwo_eval (n : ℕ) :
    ArithmeticFunction.directMoebius powTwoSet n =
      if Even n then 0 else ArithmeticFunction.moebius n := by
  rw [powTwoSet_def]
  exact ArithmeticFunction.directMoebius_powTwo_apply n

private lemma moebius_mul_eq_ite_coprime (a b : ℕ) :
    (ArithmeticFunction.moebius (a * b) : ℤ) =
      if Nat.Coprime a b then
        (ArithmeticFunction.moebius a : ℤ) * (ArithmeticFunction.moebius b : ℤ)
      else 0 := by
  by_cases hcop : Nat.Coprime a b
  · rw [ite_eq_left hcop]
    exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  · rw [ite_eq_right hcop]
    rcases eq_or_ne (a * b) 0 with hab0 | hab0
    · rw [hab0, ArithmeticFunction.map_zero]
    have hgcd_ne1 : a.gcd b ≠ 1 := hcop
    set p := (a.gcd b).minFac
    have hp : p.Prime := Nat.minFac_prime hgcd_ne1
    have hp_gcd : p ∣ a.gcd b := Nat.minFac_dvd (a.gcd b)
    have hp2 : p * p ∣ a * b :=
      mul_dvd_mul (hp_gcd.trans (Nat.gcd_dvd_left a b)) (hp_gcd.trans (Nat.gcd_dvd_right a b))
    have hnsq : ¬ Squarefree (a * b) := fun hsq ↦ hp.ne_one (Nat.isUnit_iff.mp (hsq p hp2))
    exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq

/-- Multiplicative splitting of `μ_P` for `P = powTwoSet`: `μ_P(a * b) = μ_P(a) * μ_P(b)` when
`Nat.Coprime a b`, and `0` otherwise. -/
theorem directMoebius_powTwo_mul (a b : ℕ) :
    ArithmeticFunction.directMoebius powTwoSet (a * b) =
      if Nat.Coprime a b then
        ArithmeticFunction.directMoebius powTwoSet a *
          ArithmeticFunction.directMoebius powTwoSet b
      else 0 := by
  have := isDirectFactorPair_powTwoSet_oddSet
  by_cases hcop : Nat.Coprime a b
  · rw [ite_eq_left hcop]
    exact (ArithmeticFunction.isMultiplicative_directMoebius powTwoSet oddSet).map_mul_of_coprime
      hcop
  · rw [ite_eq_right hcop, directMoebius_powTwo_eval, moebius_mul_eq_ite_coprime,
      ite_eq_right hcop]
    split_ifs <;> rfl

end DirectFactorBridges

/-! ### 2. Auxiliary Geometric Sine Sum `f_n(t)` -/

section AuxSineSum

/-- The auxiliary sine sum `f_n(t) = ∑_{a ∈ M_n^1(1)} (w_n^{a t} - w_n^{-a t}) / i`. -/
noncomputable def auxSineSum (n t : ℕ) : ℂ :=
  ∑ a ∈ mSetMod n 1 1, (primRoot n ^ (a * t) - (primRoot n ^ (a * t))⁻¹) / Complex.I

/-- Definitional unfolding of `auxSineSum`. -/
theorem auxSineSum_def (n t : ℕ) :
    auxSineSum n t =
      ∑ a ∈ mSetMod n 1 1, (primRoot n ^ (a * t) - (primRoot n ^ (a * t))⁻¹) / Complex.I := by
  unfold auxSineSum; rfl

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), f j = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    abel

private lemma auxSineSum_eq_geom_sum {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) (t : ℕ) :
    auxSineSum n t =
      (primRoot n ^ t / Complex.I) *
        ∑ j ∈ Finset.range (n / 2), (-primRoot n ^ (2 * t)) ^ j := by
  set m := n / 4 with hm_def
  have hn_eq : n = 4 * m := (Nat.mul_div_cancel' h4).symm
  have hn2 : n / 2 = 2 * m := by omega
  have hbij : auxSineSum n t =
      ∑ k ∈ Finset.range m,
        (primRoot n ^ ((4 * k + 1) * t) - (primRoot n ^ ((4 * k + 1) * t))⁻¹) / Complex.I := by
    rw [auxSineSum_def]
    refine Finset.sum_bij (fun a _ ↦ a / 4) ?_ ?_ ?_ ?_
    · intro a ha; have := mem_mSetMod.mp ha; rw [Finset.mem_range]; omega
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := mem_mSetMod.mp ha₁; have h2 := mem_mSetMod.mp ha₂
      rw [Nat.div_one] at h1 h2; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨4 * k + 1, mem_mSetMod.mpr ⟨by omega, one_dvd _, by rw [Nat.div_one]; omega⟩,
        by omega⟩
    · intro a ha; have ha' := mem_mSetMod.mp ha; rw [Nat.div_one] at ha'
      rw [show 4 * (a / 4) + 1 = a by omega]
  have hinv_sum :
      ∑ k ∈ Finset.range m, (primRoot n ^ ((4 * k + 1) * t))⁻¹ / Complex.I =
        ∑ k ∈ Finset.range m, primRoot n ^ ((4 * k + 3) * t) / Complex.I := by
    refine Finset.sum_bij (fun k _ ↦ m - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨m - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_range] at hk
      have hinv : (primRoot n ^ ((4 * k + 1) * t))⁻¹ =
          primRoot n ^ ((4 * (m - 1 - k) + 3) * t) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_add, ← add_mul, show 4 * k + 1 + (4 * (m - 1 - k) + 3) = n by omega,
          pow_mul, primRoot_pow_self hn, one_pow]
      rw [hinv]
  rw [hbij, hn2, sum_range_two_mul, Finset.mul_sum]
  have hsplit :
      ∑ k ∈ Finset.range m,
          (primRoot n ^ ((4 * k + 1) * t) - (primRoot n ^ ((4 * k + 1) * t))⁻¹) / Complex.I =
        (∑ k ∈ Finset.range m, primRoot n ^ ((4 * k + 1) * t) / Complex.I) -
          ∑ k ∈ Finset.range m, (primRoot n ^ ((4 * k + 1) * t))⁻¹ / Complex.I := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ sub_div _ _ _
  rw [hsplit, hinv_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heven : (-primRoot n ^ (2 * t)) ^ (2 * k) = primRoot n ^ (4 * k * t) := by
    rw [neg_pow, Even.neg_one_pow (even_two_mul k), one_mul, ← pow_mul]; congr 1; ring
  have hodd : (-primRoot n ^ (2 * t)) ^ (2 * k + 1) = -primRoot n ^ ((4 * k + 2) * t) := by
    rw [neg_pow, Odd.neg_one_pow ⟨k, rfl⟩, neg_one_mul, ← pow_mul]; congr 2; ring
  rw [heven, hodd, mul_add, mul_neg, div_mul_eq_mul_div, div_mul_eq_mul_div, ← pow_add, ← pow_add,
    show t + 4 * k * t = (4 * k + 1) * t by ring,
    show t + (4 * k + 2) * t = (4 * k + 3) * t by ring, sub_eq_add_neg]

/-- Closed-form evaluation of `auxSineSum n t` for positive `n` with `4 ∣ n`: it equals `n / 2`
when `t ≡ n / 4 (mod n)`, `-n / 2` when `t ≡ 3 * (n / 4) (mod n)`, and `0` otherwise. -/
theorem auxSineSum_eval {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) (t : ℕ) :
    auxSineSum n t =
      if t % n = n / 4 then ((n / 2 : ℕ) : ℂ)
      else if t % n = 3 * (n / 4) then -((n / 2 : ℕ) : ℂ)
      else 0 := by
  set m := n / 4 with hm_def
  have hn_eq : n = 4 * m := (Nat.mul_div_cancel' h4).symm
  have hn2 : n / 2 = 2 * m := by omega
  have hr_pow : (-primRoot n ^ (2 * t)) ^ (n / 2) = 1 := by
    rw [neg_pow, hn2, Even.neg_one_pow (even_two_mul m), one_mul, ← pow_mul,
      show 2 * t * (2 * m) = n * t by rw [hn_eq]; ring, pow_mul, primRoot_pow_self hn, one_pow]
  rw [auxSineSum_eq_geom_sum hn h4 t]
  split_ifs with h1 h3
  · have hwt : primRoot n ^ t = Complex.I := by
      rw [← primRoot_pow_mod hn t, h1]; exact primRoot_pow_div_four hn h4
    have hr : -primRoot n ^ (2 * t) = 1 := by
      rw [mul_comm 2 t, pow_mul, hwt, Complex.I_sq, neg_neg]
    rw [hwt, div_self Complex.I_ne_zero, one_mul, hr]; simp
  · have hwt : primRoot n ^ t = -Complex.I := by
      rw [← primRoot_pow_mod hn t, h3]; exact primRoot_pow_three_div_four hn h4
    have hr : -primRoot n ^ (2 * t) = 1 := by
      rw [mul_comm 2 t, pow_mul, hwt, neg_sq, Complex.I_sq, neg_neg]
    rw [hwt, neg_div, div_self Complex.I_ne_zero, hr]; simp
  · have hr_ne : -primRoot n ^ (2 * t) ≠ 1 := by
      intro hr
      have hneg : primRoot n ^ (2 * t) = -1 := by linear_combination -hr
      have h2 : 2 ∣ n := dvd_trans (by decide : 2 ∣ 4) h4
      have h1pow : primRoot n ^ (2 * t + n / 2) = 1 := by
        rw [pow_add, hneg, primRoot_pow_div_two hn h2]; ring
      have hdvd : n ∣ 2 * t + n / 2 := (primRoot_pow_eq_one_iff hn _).mp h1pow
      have hdvd_mod : n ∣ 2 * (t % n) + n / 2 := by
        have hmod : 2 * t + n / 2 = 2 * (t % n) + n / 2 + 2 * (t / n) * n := by
          have := Nat.div_add_mod t n
          linarith
        rw [hmod] at hdvd
        exact (Nat.dvd_add_left (dvd_mul_left n _)).mp hdvd
      obtain ⟨q, hq⟩ := hdvd_mod
      have hlt : t % n < n := Nat.mod_lt t hn
      have hq_pos : 0 < q := by
        by_contra hq0; have : q = 0 := by omega
        subst this; omega
      have hq_lt : q < 3 := by
        by_contra hq3; have : 3 * n ≤ n * q := by nlinarith
        omega
      rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl <;> omega
    have hgeom : (∑ j ∈ Finset.range (n / 2), (-primRoot n ^ (2 * t)) ^ j) *
        (-primRoot n ^ (2 * t) - 1) = 0 := by
      rw [geom_sum_mul, hr_pow, sub_self]
    have hsum0 : ∑ j ∈ Finset.range (n / 2), (-primRoot n ^ (2 * t)) ^ j = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne)
    rw [hsum0, mul_zero]

private lemma oddDivisorsMod_div_four_eq {n r : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hr : r = 1 ∨ r = 3) :
    oddDivisorsMod (n / 4) r = oddDivisorsMod n r := by
  have hn4_pos : 0 < n / 4 := Nat.div_pos (Nat.le_of_dvd hn h4) (by decide)
  ext d
  simp only [mem_oddDivisorsMod, hn.ne', hn4_pos.ne', ne_eq, not_false_eq_true, true_and]
  constructor
  · rintro ⟨hd, hmod⟩
    exact ⟨hd.trans (Nat.div_dvd_of_dvd h4), hmod⟩
  · rintro ⟨hd, hmod⟩
    have hd_odd : Odd d := Nat.odd_iff.mpr (by omega)
    have hcop : Nat.Coprime d 4 := by
      simpa [show (2 : ℕ) ^ 2 = 4 by decide] using (Nat.coprime_two_right.mpr hd_odd).pow_right 2
    have hmul : d ∣ 4 * (n / 4) := by rwa [Nat.mul_div_cancel' h4]
    exact ⟨hcop.dvd_of_dvd_mul_left hmul, hmod⟩

/-- Decomposition of `auxSineSum n t` as `∑_{d ∈ D_n^1} s_{n/d}(t)` when `4 ∣ n` and
`D_n^3 = ∅`. -/
theorem auxSineSum_eq_sum_orientRamanujanSum {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hD3 : oddDivisorsMod n 3 = ∅) (t : ℕ) :
    auxSineSum n t = ∑ d ∈ oddDivisorsMod n 1, (orientRamanujanSum (n / d) t : ℂ) := by
  have hn4_pos : 0 < n / 4 := Nat.div_pos (Nat.le_of_dvd hn h4) (by decide)
  have hn_eq : n = 4 * 1 * (n / 4) := by have := Nat.mul_div_cancel' h4; omega
  have hD3' : oddDivisorsMod (n / 4) 3 = ∅ := by
    rw [oddDivisorsMod_div_four_eq hn h4 (Or.inr rfl), hD3]
  have hD1' : oddDivisorsMod (n / 4) 1 = oddDivisorsMod n 1 :=
    oddDivisorsMod_div_four_eq hn h4 (Or.inl rfl)
  have hmSet : mSetMod n 1 1 = (oddDivisorsMod n 1).biUnion (fun d ↦ gSetMod n d 1) := by
    rw [mSetMod_one_eq_biUnion_gSetMod hn_eq one_pos hn4_pos, hD3', hD1', Finset.biUnion_empty,
      Finset.union_empty]
    simp only [mul_one]
  have hdisj : (oddDivisorsMod n 1 : Set ℕ).PairwiseDisjoint (fun d ↦ gSetMod n d 1) := by
    simpa only [mul_one] using
      pairwiseDisjoint_gSetMod_mul (n := n) (d := 1) one_pos (oddDivisorsMod n 1 : Set ℕ) 1
  rw [auxSineSum_def, hmSet, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨hd_dvd, _, hd_mod⟩ := mem_oddDivisorsMod.mp hd
  have hd_pos : 0 < d := by omega
  rw [gSetMod_eq_image_mul hd_dvd hd_pos,
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd_pos h),
    ofReal_orientRamanujanSum_eq_sum_primRoot]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, pow_mul, primRoot_pow_mul_div hn hd_dvd]

end AuxSineSum

/-! ### 3. Möbius Inversion Formula for `s_n(t)` and Corollaries -/

section SineSumFormula

private lemma oddDivisorsMod_empty_of_dvd {m n : ℕ} (hn : 0 < n) (hmn : m ∣ n)
    (hD3 : oddDivisorsMod n 3 = ∅) :
    oddDivisorsMod m 3 = ∅ := by
  ext d
  simp only [mem_oddDivisorsMod, Finset.notMem_empty, iff_false]
  rintro ⟨hdm, _, hd3⟩
  have hmem : d ∈ oddDivisorsMod n 3 := mem_oddDivisorsMod.mpr ⟨hdm.trans hmn, hn.ne', hd3⟩
  rw [hD3] at hmem
  exact Finset.notMem_empty d hmem

private lemma sum_divisors_div {α : Type*} [AddCommMonoid α] {m : ℕ} (hm : 0 < m)
    (f : ℕ → α) :
    ∑ d ∈ m.divisors, f d = ∑ e ∈ m.divisors, f (m / e) := by
  refine Finset.sum_bij (fun d _ ↦ m / d) ?_ ?_ ?_ ?_
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm.ne'⟩
  · intro a ha b hb heq
    have ha_dvd := Nat.dvd_of_mem_divisors ha
    have hb_dvd := Nat.dvd_of_mem_divisors hb
    have hq_pos : 0 < m / a := Nat.div_pos (Nat.le_of_dvd hm ha_dvd) (Nat.pos_of_mem_divisors ha)
    have hmul : a * (m / a) = b * (m / a) := by
      rw [Nat.mul_div_cancel' ha_dvd, heq, Nat.mul_div_cancel' hb_dvd]
    exact Nat.eq_of_mul_eq_mul_right hq_pos hmul
  · intro e he
    have he_dvd := Nat.dvd_of_mem_divisors he
    exact ⟨m / e, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd he_dvd, hm.ne'⟩,
      Nat.div_div_self he_dvd hm.ne'⟩
  · intro d hd
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm.ne']

private lemma auxSineSum_four_mul_eq_ite {n d' : ℕ} (hd'_pos : 0 < d') (hd'_dvd : d' ∣ n / 4)
    (t : ℕ) :
    auxSineSum (4 * d') t =
      if d' ∣ Nat.gcd (n / 4) t ∧ Odd (t / d') then
        (-1 : ℂ) ^ ((t - d') / (2 * d')) * ((2 * d' : ℕ) : ℂ)
      else 0 := by
  have h4d_pos : 0 < 4 * d' := by omega
  have h4_dvd : 4 ∣ 4 * d' := dvd_mul_right 4 d'
  rw [auxSineSum_eval h4d_pos h4_dvd t,
    show 4 * d' / 4 = d' by omega, show 4 * d' / 2 = 2 * d' by omega]
  by_cases h1 : t % (4 * d') = d'
  · rw [ite_eq_left h1]
    set q := t / (4 * d')
    have ht_eq : t = 4 * d' * q + d' := by
      conv_lhs => rw [← Nat.div_add_mod t (4 * d')]
      rw [h1]
    have hd'_t : d' ∣ t := ⟨4 * q + 1, by linarith⟩
    have ht_div : t / d' = 4 * q + 1 := by
      rw [show t = d' * (4 * q + 1) by linarith, Nat.mul_div_cancel_left _ hd'_pos]
    have hcond : d' ∣ Nat.gcd (n / 4) t ∧ Odd (t / d') :=
      ⟨Nat.dvd_gcd hd'_dvd hd'_t, ⟨2 * q, by omega⟩⟩
    have hsub : t - d' = (2 * d') * (2 * q) := by
      rw [ht_eq, Nat.add_sub_cancel]; ring
    have hexp : (t - d') / (2 * d') = 2 * q := by
      rw [hsub, Nat.mul_div_cancel_left _ (show 0 < 2 * d' by omega)]
    rw [ite_eq_left hcond, hexp, Even.neg_one_pow (even_two_mul q), one_mul]
  · rw [ite_eq_right h1]
    by_cases h3 : t % (4 * d') = 3 * d'
    · rw [ite_eq_left h3]
      set q := t / (4 * d')
      have ht_eq : t = 4 * d' * q + 3 * d' := by
        conv_lhs => rw [← Nat.div_add_mod t (4 * d')]
        rw [h3]
      have hd'_t : d' ∣ t := ⟨4 * q + 3, by linarith⟩
      have ht_div : t / d' = 4 * q + 3 := by
        rw [show t = d' * (4 * q + 3) by linarith, Nat.mul_div_cancel_left _ hd'_pos]
      have hcond : d' ∣ Nat.gcd (n / 4) t ∧ Odd (t / d') :=
        ⟨Nat.dvd_gcd hd'_dvd hd'_t, ⟨2 * q + 1, by omega⟩⟩
      have hsub : t - d' = (2 * d') * (2 * q + 1) := by
        rw [ht_eq, show 4 * d' * q + 3 * d' = (2 * d') * (2 * q + 1) + d' by ring,
          Nat.add_sub_cancel]
      have hexp : (t - d') / (2 * d') = 2 * q + 1 := by
        rw [hsub, Nat.mul_div_cancel_left _ (show 0 < 2 * d' by omega)]
      rw [ite_eq_left hcond, hexp, Odd.neg_one_pow ⟨q, rfl⟩, neg_one_mul]
    · rw [ite_eq_right h3]
      have hnot : ¬ (d' ∣ Nat.gcd (n / 4) t ∧ Odd (t / d')) := by
        rintro ⟨hd_gcd, hodd⟩
        have ht_eq : d' * (t / d') = t :=
          Nat.mul_div_cancel' (hd_gcd.trans (Nat.gcd_dvd_right (n / 4) t))
        have hmod_odd : (t / d') % 4 = 1 ∨ (t / d') % 4 = 3 := by
          have := Nat.odd_iff.mp hodd; omega
        set q := (t / d') / 4
        rcases hmod_odd with hm1 | hm3
        · have ht1 : t = 4 * d' * q + d' := by
            have hq : t / d' = 4 * q + 1 := by omega
            rw [← ht_eq, hq]; ring
          exact h1 (by rw [ht1, mul_comm (4 * d') q, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt (by omega)])
        · have ht3 : t = 4 * d' * q + 3 * d' := by
            have hq : t / d' = 4 * q + 3 := by omega
            rw [← ht_eq, hq]; ring
          exact h3 (by rw [ht3, mul_comm (4 * d') q, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt (by omega)])
      rw [ite_eq_right hnot]

private lemma sum_odd_orientRamanujanSum_eq_ite {m : ℕ} (hm_pos : 0 < m)
    (hm_D3 : oddDivisorsMod m 3 = ∅) (t : ℕ) [DecidablePred (· ∈ oddSet)] :
    ∑ d ∈ m.divisors with d ∈ oddSet,
        (if 4 ∣ m / d ∧ oddDivisorsMod (m / d) 3 = ∅ then
          (orientRamanujanSum (m / d) t : ℂ) else 0) =
      if 4 ∣ m then auxSineSum m t else 0 := by
  by_cases hm4 : 4 ∣ m
  · rw [ite_eq_left hm4, auxSineSum_eq_sum_orientRamanujanSum hm_pos hm4 hm_D3 t]
    have hfil : m.divisors.filter (· ∈ oddSet) = oddDivisorsMod m 1 := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, mem_oddSet, mem_oddDivisorsMod,
        hm_pos.ne', ne_eq, not_false_eq_true, and_true, true_and]
      constructor
      · rintro ⟨hdm, hd_odd⟩
        have := Nat.odd_iff.mp hd_odd
        refine ⟨hdm, ?_⟩
        by_contra hne1
        have hmem : d ∈ oddDivisorsMod m 3 := mem_oddDivisorsMod.mpr ⟨hdm, hm_pos.ne', by omega⟩
        rw [hm_D3] at hmem
        exact Finset.notMem_empty d hmem
      · rintro ⟨hdm, hd1⟩
        exact ⟨hdm, Nat.odd_iff.mpr (by omega)⟩
    rw [hfil]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    obtain ⟨hdm, _, hd1⟩ := mem_oddDivisorsMod.mp hd
    have hd_odd : Odd d := Nat.odd_iff.mpr (by omega)
    have hcop4d : Nat.Coprime 4 d := by
      simpa [show (2 : ℕ) ^ 2 = 4 by decide] using
        ((Nat.coprime_two_right.mpr hd_odd).pow_right 2).symm
    have h4_md : 4 ∣ m / d := by
      have hmul : 4 ∣ d * (m / d) := by rwa [Nat.mul_div_cancel' hdm]
      exact hcop4d.dvd_of_dvd_mul_left hmul
    have hmd_D3 : oddDivisorsMod (m / d) 3 = ∅ :=
      oddDivisorsMod_empty_of_dvd hm_pos (Nat.div_dvd_of_dvd hdm) hm_D3
    exact ite_eq_left ⟨h4_md, hmd_D3⟩
  · rw [ite_eq_right hm4]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    exact ite_eq_right fun h ↦ hm4 (h.1.trans (Nat.div_dvd_of_dvd hdm))

/-- Closed-form Möbius formula for the Ramanujan-type sine sum `s_n(t)` when `4 ∣ n` and
`D_n^3 = ∅`: with `δ = gcd(n / 4, t)` and `n_t = n / (4 * δ)`,
`s_n(t) = 2 * δ * μ_P(n_t) * ∑_{e ∣ δ, Odd (t * e / δ), Coprime n_t e}
  (-1)^((t * e - δ) / (2 * δ)) * μ_P(e) / e`. -/
theorem orientRamanujanSum_eq_sum_moebius {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hD3 : oddDivisorsMod n 3 = ∅) (t : ℕ) :
    orientRamanujanSum n t =
      2 * ((Nat.gcd (n / 4) t : ℕ) : ℝ) *
        (ArithmeticFunction.directMoebius powTwoSet (n / (4 * Nat.gcd (n / 4) t)) : ℝ) *
        ∑ e ∈ (Nat.gcd (n / 4) t).divisors with
            Odd (t * e / Nat.gcd (n / 4) t) ∧
              Nat.Coprime (n / (4 * Nat.gcd (n / 4) t)) e,
          (-1 : ℝ) ^ ((t * e - Nat.gcd (n / 4) t) / (2 * Nat.gcd (n / 4) t)) *
            ((ArithmeticFunction.directMoebius powTwoSet e : ℝ) / (e : ℝ)) := by
  classical
  have := isDirectFactorPair_powTwoSet_oddSet
  set δ := Nat.gcd (n / 4) t with hδ_def
  set n_t := n / (4 * δ) with hnt_def
  have hn4_pos : 0 < n / 4 := Nat.div_pos (Nat.le_of_dvd hn h4) (by decide)
  have hδ_pos : 0 < δ := Nat.gcd_pos_of_pos_left t hn4_pos
  have hδ_dvd_n4 : δ ∣ n / 4 := Nat.gcd_dvd_left (n / 4) t
  have hδ_dvd_t : δ ∣ t := Nat.gcd_dvd_right (n / 4) t
  have hnt_eq : n_t = (n / 4) / δ := by rw [hnt_def, Nat.div_div_eq_div_mul]
  let g : ℕ → ℂ := fun m ↦
    if 4 ∣ m ∧ oddDivisorsMod m 3 = ∅ then (orientRamanujanSum m t : ℂ) else 0
  let F : ℕ → ℂ := fun m ↦ ∑ d ∈ m.divisors with d ∈ oddSet, g (m / d)
  have hinv := (cohen_moebius_inversion_bridge powTwoSet oddSet F g).mp (fun _ _ ↦ rfl) n hn
  have hgn : g n = (orientRamanujanSum n t : ℂ) := ite_eq_left ⟨h4, hD3⟩
  have hstep1 : (orientRamanujanSum n t : ℂ) =
      ∑ d' ∈ (n / 4).divisors,
        auxSineSum (4 * d') t *
          (ArithmeticFunction.directMoebius powTwoSet ((n / 4) / d') : ℂ) := by
    rw [← hgn, hinv]
    have hcongr :
        ∑ d ∈ n.divisors, F d * (ArithmeticFunction.directMoebius powTwoSet (n / d) : ℂ) =
          ∑ d ∈ n.divisors with 4 ∣ d,
            auxSineSum d t * (ArithmeticFunction.directMoebius powTwoSet (n / d) : ℂ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_D3 := oddDivisorsMod_empty_of_dvd hn (Nat.dvd_of_mem_divisors hd) hD3
      have hFd : F d = if 4 ∣ d then auxSineSum d t else 0 :=
        sum_odd_orientRamanujanSum_eq_ite (Nat.pos_of_mem_divisors hd) hd_D3 t
      rw [hFd]
      split_ifs <;> simp
    rw [hcongr]
    symm
    refine Finset.sum_bij (fun d' _ ↦ 4 * d') ?_ ?_ ?_ ?_
    · intro d' hd'
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hn.ne'⟩, dvd_mul_right 4 d'⟩
      calc 4 * d' ∣ 4 * (n / 4) := mul_dvd_mul_left 4 (Nat.dvd_of_mem_divisors hd')
        _ = n := Nat.mul_div_cancel' h4
    · intro _ _ _ _ heq; omega
    · intro d hd
      obtain ⟨hd_mem, ⟨d', rfl⟩⟩ := Finset.mem_filter.mp hd
      have hd_dvd : 4 * d' ∣ 4 * (n / 4) := by
        rw [Nat.mul_div_cancel' h4]; exact Nat.dvd_of_mem_divisors hd_mem
      exact ⟨d', Nat.mem_divisors.mpr
        ⟨(mul_dvd_mul_iff_left (by decide : 4 ≠ 0)).mp hd_dvd, hn4_pos.ne'⟩, rfl⟩
    · intro d' _; rw [Nat.div_div_eq_div_mul]
  have hstep2 : (orientRamanujanSum n t : ℂ) =
      ∑ d' ∈ δ.divisors,
        if Odd (t / d') then
          (-1 : ℂ) ^ ((t - d') / (2 * d')) * ((2 * d' : ℕ) : ℂ) *
            (ArithmeticFunction.directMoebius powTwoSet ((n / 4) / d') : ℂ)
        else 0 := by
    rw [hstep1]
    have hsub : δ.divisors ⊆ (n / 4).divisors := Nat.divisors_subset_of_dvd hn4_pos.ne' hδ_dvd_n4
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d' hd' ↦ ?_
      have hd'_pos := Nat.pos_of_mem_divisors hd'
      have hd'_dvd_δ : d' ∣ δ := Nat.dvd_of_mem_divisors hd'
      have hd'_dvd_gcd : d' ∣ Nat.gcd (n / 4) t := hδ_def ▸ hd'_dvd_δ
      rw [auxSineSum_four_mul_eq_ite hd'_pos (hd'_dvd_δ.trans hδ_dvd_n4) t]
      by_cases hodd : Odd (t / d')
      · rw [ite_eq_left ⟨hd'_dvd_gcd, hodd⟩, ite_eq_left hodd]
      · rw [ite_eq_right (fun h ↦ hodd h.2), ite_eq_right hodd, zero_mul]
    · intro d' hd' hnot
      have hd'_pos := Nat.pos_of_mem_divisors hd'
      have hd'_dvd_n4 := Nat.dvd_of_mem_divisors hd'
      have hndvd : ¬ d' ∣ Nat.gcd (n / 4) t := fun h ↦
        hnot (Nat.mem_divisors.mpr ⟨hδ_def.symm ▸ h, hδ_pos.ne'⟩)
      rw [auxSineSum_four_mul_eq_ite hd'_pos hd'_dvd_n4 t, ite_eq_right (fun h ↦ hndvd h.1),
        zero_mul]
  have hstep3 : (orientRamanujanSum n t : ℂ) =
      2 * (δ : ℂ) * (ArithmeticFunction.directMoebius powTwoSet n_t : ℂ) *
        ∑ e ∈ δ.divisors with Odd (t * e / δ) ∧ Nat.Coprime n_t e,
          (-1 : ℂ) ^ ((t * e - δ) / (2 * δ)) *
            ((ArithmeticFunction.directMoebius powTwoSet e : ℂ) / (e : ℂ)) := by
    rw [hstep2, sum_divisors_div hδ_pos, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he_dvd : e ∣ δ := Nat.dvd_of_mem_divisors he
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    have hd'_pos : 0 < δ / e := Nat.div_pos (Nat.le_of_dvd hδ_pos he_dvd) he_pos
    have hed'_eq : δ / e * e = δ := Nat.div_mul_cancel he_dvd
    have hdiv_t : t / (δ / e) = t * e / δ := by
      obtain ⟨k, hk⟩ := hδ_dvd_t
      have ht_eq : t = (δ / e) * (k * e) := by
        calc t = δ * k := hk
          _ = (δ / e * e) * k := by rw [hed'_eq]
          _ = (δ / e) * (k * e) := by ring
      rw [ht_eq, Nat.mul_div_cancel_left _ hd'_pos,
        show (δ / e) * (k * e) * e = δ * (k * e) by nlinarith [hed'_eq],
        Nat.mul_div_cancel_left _ hδ_pos]
    have hdiv_exp : (t - δ / e) / (2 * (δ / e)) = (t * e - δ) / (2 * δ) := by
      rw [← Nat.mul_div_mul_right (t - δ / e) (2 * (δ / e)) he_pos,
        Nat.mul_sub_right_distrib, hed'_eq, mul_assoc, hed'_eq]
    have hdiv_n4 : (n / 4) / (δ / e) = n_t * e := by
      have hn4_eq : n / 4 = (δ / e) * (n_t * e) := by
        calc n / 4 = δ * n_t := by rw [hnt_eq, Nat.mul_div_cancel' hδ_dvd_n4]
          _ = (δ / e * e) * n_t := by rw [hed'_eq]
          _ = (δ / e) * (n_t * e) := by ring
      rw [hn4_eq, Nat.mul_div_cancel_left _ hd'_pos]
    rw [hdiv_t, hdiv_exp, hdiv_n4, directMoebius_powTwo_mul]
    by_cases hodd : Odd (t * e / δ) <;> by_cases hcop : Nat.Coprime n_t e
    · rw [ite_eq_left hodd, ite_eq_left hcop, ite_eq_left ⟨hodd, hcop⟩]
      have heC : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
      have hd'C : ((δ / e : ℕ) : ℂ) = (δ : ℂ) / (e : ℂ) := by
        rw [eq_div_iff heC]; exact_mod_cast hed'_eq
      rw [Nat.cast_mul, Nat.cast_ofNat, Int.cast_mul, hd'C]
      ring
    · rw [ite_eq_left hodd, ite_eq_right hcop, ite_eq_right (fun h ↦ hcop h.2)]
      simp
    · rw [ite_eq_right hodd, ite_eq_right (fun h ↦ hodd h.1)]
    · rw [ite_eq_right hodd, ite_eq_right (fun h ↦ hodd h.1)]
  apply Complex.ofReal_injective
  rw [hstep3]
  push_cast
  rfl

/-- Specialization of `orientRamanujanSum_eq_sum_moebius` when `gcd(n / 4, t) = 1`:
`s_n(t) = (-1)^((t - 1) / 2) * 2 * μ_P(n / 4)` for odd `t`, and `0` for even `t`. -/
theorem orientRamanujanSum_of_coprime_div_four {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hD3 : oddDivisorsMod n 3 = ∅) {t : ℕ} (hcop : Nat.Coprime (n / 4) t) :
    orientRamanujanSum n t =
      if Odd t then
        (-1 : ℝ) ^ ((t - 1) / 2) * 2 * (ArithmeticFunction.directMoebius powTwoSet (n / 4) : ℝ)
      else 0 := by
  rw [orientRamanujanSum_eq_sum_moebius hn h4 hD3 t, hcop.gcd_eq_one, mul_one, Nat.divisors_one]
  by_cases ht : Odd t
  · have hfil : ({1} : Finset ℕ).filter
        (fun e ↦ Odd (t * e / 1) ∧ Nat.Coprime (n / 4) e) = {1} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      simp [ht]
    have hmu1 : ArithmeticFunction.directMoebius powTwoSet 1 = 1 := by
      rw [directMoebius_powTwo_eval]; simp
    rw [ite_eq_left ht, hfil, Finset.sum_singleton, hmu1]
    simp only [Nat.cast_one, mul_one, Int.cast_one, div_one]
    ring
  · have hfil : ({1} : Finset ℕ).filter
        (fun e ↦ Odd (t * e / 1) ∧ Nat.Coprime (n / 4) e) = ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl hodd _
      exact ht (by simpa using hodd)
    rw [ite_eq_right ht, hfil, Finset.sum_empty, mul_zero]

private lemma odd_of_dvd_odd {a b : ℕ} (hab : a ∣ b) (hb : Odd b) : Odd a := by
  rw [Nat.odd_iff] at hb ⊢
  by_contra h
  have : 2 ∣ b := dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) hab
  omega

private lemma mod_four_eq_one_of_dvd_odd {m d : ℕ} (hm : Odd m)
    (hD3 : oddDivisorsMod (4 * m) 3 = ∅) (hdm : d ∣ m) :
    d % 4 = 1 := by
  have hd_odd : Odd d := odd_of_dvd_odd hdm hm
  have := Nat.odd_iff.mp hd_odd
  by_contra hne1
  have h4m_ne : 4 * m ≠ 0 := by have := hm.pos; omega
  have hmem : d ∈ oddDivisorsMod (4 * m) 3 :=
    mem_oddDivisorsMod.mpr ⟨hdm.trans (dvd_mul_left m 4), h4m_ne, by omega⟩
  rw [hD3] at hmem
  exact Finset.notMem_empty d hmem

/-- Specialization of `orientRamanujanSum_eq_sum_moebius` to `n = 4 * m` with `m` odd and
`D_{4m}^3 = ∅`: `s_{4m}(t) = (-1)^((t - 1) / 2) * 2 * c_m(t)` for odd `t`, and `0` for even `t`.
-/
theorem orientRamanujanSum_four_mul_odd {m : ℕ} (hm : Odd m)
    (hD3 : oddDivisorsMod (4 * m) 3 = ∅) (t : ℕ) :
    orientRamanujanSum (4 * m) t =
      if Odd t then (-1 : ℝ) ^ ((t - 1) / 2) * 2 * (Nat.ramanujanSum m t : ℝ) else 0 := by
  have hm_pos : 0 < m := hm.pos
  have h4m_pos : 0 < 4 * m := by omega
  have h4_dvd : 4 ∣ 4 * m := dvd_mul_right 4 m
  rw [orientRamanujanSum_eq_sum_moebius h4m_pos h4_dvd hD3 t,
    Nat.mul_div_cancel_left m (by decide : 0 < 4)]
  set δ := Nat.gcd m t with hδ_def
  set n_t := m / δ with hnt_def
  rw [Nat.mul_div_mul_left m δ (by decide : 0 < 4)]
  have hδ_pos : 0 < δ := Nat.gcd_pos_of_pos_left t hm_pos
  have hδ_dvd_m : δ ∣ m := Nat.gcd_dvd_left m t
  have hδ_dvd_t : δ ∣ t := Nat.gcd_dvd_right m t
  have hδ_odd : Odd δ := odd_of_dvd_odd hδ_dvd_m hm
  have hnt_odd : Odd n_t := odd_of_dvd_odd (Nat.div_dvd_of_dvd hδ_dvd_m) hm
  by_cases ht : Odd t
  · rw [ite_eq_left ht]
    have hδ_mod1 : δ % 4 = 1 := mod_four_eq_one_of_dvd_odd hm hD3 hδ_dvd_m
    obtain ⟨k, hk⟩ := hδ_dvd_t
    have hk_odd : Odd k := (Nat.odd_mul.mp (hk ▸ ht)).2
    have hfil : δ.divisors.filter (fun e ↦ Odd (t * e / δ) ∧ Nat.Coprime n_t e) =
        δ.divisors.filter (Nat.Coprime n_t) := by
      ext e
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro he
      have he_odd : Odd e := odd_of_dvd_odd ((Nat.dvd_of_mem_divisors he).trans hδ_dvd_m) hm
      have hte : Odd (t * e / δ) := by
        rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hδ_pos]; exact hk_odd.mul he_odd
      simp [hte]
    have hmu_nt : ArithmeticFunction.directMoebius powTwoSet n_t =
        ArithmeticFunction.moebius n_t := by
      rw [directMoebius_powTwo_eval, ite_eq_right (Nat.not_even_iff_odd.mpr hnt_odd)]
    rw [hfil, hmu_nt]
    have hsum_sign :
        ∑ e ∈ δ.divisors with Nat.Coprime n_t e,
            (-1 : ℝ) ^ ((t * e - δ) / (2 * δ)) *
              ((ArithmeticFunction.directMoebius powTwoSet e : ℝ) / (e : ℝ)) =
          (-1 : ℝ) ^ ((t - 1) / 2) *
            ∑ e ∈ δ.divisors with Nat.Coprime n_t e,
              ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he_dvd_δ : e ∣ δ := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
      have he_odd : Odd e := odd_of_dvd_odd (he_dvd_δ.trans hδ_dvd_m) hm
      have he_mod1 : e % 4 = 1 := mod_four_eq_one_of_dvd_odd hm hD3 (he_dvd_δ.trans hδ_dvd_m)
      have hmu_e : ArithmeticFunction.directMoebius powTwoSet e =
          ArithmeticFunction.moebius e := by
        rw [directMoebius_powTwo_eval, ite_eq_right (Nat.not_even_iff_odd.mpr he_odd)]
      have hexp : (t * e - δ) / (2 * δ) = (k * e - 1) / 2 := by
        have hsub : t * e - δ = δ * (k * e - 1) := by
          rw [hk, mul_assoc, Nat.mul_sub_left_distrib, mul_one]
        rw [hsub, mul_comm 2 δ, Nat.mul_div_mul_left _ 2 hδ_pos]
      have hmod_ke : (k * e) % 4 = t % 4 := by
        have ht_mod : t % 4 = k % 4 := by
          rw [hk, Nat.mul_mod, hδ_mod1, one_mul, Nat.mod_mod]
        rw [Nat.mul_mod, he_mod1, mul_one, Nat.mod_mod, ht_mod]
      have hsign : (-1 : ℝ) ^ ((t * e - δ) / (2 * δ)) = (-1 : ℝ) ^ ((t - 1) / 2) := by
        rw [hexp]
        have := Nat.odd_iff.mp ht
        rcases (show t % 4 = 1 ∨ t % 4 = 3 by omega) with h1 | h3
        · rw [Even.neg_one_pow ⟨(k * e) / 4, by omega⟩, Even.neg_one_pow ⟨t / 4, by omega⟩]
        · rw [Odd.neg_one_pow ⟨(k * e) / 4, by omega⟩, Odd.neg_one_pow ⟨t / 4, by omega⟩]
      rw [hmu_e, hsign]
    have hram :
        (Nat.ramanujanSum m t : ℝ) =
          (δ : ℝ) * (ArithmeticFunction.moebius n_t : ℝ) *
            ∑ e ∈ δ.divisors with Nat.Coprime n_t e,
              ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) := by
      rw [Nat.ramanujanSum_def, Int.cast_sum, sum_divisors_div hδ_pos, Finset.mul_sum,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he_dvd : e ∣ δ := Nat.dvd_of_mem_divisors he
      have he_pos : 0 < e := Nat.pos_of_mem_divisors he
      have hd'_pos : 0 < δ / e := Nat.div_pos (Nat.le_of_dvd hδ_pos he_dvd) he_pos
      have hed'_eq : δ / e * e = δ := Nat.div_mul_cancel he_dvd
      have hm_div : m / (δ / e) = n_t * e := by
        have hm_eq : m = (δ / e) * (n_t * e) := by
          calc m = δ * n_t := by rw [hnt_def, Nat.mul_div_cancel' hδ_dvd_m]
            _ = (δ / e * e) * n_t := by rw [hed'_eq]
            _ = (δ / e) * (n_t * e) := by ring
        rw [hm_eq, Nat.mul_div_cancel_left _ hd'_pos]
      rw [hm_div, moebius_mul_eq_ite_coprime]
      by_cases hcop : Nat.Coprime n_t e
      · rw [ite_eq_left hcop, ite_eq_left hcop]
        have heR : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
        have hd'R : ((δ / e : ℕ) : ℝ) = (δ : ℝ) / (e : ℝ) := by
          rw [eq_div_iff heR]; exact_mod_cast hed'_eq
        rw [Int.cast_mul, Int.cast_natCast, Int.cast_mul, hd'R]
        ring
      · rw [ite_eq_right hcop, ite_eq_right hcop]; simp
    rw [hsum_sign, hram]
    ring
  · rw [ite_eq_right ht]
    obtain ⟨k, hk⟩ := hδ_dvd_t
    have hk_even : Even k := by
      have ht_even : Even t := Nat.not_odd_iff_even.mp ht
      rw [hk, Nat.even_mul] at ht_even
      exact ht_even.resolve_left (Nat.not_even_iff_odd.mpr hδ_odd)
    have hfil : δ.divisors.filter (fun e ↦ Odd (t * e / δ) ∧ Nat.Coprime n_t e) = ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hodd _
      rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hδ_pos] at hodd
      exact Nat.not_even_iff_odd.mpr hodd (hk_even.mul_right e)
    rw [hfil, Finset.sum_empty, mul_zero]

end SineSumFormula

/-! ### 4. Concrete Numerical Witnesses -/

section Witnesses

private lemma directMoebius_powTwo_one :
    ArithmeticFunction.directMoebius powTwoSet 1 = 1 := by
  rw [directMoebius_powTwo_eval]; simp

private lemma directMoebius_powTwo_five :
    ArithmeticFunction.directMoebius powTwoSet 5 = -1 := by
  rw [directMoebius_powTwo_eval, ite_eq_right (by decide : ¬ Even 5),
    ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5)]

/-- Concrete evaluation `s_4(1) = 2` via the coprime specialization of the Möbius formula. -/
theorem orientRamanujanSum_four_one : orientRamanujanSum 4 1 = 2 := by
  have hD3 : oddDivisorsMod 4 3 = ∅ := by rw [oddDivisorsMod_def]; decide
  rw [orientRamanujanSum_of_coprime_div_four (by decide) (by decide) hD3 (by decide),
    ite_eq_left (by decide : Odd 1), show 4 / 4 = 1 by decide, directMoebius_powTwo_one]
  norm_num

/-- Concrete evaluation `s_{20}(1) = -2` via the coprime specialization of the Möbius formula. -/
theorem orientRamanujanSum_twenty_one : orientRamanujanSum 20 1 = -2 := by
  have hD3 : oddDivisorsMod 20 3 = ∅ := by rw [oddDivisorsMod_def]; decide
  rw [orientRamanujanSum_of_coprime_div_four (by decide) (by decide) hD3 (by decide),
    ite_eq_left (by decide : Odd 1), show 20 / 4 = 5 by decide, directMoebius_powTwo_five]
  norm_num

/-- Concrete even-frequency vanishing `s_{20}(2) = 0`. -/
theorem orientRamanujanSum_twenty_two : orientRamanujanSum 20 2 = 0 := by
  have hD3 : oddDivisorsMod (4 * 5) 3 = ∅ := by rw [oddDivisorsMod_def]; decide
  have h := orientRamanujanSum_four_mul_odd (m := 5) (by decide) hD3 2
  rw [ite_eq_right (by decide : ¬ Odd 2)] at h
  exact h

/-- Concrete sign-flip evaluation `s_{20}(3) = 2` at `t ≡ 3 (mod 4)`. -/
theorem orientRamanujanSum_twenty_three : orientRamanujanSum 20 3 = 2 := by
  have hD3 : oddDivisorsMod 20 3 = ∅ := by rw [oddDivisorsMod_def]; decide
  rw [orientRamanujanSum_of_coprime_div_four (by decide) (by decide) hD3 (by decide),
    ite_eq_left (by decide : Odd 3), show 20 / 4 = 5 by decide, directMoebius_powTwo_five]
  norm_num

/-- Concrete evaluation `s_{20}(5) = 8` via the odd-quotient Ramanujan-sum corollary. -/
theorem orientRamanujanSum_twenty_five : orientRamanujanSum 20 5 = 8 := by
  have hD3 : oddDivisorsMod (4 * 5) 3 = ∅ := by rw [oddDivisorsMod_def]; decide
  have h := orientRamanujanSum_four_mul_odd (m := 5) (by decide) hD3 5
  have hram : Nat.ramanujanSum 5 5 = 4 := by
    rw [Nat.ramanujanSum_def, show Nat.gcd 5 5 = 5 by decide,
      show (5 : ℕ).divisors = {1, 5} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 5),
      show 5 / 1 = 5 by decide, show 5 / 5 = 1 by decide,
      ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5),
      ArithmeticFunction.moebius_apply_one]
    norm_num
  rw [show (20 : ℕ) = 4 * 5 by decide, h, ite_eq_left (by decide : Odd 5), hram]
  norm_num

/-- Concrete composite even-quotient evaluation `s_{40}(10) = 16` directly exercising the general
Möbius inversion formula with `n / 4 = 10` even and `gcd(10, 10) = 10`. -/
theorem orientRamanujanSum_forty_ten : orientRamanujanSum 40 10 = 16 := by
  have hD3 : oddDivisorsMod 40 3 = ∅ := by rw [oddDivisorsMod_def]; decide
  rw [orientRamanujanSum_eq_sum_moebius (by decide) (by decide) hD3 10]
  have hgcd : Nat.gcd (40 / 4) 10 = 10 := by decide
  have hfil : (10 : ℕ).divisors.filter
      (fun e ↦ Odd (10 * e / 10) ∧ Nat.Coprime (40 / (4 * 10)) e) = {1, 5} := by
    decide
  rw [hgcd, hfil, Finset.sum_pair (by decide : (1 : ℕ) ≠ 5),
    show 40 / (4 * 10) = 1 by decide, directMoebius_powTwo_one, directMoebius_powTwo_five]
  norm_num

end Witnesses

end Papers.arxiv_2106_01261
