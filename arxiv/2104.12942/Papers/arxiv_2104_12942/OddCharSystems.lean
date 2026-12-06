module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqiang Wang, Dabin Zheng, "Several
   classes of PcN power functions over finite fields", arXiv:2104.12942 (v1),
   https://arxiv.org/abs/2104.12942. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Nat.PadicValNat
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.FieldTheory.Finite.PowerGcd
import Papers.arxiv_2104_12942.OddCharHelpers
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Quadratic-Plus-Frobenius Systems (I)–(IV) Over Finite Fields

This module formalizes the four quadratic-plus-Frobenius systems (I)–(IV) over $(K^\times)^2$ used
by Wang and Zheng in the classification of $(-1)$-$\mathrm{PcN}$ power functions over
odd-characteristic finite fields $\mathbb{F}_{p^m}$:

1. **Systems (I)–(IV) and solution counts**:
   - `SystemI`, `SystemII`, `SystemIII`, `SystemIV` and their solution counts
     `systemISolCount`, `systemIISolCount`, `systemIIISolCount`, `systemIVSolCount` in
     $(K^\times)^2$.
2. **Solution count dichotomy and mutual exclusivity ($p^k \equiv p^m \equiv 3 \pmod{4}$)**:
   - `systemISolCount_eq_zero_or_four`, `systemIISolCount_eq_zero_or_four`,
     `systemIIISolCount_eq_zero_or_four`, `systemIVSolCount_eq_zero_or_four`, and
     `systemSolCount_eq_zero_of_eq_pm_one`: each system has either $0$ or $4$ solutions, and $0$
     solutions when $b = \pm 1$.
   - `systems_mutually_exclusive`: no two distinct systems among (I)–(IV) admit solutions
     simultaneously in $(K^\times)^2$.

## Main declarations

- `SystemI`, `SystemII`, `SystemIII`, `SystemIV`
- `systemISolCount`, `systemIISolCount`, `systemIIISolCount`, `systemIVSolCount`
- `systemISolCount_eq_zero_or_four`, `systemIISolCount_eq_zero_or_four`,
  `systemIIISolCount_eq_zero_or_four`, `systemIVSolCount_eq_zero_or_four`,
  `systemSolCount_eq_zero_of_eq_pm_one`, `systems_mutually_exclusive`

## Source correspondence

- `main.tex` (Section 4):
  - Eq. (5): `SystemI`, `SystemII`, `SystemIII`, `SystemIV`,
    `systemISolCount`, `systemIISolCount`, `systemIIISolCount`, `systemIVSolCount`.
  - Lemma 14: `systemISolCount_eq_zero_or_four`, `systemIISolCount_eq_zero_or_four`,
    `systemIIISolCount_eq_zero_or_four`, `systemIVSolCount_eq_zero_or_four`,
    `systemSolCount_eq_zero_of_eq_pm_one`.
  - Lemma 15: `systems_mutually_exclusive`.

## Formalization Notes

None in this module (see `Papers/arxiv_2104_12942/Errata.lean` for paper-level errata items).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2104_12942

/-!
### Systems (I)–(IV) and solution-count lemmas
-/

section SystemsItoIV

/-- System (I) over $K^\times \times K^\times$:
$x^2 + y^2 = 1$ and $x^{p^k + 1} - y^{p^k + 1} = -b^{(p^k + 1)/2}$. -/
@[expose, nolint defsWithUnderscore]
def SystemI (p k : ℕ) {K : Type*} [Field K] (b : K) (xy : Kˣ × Kˣ) : Prop :=
  (xy.1 : K) ^ 2 + (xy.2 : K) ^ 2 = 1 ∧
    (xy.1 : K) ^ (p ^ k + 1) - (xy.2 : K) ^ (p ^ k + 1) = -b ^ ((p ^ k + 1) / 2)

/-- Definitional unfolding of `SystemI`. -/
theorem systemI_def (p k : ℕ) {K : Type*} [Field K] (b : K) (xy : Kˣ × Kˣ) :
    SystemI p k b xy =
      ((xy.1 : K) ^ 2 + (xy.2 : K) ^ 2 = 1 ∧
        (xy.1 : K) ^ (p ^ k + 1) - (xy.2 : K) ^ (p ^ k + 1) = -b ^ ((p ^ k + 1) / 2)) :=
  rfl

/-- System (II) over $K^\times \times K^\times$:
$x^2 - y^2 = 1$ and $x^{p^k + 1} + y^{p^k + 1} = -b^{(p^k + 1)/2}$. -/
@[expose, nolint defsWithUnderscore]
def SystemII (p k : ℕ) {K : Type*} [Field K] (b : K) (xy : Kˣ × Kˣ) : Prop :=
  (xy.1 : K) ^ 2 - (xy.2 : K) ^ 2 = 1 ∧
    (xy.1 : K) ^ (p ^ k + 1) + (xy.2 : K) ^ (p ^ k + 1) = -b ^ ((p ^ k + 1) / 2)

/-- Definitional unfolding of `SystemII`. -/
theorem systemII_def (p k : ℕ) {K : Type*} [Field K] (b : K) (xy : Kˣ × Kˣ) :
    SystemII p k b xy =
      ((xy.1 : K) ^ 2 - (xy.2 : K) ^ 2 = 1 ∧
        (xy.1 : K) ^ (p ^ k + 1) + (xy.2 : K) ^ (p ^ k + 1) = -b ^ ((p ^ k + 1) / 2)) :=
  rfl

/-- System (III) over $K^\times \times K^\times$:
$x^2 - y^2 = -1$ and $x^{p^k + 1} + y^{p^k + 1} = b^{(p^k + 1)/2}$. -/
@[expose, nolint defsWithUnderscore]
def SystemIII (p k : ℕ) {K : Type*} [Field K] (b : K) (xy : Kˣ × Kˣ) : Prop :=
  (xy.1 : K) ^ 2 - (xy.2 : K) ^ 2 = -1 ∧
    (xy.1 : K) ^ (p ^ k + 1) + (xy.2 : K) ^ (p ^ k + 1) = b ^ ((p ^ k + 1) / 2)

/-- Definitional unfolding of `SystemIII`. -/
theorem systemIII_def (p k : ℕ) {K : Type*} [Field K] (b : K) (xy : Kˣ × Kˣ) :
    SystemIII p k b xy =
      ((xy.1 : K) ^ 2 - (xy.2 : K) ^ 2 = -1 ∧
        (xy.1 : K) ^ (p ^ k + 1) + (xy.2 : K) ^ (p ^ k + 1) = b ^ ((p ^ k + 1) / 2)) :=
  rfl

/-- System (IV) over $K^\times \times K^\times$:
$x^2 + y^2 = -1$ and $x^{p^k + 1} - y^{p^k + 1} = b^{(p^k + 1)/2}$. -/
@[expose, nolint defsWithUnderscore]
def SystemIV (p k : ℕ) {K : Type*} [Field K] (b : K) (xy : Kˣ × Kˣ) : Prop :=
  (xy.1 : K) ^ 2 + (xy.2 : K) ^ 2 = -1 ∧
    (xy.1 : K) ^ (p ^ k + 1) - (xy.2 : K) ^ (p ^ k + 1) = b ^ ((p ^ k + 1) / 2)

/-- Definitional unfolding of `SystemIV`. -/
theorem systemIV_def (p k : ℕ) {K : Type*} [Field K] (b : K) (xy : Kˣ × Kˣ) :
    SystemIV p k b xy =
      ((xy.1 : K) ^ 2 + (xy.2 : K) ^ 2 = -1 ∧
        (xy.1 : K) ^ (p ^ k + 1) - (xy.2 : K) ^ (p ^ k + 1) = b ^ ((p ^ k + 1) / 2)) :=
  rfl

/-- Number of solutions $(x, y) \in (K^\times)^2$ to System (I). -/
@[expose, nolint defsWithUnderscore]
noncomputable def systemISolCount (p k : ℕ) {K : Type*} [Field K] (b : K) : ℕ :=
  Nat.card { xy : Kˣ × Kˣ // SystemI p k b xy }

/-- Definitional unfolding of `systemISolCount`. -/
theorem systemISolCount_def (p k : ℕ) {K : Type*} [Field K] (b : K) :
    systemISolCount p k b = Nat.card { xy : Kˣ × Kˣ // SystemI p k b xy } :=
  rfl

/-- Number of solutions $(x, y) \in (K^\times)^2$ to System (II). -/
@[expose, nolint defsWithUnderscore]
noncomputable def systemIISolCount (p k : ℕ) {K : Type*} [Field K] (b : K) : ℕ :=
  Nat.card { xy : Kˣ × Kˣ // SystemII p k b xy }

/-- Definitional unfolding of `systemIISolCount`. -/
theorem systemIISolCount_def (p k : ℕ) {K : Type*} [Field K] (b : K) :
    systemIISolCount p k b = Nat.card { xy : Kˣ × Kˣ // SystemII p k b xy } :=
  rfl

/-- Number of solutions $(x, y) \in (K^\times)^2$ to System (III). -/
@[expose, nolint defsWithUnderscore]
noncomputable def systemIIISolCount (p k : ℕ) {K : Type*} [Field K] (b : K) : ℕ :=
  Nat.card { xy : Kˣ × Kˣ // SystemIII p k b xy }

/-- Definitional unfolding of `systemIIISolCount`. -/
theorem systemIIISolCount_def (p k : ℕ) {K : Type*} [Field K] (b : K) :
    systemIIISolCount p k b = Nat.card { xy : Kˣ × Kˣ // SystemIII p k b xy } :=
  rfl

/-- Number of solutions $(x, y) \in (K^\times)^2$ to System (IV). -/
@[expose, nolint defsWithUnderscore]
noncomputable def systemIVSolCount (p k : ℕ) {K : Type*} [Field K] (b : K) : ℕ :=
  Nat.card { xy : Kˣ × Kˣ // SystemIV p k b xy }

/-- Definitional unfolding of `systemIVSolCount`. -/
theorem systemIVSolCount_def (p k : ℕ) {K : Type*} [Field K] (b : K) :
    systemIVSolCount p k b = Nat.card { xy : Kˣ × Kˣ // SystemIV p k b xy } :=
  rfl

private lemma pow_half_eq_one_iff_of_modEq_three {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hk3 : p ^ k ≡ 3 [MOD 4]) (hm3 : p ^ m ≡ 3 [MOD 4]) (b : K) :
    b ^ ((p ^ k + 1) / 2) = 1 ↔ b = 1 ∨ b = -1 := by
  have he_even : Even ((p ^ k + 1) / 2) := even_pow_add_one_div_two_of_modEq_three hp hp2 hk3
  have he_pos : 0 < (p ^ k + 1) / 2 := by
    have hm_val : p ^ k % 4 = 3 := hk3
    have : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    omega
  refine ⟨fun h1 ↦ ?_, fun hb ↦ ?_⟩
  · have hb0 : b ≠ 0 := by rintro rfl; rw [zero_pow he_pos.ne'] at h1; exact zero_ne_one h1
    let u : Kˣ := Units.mk0 b hb0
    have hu_e : u ^ ((p ^ k + 1) / 2) = 1 := Units.ext h1
    have hu_m : u ^ (p ^ m - 1) = 1 := by rw [← hK]; exact units_pow_natCard_sub_one_eq_one u
    have hgcd : Nat.gcd ((p ^ k + 1) / 2) (p ^ m - 1) = 2 := by
      have hg := Nat.gcd_pow_add_one_div_two_pow_sub_one hp hp2 hk hm
      have hvk := padicValNat_two_eq_zero_of_modEq_three hp hp2 hk hk3
      have hvm := padicValNat_two_eq_zero_of_modEq_three hp hp2 hm hm3
      have h4 : 4 ∣ p ^ k + 1 := by
        have h3' : p ^ k % 4 = 3 := hk3
        exact ⟨(p ^ k + 1) / 4, by omega⟩
      rw [hvk, hvm, ite_eq_left le_rfl, ite_eq_left h4] at hg
      exact hg
    have hu2 : u ^ 2 = 1 := by
      rw [← hgcd, ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
      exact ⟨orderOf_dvd_iff_pow_eq_one.mpr hu_e, orderOf_dvd_iff_pow_eq_one.mpr hu_m⟩
    have hsq : (u : K) ^ 2 = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu2
    rcases sq_eq_one_iff.mp hsq with h | h
    · left; exact h
    · right; exact h
  · rcases hb with rfl | rfl
    · exact one_pow _
    · exact he_even.neg_one_pow

private lemma natCard_unit_quad_eq_zero_or_four {R : Type*} [Field R]
    (hneg1 : (-1 : R) ≠ 1) {A B : ℕ} (hA_even : Even A) (hB_even : Even B)
    (hAB : Nat.gcd A B = 2) {ε : Rˣ} (hε : ε ^ 2 = 1) (c : R) :
    (Nat.card { u : Rˣ // u ^ B = ε ∧ u ^ 4 ≠ 1 ∧
        ((u ^ A : Rˣ) : R) ^ 2 + 2 * c * ((u ^ A : Rˣ) : R) + 1 = 0 } = 0 ∨
      Nat.card { u : Rˣ // u ^ B = ε ∧ u ^ 4 ≠ 1 ∧
        ((u ^ A : Rˣ) : R) ^ 2 + 2 * c * ((u ^ A : Rˣ) : R) + 1 = 0 } = 4) ∧
    ((c = 1 ∨ c = -1) →
      Nat.card { u : Rˣ // u ^ B = ε ∧ u ^ 4 ≠ 1 ∧
        ((u ^ A : Rˣ) : R) ^ 2 + 2 * c * ((u ^ A : Rˣ) : R) + 1 = 0 } = 0) := by
  let S := { u : Rˣ // u ^ B = ε ∧ u ^ 4 ≠ 1 ∧
    ((u ^ A : Rˣ) : R) ^ 2 + 2 * c * ((u ^ A : Rˣ) : R) + 1 = 0 }
  have h_pm : (c = 1 ∨ c = -1) → IsEmpty S := by
    rintro (rfl | rfl)
    · refine ⟨fun ⟨u, huB, hu4, huq⟩ ↦ hu4 ?_⟩
      have hA1 : (u ^ A : Rˣ) = -1 := Units.ext (add_eq_zero_iff_eq_neg.mp
        (sq_eq_zero_iff.mp (by linear_combination huq : (((u ^ A : Rˣ) : R) + 1) ^ 2 = 0)))
      have hgcd : Nat.gcd (2 * A) (2 * B) = 4 := by rw [Nat.gcd_mul_left, hAB]
      rw [← hgcd, ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
      exact ⟨orderOf_dvd_iff_pow_eq_one.mpr (by rw [mul_comm, pow_mul, hA1, neg_one_sq]),
        orderOf_dvd_iff_pow_eq_one.mpr (by rw [mul_comm, pow_mul, huB, hε])⟩
    · refine ⟨fun ⟨u, huB, hu4, huq⟩ ↦ hu4 ?_⟩
      have hA1 : (u ^ A : Rˣ) = 1 := Units.ext (sub_eq_zero.mp
        (sq_eq_zero_iff.mp (by linear_combination huq : (((u ^ A : Rˣ) : R) - 1) ^ 2 = 0)))
      have hgcd : Nat.gcd (2 * A) (2 * B) = 4 := by rw [Nat.gcd_mul_left, hAB]
      rw [← hgcd, ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
      exact ⟨orderOf_dvd_iff_pow_eq_one.mpr (by rw [mul_comm, pow_mul, hA1, one_pow]),
        orderOf_dvd_iff_pow_eq_one.mpr (by rw [mul_comm, pow_mul, huB, hε])⟩
  refine ⟨?_, fun hc ↦ Nat.card_eq_zero.mpr (Or.inl (h_pm hc))⟩
  by_cases hemp : IsEmpty S
  · left; exact Nat.card_eq_zero.mpr (Or.inl hemp)
  · right
    rw [not_isEmpty_iff] at hemp
    obtain ⟨u₀, hu₀B, hu₀4, hu₀q⟩ := hemp
    have hε_inv : ε⁻¹ = ε := inv_eq_of_mul_eq_one_right (by simpa [sq] using hε)
    have hmem_neg : ∀ u : Rˣ,
        (u ^ B = ε ∧ u ^ 4 ≠ 1 ∧ ((u ^ A : Rˣ) : R) ^ 2 + 2 * c * ((u ^ A : Rˣ) : R) + 1 = 0) →
        ((-u) ^ B = ε ∧ (-u) ^ 4 ≠ 1 ∧
          (((-u) ^ A : Rˣ) : R) ^ 2 + 2 * c * (((-u) ^ A : Rˣ) : R) + 1 = 0) := by
      intro u ⟨hB, h4, hq⟩
      rw [hA_even.neg_pow u, hB_even.neg_pow u, (by decide : Even 4).neg_pow u]
      exact ⟨hB, h4, hq⟩
    have hmem_inv : ∀ u : Rˣ,
        (u ^ B = ε ∧ u ^ 4 ≠ 1 ∧ ((u ^ A : Rˣ) : R) ^ 2 + 2 * c * ((u ^ A : Rˣ) : R) + 1 = 0) →
        ((u⁻¹) ^ B = ε ∧ (u⁻¹) ^ 4 ≠ 1 ∧
          (((u⁻¹) ^ A : Rˣ) : R) ^ 2 + 2 * c * (((u⁻¹) ^ A : Rˣ) : R) + 1 = 0) := by
      intro u ⟨hB, h4, hq⟩
      refine ⟨by rw [inv_pow, hB, hε_inv], fun hinv4 ↦ h4 (by
        have := congrArg Inv.inv hinv4; rwa [inv_pow, inv_inv, inv_one] at this), ?_⟩
      have hγ : ((u ^ A : Rˣ) : R) * (((u⁻¹) ^ A : Rˣ) : R) = 1 := by
        rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
      have hmul : ((u ^ A : Rˣ) : R) ^ 2 *
          ((((u⁻¹) ^ A : Rˣ) : R) ^ 2 + 2 * c * (((u⁻¹) ^ A : Rˣ) : R) + 1) =
          ((u ^ A : Rˣ) : R) ^ 2 + 2 * c * ((u ^ A : Rˣ) : R) + 1 := by
        linear_combination (2 * c * ((u ^ A : Rˣ) : R) + ((u ^ A : Rˣ) : R) *
          (((u⁻¹) ^ A : Rˣ) : R) + 1) * hγ
      rw [hq] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (u ^ A).ne_zero)
    have h0 : u₀ ^ B = ε ∧ u₀ ^ 4 ≠ 1 ∧
        ((u₀ ^ A : Rˣ) : R) ^ 2 + 2 * c * ((u₀ ^ A : Rˣ) : R) + 1 = 0 := ⟨hu₀B, hu₀4, hu₀q⟩
    have h1 := hmem_neg u₀ h0
    have h2 := hmem_inv u₀ h0
    have h3 := hmem_neg u₀⁻¹ h2
    have h4_quad : (u₀ ^ 2) ^ 2 = u₀ ^ 4 := by rw [← pow_mul]
    have hu₀2_ne1 : u₀ ^ 2 ≠ 1 := fun h ↦ hu₀4 (by rw [← h4_quad, h, one_pow])
    have hu₀2_neneg1 : u₀ ^ 2 ≠ -1 := fun h ↦ hu₀4 (by rw [← h4_quad, h, neg_one_sq])
    have h_ne_neg : ∀ w : Rˣ, w ≠ -w := fun w hw ↦
      hneg1 (mul_left_cancel₀ w.ne_zero (by
        have := congrArg Units.val hw; simp only [Units.val_neg] at this; linear_combination -this))
    have hall_or : ∀ u : S, u.1 = u₀ ∨ u.1 = -u₀ ∨ u.1 = u₀⁻¹ ∨ u.1 = -u₀⁻¹ := by
      rintro ⟨u, huB, _, huq⟩
      set γ : R := ((u ^ A : Rˣ) : R)
      set γ₀ : R := ((u₀ ^ A : Rˣ) : R)
      have hdiff : (γ - γ₀) * (γ + γ₀ + 2 * c) = 0 := by linear_combination huq - hu₀q
      rcases mul_eq_zero.mp hdiff with h_eq | h_sum
      · have hA_eq : u ^ A = u₀ ^ A := Units.ext (sub_eq_zero.mp h_eq)
        have hw2 : (u * u₀⁻¹) ^ 2 = 1 := by
          rw [← hAB, ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
          exact ⟨orderOf_dvd_iff_pow_eq_one.mpr (by rw [mul_pow, inv_pow, hA_eq, mul_inv_cancel]),
            orderOf_dvd_iff_pow_eq_one.mpr (by rw [mul_pow, inv_pow, huB, hu₀B, mul_inv_cancel])⟩
        have hsq : ((u * u₀⁻¹ : Rˣ) : R) ^ 2 = 1 := by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hw2
        rcases sq_eq_one_iff.mp hsq with hw1 | hwm1
        · left; exact mul_inv_eq_one.mp (Units.ext hw1)
        · right; left
          have h' : (u : R) * ((u₀⁻¹ : Rˣ) : R) = -1 := hwm1
          have hinv : (u₀ : R) * ((u₀⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u₀
          exact Units.ext (by
            simp only [Units.val_neg]
            linear_combination (u₀ : R) * h' - (u : R) * hinv)
      · have hinv : γ₀ * (((u₀⁻¹) ^ A : Rˣ) : R) = 1 := by
          rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
        have hprod : γ₀ * (γ - (((u₀⁻¹) ^ A : Rˣ) : R)) = 0 := by
          linear_combination γ₀ * h_sum - hu₀q - hinv
        have hA_eq : (u * u₀) ^ A = 1 := by
          rw [mul_pow, Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left
            (u₀ ^ A).ne_zero)), inv_pow, inv_mul_cancel]
        have hw2 : (u * u₀) ^ 2 = 1 := by
          rw [← hAB, ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
          exact ⟨orderOf_dvd_iff_pow_eq_one.mpr hA_eq,
            orderOf_dvd_iff_pow_eq_one.mpr (by rw [mul_pow, huB, hu₀B, ← sq, hε])⟩
        have hsq : ((u * u₀ : Rˣ) : R) ^ 2 = 1 := by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hw2
        rcases sq_eq_one_iff.mp hsq with hw1 | hwm1
        · right; right; left; exact mul_eq_one_iff_eq_inv.mp (Units.ext hw1)
        · right; right; right
          have h' : (u : R) * (u₀ : R) = -1 := hwm1
          have hinv : (u₀ : R) * ((u₀⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u₀
          exact Units.ext (by
            simp only [Units.val_neg]
            linear_combination ((u₀⁻¹ : Rˣ) : R) * h' - (u : R) * hinv)
    let f : Fin 4 → S := fun i ↦ match i with
      | ⟨0, _⟩ => ⟨u₀, h0⟩ | ⟨1, _⟩ => ⟨-u₀, h1⟩
      | ⟨2, _⟩ => ⟨u₀⁻¹, h2⟩ | ⟨3, _⟩ => ⟨-u₀⁻¹, h3⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hval : (f i : Rˣ) = (f j : Rˣ) := congrArg Subtype.val hij
      have hinv : (u₀ : R) * ((u₀⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u₀
      have h_no_inv_neg : u₀ = -u₀⁻¹ → False := fun h' ↦ hu₀2_neneg1
        (Units.ext (by
          have h'' : (u₀ : R) = -((u₀⁻¹ : Rˣ) : R) := by
            simpa [Units.val_neg] using congrArg Units.val h'
          simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
          linear_combination (u₀ : R) * h'' - hinv))
      fin_cases i <;> fin_cases j <;> simp only [f] at hval ⊢ <;>
        first
        | exfalso; exact h_ne_neg u₀ hval
        | exfalso; exact h_ne_neg u₀ hval.symm
        | exfalso; exact h_ne_neg u₀⁻¹ hval
        | exfalso; exact h_ne_neg u₀⁻¹ hval.symm
        | exfalso; exact hu₀2_ne1 (by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr hval)
        | exfalso; exact hu₀2_ne1 (by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr hval.symm)
        | exfalso; exact hu₀2_ne1 (by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr (neg_inj.mp hval))
        | exfalso; exact hu₀2_ne1
            (by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr (neg_inj.mp hval.symm))
        | exfalso; exact h_no_inv_neg hval
        | exfalso; exact h_no_inv_neg hval.symm
        | exfalso; exact h_no_inv_neg (neg_eq_iff_eq_neg.mp hval)
        | exfalso; exact h_no_inv_neg (neg_eq_iff_eq_neg.mp hval.symm)
    have hf_surj : Function.Surjective f := fun u ↦ by
      rcases hall_or u with h | h | h | h
      · exact ⟨⟨0, by decide⟩, Subtype.ext h.symm⟩
      · exact ⟨⟨1, by decide⟩, Subtype.ext h.symm⟩
      · exact ⟨⟨2, by decide⟩, Subtype.ext h.symm⟩
      · exact ⟨⟨3, by decide⟩, Subtype.ext h.symm⟩
    exact (Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)).symm.trans (Nat.card_fin 4)

/-- Parameterization equivalence for Systems (I) and (IV) via `θ = x - y * t` in `QuadExt (-1)`. -/
private noncomputable def systemIOrIVEquiv {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (_hk : 0 < k) (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hk3 : p ^ k ≡ 3 [MOD 4]) (hm3 : p ^ m ≡ 3 [MOD 4]) (isIV : Bool) (b : K) :
    { xy : Kˣ × Kˣ // if isIV then SystemIV p k b xy else SystemI p k b xy } ≃
      { θ : (QuadExt (-1 : K))ˣ //
        θ ^ (p ^ m + 1) = (if isIV then (-1 : (QuadExt (-1 : K))ˣ) else 1) ∧
        θ ^ 4 ≠ 1 ∧
        ((θ ^ (p ^ k - 1) : (QuadExt (-1 : K))ˣ) : QuadExt (-1 : K)) ^ 2 +
          2 * algebraMap K (QuadExt (-1 : K)) (b ^ ((p ^ k + 1) / 2)) *
            ((θ ^ (p ^ k - 1) : (QuadExt (-1 : K))ˣ) : QuadExt (-1 : K)) + 1 = 0 } := by
  have hns : ¬ IsSquare (-1 : K) := not_isSquare_neg_one_of_modEq_three hp hp2 hm hK hm3
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (-1 : K) : K[X])) :=
    ⟨irreducible_X_sq_sub_C hns⟩
  let E := QuadExt (-1 : K)
  let t : E := AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (-1 : K) : K[X])
  have ht2 : t ^ 2 = -1 := by
    have hr : Polynomial.aeval t (Polynomial.X ^ 2 - Polynomial.C (-1 : K) : K[X]) = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp only [map_sub, map_pow, map_neg, map_one, Polynomial.aeval_X, sub_eq_zero] at hr
    exact hr
  have ht_ne : t ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at ht2
    exact zero_ne_one (by linear_combination -ht2 : (0 : E) = 1)
  have hcardE : Nat.card E = p ^ (m * 2) := by rw [quadExt_natCard hns, hK, ← pow_mul]
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hcardE]; exact pow_ne_zero _ hp.ne_zero)
  have hrcE : ringChar E = p := ringChar_eq_of_natCard_eq_pow hp (by omega) hcardE
  have : CharP E p := by
    have hcp : CharP E (ringChar E) := inferInstance; rwa [hrcE] at hcp
  have h2E : (2 : E) ≠ 0 := two_ne_zero_of_odd_prime hp hp2 (by omega) hcardE
  have h4E : (4 : E) ≠ 0 := fun h4 ↦ h2E ((mul_eq_zero.mp (by linear_combination h4 :
    (2 : E) * 2 = 0)).resolve_left h2E)
  have ht4 : t ^ 4 = 1 := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [ht2]
      _ = 1 := by ring
  have ht_pm : t ^ (p ^ m) = -t := by
    have hm_val : p ^ m % 4 = 3 := hm3
    rw [show p ^ m = 4 * (p ^ m / 4) + 3 by omega, pow_add, pow_mul, ht4, one_pow, one_mul,
      show t ^ 3 = t ^ 2 * t by ring, ht2]; ring
  have ht_pk : t ^ (p ^ k) = -t := by
    have hk_val : p ^ k % 4 = 3 := hk3
    rw [show p ^ k = 4 * (p ^ k / 4) + 3 by omega, pow_add, pow_mul, ht4, one_pow, one_mul,
      show t ^ 3 = t ^ 2 * t by ring, ht2]; ring
  have hfrob := frobenius_pow_add_sub_helpers (p := p) (k := k) (E := E) hp
  have h2pow : (2 : E) ^ (p ^ k + 1) = 4 := two_pow_add_one_eq_four hp hp2
  have : ExpChar E p := ExpChar.prime hp
  have h_mem_K : ∀ z : E, z ^ (p ^ m) = z → ∃ a : K, algebraMap K E a = z := fun z hz ↦ by
    rw [← hK] at hz
    exact (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap z).mp hz
  let sgn : E := if isIV then -1 else 1
  have hsgn_sq : sgn ^ 2 = 1 := by cases isIV <;> simp [sgn]
  have hsgn_pm : sgn ^ (p ^ m) = sgn := by
    cases isIV <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte, one_pow]
    exact (hp.odd_of_ne_two hp2).pow.neg_one_pow
  have h2_pm : (2 : E) ^ (p ^ m) = 2 := by
    have := two_pow_add_one_eq_four hp hp2 (k := m) (E := E)
    rw [pow_succ] at this
    apply mul_left_cancel₀ h2E; linear_combination this
  have h_inv_formula : ∀ (x y : K),
      (x ^ 2 + y ^ 2 = (if isIV then -1 else 1)) →
      let θval : E := algebraMap K E x - algebraMap K E y * t
      ∃ (hne : θval ≠ 0),
        (((Units.mk0 θval hne)⁻¹ : Eˣ) : E) =
          sgn * (algebraMap K E x + algebraMap K E y * t) := by
    intro x y hxy
    have hprod : (algebraMap K E x - algebraMap K E y * t) *
        (algebraMap K E x + algebraMap K E y * t) = sgn := by
      calc (algebraMap K E x - algebraMap K E y * t) * (algebraMap K E x + algebraMap K E y * t)
          = algebraMap K E x ^ 2 - algebraMap K E y ^ 2 * t ^ 2 := by ring
        _ = algebraMap K E (x ^ 2 + y ^ 2) := by rw [ht2]; simp [map_add, map_pow]
        _ = sgn := by rw [hxy]; cases isIV <;> simp [sgn]
    have hne : algebraMap K E x - algebraMap K E y * t ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod; cases isIV <;> simp [sgn] at hprod
    refine ⟨hne, ?_⟩
    apply mul_left_cancel₀ hne
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, mul_inv_cancel₀ hne]
    symm
    calc (algebraMap K E x - algebraMap K E y * t) *
          (sgn * (algebraMap K E x + algebraMap K E y * t))
        = sgn * ((algebraMap K E x - algebraMap K E y * t) *
            (algebraMap K E x + algebraMap K E y * t)) := by ring
      _ = sgn * sgn := by rw [hprod]
      _ = sgn ^ 2 := (sq sgn).symm
      _ = 1 := hsgn_sq
  have hk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have ht_pow : t ^ (p ^ k + 1) = 1 := by rw [pow_succ, ht_pk]; linear_combination -ht2
  refine
    { toFun := fun ⟨⟨x, y⟩, hxy⟩ ↦
        have hxy1 : (x : K) ^ 2 + (y : K) ^ 2 = if isIV then -1 else 1 := by
          cases isIV <;> simp only [SystemI, SystemIV, Bool.false_eq_true, ↓reduceIte] at hxy ⊢ <;>
            exact hxy.1
        let θval : E := algebraMap K E (x : K) - algebraMap K E (y : K) * t
        let θ : Eˣ := Units.mk0 θval (h_inv_formula x y hxy1).1
        have hθ_inv : ((θ⁻¹ : Eˣ) : E) =
            sgn * (algebraMap K E (x : K) + algebraMap K E (y : K) * t) :=
          (h_inv_formula x y hxy1).2
        have hx_rep : algebraMap K E (x : K) = ((θ : E) + sgn * ((θ⁻¹ : Eˣ) : E)) / 2 := by
          rw [hθ_inv]; cases isIV <;>
            simp only [θ, sgn, θval, Units.val_mk0, Bool.false_eq_true, ↓reduceIte] <;>
            · field_simp [h2E]; ring
        have hy_rep : algebraMap K E (y : K) = t * ((θ : E) - sgn * ((θ⁻¹ : Eˣ) : E)) / 2 := by
          rw [hθ_inv]; cases isIV <;>
            simp only [θ, sgn, θval, Units.val_mk0, Bool.false_eq_true, ↓reduceIte] <;>
            · field_simp [h2E]; linear_combination 2 * algebraMap K E (y : K) * ht2
        have hθ_pm : θ ^ (p ^ m + 1) = if isIV then (-1 : Eˣ) else 1 := by
          apply Units.ext
          rw [Units.val_pow_eq_pow_val, pow_succ, show (θ : E) = θval from rfl,
            sub_pow_expChar_pow, mul_pow, ht_pm, ← map_pow, ← map_pow, ← hK,
            pow_natCard_eq_self_in_field, pow_natCard_eq_self_in_field]
          have hcalc : (algebraMap K E (x : K) - algebraMap K E (y : K) * -t) *
              (algebraMap K E (x : K) - algebraMap K E (y : K) * t) =
              algebraMap K E ((x : K) ^ 2 + (y : K) ^ 2) := by
            calc (algebraMap K E (x : K) - algebraMap K E (y : K) * -t) *
                  (algebraMap K E (x : K) - algebraMap K E (y : K) * t)
                = algebraMap K E (x : K) ^ 2 - algebraMap K E (y : K) ^ 2 * t ^ 2 := by ring
              _ = algebraMap K E ((x : K) ^ 2 + (y : K) ^ 2) := by
                  rw [ht2]; simp [map_add, map_pow]
          rw [hcalc, hxy1]
          cases isIV <;> simp
        have hθ_4 : θ ^ 4 ≠ 1 := fun h4 ↦ by
          have hsq : ((θ : E) ^ 2 - 1) * ((θ : E) ^ 2 + 1) = 0 := by
            have h4' : (θ : E) ^ 4 = 1 := by
              simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h4
            linear_combination h4'
          have hinv : (θ : E) * ((θ⁻¹ : Eˣ) : E) = 1 := Units.mul_inv θ
          rcases mul_eq_zero.mp hsq with h | h
          · cases isIV <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] at hx_rep hy_rep
            · apply y.ne_zero; apply (algebraMap K E).injective; rw [map_zero, hy_rep]
              have : t * ((θ : E) - 1 * ((θ⁻¹ : Eˣ) : E)) = 0 := by
                linear_combination t * ((θ⁻¹ : Eˣ) : E) * h - t * (θ : E) * hinv
              rw [this, zero_div]
            · apply x.ne_zero; apply (algebraMap K E).injective; rw [map_zero, hx_rep]
              have : (θ : E) + -1 * ((θ⁻¹ : Eˣ) : E) = 0 := by
                linear_combination ((θ⁻¹ : Eˣ) : E) * h - (θ : E) * hinv
              rw [this, zero_div]
          · cases isIV <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] at hx_rep hy_rep
            · apply x.ne_zero; apply (algebraMap K E).injective; rw [map_zero, hx_rep]
              have : (θ : E) + 1 * ((θ⁻¹ : Eˣ) : E) = 0 := by
                linear_combination ((θ⁻¹ : Eˣ) : E) * h - (θ : E) * hinv
              rw [this, zero_div]
            · apply y.ne_zero; apply (algebraMap K E).injective; rw [map_zero, hy_rep]
              have : t * ((θ : E) - -1 * ((θ⁻¹ : Eˣ) : E)) = 0 := by
                linear_combination t * ((θ⁻¹ : Eˣ) : E) * h - t * (θ : E) * hinv
              rw [this, zero_div]
        have hquad : ((θ ^ (p ^ k - 1) : Eˣ) : E) ^ 2 +
            2 * algebraMap K E (b ^ ((p ^ k + 1) / 2)) *
              ((θ ^ (p ^ k - 1) : Eˣ) : E) + 1 = 0 := by
          have hinv1 : (θ : E) * ((θ⁻¹ : Eˣ) : E) = 1 := Units.mul_inv θ
          have hγ1 : ((θ ^ (p ^ k - 1) : Eˣ) : E) = (θ : E) ^ (p ^ k) * ((θ⁻¹ : Eˣ) : E) := by
            calc ((θ ^ (p ^ k - 1) : Eˣ) : E)
                = ((θ ^ (p ^ k - 1) : Eˣ) : E) * ((θ : E) * ((θ⁻¹ : Eˣ) : E)) := by
                  rw [hinv1, mul_one]
              _ = (((θ ^ (p ^ k - 1) : Eˣ) : E) * (θ : E)) * ((θ⁻¹ : Eˣ) : E) := by ring
              _ = (θ : E) ^ (p ^ k) * ((θ⁻¹ : Eˣ) : E) := by
                  rw [Units.val_pow_eq_pow_val, ← pow_succ, Nat.sub_add_cancel hk_pos]
          have hγ2 : (((θ⁻¹ ^ (p ^ k - 1) : Eˣ) : E)) = (θ : E) * ((θ⁻¹ : Eˣ) : E) ^ (p ^ k) := by
            calc (((θ⁻¹ ^ (p ^ k - 1) : Eˣ) : E))
                = (((θ⁻¹ ^ (p ^ k - 1) : Eˣ) : E)) * ((θ : E) * ((θ⁻¹ : Eˣ) : E)) := by
                  rw [hinv1, mul_one]
              _ = (θ : E) * ((((θ⁻¹ ^ (p ^ k - 1) : Eˣ) : E)) * ((θ⁻¹ : Eˣ) : E)) := by ring
              _ = (θ : E) * ((θ⁻¹ : Eˣ) : E) ^ (p ^ k) := by
                  rw [Units.val_pow_eq_pow_val, ← pow_succ, Nat.sub_add_cancel hk_pos]
          have hinv_prod : ((θ ^ (p ^ k - 1) : Eˣ) : E) * ((θ⁻¹ ^ (p ^ k - 1) : Eˣ) : E) = 1 := by
            rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
          have hf2 := (hfrob (θ : E) ((θ⁻¹ : Eˣ) : E)).2
          have h_xy_pow : algebraMap K E ((x : K) ^ (p ^ k + 1) - (y : K) ^ (p ^ k + 1)) =
              sgn * (((θ ^ (p ^ k - 1) : Eˣ) : E) + ((θ⁻¹ ^ (p ^ k - 1) : Eˣ) : E)) / 2 := by
            rw [map_sub, map_pow, map_pow, hx_rep, hy_rep, div_pow, div_pow, mul_pow, ht_pow,
              one_mul, h2pow]
            cases isIV <;>
              simp only [sgn, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
            · rw [← sub_div, hf2, ← hγ1, ← hγ2]; field_simp [h2E, h4E]; ring
            · simp only [← sub_eq_add_neg, sub_neg_eq_add]
              rw [← sub_div, show ((θ : E) - ((θ⁻¹ : Eˣ) : E)) ^ (p ^ k + 1) -
                ((θ : E) + ((θ⁻¹ : Eˣ) : E)) ^ (p ^ k + 1) =
                -(((θ : E) + ((θ⁻¹ : Eˣ) : E)) ^ (p ^ k + 1) -
                  ((θ : E) - ((θ⁻¹ : Eˣ) : E)) ^ (p ^ k + 1)) by ring,
                hf2, ← hγ1, ← hγ2]
              field_simp [h2E, h4E]; ring
          cases isIV <;>
            simp only [SystemI, SystemIV, sgn, Bool.false_eq_true, ↓reduceIte] at hxy h_xy_pow ⊢
          · have h2 : algebraMap K E ((x : K) ^ (p ^ k + 1) - (y : K) ^ (p ^ k + 1)) =
                -algebraMap K E (b ^ ((p ^ k + 1) / 2)) := by rw [hxy.2, map_neg]
            rw [h2] at h_xy_pow; field_simp [h2E] at h_xy_pow
            linear_combination -((θ ^ (p ^ k - 1) : Eˣ) : E) * h_xy_pow - hinv_prod
          · have h2 : algebraMap K E ((x : K) ^ (p ^ k + 1) - (y : K) ^ (p ^ k + 1)) =
                algebraMap K E (b ^ ((p ^ k + 1) / 2)) := by rw [hxy.2]
            rw [h2] at h_xy_pow; field_simp [h2E] at h_xy_pow
            linear_combination ((θ ^ (p ^ k - 1) : Eˣ) : E) * h_xy_pow - hinv_prod
        ⟨θ, hθ_pm, hθ_4, hquad⟩
      invFun := fun ⟨θ, hθ_pm, hθ_4, hquad⟩ ↦
        let xval : E := ((θ : E) + sgn * ((θ⁻¹ : Eˣ) : E)) / 2
        let yval : E := t * ((θ : E) - sgn * ((θ⁻¹ : Eˣ) : E)) / 2
        have h1 : (θ : E) ^ (p ^ m + 1) = sgn := by
          cases isIV <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] at hθ_pm ⊢
          · rw [← Units.val_pow_eq_pow_val, hθ_pm, Units.val_one]
          · rw [← Units.val_pow_eq_pow_val, hθ_pm, Units.val_neg, Units.val_one]
        have hinv1 : (θ : E) * ((θ⁻¹ : Eˣ) : E) = 1 := Units.mul_inv θ
        have hθ_frob : (θ : E) ^ (p ^ m) = sgn * ((θ⁻¹ : Eˣ) : E) := by
          rw [pow_succ] at h1
          linear_combination ((θ⁻¹ : Eˣ) : E) * h1 - (θ : E) ^ (p ^ m) * hinv1
        have hθ_inv_pm : ((θ⁻¹ : Eˣ) : E) ^ (p ^ m) = sgn * (θ : E) := by
          have hinv_pow : ((θ⁻¹ : Eˣ) : E) ^ (p ^ m) * (θ : E) ^ (p ^ m) = 1 := by
            rw [← mul_pow, mul_comm, hinv1, one_pow]
          linear_combination -((θ⁻¹ : Eˣ) : E) ^ (p ^ m) * sgn * h1 +
            (θ : E) * sgn * hinv_pow - ((θ⁻¹ : Eˣ) : E) ^ (p ^ m) * hsgn_sq
        have hx_frob : xval ^ (p ^ m) = xval := by
          dsimp only [xval]
          rw [div_pow, add_pow_expChar_pow, mul_pow, hθ_frob, hθ_inv_pm, hsgn_pm, h2_pm]
          linear_combination ((θ : E) / 2) * hsgn_sq
        have hy_frob : yval ^ (p ^ m) = yval := by
          dsimp only [yval]
          rw [div_pow, mul_pow, sub_pow_expChar_pow, mul_pow, ht_pm, hθ_frob, hθ_inv_pm, hsgn_pm,
            h2_pm]
          linear_combination (t * (θ : E) / 2) * hsgn_sq
        let xK : K := (h_mem_K xval hx_frob).choose
        let yK : K := (h_mem_K yval hy_frob).choose
        have hxK : algebraMap K E xK = xval := (h_mem_K xval hx_frob).choose_spec
        have hyK : algebraMap K E yK = yval := (h_mem_K yval hy_frob).choose_spec
        have hxK_ne : xK ≠ 0 := fun h0 ↦ hθ_4 (Units.ext (by
          have hx0 : xval = 0 := by rw [← hxK, h0, map_zero]
          have hsum0 : (θ : E) + sgn * ((θ⁻¹ : Eˣ) : E) = 0 := by
            have := congrArg (· * 2) hx0; rwa [div_mul_cancel₀ _ h2E, zero_mul] at this
          have hsq : (θ : E) ^ 2 = -sgn := by linear_combination (θ : E) * hsum0 - sgn * hinv1
          calc (θ : E) ^ 4 = ((θ : E) ^ 2) ^ 2 := by ring
            _ = (-sgn) ^ 2 := by rw [hsq]
            _ = sgn ^ 2 := by ring
            _ = 1 := hsgn_sq))
        have hyK_ne : yK ≠ 0 := fun h0 ↦ hθ_4 (Units.ext (by
          have hy0 : yval = 0 := by rw [← hyK, h0, map_zero]
          have hsum0 : (θ : E) - sgn * ((θ⁻¹ : Eˣ) : E) = 0 := by
            have := congrArg (· * 2) hy0
            rw [div_mul_cancel₀ _ h2E, zero_mul] at this
            exact (mul_eq_zero.mp this).resolve_left ht_ne
          have hsq : (θ : E) ^ 2 = sgn := by linear_combination (θ : E) * hsum0 + sgn * hinv1
          calc (θ : E) ^ 4 = ((θ : E) ^ 2) ^ 2 := by ring
            _ = sgn ^ 2 := by rw [hsq]
            _ = 1 := hsgn_sq))
        let x : Kˣ := Units.mk0 xK hxK_ne
        let y : Kˣ := Units.mk0 yK hyK_ne
        have hsys : if isIV then SystemIV p k b (x, y) else SystemI p k b (x, y) := by
          have hγ1 : ((θ ^ (p ^ k - 1) : Eˣ) : E) = (θ : E) ^ (p ^ k) * ((θ⁻¹ : Eˣ) : E) := by
            calc ((θ ^ (p ^ k - 1) : Eˣ) : E)
                = ((θ ^ (p ^ k - 1) : Eˣ) : E) * ((θ : E) * ((θ⁻¹ : Eˣ) : E)) := by
                  rw [hinv1, mul_one]
              _ = (((θ ^ (p ^ k - 1) : Eˣ) : E) * (θ : E)) * ((θ⁻¹ : Eˣ) : E) := by ring
              _ = (θ : E) ^ (p ^ k) * ((θ⁻¹ : Eˣ) : E) := by
                  rw [Units.val_pow_eq_pow_val, ← pow_succ, Nat.sub_add_cancel hk_pos]
          have hγ2 : (((θ⁻¹ ^ (p ^ k - 1) : Eˣ) : E)) = (θ : E) * ((θ⁻¹ : Eˣ) : E) ^ (p ^ k) := by
            calc (((θ⁻¹ ^ (p ^ k - 1) : Eˣ) : E))
                = (((θ⁻¹ ^ (p ^ k - 1) : Eˣ) : E)) * ((θ : E) * ((θ⁻¹ : Eˣ) : E)) := by
                  rw [hinv1, mul_one]
              _ = (θ : E) * ((((θ⁻¹ ^ (p ^ k - 1) : Eˣ) : E)) * ((θ⁻¹ : Eˣ) : E)) := by ring
              _ = (θ : E) * ((θ⁻¹ : Eˣ) : E) ^ (p ^ k) := by
                  rw [Units.val_pow_eq_pow_val, ← pow_succ, Nat.sub_add_cancel hk_pos]
          have hinv_prod : ((θ ^ (p ^ k - 1) : Eˣ) : E) * ((θ⁻¹ ^ (p ^ k - 1) : Eˣ) : E) = 1 := by
            rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
          have hf2 := (hfrob (θ : E) ((θ⁻¹ : Eˣ) : E)).2
          cases isIV <;>
            simp only [SystemI, SystemIV, Bool.false_eq_true, ↓reduceIte] at hquad ⊢
          · refine ⟨(algebraMap K E).injective ?_, (algebraMap K E).injective ?_⟩
            · simp only [map_add, map_pow, map_one, show (x : K) = xK from rfl,
                show (y : K) = yK from rfl, hxK, hyK, xval, yval, sgn, Bool.false_eq_true,
                ↓reduceIte]
              field_simp [h2E]
              linear_combination ((θ : E) - ((θ⁻¹ : Eˣ) : E)) ^ 2 * ht2 + 4 * hinv1
            · simp only [map_sub, map_pow, map_neg, show (x : K) = xK from rfl,
                show (y : K) = yK from rfl, hxK, hyK, xval, yval, sgn, Bool.false_eq_true,
                ↓reduceIte, div_pow, mul_pow, ht_pow, one_mul, h2pow]
              have h_q : ((θ ^ (p ^ k - 1) : Eˣ) : E) *
                  (((θ ^ (p ^ k - 1) : Eˣ) : E) + ((θ⁻¹ ^ (p ^ k - 1) : Eˣ) : E) +
                    2 * algebraMap K E (b ^ ((p ^ k + 1) / 2))) = 0 := by
                linear_combination hquad + hinv_prod
              have h_sum : ((θ ^ (p ^ k - 1) : Eˣ) : E) + ((θ⁻¹ ^ (p ^ k - 1) : Eˣ) : E) =
                  -2 * algebraMap K E (b ^ ((p ^ k + 1) / 2)) := by
                linear_combination (mul_eq_zero.mp h_q).resolve_left (θ ^ (p ^ k - 1)).ne_zero
              rw [← sub_div, hf2, ← hγ1, ← hγ2, h_sum, ← map_pow (algebraMap K E) b]
              field_simp [h2E, h4E]; ring
          · refine ⟨(algebraMap K E).injective ?_, (algebraMap K E).injective ?_⟩
            · simp only [map_add, map_pow, map_neg, map_one, show (x : K) = xK from rfl,
                show (y : K) = yK from rfl, hxK, hyK, xval, yval, sgn, ↓reduceIte]
              field_simp [h2E]
              linear_combination ((θ : E) + ((θ⁻¹ : Eˣ) : E)) ^ 2 * ht2 - 4 * hinv1
            · simp only [map_sub, map_pow, show (x : K) = xK from rfl,
                show (y : K) = yK from rfl, hxK, hyK, xval, yval, sgn, ↓reduceIte, div_pow,
                mul_pow, ht_pow, one_mul, h2pow]
              have h_q : ((θ ^ (p ^ k - 1) : Eˣ) : E) *
                  (((θ ^ (p ^ k - 1) : Eˣ) : E) + ((θ⁻¹ ^ (p ^ k - 1) : Eˣ) : E) +
                    2 * algebraMap K E (b ^ ((p ^ k + 1) / 2))) = 0 := by
                linear_combination hquad + hinv_prod
              have h_sum : ((θ ^ (p ^ k - 1) : Eˣ) : E) + ((θ⁻¹ ^ (p ^ k - 1) : Eˣ) : E) =
                  -2 * algebraMap K E (b ^ ((p ^ k + 1) / 2)) := by
                linear_combination (mul_eq_zero.mp h_q).resolve_left (θ ^ (p ^ k - 1)).ne_zero
              simp only [neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add]
              rw [← sub_div, show ((θ : E) - ((θ⁻¹ : Eˣ) : E)) ^ (p ^ k + 1) -
                ((θ : E) + ((θ⁻¹ : Eˣ) : E)) ^ (p ^ k + 1) =
                -(((θ : E) + ((θ⁻¹ : Eˣ) : E)) ^ (p ^ k + 1) -
                  ((θ : E) - ((θ⁻¹ : Eˣ) : E)) ^ (p ^ k + 1)) by ring,
                hf2, ← hγ1, ← hγ2, h_sum, ← map_pow (algebraMap K E) b]
              field_simp [h2E, h4E]; ring
        ⟨(x, y), hsys⟩
      left_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ by
        have hxy1 : (x : K) ^ 2 + (y : K) ^ 2 = if isIV then -1 else 1 := by
          cases isIV <;> simp only [SystemI, SystemIV, Bool.false_eq_true, ↓reduceIte] at hxy ⊢ <;>
            exact hxy.1
        ext <;> apply (algebraMap K E).injective <;> simp only [Units.val_mk0]
        · rw [(h_mem_K _ _).choose_spec]
          · rw [(h_inv_formula x y hxy1).2]
            cases isIV <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;>
              · field_simp [h2E]; ring
          · have hx_id : (algebraMap K E (x : K) - algebraMap K E (y : K) * t +
                sgn * (((Units.mk0 (algebraMap K E (x : K) - algebraMap K E (y : K) * t)
                  (h_inv_formula x y hxy1).1)⁻¹ : Eˣ) : E)) / 2 = algebraMap K E (x : K) := by
              rw [(h_inv_formula x y hxy1).2]
              cases isIV <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;>
                · field_simp [h2E]; ring
            rw [hx_id, ← map_pow, ← hK, pow_natCard_eq_self_in_field]
        · rw [(h_mem_K _ _).choose_spec]
          · rw [(h_inv_formula x y hxy1).2]
            cases isIV <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;>
              · field_simp [h2E]; linear_combination -2 * algebraMap K E (y : K) * ht2
          · have hy_id : t * (algebraMap K E (x : K) - algebraMap K E (y : K) * t -
                sgn * (((Units.mk0 (algebraMap K E (x : K) - algebraMap K E (y : K) * t)
                  (h_inv_formula x y hxy1).1)⁻¹ : Eˣ) : E)) / 2 = algebraMap K E (y : K) := by
              rw [(h_inv_formula x y hxy1).2]
              cases isIV <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;>
                · field_simp [h2E]; linear_combination -2 * algebraMap K E (y : K) * ht2
            rw [hy_id, ← map_pow, ← hK, pow_natCard_eq_self_in_field]
      right_inv := fun ⟨θ, hθ_pm, _, _⟩ ↦ by
        apply Subtype.ext; apply Units.ext; simp only [Units.val_mk0]
        have h1 : (θ : E) ^ (p ^ m + 1) = sgn := by
          cases isIV <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] at hθ_pm ⊢
          · rw [← Units.val_pow_eq_pow_val, hθ_pm, Units.val_one]
          · rw [← Units.val_pow_eq_pow_val, hθ_pm, Units.val_neg, Units.val_one]
        have hinv1 : (θ : E) * ((θ⁻¹ : Eˣ) : E) = 1 := Units.mul_inv θ
        have hθ_frob : (θ : E) ^ (p ^ m) = sgn * ((θ⁻¹ : Eˣ) : E) := by
          rw [pow_succ] at h1
          linear_combination ((θ⁻¹ : Eˣ) : E) * h1 - (θ : E) ^ (p ^ m) * hinv1
        have hθ_inv_pm : ((θ⁻¹ : Eˣ) : E) ^ (p ^ m) = sgn * (θ : E) := by
          have hinv_pow : ((θ⁻¹ : Eˣ) : E) ^ (p ^ m) * (θ : E) ^ (p ^ m) = 1 := by
            rw [← mul_pow, mul_comm, hinv1, one_pow]
          linear_combination -((θ⁻¹ : Eˣ) : E) ^ (p ^ m) * sgn * h1 +
            (θ : E) * sgn * hinv_pow - ((θ⁻¹ : Eˣ) : E) ^ (p ^ m) * hsgn_sq
        rw [(h_mem_K _ _).choose_spec, (h_mem_K _ _).choose_spec]
        · cases isIV <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte]
          · field_simp [h2E]; linear_combination -((θ : E) - ((θ⁻¹ : Eˣ) : E)) * ht2
          · field_simp [h2E]; linear_combination -((θ : E) + ((θ⁻¹ : Eˣ) : E)) * ht2
        · rw [div_pow, mul_pow, sub_pow_expChar_pow, mul_pow, ht_pm, hθ_frob, hθ_inv_pm, hsgn_pm,
            h2_pm]
          linear_combination (t * (θ : E) / 2) * hsgn_sq
        · rw [div_pow, add_pow_expChar_pow, mul_pow, hθ_frob, hθ_inv_pm, hsgn_pm, h2_pm]
          linear_combination ((θ : E) / 2) * hsgn_sq }

private lemma gcd_pow_add_one_pow_sub_one_of_modEq_three {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) (hk3 : p ^ k ≡ 3 [MOD 4]) (hm3 : p ^ m ≡ 3 [MOD 4]) :
    Nat.gcd (p ^ k + 1) (p ^ m - 1) = 2 := by
  have he_mul : 2 * ((p ^ k + 1) / 2) = p ^ k + 1 := pow_add_one_div_two_mul_two hp hp2
  have hg := Nat.gcd_pow_add_one_div_two_pow_sub_one hp hp2 hk hm
  have hvk := padicValNat_two_eq_zero_of_modEq_three hp hp2 hk hk3
  have hvm := padicValNat_two_eq_zero_of_modEq_three hp hp2 hm hm3
  have h4 : 4 ∣ p ^ k + 1 := by
    have h3' : p ^ k % 4 = 3 := hk3
    exact ⟨(p ^ k + 1) / 4, by omega⟩
  rw [hvk, hvm, ite_eq_left le_rfl, ite_eq_left h4] at hg
  have hnot4_m : ¬ 4 ∣ p ^ m - 1 := by
    have hm' : p ^ m % 4 = 3 := hm3
    have : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
    omega
  have hdvd4 : Nat.gcd (p ^ k + 1) (p ^ m - 1) ∣ 4 := by
    have hmul : Nat.gcd (p ^ k + 1) (p ^ m - 1) ∣
        Nat.gcd (2 * ((p ^ k + 1) / 2)) (2 * (p ^ m - 1)) := by
      rw [he_mul]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2)
    rw [Nat.gcd_mul_left, hg] at hmul
    exact hmul
  have h2dvd : 2 ∣ Nat.gcd (p ^ k + 1) (p ^ m - 1) := by
    refine Nat.dvd_gcd ?_ ?_
    · rcases (hp.odd_of_ne_two hp2).pow (n := k) with ⟨t, _⟩; exact ⟨t + 1, by omega⟩
    · rcases (hp.odd_of_ne_two hp2).pow (n := m) with ⟨t, _⟩; exact ⟨t, by omega⟩
  obtain ⟨s, hs⟩ := h2dvd
  rw [hs] at hdvd4
  have hs2 : s ∣ 2 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd4
  rcases (Nat.dvd_prime Nat.prime_two).mp hs2 with rfl | rfl
  · omega
  · exfalso; apply hnot4_m
    have hr := Nat.gcd_dvd_right (p ^ k + 1) (p ^ m - 1)
    rwa [hs] at hr

private lemma gcd_pow_sub_one_pow_add_one_of_modEq_three {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) (hk3 : p ^ k ≡ 3 [MOD 4]) (hm3 : p ^ m ≡ 3 [MOD 4]) :
    Nat.gcd (p ^ k - 1) (p ^ m + 1) = 2 := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hvk : padicValNat 2 k = 0 := padicValNat_two_eq_zero_of_modEq_three hp hp2 hk hk3
  have hvm : padicValNat 2 m = 0 := padicValNat_two_eq_zero_of_modEq_three hp hp2 hm hm3
  set g := Nat.gcd k m
  have hg_odd : Odd g := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨r, hr⟩
    have h2k : 2 ∣ k := dvd_trans ⟨r, by omega⟩ (Nat.gcd_dvd_left k m)
    have h1 : 1 ≤ padicValNat 2 k := by
      rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity (by decide) hk.ne', pow_one]
      exact h2k
    omega
  have hg3 : p ^ g ≡ 3 [MOD 4] := by
    have hp4 : p % 4 = 3 := by
      rcases hp.odd_of_ne_two hp2 with ⟨t, hp_eq⟩
      rcases Nat.even_or_odd t with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exfalso
        have h1k : p ^ k % 4 = 1 := by
          rw [hp_eq, show 2 * (q + q) + 1 = 4 * q + 1 by ring]
          clear hk hk3 hvk g hg_odd
          induction k with
          | zero => simp
          | succ n ih => rw [pow_succ, Nat.mul_mod, ih]; omega
        have hk3' : p ^ k % 4 = 3 := hk3
        omega
      · omega
    rcases hg_odd with ⟨r, hgr⟩
    rw [hgr]
    have h1 : p ^ (2 * r) ≡ 1 [MOD 4] := pow_modEq_one_of_even hp hp2 ⟨r, by ring⟩
    have h1' : p ^ (2 * r) % 4 = 1 := h1
    change p ^ (2 * r + 1) % 4 = 3 % 4
    rw [pow_succ, Nat.mul_mod, h1', hp4]
  have hdvd_2g : Nat.gcd (p ^ k - 1) (p ^ m + 1) ∣ p ^ (2 * g) - 1 := by
    have hmul : Nat.gcd (p ^ k - 1) (p ^ m + 1) ∣
        Nat.gcd (p ^ (2 * k) - 1) (p ^ (2 * m) - 1) := by
      refine Nat.dvd_gcd ?_ ?_
      · refine dvd_trans (Nat.gcd_dvd_left _ _) ⟨p ^ k + 1, ?_⟩
        have hx : 1 ≤ p ^ k := Nat.one_le_pow k p hp1
        have hsq : (p ^ k) ^ 2 = (p ^ k - 1) * (p ^ k + 1) + 1 := by zify [hx]; ring
        rw [mul_comm 2 k, pow_mul, hsq, Nat.add_sub_cancel]
      · refine dvd_trans (Nat.gcd_dvd_right _ _) ⟨p ^ m - 1, ?_⟩
        have hx : 1 ≤ p ^ m := Nat.one_le_pow m p hp1
        have hsq : (p ^ m) ^ 2 = (p ^ m + 1) * (p ^ m - 1) + 1 := by zify [hx]; ring
        rw [mul_comm 2 m, pow_mul, hsq, Nat.add_sub_cancel]
    rwa [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_mul_left] at hmul
  have hnot4_k : ¬ 4 ∣ p ^ k - 1 := by
    have hk' : p ^ k % 4 = 3 := hk3
    have : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    omega
  set d := Nat.gcd (p ^ k - 1) (p ^ m + 1)
  have h2dvd_d : 2 ∣ d := by
    refine Nat.dvd_gcd ?_ ?_
    · rcases (hp.odd_of_ne_two hp2).pow (n := k) with ⟨t, _⟩; exact ⟨t, by omega⟩
    · rcases (hp.odd_of_ne_two hp2).pow (n := m) with ⟨t, _⟩; exact ⟨t + 1, by omega⟩
  obtain ⟨s, hs⟩ := h2dvd_d
  have hs_odd : Odd s := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨r, rfl⟩
    apply hnot4_k
    exact dvd_trans ⟨r, by omega⟩ (Nat.gcd_dvd_left (p ^ k - 1) (p ^ m + 1))
  have hs_eq1 : s = 1 := by
    by_contra hs1
    obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hs1
    have hr_ne2 : r ≠ 2 := fun h2 ↦ (Nat.not_even_iff_odd.mpr hs_odd)
      (even_iff_two_dvd.mpr (h2 ▸ hr_dvd))
    have hr_d : r ∣ d := dvd_trans hr_dvd ⟨2, by omega⟩
    have hr_2g : r ∣ (p ^ g - 1) * (p ^ g + 1) := by
      have hx : 1 ≤ p ^ g := Nat.one_le_pow g p hp1
      have hfac : p ^ (2 * g) - 1 = (p ^ g - 1) * (p ^ g + 1) := by
        zify [hx, Nat.one_le_pow (2 * g) p hp1]; rw [mul_comm 2 g, pow_mul]; ring
      rw [← hfac]
      exact dvd_trans hr_d hdvd_2g
    rcases hr_prime.dvd_mul.mp hr_2g with hr_sub | hr_add
    · have hr_m_sub : r ∣ p ^ m - 1 :=
        dvd_trans hr_sub (Nat.pow_sub_one_dvd_pow_sub_one p (Nat.gcd_dvd_right k m))
      have hr_m_add : r ∣ p ^ m + 1 := dvd_trans hr_d (Nat.gcd_dvd_right _ _)
      have hr_2 : r ∣ (p ^ m + 1) - (p ^ m - 1) := Nat.dvd_sub hr_m_add hr_m_sub
      have hx : 1 ≤ p ^ m := Nat.one_le_pow m p hp1
      rw [show (p ^ m + 1) - (p ^ m - 1) = 2 by omega] at hr_2
      exact hr_ne2 (((Nat.dvd_prime Nat.prime_two).mp hr_2).resolve_left hr_prime.ne_one)
    · have hk_odd_quot : Odd (k / g) := by
        rw [← Nat.not_even_iff_odd]; rintro ⟨q, hq⟩
        have h2k : 2 ∣ k := by
          rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left k m), hq]; exact ⟨g * q, by ring⟩
        have h1 : 1 ≤ padicValNat 2 k := by
          rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity (by decide) hk.ne', pow_one]
          exact h2k
        omega
      have ha_dvd : ∀ q : ℕ, p ^ g + 1 ∣ p ^ (g * (2 * q + 1)) + 1 := by
        intro q
        induction q with
        | zero => simp
        | succ n ih =>
          have hx1 : 1 ≤ p ^ g := Nat.one_le_pow g p hp1
          have hx2 : 1 ≤ p ^ (g * (2 * n + 1)) := Nat.one_le_pow _ p hp1
          have hid : (p ^ (g * (2 * (n + 1) + 1)) + 1) + (p ^ g + 1) * (p ^ g - 1) =
              (p ^ g) ^ 2 * (p ^ (g * (2 * n + 1)) + 1) := by
            zify [hx1, hx2, Nat.one_le_pow (g * (2 * (n + 1) + 1)) p hp1]
            rw [show g * (2 * (n + 1) + 1) = g * (2 * n + 1) + g + g by ring, pow_add, pow_add]
            ring
          have hdvd_lhs :
              p ^ g + 1 ∣ (p ^ (g * (2 * (n + 1) + 1)) + 1) + (p ^ g + 1) * (p ^ g - 1) := by
            rw [hid]; exact dvd_mul_of_dvd_right ih _
          exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp hdvd_lhs
      obtain ⟨q, hq⟩ := hk_odd_quot
      have hr_k_add : r ∣ p ^ k + 1 := by
        rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left k m), hq]
        exact dvd_trans hr_add (ha_dvd q)
      have hr_k_sub : r ∣ p ^ k - 1 := dvd_trans hr_d (Nat.gcd_dvd_left _ _)
      have hr_2 : r ∣ (p ^ k + 1) - (p ^ k - 1) := Nat.dvd_sub hr_k_add hr_k_sub
      have hx : 1 ≤ p ^ k := Nat.one_le_pow k p hp1
      rw [show (p ^ k + 1) - (p ^ k - 1) = 2 by omega] at hr_2
      exact hr_ne2 (((Nat.dvd_prime Nat.prime_two).mp hr_2).resolve_left hr_prime.ne_one)
  omega

/-- Parameterization equivalence for Systems (II) and (III) via `δ = x - y` in `Kˣ`. -/
private noncomputable def systemIIOrIIIEquiv {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (_hk : 0 < k) (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hk3 : p ^ k ≡ 3 [MOD 4]) (isIII : Bool) (b : K) :
    { xy : Kˣ × Kˣ // if isIII then SystemIII p k b xy else SystemII p k b xy } ≃
      { δ : Kˣ //
        δ ^ (p ^ m - 1) = 1 ∧
        δ ^ 4 ≠ 1 ∧
        ((δ ^ (p ^ k + 1) : Kˣ) : K) ^ 2 +
          2 * (if isIII then -b ^ ((p ^ k + 1) / 2) else b ^ ((p ^ k + 1) / 2)) *
            ((δ ^ (p ^ k + 1) : Kˣ) : K) + 1 = 0 } := by
  have h2K : (2 : K) ≠ 0 := two_ne_zero_of_odd_prime hp hp2 hm hK
  have h4K : (4 : K) ≠ 0 := fun h4 ↦ h2K ((mul_eq_zero.mp (by linear_combination h4 :
    (2 : K) * 2 = 0)).resolve_left h2K)
  have hrcK : ringChar K = p := ringChar_eq_of_natCard_eq_pow hp hm hK
  have : CharP K p := by
    have hcp : CharP K (ringChar K) := inferInstance; rwa [hrcK] at hcp
  have hfrob := frobenius_pow_add_sub_helpers (p := p) (k := k) (E := K) hp
  have h2pow : (2 : K) ^ (p ^ k + 1) = 4 := two_pow_add_one_eq_four hp hp2
  have hev_pk : Even (p ^ k + 1) := by
    have hk' : p ^ k % 4 = 3 := hk3
    exact ⟨(p ^ k + 1) / 2, by omega⟩
  let s : K := if isIII then -1 else 1
  have hs_sq : s ^ 2 = 1 := by cases isIII <;> simp [s]
  have hs_pk : s ^ (p ^ k + 1) = 1 := by
    cases isIII <;> simp only [s, Bool.false_eq_true, ↓reduceIte, one_pow]
    have hneg : (-1 : K) ^ (p ^ k + 1) = 1 := hev_pk.neg_one_pow
    exact hneg
  have h_inv_formula : ∀ (x y : K),
      (x ^ 2 - y ^ 2 = (if isIII then -1 else 1)) →
      let δval : K := x - y
      ∃ (hne : δval ≠ 0), (((Units.mk0 δval hne)⁻¹ : Kˣ) : K) = s * (x + y) := by
    intro x y hxy
    have hprod : (x - y) * (x + y) = s := by
      calc (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
        _ = s := hxy
    have hne : x - y ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod; cases isIII <;> simp [s] at hprod
    refine ⟨hne, ?_⟩
    apply mul_left_cancel₀ hne
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, mul_inv_cancel₀ hne]
    symm
    calc (x - y) * (s * (x + y)) = s * ((x - y) * (x + y)) := by ring
      _ = s ^ 2 := by rw [hprod, sq]
      _ = 1 := hs_sq
  refine
    { toFun := fun ⟨⟨x, y⟩, hxy⟩ ↦
        have hxy1 : (x : K) ^ 2 - (y : K) ^ 2 = if isIII then -1 else 1 := by
          cases isIII <;>
            simp only [SystemII, SystemIII, Bool.false_eq_true, ↓reduceIte] at hxy ⊢ <;>
            exact hxy.1
        let δval : K := (x : K) - (y : K)
        let δ : Kˣ := Units.mk0 δval (h_inv_formula x y hxy1).1
        have hδ_inv : ((δ⁻¹ : Kˣ) : K) = s * ((x : K) + (y : K)) :=
          (h_inv_formula x y hxy1).2
        have hx_rep : (x : K) = ((δ : K) + s * ((δ⁻¹ : Kˣ) : K)) / 2 := by
          calc (x : K) = (((x : K) - (y : K)) + s ^ 2 * ((x : K) + (y : K))) / 2 := by
                rw [hs_sq]; field_simp [h2K]; ring
            _ = ((δ : K) + s * ((δ⁻¹ : Kˣ) : K)) / 2 := by
                rw [hδ_inv]; change (((x : K) - (y : K)) + s ^ 2 * ((x : K) + (y : K))) / 2 =
                  (((x : K) - (y : K)) + s * (s * ((x : K) + (y : K)))) / 2; ring
        have hy_rep : (y : K) = (s * ((δ⁻¹ : Kˣ) : K) - (δ : K)) / 2 := by
          calc (y : K) = (s ^ 2 * ((x : K) + (y : K)) - ((x : K) - (y : K))) / 2 := by
                rw [hs_sq]; field_simp [h2K]; ring
            _ = (s * ((δ⁻¹ : Kˣ) : K) - (δ : K)) / 2 := by
                rw [hδ_inv]; change (s ^ 2 * ((x : K) + (y : K)) - ((x : K) - (y : K))) / 2 =
                  (s * (s * ((x : K) + (y : K))) - ((x : K) - (y : K))) / 2; ring
        have hδ_pm : δ ^ (p ^ m - 1) = 1 := by rw [← hK]; exact units_pow_natCard_sub_one_eq_one δ
        have hδ_4 : δ ^ 4 ≠ 1 := fun h4 ↦ by
          have hsq : ((δ : K) ^ 2 - 1) * ((δ : K) ^ 2 + 1) = 0 := by
            have h4' : (δ : K) ^ 4 = 1 := by
              simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h4
            linear_combination h4'
          have hinv : (δ : K) * ((δ⁻¹ : Kˣ) : K) = 1 := Units.mul_inv δ
          rcases mul_eq_zero.mp hsq with h | h
          · cases isIII <;> simp only [s, Bool.false_eq_true, ↓reduceIte] at hx_rep hy_rep
            · apply y.ne_zero; rw [hy_rep]
              have : 1 * ((δ⁻¹ : Kˣ) : K) - (δ : K) = 0 := by
                linear_combination -((δ⁻¹ : Kˣ) : K) * h + (δ : K) * hinv
              rw [this, zero_div]
            · apply x.ne_zero; rw [hx_rep]
              have : (δ : K) + -1 * ((δ⁻¹ : Kˣ) : K) = 0 := by
                linear_combination ((δ⁻¹ : Kˣ) : K) * h - (δ : K) * hinv
              rw [this, zero_div]
          · cases isIII <;> simp only [s, Bool.false_eq_true, ↓reduceIte] at hx_rep hy_rep
            · apply x.ne_zero; rw [hx_rep]
              have : (δ : K) + 1 * ((δ⁻¹ : Kˣ) : K) = 0 := by
                linear_combination ((δ⁻¹ : Kˣ) : K) * h - (δ : K) * hinv
              rw [this, zero_div]
            · apply y.ne_zero; rw [hy_rep]
              have : -1 * ((δ⁻¹ : Kˣ) : K) - (δ : K) = 0 := by
                linear_combination -((δ⁻¹ : Kˣ) : K) * h + (δ : K) * hinv
              rw [this, zero_div]
        have hquad : ((δ ^ (p ^ k + 1) : Kˣ) : K) ^ 2 +
            2 * (if isIII then -b ^ ((p ^ k + 1) / 2) else b ^ ((p ^ k + 1) / 2)) *
              ((δ ^ (p ^ k + 1) : Kˣ) : K) + 1 = 0 := by
          have hinv_prod : ((δ ^ (p ^ k + 1) : Kˣ) : K) * ((δ⁻¹ ^ (p ^ k + 1) : Kˣ) : K) = 1 := by
            rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
          have h_xy_pow : (x : K) ^ (p ^ k + 1) + (y : K) ^ (p ^ k + 1) =
              (((δ ^ (p ^ k + 1) : Kˣ) : K) + ((δ⁻¹ ^ (p ^ k + 1) : Kˣ) : K)) / 2 := by
            rw [hx_rep, hy_rep, div_pow, div_pow, h2pow]
            have h_neg : (s * ((δ⁻¹ : Kˣ) : K) - (δ : K)) ^ (p ^ k + 1) =
                ((δ : K) - s * ((δ⁻¹ : Kˣ) : K)) ^ (p ^ k + 1) := by
              rw [← hev_pk.neg_pow]; congr 1; ring
            rw [h_neg, ← add_div, (hfrob (δ : K) (s * ((δ⁻¹ : Kˣ) : K))).1, mul_pow, hs_pk,
              one_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
            field_simp [h4K]; ring
          cases isIII <;>
            simp only [SystemII, SystemIII, Bool.false_eq_true, ↓reduceIte] at hxy h_xy_pow ⊢
          · have h2 := hxy.2; rw [h_xy_pow] at h2; field_simp [h2K] at h2
            linear_combination ((δ ^ (p ^ k + 1) : Kˣ) : K) * h2 - hinv_prod
          · have h2 := hxy.2; rw [h_xy_pow] at h2; field_simp [h2K] at h2
            linear_combination ((δ ^ (p ^ k + 1) : Kˣ) : K) * h2 - hinv_prod
        ⟨δ, hδ_pm, hδ_4, hquad⟩
      invFun := fun ⟨δ, _, hδ_4, hquad⟩ ↦
        let xval : K := ((δ : K) + s * ((δ⁻¹ : Kˣ) : K)) / 2
        let yval : K := (s * ((δ⁻¹ : Kˣ) : K) - (δ : K)) / 2
        have hinv1 : (δ : K) * ((δ⁻¹ : Kˣ) : K) = 1 := Units.mul_inv δ
        have hx_ne : xval ≠ 0 := fun h0 ↦ hδ_4 (Units.ext (by
          have hsum0 : (δ : K) + s * ((δ⁻¹ : Kˣ) : K) = 0 := by
            have := congrArg (· * 2) h0; rwa [div_mul_cancel₀ _ h2K, zero_mul] at this
          have hsq : (δ : K) ^ 2 = -s := by linear_combination (δ : K) * hsum0 - s * hinv1
          calc (δ : K) ^ 4 = ((δ : K) ^ 2) ^ 2 := by ring
            _ = (-s) ^ 2 := by rw [hsq]
            _ = s ^ 2 := by ring
            _ = 1 := hs_sq))
        have hy_ne : yval ≠ 0 := fun h0 ↦ hδ_4 (Units.ext (by
          have hsum0 : s * ((δ⁻¹ : Kˣ) : K) - (δ : K) = 0 := by
            have := congrArg (· * 2) h0; rwa [div_mul_cancel₀ _ h2K, zero_mul] at this
          have hsq : (δ : K) ^ 2 = s := by linear_combination -(δ : K) * hsum0 + s * hinv1
          calc (δ : K) ^ 4 = ((δ : K) ^ 2) ^ 2 := by ring
            _ = s ^ 2 := by rw [hsq]
            _ = 1 := hs_sq))
        let x : Kˣ := Units.mk0 xval hx_ne
        let y : Kˣ := Units.mk0 yval hy_ne
        have hsys : if isIII then SystemIII p k b (x, y) else SystemII p k b (x, y) := by
          have hinv_prod : ((δ ^ (p ^ k + 1) : Kˣ) : K) * ((δ⁻¹ ^ (p ^ k + 1) : Kˣ) : K) = 1 := by
            rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
          have h_xy_pow : (x : K) ^ (p ^ k + 1) + (y : K) ^ (p ^ k + 1) =
              (((δ ^ (p ^ k + 1) : Kˣ) : K) + ((δ⁻¹ ^ (p ^ k + 1) : Kˣ) : K)) / 2 := by
            change xval ^ (p ^ k + 1) + yval ^ (p ^ k + 1) = _
            dsimp only [xval, yval]
            rw [div_pow, div_pow, h2pow]
            have h_neg : (s * ((δ⁻¹ : Kˣ) : K) - (δ : K)) ^ (p ^ k + 1) =
                ((δ : K) - s * ((δ⁻¹ : Kˣ) : K)) ^ (p ^ k + 1) := by
              rw [← hev_pk.neg_pow]; congr 1; ring
            rw [h_neg, ← add_div, (hfrob (δ : K) (s * ((δ⁻¹ : Kˣ) : K))).1, mul_pow, hs_pk,
              one_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
            field_simp [h4K]; ring
          cases isIII <;>
            simp only [SystemII, SystemIII, Bool.false_eq_true, ↓reduceIte] at hquad ⊢
          · refine ⟨?_, ?_⟩
            · change xval ^ 2 - yval ^ 2 = 1
              dsimp only [xval, yval, s]; simp only [Bool.false_eq_true, ↓reduceIte]
              field_simp [h2K]; linear_combination 4 * hinv1
            · rw [h_xy_pow]
              have h_q : ((δ ^ (p ^ k + 1) : Kˣ) : K) *
                  (((δ ^ (p ^ k + 1) : Kˣ) : K) + ((δ⁻¹ ^ (p ^ k + 1) : Kˣ) : K) +
                    2 * b ^ ((p ^ k + 1) / 2)) = 0 := by linear_combination hquad + hinv_prod
              have h_sum := (mul_eq_zero.mp h_q).resolve_left (δ ^ (p ^ k + 1)).ne_zero
              field_simp [h2K]; linear_combination h_sum
          · refine ⟨?_, ?_⟩
            · change xval ^ 2 - yval ^ 2 = -1
              dsimp only [xval, yval, s]; simp only [↓reduceIte]
              field_simp [h2K]; linear_combination -4 * hinv1
            · rw [h_xy_pow]
              have h_q : ((δ ^ (p ^ k + 1) : Kˣ) : K) *
                  (((δ ^ (p ^ k + 1) : Kˣ) : K) + ((δ⁻¹ ^ (p ^ k + 1) : Kˣ) : K) -
                    2 * b ^ ((p ^ k + 1) / 2)) = 0 := by linear_combination hquad + hinv_prod
              have h_sum := (mul_eq_zero.mp h_q).resolve_left (δ ^ (p ^ k + 1)).ne_zero
              field_simp [h2K]; linear_combination h_sum
        ⟨(x, y), hsys⟩
      left_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ by
        have hxy1 : (x : K) ^ 2 - (y : K) ^ 2 = if isIII then -1 else 1 := by
          cases isIII <;>
            simp only [SystemII, SystemIII, Bool.false_eq_true, ↓reduceIte] at hxy ⊢ <;>
            exact hxy.1
        ext <;> simp only [Units.val_mk0]
        · rw [(h_inv_formula x y hxy1).2]
          cases isIII <;> simp only [s, Bool.false_eq_true, ↓reduceIte] <;>
            · field_simp [h2K]; ring
        · rw [(h_inv_formula x y hxy1).2]
          cases isIII <;> simp only [s, Bool.false_eq_true, ↓reduceIte] <;>
            · field_simp [h2K]; ring
      right_inv := fun ⟨δ, _, _, _⟩ ↦ by
        apply Subtype.ext; apply Units.ext; simp only [Units.val_mk0]
        cases isIII <;> simp only [s, Bool.false_eq_true, ↓reduceIte] <;>
          · field_simp [h2K]; ring }

private lemma systemIOrIV_count_props {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hk3 : p ^ k ≡ 3 [MOD 4]) (hm3 : p ^ m ≡ 3 [MOD 4]) (isIV : Bool) (b : K) :
    (Nat.card { xy : Kˣ × Kˣ // if isIV then SystemIV p k b xy else SystemI p k b xy } = 0 ∨
      Nat.card { xy : Kˣ × Kˣ // if isIV then SystemIV p k b xy else SystemI p k b xy } = 4) ∧
    ((b = 1 ∨ b = -1) →
      Nat.card { xy : Kˣ × Kˣ // if isIV then SystemIV p k b xy else SystemI p k b xy } = 0) := by
  have hns : ¬ IsSquare (-1 : K) := not_isSquare_neg_one_of_modEq_three hp hp2 hm hK hm3
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (-1 : K) : K[X])) :=
    ⟨irreducible_X_sq_sub_C hns⟩
  let E := QuadExt (-1 : K)
  have hcardE : Nat.card E = p ^ (m * 2) := by rw [quadExt_natCard hns, hK, ← pow_mul]
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hcardE]; exact pow_ne_zero _ hp.ne_zero)
  have hneg1 : (-1 : E) ≠ 1 := neg_one_ne_one_of_odd_prime hp hp2 (by omega) hcardE
  have hA_even : Even (p ^ k - 1) := by
    rcases (hp.odd_of_ne_two hp2).pow (n := k) with ⟨t, _⟩; exact ⟨t, by omega⟩
  have hB_even : Even (p ^ m + 1) := by
    rcases (hp.odd_of_ne_two hp2).pow (n := m) with ⟨t, _⟩; exact ⟨t + 1, by omega⟩
  have hAB : Nat.gcd (p ^ k - 1) (p ^ m + 1) = 2 :=
    gcd_pow_sub_one_pow_add_one_of_modEq_three hp hp2 hk hm hk3 hm3
  have hε : (if isIV then (-1 : Eˣ) else 1) ^ 2 = 1 := by cases isIV <;> simp
  have hcard_eq := Nat.card_congr (systemIOrIVEquiv hp hp2 hk hm hK hk3 hm3 isIV b)
  obtain ⟨h04, hpm⟩ := natCard_unit_quad_eq_zero_or_four hneg1 hA_even hB_even hAB hε
    (algebraMap K E (b ^ ((p ^ k + 1) / 2)))
  refine ⟨by rw [hcard_eq]; exact h04, fun hb ↦ ?_⟩
  rw [hcard_eq]
  refine hpm (Or.inl ?_)
  have hbpow : b ^ ((p ^ k + 1) / 2) = 1 :=
    (pow_half_eq_one_iff_of_modEq_three hp hp2 hk hm hK hk3 hm3 b).mpr hb
  rw [hbpow, map_one]

private lemma systemIIOrIII_count_props {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hk3 : p ^ k ≡ 3 [MOD 4]) (hm3 : p ^ m ≡ 3 [MOD 4]) (isIII : Bool) (b : K) :
    (Nat.card { xy : Kˣ × Kˣ // if isIII then SystemIII p k b xy else SystemII p k b xy } = 0 ∨
      Nat.card { xy : Kˣ × Kˣ //
        if isIII then SystemIII p k b xy else SystemII p k b xy } = 4) ∧
    ((b = 1 ∨ b = -1) →
      Nat.card { xy : Kˣ × Kˣ //
        if isIII then SystemIII p k b xy else SystemII p k b xy } = 0) := by
  have hneg1 : (-1 : K) ≠ 1 := neg_one_ne_one_of_odd_prime hp hp2 hm hK
  have hA_even : Even (p ^ k + 1) := by
    rcases (hp.odd_of_ne_two hp2).pow (n := k) with ⟨t, _⟩; exact ⟨t + 1, by omega⟩
  have hB_even : Even (p ^ m - 1) := by
    rcases (hp.odd_of_ne_two hp2).pow (n := m) with ⟨t, _⟩; exact ⟨t, by omega⟩
  have hAB : Nat.gcd (p ^ k + 1) (p ^ m - 1) = 2 :=
    gcd_pow_add_one_pow_sub_one_of_modEq_three hp hp2 hk hm hk3 hm3
  have hcard_eq := Nat.card_congr (systemIIOrIIIEquiv hp hp2 hk hm hK hk3 isIII b)
  obtain ⟨h04, hpm⟩ := natCard_unit_quad_eq_zero_or_four hneg1 hA_even hB_even hAB (one_pow 2)
    (if isIII then -b ^ ((p ^ k + 1) / 2) else b ^ ((p ^ k + 1) / 2))
  refine ⟨by rw [hcard_eq]; exact h04, fun hb ↦ ?_⟩
  rw [hcard_eq]
  refine hpm ?_
  have hbpow : b ^ ((p ^ k + 1) / 2) = 1 :=
    (pow_half_eq_one_iff_of_modEq_three hp hp2 hk hm hK hk3 hm3 b).mpr hb
  cases isIII <;> simp [hbpow]

/-- For $p^k \equiv p^m \equiv 3 \pmod{4}$ and any $b \in K$, System (I) has either $0$ or $4$
solutions in $(K^\times)^2$. -/
theorem systemISolCount_eq_zero_or_four {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hk3 : p ^ k ≡ 3 [MOD 4]) (hm3 : p ^ m ≡ 3 [MOD 4]) (b : K) :
    systemISolCount p k b = 0 ∨ systemISolCount p k b = 4 :=
  (systemIOrIV_count_props hp hp2 hk hm hK hk3 hm3 false b).1

/-- For $p^k \equiv p^m \equiv 3 \pmod{4}$ and any $b \in K$, System (II) has either $0$ or $4$
solutions in $(K^\times)^2$. -/
theorem systemIISolCount_eq_zero_or_four {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hk3 : p ^ k ≡ 3 [MOD 4]) (hm3 : p ^ m ≡ 3 [MOD 4]) (b : K) :
    systemIISolCount p k b = 0 ∨ systemIISolCount p k b = 4 :=
  (systemIIOrIII_count_props hp hp2 hk hm hK hk3 hm3 false b).1

/-- For $p^k \equiv p^m \equiv 3 \pmod{4}$ and any $b \in K$, System (III) has either $0$ or $4$
solutions in $(K^\times)^2$. -/
theorem systemIIISolCount_eq_zero_or_four {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hk3 : p ^ k ≡ 3 [MOD 4]) (hm3 : p ^ m ≡ 3 [MOD 4]) (b : K) :
    systemIIISolCount p k b = 0 ∨ systemIIISolCount p k b = 4 :=
  (systemIIOrIII_count_props hp hp2 hk hm hK hk3 hm3 true b).1

/-- For $p^k \equiv p^m \equiv 3 \pmod{4}$ and any $b \in K$, System (IV) has either $0$ or $4$
solutions in $(K^\times)^2$. -/
theorem systemIVSolCount_eq_zero_or_four {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hk3 : p ^ k ≡ 3 [MOD 4]) (hm3 : p ^ m ≡ 3 [MOD 4]) (b : K) :
    systemIVSolCount p k b = 0 ∨ systemIVSolCount p k b = 4 :=
  (systemIOrIV_count_props hp hp2 hk hm hK hk3 hm3 true b).1

/-- For $p^k \equiv p^m \equiv 3 \pmod{4}$ and $b = \pm 1$, every one of Systems (I)–(IV) has $0$
solutions in $(K^\times)^2$. -/
theorem systemSolCount_eq_zero_of_eq_pm_one {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hk3 : p ^ k ≡ 3 [MOD 4]) (hm3 : p ^ m ≡ 3 [MOD 4]) {b : K} (hb : b = 1 ∨ b = -1) :
    systemISolCount p k b = 0 ∧ systemIISolCount p k b = 0 ∧
      systemIIISolCount p k b = 0 ∧ systemIVSolCount p k b = 0 :=
  ⟨(systemIOrIV_count_props hp hp2 hk hm hK hk3 hm3 false b).2 hb,
   (systemIIOrIII_count_props hp hp2 hk hm hK hk3 hm3 false b).2 hb,
   (systemIIOrIII_count_props hp hp2 hk hm hK hk3 hm3 true b).2 hb,
   (systemIOrIV_count_props hp hp2 hk hm hK hk3 hm3 true b).2 hb⟩

/-- For $p^k \equiv p^m \equiv 3 \pmod{4}$ and any $b \in K$, no two distinct systems among
Systems (I)–(IV) admit solutions in $(K^\times)^2$ simultaneously. -/
theorem systems_mutually_exclusive {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hk3 : p ^ k ≡ 3 [MOD 4]) (hm3 : p ^ m ≡ 3 [MOD 4]) (b : K) :
    (¬ ((∃ xy, SystemI p k b xy) ∧ (∃ xy, SystemII p k b xy))) ∧
    (¬ ((∃ xy, SystemI p k b xy) ∧ (∃ xy, SystemIII p k b xy))) ∧
    (¬ ((∃ xy, SystemI p k b xy) ∧ (∃ xy, SystemIV p k b xy))) ∧
    (¬ ((∃ xy, SystemII p k b xy) ∧ (∃ xy, SystemIII p k b xy))) ∧
    (¬ ((∃ xy, SystemII p k b xy) ∧ (∃ xy, SystemIV p k b xy))) ∧
    (¬ ((∃ xy, SystemIII p k b xy) ∧ (∃ xy, SystemIV p k b xy))) := by
  have hns : ¬ IsSquare (-1 : K) := not_isSquare_neg_one_of_modEq_three hp hp2 hm hK hm3
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (-1 : K) : K[X])) :=
    ⟨irreducible_X_sq_sub_C hns⟩
  let E := QuadExt (-1 : K)
  have hcardE : Nat.card E = p ^ (m * 2) := by rw [quadExt_natCard hns, hK, ← pow_mul]
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hcardE]; exact pow_ne_zero _ hp.ne_zero)
  have hgcd_sub : Nat.gcd (p ^ k - 1) (p ^ m + 1) = 2 :=
    gcd_pow_sub_one_pow_add_one_of_modEq_three hp hp2 hk hm hk3 hm3
  have hgcd_add : Nat.gcd (p ^ k + 1) (p ^ m - 1) = 2 :=
    gcd_pow_add_one_pow_sub_one_of_modEq_three hp hp2 hk hm hk3 hm3
  have h_sum_theta : ∀ {isIV : Bool} {xy : Kˣ × Kˣ},
      (if isIV then SystemIV p k b xy else SystemI p k b xy) →
      ∃ θ : Eˣ, θ ^ (p ^ m + 1) = (if isIV then (-1 : Eˣ) else 1) ∧ θ ^ 4 ≠ 1 ∧
        ((θ ^ (p ^ k - 1) : Eˣ) : E) + (((θ ^ (p ^ k - 1))⁻¹ : Eˣ) : E) =
          -2 * algebraMap K E (b ^ ((p ^ k + 1) / 2)) := by
    intro isIV xy hxy
    obtain ⟨θ, hpm, h4, hq⟩ := systemIOrIVEquiv hp hp2 hk hm hK hk3 hm3 isIV b ⟨xy, hxy⟩
    refine ⟨θ, hpm, h4, ?_⟩
    set γ : E := ((θ ^ (p ^ k - 1) : Eˣ) : E)
    have hinv : γ * (((θ ^ (p ^ k - 1))⁻¹ : Eˣ) : E) = 1 := Units.mul_inv (θ ^ (p ^ k - 1))
    have hmul : γ * (γ + (((θ ^ (p ^ k - 1))⁻¹ : Eˣ) : E) +
        2 * algebraMap K E (b ^ ((p ^ k + 1) / 2))) = 0 := by linear_combination hq + hinv
    linear_combination (mul_eq_zero.mp hmul).resolve_left (θ ^ (p ^ k - 1)).ne_zero
  have h_sum_delta : ∀ {isIII : Bool} {xy : Kˣ × Kˣ},
      (if isIII then SystemIII p k b xy else SystemII p k b xy) →
      ∃ δ : Kˣ, δ ^ (p ^ m - 1) = 1 ∧ δ ^ 4 ≠ 1 ∧
        ((δ ^ (p ^ k + 1) : Kˣ) : K) + (((δ ^ (p ^ k + 1))⁻¹ : Kˣ) : K) =
          2 * (if isIII then b ^ ((p ^ k + 1) / 2) else -b ^ ((p ^ k + 1) / 2)) := by
    intro isIII xy hxy
    obtain ⟨δ, hpm, h4, hq⟩ := systemIIOrIIIEquiv hp hp2 hk hm hK hk3 isIII b ⟨xy, hxy⟩
    refine ⟨δ, hpm, h4, ?_⟩
    set μ : K := ((δ ^ (p ^ k + 1) : Kˣ) : K)
    have hinv : μ * (((δ ^ (p ^ k + 1))⁻¹ : Kˣ) : K) = 1 := Units.mul_inv (δ ^ (p ^ k + 1))
    cases isIII <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq ⊢
    · have hmul : μ * (μ + (((δ ^ (p ^ k + 1))⁻¹ : Kˣ) : K) +
          2 * b ^ ((p ^ k + 1) / 2)) = 0 := by linear_combination hq + hinv
      linear_combination (mul_eq_zero.mp hmul).resolve_left (δ ^ (p ^ k + 1)).ne_zero
    · have hmul : μ * (μ + (((δ ^ (p ^ k + 1))⁻¹ : Kˣ) : K) +
          2 * -b ^ ((p ^ k + 1) / 2)) = 0 := by linear_combination hq + hinv
      linear_combination (mul_eq_zero.mp hmul).resolve_left (δ ^ (p ^ k + 1)).ne_zero
  have h_no_I_or_IV_with_II_or_III : ∀ (isIV isIII : Bool),
      (if isIV then ∃ xy, SystemIV p k b xy else ∃ xy, SystemI p k b xy) →
      (if isIII then ∃ xy, SystemIII p k b xy else ∃ xy, SystemII p k b xy) → False := by
    intro isIV isIII h1 h2
    obtain ⟨xy₁, hxy₁⟩ : ∃ xy, if isIV then SystemIV p k b xy else SystemI p k b xy := by
      cases isIV <;> simpa using h1
    obtain ⟨xy₂, hxy₂⟩ : ∃ xy, if isIII then SystemIII p k b xy else SystemII p k b xy := by
      cases isIII <;> simpa using h2
    have hb_ne : b ≠ 0 := by
      rintro rfl
      have hhalf_pos : 0 < (p ^ k + 1) / 2 := by
        have hk' : p ^ k % 4 = 3 := hk3; omega
      have hratio : (xy₂.1 * xy₂.2⁻¹) ^ (p ^ k + 1) = -1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_mul, mul_pow, Units.val_neg, Units.val_one]
        have hsum0 : (xy₂.1 : K) ^ (p ^ k + 1) + (xy₂.2 : K) ^ (p ^ k + 1) = 0 := by
          cases isIII <;>
            simp only [SystemII, SystemIII, Bool.false_eq_true, ↓reduceIte,
              zero_pow hhalf_pos.ne', neg_zero] at hxy₂ <;> exact hxy₂.2
        have hinv : (xy₂.2 : K) ^ (p ^ k + 1) * ((xy₂.2⁻¹ : Kˣ) : K) ^ (p ^ k + 1) = 1 := by
          rw [← mul_pow, Units.mul_inv, one_pow]
        linear_combination ((xy₂.2⁻¹ : Kˣ) : K) ^ (p ^ k + 1) * hsum0 - hinv
      have hodd_m : Odd ((p ^ m - 1) / 2) := by
        have hm' : p ^ m % 4 = 3 := hm3; have : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
        refine ⟨(p ^ m - 3) / 4, by omega⟩
      have hm_mul : p ^ m - 1 = 2 * ((p ^ m - 1) / 2) := by
        have hm' : p ^ m % 4 = 3 := hm3; have : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos; omega
      have hk_mul : p ^ k + 1 = 2 * ((p ^ k + 1) / 2) := by
        have hk' : p ^ k % 4 = 3 := hk3; omega
      have h1' := congrArg (· ^ ((p ^ m - 1) / 2)) hratio
      rw [← pow_mul, hk_mul, mul_assoc, mul_left_comm 2 ((p ^ k + 1) / 2), ← hm_mul,
        pow_mul, hodd_m.neg_one_pow, ← hK, units_pow_natCard_sub_one_eq_one] at h1'
      exact neg_one_ne_one_of_odd_prime hp hp2 hm hK (congrArg Units.val h1').symm
    obtain ⟨θ, hθ_pm, hθ_4, hθ_sum⟩ := h_sum_theta hxy₁
    obtain ⟨δ, hδ_pm, _, hδ_sum⟩ := h_sum_delta hxy₂
    let δE : Eˣ := Units.map (algebraMap K E).toMonoidHom δ
    have hδE_pm : δE ^ (p ^ m - 1) = 1 := by dsimp only [δE]; rw [← map_pow, hδ_pm, map_one]
    let sgn_eq : E := if isIII then -1 else 1
    have hsgn_eq_sq : sgn_eq ^ 2 = 1 := by cases isIII <;> simp [sgn_eq]
    have h_same_sum : ((θ ^ (p ^ k - 1) : Eˣ) : E) + (((θ ^ (p ^ k - 1))⁻¹ : Eˣ) : E) =
        sgn_eq * (((δE ^ (p ^ k + 1) : Eˣ) : E) + (((δE ^ (p ^ k + 1))⁻¹ : Eˣ) : E)) := by
      have hδE_val : ((δE ^ (p ^ k + 1) : Eˣ) : E) + (((δE ^ (p ^ k + 1))⁻¹ : Eˣ) : E) =
          algebraMap K E (((δ ^ (p ^ k + 1) : Kˣ) : K) + (((δ ^ (p ^ k + 1))⁻¹ : Kˣ) : K)) := by
        simp [δE]
      have h2_map : algebraMap K E 2 = 2 := map_ofNat (algebraMap K E) 2
      rw [hθ_sum, hδE_val, hδ_sum]
      cases isIII <;>
        simp only [sgn_eq, Bool.false_eq_true, ↓reduceIte, map_mul, map_neg, h2_map] <;> ring
    set A : Eˣ := θ ^ (p ^ k - 1)
    set B : Eˣ := δE ^ (p ^ k + 1)
    have hprod : ((A : E) - sgn_eq * (B : E)) * ((A : E) - sgn_eq * ((B⁻¹ : Eˣ) : E)) = 0 := by
      have hinvA : (A : E) * ((A⁻¹ : Eˣ) : E) = 1 := Units.mul_inv A
      have hinvB : (B : E) * ((B⁻¹ : Eˣ) : E) = 1 := Units.mul_inv B
      have hmul : (A : E) * (B : E) *
          (((A : E) - sgn_eq * (B : E)) * ((A : E) - sgn_eq * ((B⁻¹ : Eˣ) : E))) = 0 := by
        linear_combination (A : E) ^ 2 * (B : E) * h_same_sum -
          (A : E) * (B : E) * hinvA + sgn_eq ^ 2 * (A : E) * (B : E) * hinvB +
          (A : E) * (B : E) * hsgn_eq_sq
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero A.ne_zero B.ne_zero)
    have hA_eq : (A : E) = sgn_eq * (B : E) ∨ (A : E) = sgn_eq * ((B⁻¹ : Eˣ) : E) := by
      rcases mul_eq_zero.mp hprod with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (sub_eq_zero.mp h)
    have hA_pow : A ^ (p ^ m - 1) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      have hsgn_pm : sgn_eq ^ (p ^ m - 1) = 1 := by
        have hm_mul : p ^ m - 1 = 2 * ((p ^ m - 1) / 2) := by
          have hm' : p ^ m % 4 = 3 := hm3; have : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos; omega
        rw [hm_mul, pow_mul, hsgn_eq_sq, one_pow]
      rcases hA_eq with hAB | hAB
      · rw [hAB, mul_pow, hsgn_pm, one_mul]
        dsimp only [B]
        rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm (p ^ k + 1), pow_mul, hδE_pm,
          one_pow, Units.val_one]
      · rw [hAB, mul_pow, hsgn_pm, one_mul]
        dsimp only [B]
        rw [← Units.val_pow_eq_pow_val, inv_pow, ← pow_mul, mul_comm (p ^ k + 1), pow_mul, hδE_pm,
          one_pow, inv_one, Units.val_one]
    have hθ_sub : θ ^ ((p ^ k - 1) * (p ^ m - 1)) = 1 := by
      dsimp only [A] at hA_pow; rwa [← pow_mul] at hA_pow
    have hθ_add : θ ^ (2 * (p ^ m + 1)) = 1 := by
      rw [mul_comm, pow_mul, hθ_pm]; cases isIV <;> simp
    have hgcd4 : Nat.gcd ((p ^ k - 1) * (p ^ m - 1)) (2 * (p ^ m + 1)) = 4 := by
      have hk_odd : Odd ((p ^ k - 1) / 2) := by
        have hk' : p ^ k % 4 = 3 := hk3; have : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
        refine ⟨(p ^ k - 3) / 4, by omega⟩
      have hm_odd : Odd ((p ^ m - 1) / 2) := by
        have hm' : p ^ m % 4 = 3 := hm3; have : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
        refine ⟨(p ^ m - 3) / 4, by omega⟩
      have hk_mul : p ^ k - 1 = 2 * ((p ^ k - 1) / 2) := by
        have hk' : p ^ k % 4 = 3 := hk3; have : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos; omega
      have hm_mul : p ^ m - 1 = 2 * ((p ^ m - 1) / 2) := by
        have hm' : p ^ m % 4 = 3 := hm3; have : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos; omega
      have hm_add_mul : p ^ m + 1 = 4 * ((p ^ m + 1) / 4) := by
        have hm' : p ^ m % 4 = 3 := hm3; omega
      have hcop_m : Nat.Coprime ((p ^ m - 1) / 2) (2 * ((p ^ m + 1) / 4)) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        apply Nat.dvd_antisymm _ (Nat.one_dvd _)
        have hdvd : Nat.gcd ((p ^ m - 1) / 2) (2 * ((p ^ m + 1) / 4)) ∣
            2 * ((p ^ m + 1) / 4) - (p ^ m - 1) / 2 :=
          Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        have hm' : p ^ m % 4 = 3 := hm3; have : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
        rw [show 2 * ((p ^ m + 1) / 4) - (p ^ m - 1) / 2 = 1 by omega] at hdvd
        exact hdvd
      have hcop_k : Nat.Coprime ((p ^ k - 1) / 2) (2 * ((p ^ m + 1) / 4)) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        apply Nat.dvd_antisymm _ (Nat.one_dvd _)
        have hd1 : Nat.gcd ((p ^ k - 1) / 2) (2 * ((p ^ m + 1) / 4)) ∣
            Nat.gcd (p ^ k - 1) (p ^ m + 1) :=
          Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) ⟨2, by omega⟩)
            (dvd_trans (Nat.gcd_dvd_right _ _) ⟨2, by omega⟩)
        rw [hgcd_sub] at hd1
        rcases (Nat.dvd_prime Nat.prime_two).mp hd1 with h1 | h2
        · rw [h1]
        · exfalso
          apply Nat.not_even_iff_odd.mpr hk_odd
          rw [even_iff_two_dvd]
          have hd := Nat.gcd_dvd_left ((p ^ k - 1) / 2) (2 * ((p ^ m + 1) / 4))
          rwa [h2] at hd
      calc Nat.gcd ((p ^ k - 1) * (p ^ m - 1)) (2 * (p ^ m + 1))
          = Nat.gcd (4 * (((p ^ k - 1) / 2) * ((p ^ m - 1) / 2)))
              (4 * (2 * ((p ^ m + 1) / 4))) := by
            congr 1
            · conv_lhs => rw [hk_mul, hm_mul]
              ring
            · conv_lhs => rw [hm_add_mul]
              ring
        _ = 4 * Nat.gcd (((p ^ k - 1) / 2) * ((p ^ m - 1) / 2)) (2 * ((p ^ m + 1) / 4)) :=
            Nat.gcd_mul_left 4 _ _
        _ = 4 * 1 := by
            congr 1
            exact Nat.Coprime.gcd_eq_one (hcop_k.mul_left hcop_m)
        _ = 4 := mul_one 4
    apply hθ_4
    rw [← hgcd4, ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
    exact ⟨orderOf_dvd_iff_pow_eq_one.mpr hθ_sub, orderOf_dvd_iff_pow_eq_one.mpr hθ_add⟩
  have h_no_I_and_IV : ¬ ((∃ xy, SystemI p k b xy) ∧ (∃ xy, SystemIV p k b xy)) := by
    rintro ⟨⟨xy₁, hxy₁⟩, ⟨xy₂, hxy₂⟩⟩
    obtain ⟨θ₁, hθ₁_pm, _, hθ₁_sum⟩ := h_sum_theta (isIV := false) hxy₁
    obtain ⟨θ₂, hθ₂_pm, _, hθ₂_sum⟩ := h_sum_theta (isIV := true) hxy₂
    simp only [Bool.false_eq_true, ↓reduceIte] at hθ₁_pm hθ₂_pm
    set A : Eˣ := θ₁ ^ (p ^ k - 1)
    set B : Eˣ := θ₂ ^ (p ^ k - 1)
    have hinvA : (A : E) * ((A⁻¹ : Eˣ) : E) = 1 := Units.mul_inv A
    have hinvB : (B : E) * ((B⁻¹ : Eˣ) : E) = 1 := Units.mul_inv B
    have hprod : ((A : E) - (B : E)) * ((A : E) - ((B⁻¹ : Eˣ) : E)) = 0 := by
      have hsum0 : (A : E) + ((A⁻¹ : Eˣ) : E) - ((B : E) + ((B⁻¹ : Eˣ) : E)) = 0 := by
        rw [hθ₁_sum, hθ₂_sum]; ring
      have hmul :
          (A : E) * (B : E) * (((A : E) - (B : E)) * ((A : E) - ((B⁻¹ : Eˣ) : E))) = 0 := by
        linear_combination (A : E) ^ 2 * (B : E) * hsum0 -
          (A : E) * (B : E) * hinvA + (A : E) * (B : E) * hinvB
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero A.ne_zero B.ne_zero)
    have h_ex_u : ∃ u : Eˣ, u ^ (p ^ k - 1) = 1 ∧ u ^ (p ^ m + 1) = -1 := by
      rcases mul_eq_zero.mp hprod with h | h
      · refine ⟨θ₁ * θ₂⁻¹, ?_, ?_⟩
        · dsimp only [A, B] at h hinvB
          exact Units.ext (by
            rw [Units.val_pow_eq_pow_val, Units.val_mul, mul_pow,
              ← Units.val_pow_eq_pow_val θ₁, ← Units.val_pow_eq_pow_val θ₂⁻¹,
              Units.val_one]
            linear_combination (((θ₂ ^ (p ^ k - 1))⁻¹ : Eˣ) : E) * h + hinvB)
        · rw [mul_pow, inv_pow, hθ₁_pm, hθ₂_pm, inv_neg, inv_one, mul_neg, mul_one]
      · refine ⟨θ₁ * θ₂, ?_, ?_⟩
        · dsimp only [A, B] at h hinvB
          exact Units.ext (by
            rw [Units.val_pow_eq_pow_val, Units.val_mul, mul_pow,
              ← Units.val_pow_eq_pow_val θ₁, ← Units.val_pow_eq_pow_val θ₂,
              Units.val_one]
            linear_combination ((θ₂ ^ (p ^ k - 1) : Eˣ) : E) * h + hinvB)
        · rw [mul_pow, hθ₁_pm, hθ₂_pm, one_mul]
    obtain ⟨u, hu_k, hu_m⟩ := h_ex_u
    have hu4 : u ^ 4 = 1 := by
      have hgcd4 : Nat.gcd (2 * (p ^ k - 1)) (2 * (p ^ m + 1)) = 4 := by
        rw [Nat.gcd_mul_left, hgcd_sub]
      rw [← hgcd4, ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
      exact ⟨orderOf_dvd_iff_pow_eq_one.mpr (by rw [mul_comm, pow_mul, hu_k, one_pow]),
        orderOf_dvd_iff_pow_eq_one.mpr (by rw [mul_comm, pow_mul, hu_m, neg_one_sq])⟩
    have hsq : (u ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact hu4
    have hsq' : ((u ^ 2 : Eˣ) : E) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val (u ^ 2) 2]; exact congrArg Units.val hsq
    rcases sq_eq_one_iff.mp hsq' with hu2 | hu2
    · have hu2' : u ^ 2 = 1 := Units.ext hu2
      have hev_m : Even ((p ^ m + 1) / 2) := even_pow_add_one_div_two_of_modEq_three hp hp2 hm3
      have hhm : p ^ m + 1 = 2 * ((p ^ m + 1) / 2) := by
        have hm' : p ^ m % 4 = 3 := hm3; omega
      have h1 : u ^ (p ^ m + 1) = 1 := by rw [hhm, pow_mul, hu2', one_pow]
      rw [hu_m] at h1
      exact neg_one_ne_one_of_odd_prime hp hp2 (by omega) hcardE (congrArg Units.val h1)
    · have hu2' : u ^ 2 = -1 := Units.ext hu2
      have hodd_k : Odd ((p ^ k - 1) / 2) := by
        have hk' : p ^ k % 4 = 3 := hk3; have : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
        refine ⟨(p ^ k - 3) / 4, by omega⟩
      have hhk : p ^ k - 1 = 2 * ((p ^ k - 1) / 2) := by
        have hk' : p ^ k % 4 = 3 := hk3; have : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos; omega
      have h1 : u ^ (p ^ k - 1) = -1 := by rw [hhk, pow_mul, hu2', hodd_k.neg_one_pow]
      rw [hu_k] at h1
      exact neg_one_ne_one_of_odd_prime hp hp2 (by omega) hcardE (congrArg Units.val h1).symm
  have h_no_II_and_III : ¬ ((∃ xy, SystemII p k b xy) ∧ (∃ xy, SystemIII p k b xy)) := by
    rintro ⟨⟨xy₁, hxy₁⟩, ⟨xy₂, hxy₂⟩⟩
    obtain ⟨δ₁, _, _, hδ₁_sum⟩ := h_sum_delta (isIII := false) hxy₁
    obtain ⟨δ₂, _, _, hδ₂_sum⟩ := h_sum_delta (isIII := true) hxy₂
    simp only [Bool.false_eq_true, ↓reduceIte] at hδ₁_sum hδ₂_sum
    set A : Kˣ := δ₁ ^ (p ^ k + 1)
    set B : Kˣ := δ₂ ^ (p ^ k + 1)
    have hinvA : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := Units.mul_inv A
    have hinvB : (B : K) * ((B⁻¹ : Kˣ) : K) = 1 := Units.mul_inv B
    have hprod : ((A : K) + (B : K)) * ((A : K) + ((B⁻¹ : Kˣ) : K)) = 0 := by
      have hsum0 : (A : K) + ((A⁻¹ : Kˣ) : K) + ((B : K) + ((B⁻¹ : Kˣ) : K)) = 0 := by
        rw [hδ₁_sum, hδ₂_sum]; ring
      have hmul :
          (A : K) * (B : K) * (((A : K) + (B : K)) * ((A : K) + ((B⁻¹ : Kˣ) : K))) = 0 := by
        linear_combination (A : K) ^ 2 * (B : K) * hsum0 -
          (A : K) * (B : K) * hinvA + (A : K) * (B : K) * hinvB
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero A.ne_zero B.ne_zero)
    have h_ex_w : ∃ w : K, w ^ (p ^ k + 1) = -1 := by
      rcases mul_eq_zero.mp hprod with h | h
      · refine ⟨(δ₁ * δ₂⁻¹ : Kˣ), ?_⟩
        dsimp only [A, B] at h hinvB
        rw [Units.val_mul, mul_pow,
          ← Units.val_pow_eq_pow_val δ₁, ← Units.val_pow_eq_pow_val δ₂⁻¹]
        linear_combination (((δ₂ ^ (p ^ k + 1))⁻¹ : Kˣ) : K) * h - hinvB
      · refine ⟨(δ₁ * δ₂ : Kˣ), ?_⟩
        dsimp only [A, B] at h hinvB
        rw [Units.val_mul, mul_pow,
          ← Units.val_pow_eq_pow_val δ₁, ← Units.val_pow_eq_pow_val δ₂]
        linear_combination ((δ₂ ^ (p ^ k + 1) : Kˣ) : K) * h - hinvB
    obtain ⟨w, hw⟩ := h_ex_w
    have hhk : p ^ k + 1 = 2 * ((p ^ k + 1) / 2) := by
      have hk' : p ^ k % 4 = 3 := hk3; omega
    apply hns
    refine ⟨w ^ ((p ^ k + 1) / 2), ?_⟩
    rw [← sq, ← pow_mul, mul_comm, ← hhk, hw]
  exact
    ⟨fun ⟨h1, h2⟩ ↦ h_no_I_or_IV_with_II_or_III false false h1 h2,
     fun ⟨h1, h2⟩ ↦ h_no_I_or_IV_with_II_or_III false true h1 h2,
     h_no_I_and_IV,
     h_no_II_and_III,
     fun ⟨h1, h2⟩ ↦ h_no_I_or_IV_with_II_or_III true false h2 h1,
     fun ⟨h1, h2⟩ ↦ h_no_I_or_IV_with_II_or_III true true h2 h1⟩

end SystemsItoIV

end Papers.arxiv_2104_12942
