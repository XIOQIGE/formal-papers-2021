module

/- Source paper attribution (adapted work):
   Title: Congruence modulo 4 for Andrews' integer partition with even parts below odd parts
   Creators: Dandan Chen, Rong Chen
   Source: arXiv:2110.12682 (2021-10-25), https://arxiv.org/abs/2110.12682
   Copyright: Copyright © 2021 Dandan Chen, Rong Chen
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.ZMod.Basic

import PaperLib.NumberTheory.QSeries.Lebesgue
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Andrews' Partitions with Even Parts Below Odd Parts and Generating Functions

Formalization of the $q$-Pochhammer product series $J_k$, Jacobi triple product specializations,
Andrews' partition functions $\mathcal{EO}(n)$ and $\overline{\mathcal{EO}}(n)$, Andrews'
generating function $\sum_{n=0}^{\infty} \overline{\mathcal{EO}}(n) q^n = J_4^3 / J_2^2$, and
its modulo-$4$ reduction $J_2^2 J_4$ from Sections 1, 2, and 4 of Dandan Chen and Rong Chen,
*Congruence modulo 4 for Andrews' integer partition with even parts below odd parts*
(`arXiv:2110.12682v1`).

## Main declarations

* `Papers.arxiv_2110_12682.jacobiJ`, `Papers.arxiv_2110_12682.thetaDoublePentagonal`,
  `Papers.arxiv_2110_12682.rescale_neg_one_ramanujanPhi_mul_jacobiJ_two`,
  `Papers.arxiv_2110_12682.rescale_neg_one_ramanujanPhi_eq_jacobiJ_div`,
  `Papers.arxiv_2110_12682.tsum_negOnePow_sq_eq_jacobiJ_div`,
  `Papers.arxiv_2110_12682.tsum_negOnePow_pentagonal_eq_jacobiJ_one`,
  `Papers.arxiv_2110_12682.hasSum_jacobiJ_two`,
  `Papers.arxiv_2110_12682.hasSum_thetaDoublePentagonal`,
  `Papers.arxiv_2110_12682.jacobiJ_one_pow_four_zmod_four`,
  `Papers.arxiv_2110_12682.jacobiJ_two_pow_four_zmod_four`: $q$-Pochhammer series
  $J_k = \prod_{n=1}^{\infty} (1 - X^{kn})$, Jacobi triple product specializations, and modulo-$4$
  fourth-power reductions.
* `Papers.arxiv_2110_12682.IsEvenBelowOdd`,
  `Papers.arxiv_2110_12682.IsMarkedEvenBelowOdd`, `Papers.arxiv_2110_12682.eoCount`,
  `Papers.arxiv_2110_12682.eoBarCount`, `Papers.arxiv_2110_12682.eoBarInt`,
  `Papers.arxiv_2110_12682.eoCount_zero`, `Papers.arxiv_2110_12682.eoBarCount_zero`,
  `Papers.arxiv_2110_12682.eoBarCount_odd`, `Papers.arxiv_2110_12682.eoBarInt_odd`,
  `Papers.arxiv_2110_12682.eoCount_eight`, `Papers.arxiv_2110_12682.eoBarCount_eight`:
  Andrews' partition predicates and counting functions $\mathcal{EO}(n)$ and
  $\overline{\mathcal{EO}}(n)$ on `Nat.Partition n`.
* `Papers.arxiv_2110_12682.eoBarSeries`,
  `Papers.arxiv_2110_12682.eoBarSeries_mul_jacobiJ_two_sq`,
  `Papers.arxiv_2110_12682.eoBarSeries_eq_jacobiJ_div`,
  `Papers.arxiv_2110_12682.eoBarSeries_zmod_four`: Andrews' generating function
  $\sum_{n=0}^{\infty} \overline{\mathcal{EO}}(n) q^n = J_4^3 / J_2^2$ and its modulo-$4$ reduction
  $J_2^2 J_4$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.12682v1`):

* Section 1 (lines 173–182): `IsEvenBelowOdd`, `IsMarkedEvenBelowOdd`,
  `eoCount`, `eoBarCount`, `eoBarInt`, `eoCount_zero`, `eoBarCount_zero`, `eoBarCount_odd`,
  `eoBarInt_odd`, `eoCount_eight`, `eoBarCount_eight`, `eoBarSeries`,
  `eoBarSeries_mul_jacobiJ_two_sq`, `eoBarSeries_eq_jacobiJ_div`.
* Section 2 (`\label{sec-pre}`, lines 233–236):
  `rescale_neg_one_ramanujanPhi_mul_jacobiJ_two`, `rescale_neg_one_ramanujanPhi_eq_jacobiJ_div`,
  `tsum_negOnePow_sq_eq_jacobiJ_div`, `tsum_negOnePow_pentagonal_eq_jacobiJ_one`,
  `hasSum_jacobiJ_two`, `hasSum_thetaDoublePentagonal`.
* Section 4 (`\label{sec-proof}`, lines 439–442, citing `\cite[p.333]{Ray+Barman-NT-20}`):
  `jacobiJ_one_pow_four_zmod_four`, `jacobiJ_two_pow_four_zmod_four`, `eoBarSeries_zmod_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_12682

open PowerSeries
open scoped Finset PowerSeries.WithPiTopology

/-! ### Euler–Jacobi Product Series `J_k`, Jacobi Specializations, and Modulo-4 Reduction -/

section JacobiJ
variable (R : Type*) [CommRing R]

/-- The formal $q$-Pochhammer product series $J_k(X) = \prod_{n=1}^{\infty} (1 - X^{kn})$, realized
canonically for $k \ne 0$ as `expand k (NeZero.ne k) (pentagonalSeries R)`. -/
noncomputable def jacobiJ (k : ℕ) [NeZero k] : R⟦X⟧ :=
  expand k (NeZero.ne k) (pentagonalSeries R)

lemma jacobiJ_def (k : ℕ) [NeZero k] :
    jacobiJ R k = expand k (NeZero.ne k) (pentagonalSeries R) := rfl

@[simp, grind =]
lemma jacobiJ_one : jacobiJ R 1 = pentagonalSeries R := by
  ext n; rw [jacobiJ_def, coeff_expand 1 one_ne_zero]; simp

/-- Infinite product expansion $J_k(X) = \prod_{n=0}^{\infty} (1 - X^{k(n+1)})$ in
`PowerSeries.WithPiTopology`. -/
theorem jacobiJ_eq_tprod [TopologicalSpace R] [T2Space R] (k : ℕ) [NeZero k] :
    jacobiJ R k = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (k * (n + 1))) :=
  expand_pentagonalSeries_eq_tprod (NeZero.ne k)

@[simp, grind =]
lemma constantCoeff_jacobiJ (k : ℕ) [NeZero k] : constantCoeff (jacobiJ R k) = 1 := by
  rw [jacobiJ_def, constantCoeff_expand, constantCoeff_pentagonalSeries]

/-- Every $J_k(X)$ ($k \ne 0$) is a unit in `R⟦X⟧`. -/
theorem isUnit_jacobiJ (k : ℕ) [NeZero k] : IsUnit (jacobiJ R k) :=
  isUnit_expand_pentagonalSeries R (NeZero.ne k)

lemma expand_jacobiJ (m k : ℕ) [NeZero m] [NeZero k] :
    expand m (NeZero.ne m) (jacobiJ R k) = @jacobiJ R _ (m * k) ⟨mul_ne_zero (NeZero.ne m)
      (NeZero.ne k)⟩ := by
  rw [jacobiJ_def, jacobiJ_def, ← expand_mul]

@[simp, grind =]
lemma map_pentagonalSeries {S : Type*} [CommRing S] (φ : R →+* S) :
    map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn; simp
  · rw [coeff_map, coeff_pentagonalSeries_eq_zero R hn, map_zero,
      coeff_pentagonalSeries_eq_zero S hn]

@[simp, grind =]
lemma map_jacobiJ {S : Type*} [CommRing S] (φ : R →+* S) (k : ℕ) [NeZero k] :
    map φ (jacobiJ R k) = jacobiJ S k := by
  ext n; rw [jacobiJ_def, jacobiJ_def, coeff_map, coeff_expand, coeff_expand]
  split_ifs with h
  · rw [← coeff_map, map_pentagonalSeries]
  · exact map_zero φ

/-- Denominator-free Gauss–Jacobi specialization $\varphi(-X) J_2(X) = J_1(X)^2$. -/
theorem rescale_neg_one_ramanujanPhi_mul_jacobiJ_two :
    rescale (-1) (ramanujanPhi R) * jacobiJ R 2 = jacobiJ R 1 ^ 2 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  rw [jacobiJ_def, jacobiJ_one, rescale_neg_one_ramanujanPhi_eq_tprod]
  calc
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R)
      = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2 := by ring
    _ = pentagonalSeries R ^ 2 := by rw [tprod_one_sub_odd_mul_expand_two]

/-- Quotient form $\varphi(-X) = J_1(X)^2 / J_2(X)$ of the Gauss–Jacobi identity. -/
theorem rescale_neg_one_ramanujanPhi_eq_jacobiJ_div :
    rescale (-1) (ramanujanPhi R) = jacobiJ R 1 ^ 2 * invOfUnit (jacobiJ R 2) 1 := by
  refine (isUnit_jacobiJ R 2).mul_right_cancel ?_
  rw [rescale_neg_one_ramanujanPhi_mul_jacobiJ_two, mul_assoc,
    invOfUnit_mul _ 1 (constantCoeff_jacobiJ R 2), mul_one]

/-- Bilateral series form $\sum_{n \in \mathbb{Z}} (-1)^n X^{n^2} = J_1(X)^2 / J_2(X)$. -/
theorem tsum_negOnePow_sq_eq_jacobiJ_div [TopologicalSpace R] [T2Space R] :
    (∑' n : ℤ, n.negOnePow • (X : R⟦X⟧) ^ n.natAbs ^ 2) =
      jacobiJ R 1 ^ 2 * invOfUnit (jacobiJ R 2) 1 := by
  rw [(hasSum_rescale_neg_one_ramanujanPhi (R := R)).tsum_eq,
    rescale_neg_one_ramanujanPhi_eq_jacobiJ_div]

/-- Bilateral pentagonal series identity $\sum_{n \in \mathbb{Z}} (-1)^n X^{n(3n-1)/2} = J_1(X)$. -/
theorem tsum_negOnePow_pentagonal_eq_jacobiJ_one [TopologicalSpace R] [T2Space R] :
    (∑' n : ℤ, (n.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal n) = jacobiJ R 1 := by
  rw [← WithPiTopology.pentagonalSeries_eq_tsum R, jacobiJ_one]

private lemma two_mul_pentagonal_eq_toNat (n : ℤ) :
    2 * pentagonal n = (3 * n ^ 2 - n).toNat := by
  have h2 : (2 * pentagonal n : ℤ) = 3 * n ^ 2 - n := by
    calc (2 * pentagonal n : ℤ) = n * (3 * n - 1) := two_mul_natCast_pentagonal n
      _ = 3 * n ^ 2 - n := by ring
  have hnn : 0 ≤ 3 * n ^ 2 - n := by linarith [Nat.cast_nonneg (α := ℤ) (pentagonal n)]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnn
  rw [hk, Int.toNat_natCast]
  exact Int.ofNat.inj (by
    change ((2 * pentagonal n : ℕ) : ℤ) = (k : ℤ)
    rw [Nat.cast_mul, Nat.cast_ofNat, h2, hk])

/-- Bilateral series expansion $\sum_{n \in \mathbb{Z}} (-1)^n X^{3n^2 - n} = J_2(X)$. -/
theorem hasSum_jacobiJ_two [TopologicalSpace R] :
    HasSum (fun n : ℤ ↦ n.negOnePow • (X : R⟦X⟧) ^ (3 * n ^ 2 - n).toNat) (jacobiJ R 2) := by
  have h := hasSum_expand (WithPiTopology.hasSum_pentagonalSeries R) 2 (NeZero.ne 2)
  rw [← jacobiJ_def] at h
  refine h.congr_fun fun n ↦ ?_
  rw [map_mul, map_pow, expand_X, ← pow_mul, two_mul_pentagonal_eq_toNat,
    Units.smul_def, zsmul_eq_mul]
  rcases Int.units_eq_one_or n.negOnePow with hu | hu <;> simp [hu]

/-- Unsigned double-pentagonal theta series $\sum_{n \in \mathbb{Z}} X^{3n^2 - n} \in R\llbracket X
\rrbracket$. -/
noncomputable def thetaDoublePentagonal : R⟦X⟧ :=
  expand 2 (NeZero.ne 2) (mk fun n ↦ coeff n (pentagonalSeries ℤ) ^ 2)

lemma thetaDoublePentagonal_def :
    thetaDoublePentagonal R =
      expand 2 (NeZero.ne 2) (mk fun n ↦ (coeff n (pentagonalSeries ℤ) ^ 2 : R)) := rfl

private lemma coeff_pentagonalSeries_int_sq_pentagonal (k : ℤ) :
    coeff (pentagonal k) (pentagonalSeries ℤ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or k.negOnePow with h | h <;>
    simp [coeff_pentagonalSeries_pentagonal, h]

/-- Bilateral series expansion $\sum_{n \in \mathbb{Z}} X^{3n^2 - n}$ for
`thetaDoublePentagonal R`. -/
theorem hasSum_thetaDoublePentagonal [TopologicalSpace R] :
    HasSum (fun n : ℤ ↦ (X : R⟦X⟧) ^ (3 * n ^ 2 - n).toNat) (thetaDoublePentagonal R) := by
  set u : R⟦X⟧ := mk fun m ↦ (coeff m (pentagonalSeries ℤ) ^ 2 : R)
  have hu : HasSum (fun n : ℤ ↦ (X : R⟦X⟧) ^ pentagonal n) u := by
    have hcomp : HasSum ((fun m ↦ C (coeff m u) * (X : R⟦X⟧) ^ m) ∘ pentagonal) u := by
      rw [pentagonal_injective.hasSum_iff]
      · simpa [monomial_eq_C_mul_X_pow] using u.hasSum_of_monomials_self
      · intro m hm; simp [u, coeff_pentagonalSeries_eq_zero ℤ hm]
    refine hcomp.congr_fun fun n ↦ ?_
    dsimp only [Function.comp_apply, u]
    rw [coeff_mk, ← Int.cast_pow, coeff_pentagonalSeries_int_sq_pentagonal, Int.cast_one,
      map_one, one_mul]
  refine (hasSum_expand hu 2 (NeZero.ne 2)).congr_fun fun n ↦ ?_
  rw [map_pow, expand_X, ← pow_mul, two_mul_pentagonal_eq_toNat]

end JacobiJ

section ModFourJacobi

private lemma dvd_one_sub_X_pow_succ_pow {R : Type*} [CommRing R] (c k : ℕ) (hc : c ≠ 0) :
    ∀ d, ∃ B, ∀ n, B ≤ n → X ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ (c * (n + 1))) ^ k - 1 := by
  intro d; refine ⟨d + 1, fun n hn ↦ ?_⟩
  have hle : d + 1 ≤ c * (n + 1) := by have := Nat.pos_of_ne_zero hc; nlinarith
  have hdvd1 : X ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ (c * (n + 1))) - 1 := by
    rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) hle)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (1 - _), show (1 - (X : R⟦X⟧) ^ (c * (n + 1))) ^ k * (1 - X ^ (c * (n + 1))) - 1 =
      ((1 - X ^ (c * (n + 1))) ^ k - 1) * (1 - X ^ (c * (n + 1))) +
        ((1 - X ^ (c * (n + 1))) - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) hdvd1

/-- Modulo-$4$ product identity $J_1(X)^4 = J_2(X)^2$ in `(ZMod 4)⟦X⟧`. -/
theorem jacobiJ_one_pow_four_zmod_four :
    jacobiJ (ZMod 4) 1 ^ 4 = jacobiJ (ZMod 4) 2 ^ 2 := by
  let _ : TopologicalSpace (ZMod 4) := ⊥
  have _ : DiscreteTopology (ZMod 4) := ⟨rfl⟩
  have h1 := dvd_one_sub_X_pow_succ_pow (R := ZMod 4) 1 1 one_ne_zero
  simp only [one_mul, pow_one] at h1
  have h1_mul : ∀ d, ∃ B, ∀ n, B ≤ n →
      X ^ (d + 1) ∣ (1 - (X : (ZMod 4)⟦X⟧) ^ (n + 1)) * (1 - X ^ (n + 1)) - 1 := fun d ↦ by
    simpa only [one_mul, sq] using dvd_one_sub_X_pow_succ_pow (R := ZMod 4) 1 2 one_ne_zero d
  have h2 := dvd_one_sub_X_pow_succ_pow (R := ZMod 4) 2 1 (NeZero.ne 2)
  simp only [pow_one] at h2
  have hj1 : jacobiJ (ZMod 4) 1 = ∏' n : ℕ, (1 - (X : (ZMod 4)⟦X⟧) ^ (n + 1)) := by
    simpa only [one_mul] using jacobiJ_eq_tprod (ZMod 4) 1
  have hj2 : jacobiJ (ZMod 4) 2 = ∏' n : ℕ, (1 - (X : (ZMod 4)⟦X⟧) ^ (2 * (n + 1))) :=
    jacobiJ_eq_tprod (ZMod 4) 2
  have hp1_four : jacobiJ (ZMod 4) 1 ^ 4 = ∏' n : ℕ, (1 - (X : (ZMod 4)⟦X⟧) ^ (n + 1)) ^ 4 := by
    rw [show jacobiJ (ZMod 4) 1 ^ 4 = (jacobiJ (ZMod 4) 1 * jacobiJ (ZMod 4) 1) *
      (jacobiJ (ZMod 4) 1 * jacobiJ (ZMod 4) 1) by ring, hj1,
      tprod_mul_tprod h1 h1, tprod_mul_tprod h1_mul h1_mul]
    congr 1; funext n; ring
  have hp2_sq : jacobiJ (ZMod 4) 2 ^ 2 = ∏' n : ℕ, (1 - (X : (ZMod 4)⟦X⟧) ^ (2 * (n + 1))) ^ 2 := by
    rw [sq, hj2, tprod_mul_tprod h2 h2]; congr 1; funext n; rw [sq]
  rw [hp1_four, hp2_sq]; congr 1; funext n
  set u : (ZMod 4)⟦X⟧ := X ^ (n + 1)
  have hu2 : (X : (ZMod 4)⟦X⟧) ^ (2 * (n + 1)) = u ^ 2 := by
    rw [mul_comm 2 (n + 1), pow_mul]
  have hfour : (4 : (ZMod 4)⟦X⟧) = 0 := by
    rw [← map_ofNat C 4, show (4 : ZMod 4) = 0 from rfl, map_zero]
  rw [hu2]
  calc (1 - u) ^ 4 = (1 - u ^ 2) ^ 2 + 4 * (-u + 2 * u ^ 2 - u ^ 3) := by ring
    _ = (1 - u ^ 2) ^ 2 := by rw [hfour, zero_mul, add_zero]

/-- Modulo-$4$ product identity $J_2(X)^4 = J_4(X)^2$ in `(ZMod 4)⟦X⟧`. -/
theorem jacobiJ_two_pow_four_zmod_four :
    jacobiJ (ZMod 4) 2 ^ 4 = jacobiJ (ZMod 4) 4 ^ 2 := by
  have h := congrArg (expand 2 (NeZero.ne 2)) jacobiJ_one_pow_four_zmod_four
  rw [map_pow, map_pow, expand_jacobiJ, expand_jacobiJ] at h; exact h

end ModFourJacobi

/-! ### Andrews' Partition Functions $\mathcal{EO}(n)$ and $\overline{\mathcal{EO}}(n)$ -/

/-- A partition `p : Nat.Partition n` has *even parts below odd parts* (`\mathcal{EO}`) if every
even part of `p` is strictly smaller than every odd part of `p`. -/
def IsEvenBelowOdd {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ e ∈ p.parts, Even e → ∀ o ∈ p.parts, Odd o → e < o

lemma isEvenBelowOdd_def {n : ℕ} (p : Nat.Partition n) :
    IsEvenBelowOdd p ↔ ∀ e ∈ p.parts, Even e → ∀ o ∈ p.parts, Odd o → e < o := Iff.rfl

@[simp, grind =]
lemma isEvenBelowOdd_iff {n : ℕ} {p : Nat.Partition n} :
    IsEvenBelowOdd p ↔ ∀ e ∈ p.parts, Even e → ∀ o ∈ p.parts, Odd o → e < o := Iff.rfl

/-- Decidability of `IsEvenBelowOdd`. -/
instance instDecidableIsEvenBelowOdd {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsEvenBelowOdd p) :=
  inferInstanceAs (Decidable (∀ e ∈ p.parts, Even e → ∀ o ∈ p.parts, Odd o → e < o))

/-- A partition `p : Nat.Partition n` is counted by Andrews' $\overline{\mathcal{EO}}(n)$ if every
even part of `p` lies below every odd part and a part of `p` has odd multiplicity if and only if it
is the largest even part of `p` (so when `p` has no even parts, every odd part occurs with even
multiplicity). -/
def IsMarkedEvenBelowOdd {n : ℕ} (p : Nat.Partition n) : Prop :=
  IsEvenBelowOdd p ∧
    ∀ x ∈ p.parts, Odd (p.parts.count x) ↔ (Even x ∧ ∀ y ∈ p.parts, Even y → y ≤ x)

lemma isMarkedEvenBelowOdd_def {n : ℕ} (p : Nat.Partition n) :
    IsMarkedEvenBelowOdd p ↔
      IsEvenBelowOdd p ∧
        ∀ x ∈ p.parts, Odd (p.parts.count x) ↔ (Even x ∧ ∀ y ∈ p.parts, Even y → y ≤ x) :=
  Iff.rfl

@[simp, grind =]
lemma isMarkedEvenBelowOdd_iff {n : ℕ} {p : Nat.Partition n} :
    IsMarkedEvenBelowOdd p ↔
      IsEvenBelowOdd p ∧
        ∀ x ∈ p.parts, Odd (p.parts.count x) ↔ (Even x ∧ ∀ y ∈ p.parts, Even y → y ≤ x) :=
  Iff.rfl

/-- Decidability of `IsMarkedEvenBelowOdd`. -/
instance instDecidableIsMarkedEvenBelowOdd {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsMarkedEvenBelowOdd p) :=
  inferInstanceAs (Decidable (IsEvenBelowOdd p ∧
    ∀ x ∈ p.parts, Odd (p.parts.count x) ↔ (Even x ∧ ∀ y ∈ p.parts, Even y → y ≤ x)))

/-- Andrews' partition function $\mathcal{EO}(n)$, counting partitions of $n$ in which every even
part is less than every odd part. -/
def eoCount (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n ↦ IsEvenBelowOdd p)).card

lemma eoCount_def (n : ℕ) :
    eoCount n = (Finset.univ.filter (fun p : Nat.Partition n ↦ IsEvenBelowOdd p)).card := rfl

/-- Andrews' partition function $\overline{\mathcal{EO}}(n)$, counting partitions of $n$ in
$\mathcal{EO}(n)$ in which only the largest even part appears an odd number of times. -/
def eoBarCount (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n ↦ IsMarkedEvenBelowOdd p)).card

lemma eoBarCount_def (n : ℕ) :
    eoBarCount n = (Finset.univ.filter (fun p : Nat.Partition n ↦ IsMarkedEvenBelowOdd p)).card :=
  rfl

/-- Zero-extension of $\overline{\mathcal{EO}}$ from $\mathbb{N}$ to $\mathbb{Z}$. -/
def eoBarInt (n : ℤ) : ℤ := Int.extendZero (fun k ↦ (eoBarCount k : ℤ)) n

lemma eoBarInt_def (n : ℤ) : eoBarInt n = Int.extendZero (fun k ↦ (eoBarCount k : ℤ)) n := rfl

@[simp, grind =]
lemma eoBarInt_natCast (n : ℕ) : eoBarInt (n : ℤ) = eoBarCount n := by
  simp [eoBarInt_def]

@[simp, grind =]
lemma eoBarInt_of_neg {n : ℤ} (hn : n < 0) : eoBarInt n = 0 := by
  simp [eoBarInt_def, hn]

/-- Base evaluation $\mathcal{EO}(0) = 1$. -/
@[simp, grind =]
theorem eoCount_zero : eoCount 0 = 1 := by
  rw [eoCount_def]
  have heq : (Finset.univ.filter (fun p : Nat.Partition 0 ↦ IsEvenBelowOdd p)) = {default} := by
    ext p; simp [Subsingleton.elim p default]
  rw [heq, Finset.card_singleton]

/-- Base evaluation $\overline{\mathcal{EO}}(0) = 1$. -/
@[simp, grind =]
theorem eoBarCount_zero : eoBarCount 0 = 1 := by
  rw [eoBarCount_def]
  have heq :
      (Finset.univ.filter (fun p : Nat.Partition 0 ↦ IsMarkedEvenBelowOdd p)) = {default} := by
    ext p; simp [Subsingleton.elim p default]
  rw [heq, Finset.card_singleton]

@[simp, grind =]
lemma eoBarInt_zero : eoBarInt 0 = 1 := by
  simpa using eoBarInt_natCast 0

private lemma even_multiset_sum_of_forall {s : Multiset ℕ}
    (hs : ∀ x ∈ s, Even (s.count x * x)) : Even s.sum := by
  induction hn : s.card using Nat.strongRecOn generalizing s with
  | ind n ih =>
    rcases s.empty_or_exists_mem with rfl | ⟨a, ha⟩
    · simp
    · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
      by_cases hat : a ∈ t
      · obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hat
        rw [Multiset.sum_cons, Multiset.sum_cons, ← add_assoc]
        have haa : Even (a + a) := ⟨a, rfl⟩
        refine haa.add (ih t'.card (by simp [← hn]) (fun x hx ↦ ?_) rfl)
        have hcnt : (a ::ₘ a ::ₘ t').count x = (if x = a then 2 else 0) + t'.count x := by
          simp only [Multiset.count_cons]; split_ifs <;> omega
        have h0 := hs x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))
        rw [hcnt] at h0
        split_ifs at h0 with hxa
        · obtain ⟨c, hc⟩ := h0; rw [add_mul, two_mul] at hc; exact ⟨c - x, by omega⟩
        · simpa using h0
      · rw [Multiset.sum_cons]
        have ha_ev : Even a := by
          have h0 := hs a (Multiset.mem_cons_self a t)
          rwa [Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem hat, zero_add,
            one_mul] at h0
        refine ha_ev.add (ih t.card (by simp [← hn]) (fun x hx ↦ ?_) rfl)
        have hxa : x ≠ a := fun h ↦ hat (h ▸ hx)
        have h0 := hs x (Multiset.mem_cons_of_mem hx)
        rwa [Multiset.count_cons_of_ne hxa] at h0

/-- Vanishing on odd arguments: $\overline{\mathcal{EO}}(2n + 1) = 0$ for every $n \in \mathbb{N}$,
since every odd part occurs with even multiplicity and every even part contributes an even summand.
-/
@[simp, grind =]
theorem eoBarCount_odd (n : ℕ) : eoBarCount (2 * n + 1) = 0 := by
  rw [eoBarCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have heven_sum : Even p.parts.sum := by
    refine even_multiset_sum_of_forall fun x hx ↦ ?_
    by_cases he : Even x
    · exact he.mul_left _
    · have hnot_odd : ¬ Odd (p.parts.count x) := fun ho ↦ he ((hp.2 x hx).mp ho).1
      exact (Nat.not_odd_iff_even.mp hnot_odd).mul_right x
  rw [p.parts_sum] at heven_sum
  obtain ⟨k, hk⟩ := heven_sum; omega

lemma eoBarInt_odd (n : ℤ) : eoBarInt (2 * n + 1) = 0 := by
  rcases lt_or_ge n 0 with hn | hn
  · exact eoBarInt_of_neg (by omega)
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [show 2 * (k : ℤ) + 1 = ((2 * k + 1 : ℕ) : ℤ) by push_cast; rfl,
      eoBarInt_natCast, eoBarCount_odd, Nat.cast_zero]

/-! ### Computable Sorted-List Enumeration for $\mathcal{EO}(8) = 12$ and
$\overline{\mathcal{EO}}(8) = 5$ -/

private def sortedPartsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, _, 0 => [[]]
  | _ + 1, 0, _ + 1 => []
  | fuel + 1, b + 1, s + 1 =>
    (if b ≤ s then (sortedPartsAux fuel (b + 1) (s - b)).map ((b + 1) :: ·) else []) ++
      sortedPartsAux fuel b (s + 1)

private def sortedPartsList (b s : ℕ) : List (List ℕ) :=
  sortedPartsAux (b + s + 1) b s

private lemma mem_sortedPartsAux {fuel b s : ℕ} (hfuel : b + s < fuel) {l : List ℕ} :
    l ∈ sortedPartsAux fuel b s ↔
      l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x ∧ x ≤ b) ∧ l.sum = s := by
  induction fuel generalizing b s l with
  | zero => omega
  | succ fuel ih =>
    rcases s with _ | s
    · simp only [sortedPartsAux, List.mem_singleton]
      refine ⟨?_, fun ⟨_, hpos, hsum⟩ ↦ ?_⟩
      · rintro rfl; simp
      · rcases l with _ | ⟨a, t⟩
        · rfl
        · have ha := (hpos a List.mem_cons_self).1; simp only [List.sum_cons] at hsum; omega
    · rcases b with _ | b
      · simp only [sortedPartsAux, List.not_mem_nil, false_iff]
        rintro ⟨_, hpos, hsum⟩
        rcases l with _ | ⟨a, t⟩
        · simp at hsum
        · have ha := hpos a List.mem_cons_self; omega
      · rw [sortedPartsAux, List.mem_append]
        have ih1 : ∀ {t : List ℕ}, b ≤ s →
            (t ∈ sortedPartsAux fuel (b + 1) (s - b) ↔
              t.Pairwise (· ≥ ·) ∧ (∀ x ∈ t, 0 < x ∧ x ≤ b + 1) ∧ t.sum = s - b) :=
          fun hle ↦ ih (by omega)
        have ih2 : l ∈ sortedPartsAux fuel b (s + 1) ↔
            l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x ∧ x ≤ b) ∧ l.sum = s + 1 :=
          ih (by omega)
        rw [ih2]
        constructor
        · rintro (hleft | ⟨hpw, hb, hsum⟩)
          · split_ifs at hleft with hle
            · rw [List.mem_map] at hleft; obtain ⟨t, ht, rfl⟩ := hleft; rw [ih1 hle] at ht
              refine ⟨List.pairwise_cons.mpr ⟨fun x hx ↦ (ht.2.1 x hx).2, ht.1⟩, ?_, ?_⟩
              · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
                · omega
                · exact ht.2.1 x hx
              · simp only [List.sum_cons, ht.2.2]; omega
            · simp at hleft
          · exact ⟨hpw, fun x hx ↦ ⟨(hb x hx).1, by have := (hb x hx).2; omega⟩, hsum⟩
        · rintro ⟨hpw, hb, hsum⟩
          rcases l with _ | ⟨a, t⟩
          · simp at hsum
          · have ha := hb a List.mem_cons_self
            rcases Nat.lt_or_eq_of_le ha.2 with hlt | rfl
            · right; refine ⟨hpw, fun x hx ↦ ⟨(hb x hx).1, ?_⟩, hsum⟩
              rcases List.mem_cons.mp hx with rfl | hx
              · omega
              · have hax := (List.pairwise_cons.mp hpw).1 x hx; omega
            · left; simp only [List.sum_cons] at hsum; have hle : b ≤ s := by omega
              split_ifs
              rw [List.mem_map]
              refine ⟨t, (ih1 hle).mpr ⟨(List.pairwise_cons.mp hpw).2,
                fun x hx ↦ hb x (List.mem_cons_of_mem _ hx), by omega⟩, rfl⟩

private lemma nodup_sortedPartsAux {fuel b s : ℕ} (hfuel : b + s < fuel) :
    (sortedPartsAux fuel b s).Nodup := by
  induction fuel generalizing b s with
  | zero => omega
  | succ fuel ih =>
    rcases s with _ | s
    · simp [sortedPartsAux]
    · rcases b with _ | b
      · simp [sortedPartsAux]
      · rw [sortedPartsAux, List.nodup_append]
        refine ⟨?_, ih (by omega), fun l₁ hl1 l₂ hl2 h_eq ↦ ?_⟩
        · split_ifs with hle
          · exact (ih (by omega)).map (fun _ _ h ↦ (List.cons.inj h).2)
          · simp
        · split_ifs at hl1 with hle
          · rw [List.mem_map] at hl1; obtain ⟨t, _, rfl⟩ := hl1
            subst h_eq
            have hb2 := ((mem_sortedPartsAux (by omega)).mp hl2).2.1 (b + 1) List.mem_cons_self
            omega
          · simp at hl1

private def isEvenBelowOddList (l : List ℕ) : Bool :=
  l.all fun e ↦ !(e % 2 == 0) || l.all fun o ↦ !(o % 2 == 1) || decide (e < o)

private def isMarkedEvenBelowOddList (l : List ℕ) : Bool :=
  isEvenBelowOddList l &&
    l.all fun x ↦
      decide (l.count x % 2 = 1 ↔ (x % 2 = 0 ∧ ∀ y ∈ l, y % 2 = 0 → y ≤ x))

private lemma card_filter_partition_eq_countP (n : ℕ) (P : Nat.Partition n → Prop)
    [DecidablePred P] (PList : List ℕ → Bool)
    (hP : ∀ p : Nat.Partition n, P p ↔ PList (p.parts.sort (· ≥ ·)) = true) :
    (Finset.univ.filter P).card = (sortedPartsList n n).countP PList := by
  have hnodup : (sortedPartsList n n).Nodup := nodup_sortedPartsAux (by omega)
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnodup.filter _)]
  refine Finset.card_bij (fun p _ ↦ p.parts.sort (· ≥ ·)) ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_filter] at hp
    rw [List.mem_toFinset, List.mem_filter, sortedPartsList, mem_sortedPartsAux (by omega)]
    refine ⟨⟨Multiset.pairwise_sort p.parts (· ≥ ·), fun x hx ↦ ?_, p.sum_sort_parts⟩,
      (hP p).mp hp.2⟩
    have hmem : x ∈ p.parts := (Multiset.mem_sort _).mp hx
    exact ⟨p.parts_pos hmem, Nat.Partition.le_of_mem_parts hmem⟩
  · intro p₁ _ p₂ _ h; exact Nat.Partition.sort_parts_injective h
  · intro l hl
    rw [List.mem_toFinset, List.mem_filter, sortedPartsList, mem_sortedPartsAux (by omega)] at hl
    obtain ⟨⟨hpw, hbounds, hsum⟩, hPl⟩ := hl
    let p : Nat.Partition n :=
      ⟨l, fun hx ↦ (hbounds _ (Multiset.mem_coe.mp hx)).1, (Multiset.sum_coe l).trans hsum⟩
    have hsort : p.parts.sort (· ≥ ·) = l :=
      List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega)
        (Multiset.pairwise_sort _ _) hpw
        (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) (· ≥ ·)))
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, (hP p).mpr (hsort.symm ▸ hPl)⟩, hsort⟩

private lemma isEvenBelowOdd_iff_list {n : ℕ} (p : Nat.Partition n) :
    IsEvenBelowOdd p ↔ isEvenBelowOddList (p.parts.sort (· ≥ ·)) = true := by
  simp only [isEvenBelowOdd_iff, isEvenBelowOddList, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq, Multiset.mem_sort,
    Nat.even_iff, Nat.odd_iff]
  constructor
  · intro h e he; by_cases he2 : e % 2 = 0
    · right; intro o ho; by_cases ho2 : o % 2 = 1
      · exact Or.inr (h e he he2 o ho ho2)
      · exact Or.inl ho2
    · exact Or.inl he2
  · intro h e he he2 o ho ho2; rcases h e he with hne | hall
    · exact absurd he2 hne
    · rcases hall o ho with hno | hlt
      · exact absurd ho2 hno
      · exact hlt

/-- Explicit evaluation $\mathcal{EO}(8) = 12$ matching Section 1 of the source paper. -/
theorem eoCount_eight : eoCount 8 = 12 := by
  rw [eoCount_def, card_filter_partition_eq_countP 8 IsEvenBelowOdd isEvenBelowOddList
    isEvenBelowOdd_iff_list]
  decide

/-- Explicit evaluation $\overline{\mathcal{EO}}(8) = 5$ matching Section 1 of the source paper. -/
theorem eoBarCount_eight : eoBarCount 8 = 5 := by
  rw [eoBarCount_def, card_filter_partition_eq_countP 8 IsMarkedEvenBelowOdd
    isMarkedEvenBelowOddList]
  · decide
  · intro p
    have hcnt : ∀ x, (p.parts.sort (· ≥ ·)).count x = p.parts.count x := fun x ↦ by
      rw [← Multiset.coe_count, Multiset.sort_eq]
    simp only [isMarkedEvenBelowOdd_iff, isMarkedEvenBelowOddList, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, hcnt, Multiset.mem_sort, Nat.odd_iff, Nat.even_iff]
    exact and_congr (isEvenBelowOdd_iff_list p) Iff.rfl

/-! ### Generating Function $\sum_{n=0}^{\infty} \overline{\mathcal{EO}}(n) q^n = J_4^3 / J_2^2$ -/

/-- Ordinary generating series $\sum_{n=0}^{\infty} \overline{\mathcal{EO}}(n) X^n \in
R\llbracket X \rrbracket$. -/
noncomputable def eoBarSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  mk fun n ↦ (eoBarCount n : R)

lemma eoBarSeries_def (R : Type*) [Semiring R] :
    eoBarSeries R = mk fun n ↦ (eoBarCount n : R) := rfl

@[simp, grind =]
lemma coeff_eoBarSeries (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (eoBarSeries R) = (eoBarCount n : R) :=
  coeff_mk n _

@[simp, grind =]
lemma constantCoeff_eoBarSeries (R : Type*) [Semiring R] :
    constantCoeff (eoBarSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_eoBarSeries, eoBarCount_zero, Nat.cast_one]

@[simp, grind =]
lemma map_eoBarSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    map φ (eoBarSeries R) = eoBarSeries S := by
  ext n; simp

section GeneratingFunction

private def eoHalfPred (k x : ℕ) : Prop :=
  if Even x then x ≤ 2 * k else 2 * k < x

private instance instDecidableEoHalfPred (k : ℕ) : DecidablePred (eoHalfPred k) :=
  fun x ↦ by unfold eoHalfPred; exact inferInstance

private def halveMultiset (q : Multiset ℕ) : Multiset ℕ :=
  ∑ x ∈ q.toFinset, Multiset.replicate (q.count x / 2) x

private lemma count_halveMultiset (q : Multiset ℕ) (a : ℕ) :
    (halveMultiset q).count a = q.count a / 2 := by
  rw [halveMultiset, Multiset.count_sum']
  by_cases ha : a ∈ q.toFinset
  · rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [Multiset.count_replicate, hxa]
    · intro hnot; exact absurd ha hnot
  · rw [Multiset.mem_toFinset] at ha
    rw [Multiset.count_eq_zero_of_notMem ha, Nat.zero_div]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Multiset.mem_toFinset] at hx
    have hne : x ≠ a := fun h ↦ ha (h ▸ hx)
    simp [Multiset.count_replicate, hne]

private lemma add_self_halveMultiset {q : Multiset ℕ} (hq : ∀ a, Even (q.count a)) :
    halveMultiset q + halveMultiset q = q := by
  ext a; rw [Multiset.count_add, count_halveMultiset]; obtain ⟨c, hc⟩ := hq a; omega

private lemma halveMultiset_add_self (r : Multiset ℕ) :
    halveMultiset (r + r) = r := by
  ext a; rw [count_halveMultiset, Multiset.count_add]; omega

private lemma finset_sup_id_mem_of_ne_zero {s : Finset ℕ} (hs : s.sup id ≠ 0) :
    s.sup id ∈ s := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a t ha ih =>
    simp only [Finset.sup_insert, id_eq] at hs ⊢
    rcases le_total a (t.sup id) with hle | hle
    · rw [max_eq_right hle] at hs ⊢
      exact Finset.mem_insert_of_mem (ih hs)
    · rw [max_eq_left hle]
      exact Finset.mem_insert_self a t

private lemma maxEven_mem_and_even {n : ℕ} {p : Nat.Partition n}
    (hk : (p.parts.toFinset.filter Even).sup id ≠ 0) :
    (p.parts.toFinset.filter Even).sup id ∈ p.parts ∧
      Even ((p.parts.toFinset.filter Even).sup id) := by
  simpa using finset_sup_id_mem_of_ne_zero hk

private lemma even_maxEven {n : ℕ} (p : Nat.Partition n) :
    Even ((p.parts.toFinset.filter Even).sup id) := by
  by_cases h0 : (p.parts.toFinset.filter Even).sup id = 0
  · simp [h0]
  · exact (maxEven_mem_and_even h0).2

private def eoBarReconstructParts (k : ℕ) (r : Multiset ℕ) : Multiset ℕ :=
  (if k = 0 then 0 else {2 * k}) + (r + r)

private lemma mem_eoBarReconstructParts {k x : ℕ} {r : Multiset ℕ} :
    x ∈ eoBarReconstructParts k r ↔ (k ≠ 0 ∧ x = 2 * k) ∨ x ∈ r := by
  rw [eoBarReconstructParts]; split_ifs with hk0 <;> simp [hk0]

private lemma count_eoBarReconstructParts (k x : ℕ) (r : Multiset ℕ) :
    (eoBarReconstructParts k r).count x =
      (if k ≠ 0 ∧ x = 2 * k then 1 else 0) + 2 * r.count x := by
  rw [eoBarReconstructParts]
  by_cases hk0 : k = 0
  · simp [hk0, two_mul]
  · simp only [hk0, ↓reduceIte, Multiset.singleton_add, Multiset.count_cons, Multiset.count_add,
      ne_eq, not_false_eq_true, true_and]
    split_ifs <;> omega

private lemma isMarkedEvenBelowOdd_eoBarReconstruct {n k : ℕ} {r : Multiset ℕ}
    (hr_pos : ∀ x ∈ r, 0 < x) (hr_pred : ∀ x ∈ r, eoHalfPred k x)
    (hsum : (eoBarReconstructParts k r).sum = n) :
    IsMarkedEvenBelowOdd
      ⟨eoBarReconstructParts k r, fun hx ↦ by
        rcases mem_eoBarReconstructParts.mp hx with ⟨hk0, rfl⟩ | hxr
        · omega
        · exact hr_pos _ hxr, hsum⟩ := by
  set L := eoBarReconstructParts k r
  have hodd_cnt : ∀ x, Odd (L.count x) ↔ k ≠ 0 ∧ x = 2 * k := fun x ↦ by
    rw [count_eoBarReconstructParts, Nat.odd_iff]; split_ifs with h <;> omega
  refine ⟨fun e he hev o ho hodd ↦ ?_, fun x hx ↦ ?_⟩
  · have hor : o ∈ r := by
      rcases mem_eoBarReconstructParts.mp ho with ⟨_, rfl⟩ | hor
      · obtain ⟨t, ht⟩ := hodd; omega
      · exact hor
    have h2ko : 2 * k < o := by
      have hp := hr_pred o hor; unfold eoHalfPred at hp
      split_ifs at hp with h
      · exact absurd h (Nat.not_even_iff_odd.mpr hodd)
      · exact hp
    rcases mem_eoBarReconstructParts.mp he with ⟨_, rfl⟩ | her
    · exact h2ko
    · have hp := hr_pred e her; unfold eoHalfPred at hp
      split_ifs at hp
      omega
  · rw [hodd_cnt]
    constructor
    · rintro ⟨hk0, rfl⟩
      refine ⟨⟨k, by omega⟩, fun y hy hyev ↦ ?_⟩
      rcases mem_eoBarReconstructParts.mp hy with ⟨_, rfl⟩ | hyr
      · exact le_rfl
      · have hp := hr_pred y hyr; unfold eoHalfPred at hp
        split_ifs at hp
        exact hp
    · rintro ⟨hxev, hmax⟩
      have hk0 : k ≠ 0 := fun hk0 ↦ by
        rcases mem_eoBarReconstructParts.mp hx with ⟨h, _⟩ | hxr
        · exact absurd hk0 h
        · have hp := hr_pred x hxr; unfold eoHalfPred at hp
          split_ifs at hp
          have := hr_pos x hxr; omega
      refine ⟨hk0, ?_⟩
      have hle1 : 2 * k ≤ x :=
        hmax (2 * k) (mem_eoBarReconstructParts.mpr (Or.inl ⟨hk0, rfl⟩)) ⟨k, by omega⟩
      have hle2 : x ≤ 2 * k := by
        rcases mem_eoBarReconstructParts.mp hx with ⟨_, rfl⟩ | hxr
        · exact le_rfl
        · have hp := hr_pred x hxr; unfold eoHalfPred at hp
          split_ifs at hp
          exact hp
      omega

private lemma maxEven_eoBarReconstructParts {k : ℕ} {r : Multiset ℕ}
    (hr_pred : ∀ x ∈ r, eoHalfPred k x) :
    ((eoBarReconstructParts k r).toFinset.filter Even).sup id = 2 * k := by
  set L := eoBarReconstructParts k r
  have hle : (L.toFinset.filter Even).sup id ≤ 2 * k := by
    refine Finset.sup_le fun y hy ↦ ?_
    rw [Finset.mem_filter, Multiset.mem_toFinset] at hy
    rcases mem_eoBarReconstructParts.mp hy.1 with ⟨_, rfl⟩ | hyr
    · exact le_rfl
    · have hp := hr_pred y hyr; unfold eoHalfPred at hp
      split_ifs at hp with hyev
      · exact hp
      · exact absurd hy.2 hyev
  by_cases hk0 : k = 0
  · subst hk0; exact Nat.eq_zero_of_le_zero hle
  · refine le_antisymm hle ?_
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
      (mem_eoBarReconstructParts.mpr (Or.inl ⟨hk0, rfl⟩)), ⟨k, by omega⟩⟩)

private lemma eoBar_halve_even {n : ℕ} {p : Nat.Partition n} (hp : IsMarkedEvenBelowOdd p) :
    let M := (p.parts.toFinset.filter Even).sup id
    let k := M / 2
    let q := if k = 0 then p.parts else p.parts.erase (2 * k)
    ∀ a, Even (q.count a) := by
  intro M k q a
  have hM_even : Even M := even_maxEven p
  have h2k : 2 * k = M := by obtain ⟨t, ht⟩ := hM_even; omega
  by_cases hk0 : k = 0
  · simp only [q, hk0, ↓reduceIte]
    by_cases hap : a ∈ p.parts
    · have hnot_ev : ¬ Even a := fun he ↦ by
        have hle : a ≤ M := Finset.le_sup (f := id)
          (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hap, he⟩)
        have hpos := p.parts_pos hap; omega
      exact Nat.not_odd_iff_even.mp fun ho ↦ hnot_ev ((hp.2 a hap).mp ho).1
    · simp [Multiset.count_eq_zero_of_notMem hap]
  · have hM0 : M ≠ 0 := by omega
    have hM_mem : M ∈ p.parts := (maxEven_mem_and_even hM0).1
    have hM_odd : Odd (p.parts.count M) :=
      (hp.2 M hM_mem).mpr ⟨hM_even, fun y hy hyev ↦ Finset.le_sup (f := id)
        (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hy, hyev⟩)⟩
    simp only [q, hk0, ↓reduceIte, h2k]
    by_cases haM : a = M
    · subst haM; rw [Multiset.count_erase_self]; obtain ⟨t, ht⟩ := hM_odd; exact ⟨t, by omega⟩
    · rw [Multiset.count_erase_of_ne haM]
      by_cases hap : a ∈ p.parts
      · refine Nat.not_odd_iff_even.mp fun ho ↦ haM ?_
        have ⟨haev, hamax⟩ := (hp.2 a hap).mp ho
        have hle1 : a ≤ M := Finset.le_sup (f := id)
          (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hap, haev⟩)
        have hle2 : M ≤ a := hamax M hM_mem hM_even
        omega
      · simp [Multiset.count_eq_zero_of_notMem hap]

private lemma eoBarCount_two_mul_eq_sum (m : ℕ) :
    eoBarCount (2 * m) =
      ∑ k ∈ Finset.range (m + 1), (Nat.Partition.restricted (m - k) (eoHalfPred k)).card := by
  rw [eoBarCount_def, ← Finset.card_sigma]
  let f : (p : Nat.Partition (2 * m)) → p ∈ Finset.univ.filter IsMarkedEvenBelowOdd →
      Σ k : ℕ, Nat.Partition (m - k) :=
    fun p hp ↦
      have hp' : IsMarkedEvenBelowOdd p := (Finset.mem_filter.mp hp).2
      let M := (p.parts.toFinset.filter Even).sup id
      let k := M / 2
      let q := if k = 0 then p.parts else p.parts.erase (2 * k)
      have hM_even : Even M := even_maxEven p
      have h2k : 2 * k = M := by obtain ⟨t, ht⟩ := hM_even; omega
      have hq_even : ∀ a, Even (q.count a) := eoBar_halve_even hp'
      have hq_sum : q.sum = 2 * (m - k) := by
        by_cases hk0 : k = 0
        · simp only [q, hk0, ↓reduceIte, p.parts_sum]; omega
        · have hM_mem : M ∈ p.parts := (maxEven_mem_and_even (by omega)).1
          have hcons : M + (p.parts.erase M).sum = p.parts.sum := by
            simpa using congrArg Multiset.sum (Multiset.cons_erase hM_mem)
          rw [p.parts_sum] at hcons; simp only [q, hk0, ↓reduceIte, h2k]; omega
      have hr_sum : (halveMultiset q).sum = m - k := by
        have hs : (halveMultiset q + halveMultiset q).sum = q.sum :=
          congrArg Multiset.sum (add_self_halveMultiset hq_even)
        rw [Multiset.sum_add, hq_sum] at hs; omega
      ⟨k, ⟨halveMultiset q, fun {x} hx ↦ by
        have hcnt : 0 < (halveMultiset q).count x := Multiset.count_pos.mpr hx
        rw [count_halveMultiset] at hcnt
        have hqx : x ∈ q := Multiset.count_pos.mp (by omega)
        by_cases hk0 : k = 0
        · simp only [q, hk0, ↓reduceIte] at hqx; exact p.parts_pos hqx
        · simp only [q, hk0, ↓reduceIte] at hqx
          exact p.parts_pos (Multiset.mem_of_le (Multiset.erase_le _ _) hqx), hr_sum⟩⟩
  refine Finset.card_bij f ?_ ?_ ?_
  · intro p hp
    have hp' : IsMarkedEvenBelowOdd p := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_sigma, Finset.mem_range, Nat.Partition.restricted, Finset.mem_filter,
      Finset.mem_univ, true_and]
    dsimp only [f]
    set M := (p.parts.toFinset.filter Even).sup id
    set k := M / 2
    set q := if k = 0 then p.parts else p.parts.erase (2 * k)
    have hM_even : Even M := even_maxEven p
    have h2k : 2 * k = M := by obtain ⟨t, ht⟩ := hM_even; omega
    refine ⟨?_, fun x hx ↦ ?_⟩
    · by_cases hk0 : k = 0
      · omega
      · have hM_mem : M ∈ p.parts := (maxEven_mem_and_even (by omega)).1
        have hcons : M + (p.parts.erase M).sum = p.parts.sum := by
          simpa using congrArg Multiset.sum (Multiset.cons_erase hM_mem)
        rw [p.parts_sum] at hcons; omega
    · have hcnt : 0 < (halveMultiset q).count x := Multiset.count_pos.mpr hx
      rw [count_halveMultiset] at hcnt
      have hqx : x ∈ q := Multiset.count_pos.mp (by omega)
      have hpx : x ∈ p.parts := by
        by_cases hk0 : k = 0
        · simp only [q, hk0, ↓reduceIte] at hqx; exact hqx
        · simp only [q, hk0, ↓reduceIte] at hqx
          exact Multiset.mem_of_le (Multiset.erase_le _ _) hqx
      unfold eoHalfPred; split_ifs with hxev
      · have hle : x ≤ M := Finset.le_sup (f := id)
          (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hpx, hxev⟩)
        omega
      · by_cases hk0 : k = 0
        · have := p.parts_pos hpx; omega
        · have hM_mem : M ∈ p.parts := (maxEven_mem_and_even (by omega)).1
          have := hp'.1 M hM_mem hM_even x hpx (Nat.not_even_iff_odd.mp hxev); omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' : IsMarkedEvenBelowOdd p₁ := (Finset.mem_filter.mp hp₁).2
    have hp₂' : IsMarkedEvenBelowOdd p₂ := (Finset.mem_filter.mp hp₂).2
    have hq_rec : ∀ (p : Nat.Partition (2 * m)), IsMarkedEvenBelowOdd p →
        eoBarReconstructParts ((p.parts.toFinset.filter Even).sup id / 2)
          (halveMultiset (if (p.parts.toFinset.filter Even).sup id / 2 = 0 then p.parts
            else p.parts.erase (2 * ((p.parts.toFinset.filter Even).sup id / 2)))) = p.parts := by
      intro p hp
      have hM_even : Even ((p.parts.toFinset.filter Even).sup id) := even_maxEven p
      have hhe := eoBar_halve_even hp
      dsimp only at hhe
      generalize hM_eq : (p.parts.toFinset.filter Even).sup id = M at hM_even hhe ⊢
      generalize hk_eq : M / 2 = k at hhe ⊢
      have h2k : 2 * k = M := by obtain ⟨t, ht⟩ := hM_even; omega
      rw [eoBarReconstructParts, add_self_halveMultiset hhe]
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte, Multiset.zero_add]
      · have hM_mem : M ∈ p.parts := hM_eq ▸ (maxEven_mem_and_even (by rw [hM_eq]; omega)).1
        simp only [hk0, ↓reduceIte, h2k, Multiset.singleton_add]
        exact Multiset.cons_erase hM_mem
    ext : 1; rw [← hq_rec p₁ hp₁', ← hq_rec p₂ hp₂']
    exact congrArg (fun s : Σ k : ℕ, Nat.Partition (m - k) ↦
      eoBarReconstructParts s.1 s.2.parts) heq
  · rintro ⟨k_s, q_s⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_range, Nat.Partition.restricted, Finset.mem_filter,
      Finset.mem_univ, true_and] at hs
    obtain ⟨hk_lt, hpred⟩ := hs
    have hsum : (eoBarReconstructParts k_s q_s.parts).sum = 2 * m := by
      rw [eoBarReconstructParts]; split_ifs with hk0
      · simp only [Multiset.zero_add, Multiset.sum_add]
        rw [q_s.parts_sum]; omega
      · simp [q_s.parts_sum]; omega
    let p : Nat.Partition (2 * m) :=
      ⟨eoBarReconstructParts k_s q_s.parts, fun {x} hx ↦ by
        rcases mem_eoBarReconstructParts.mp hx with ⟨hk0, rfl⟩ | hxr
        · omega
        · exact q_s.parts_pos hxr, hsum⟩
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p,
      isMarkedEvenBelowOdd_eoBarReconstruct (fun x hx ↦ q_s.parts_pos hx) hpred hsum⟩, ?_⟩
    have hmax := maxEven_eoBarReconstructParts (k := k_s) hpred
    have hk_rec : (p.parts.toFinset.filter Even).sup id / 2 = k_s := by rw [hmax]; omega
    have hq_rec : (if k_s = 0 then p.parts else p.parts.erase (2 * k_s)) =
        q_s.parts + q_s.parts := by
      dsimp only [p, eoBarReconstructParts]; by_cases hk0 : k_s = 0 <;> simp [hk0]
    rcases hf_eq : f p (Finset.mem_filter.mpr ⟨Finset.mem_univ p,
      isMarkedEvenBelowOdd_eoBarReconstruct (fun x hx ↦ q_s.parts_pos hx) hpred hsum⟩) with
      ⟨k₁, q₁⟩
    have hk1 : k₁ = k_s := by
      have := congrArg Sigma.fst hf_eq
      dsimp only [f] at this
      rw [← this, hk_rec]
    have hq1 : q₁.parts = q_s.parts := by
      have := congrArg (fun s : Σ k : ℕ, Nat.Partition (m - k) ↦ s.2.parts) hf_eq
      dsimp only [f] at this
      rw [← this, hk_rec, hq_rec, halveMultiset_add_self]
    subst hk1
    rw [Sigma.mk.inj_iff, heq_iff_eq]
    refine ⟨rfl, ?_⟩
    ext : 1
    exact hq1

private lemma coeff_eq_of_X_pow_dvd_sub_int {f g : ℤ⟦X⟧} {d : ℕ} (h : X ^ (d + 1) ∣ f - g) :
    coeff d f = coeff d g := by
  have h0 := X_pow_dvd_iff.mp h d (Nat.lt_succ_self d); rwa [map_sub, sub_eq_zero] at h0

private lemma tprod_sub_prod_range_dvd_int {g : ℕ → ℤ⟦X⟧}
    (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1) (d N : ℕ)
    (hN : ∀ i, N ≤ i → X ^ (d + 1) ∣ g i - 1) :
    X ^ (d + 1) ∣ (∏' i : ℕ, g i) - ∏ i ∈ Finset.range N, g i := by
  choose B hB using hg
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (B n)) fun n i hi ↦
    hB n i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, hp.tprod_eq, coeff_mk, sub_eq_zero]
  refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (le_max_left (B k) N))
    fun i hi ↦ hB k i (Nat.le_of_not_lt
      (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))).symm.trans
    (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (le_max_right (B k) N))
      fun i hi ↦ (pow_dvd_pow (X : ℤ⟦X⟧) (Nat.succ_le_succ (Nat.le_of_lt_succ hk))).trans
        (hN i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))))

private noncomputable def eoOddProdInt : ℤ⟦X⟧ :=
  ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))

private noncomputable def eoOddFinInt (k : ℕ) : ℤ⟦X⟧ :=
  ∏ j ∈ Finset.range k, (1 - (X : ℤ⟦X⟧) ^ (2 * j + 1))

private noncomputable def eoEvenFinInt (k : ℕ) : ℤ⟦X⟧ :=
  ∏ r ∈ Finset.range k, (1 - (X : ℤ⟦X⟧) ^ (2 * (r + 1)))

private noncomputable def eoF0Int : ℤ⟦X⟧ :=
  ∑' k : ℕ, (X : ℤ⟦X⟧) ^ k * invOfUnit (eoEvenFinInt k) 1

private noncomputable def eoHInt : ℤ⟦X⟧ :=
  mk fun m ↦ (eoBarCount (2 * m) : ℤ)

private noncomputable def eoGInt (k : ℕ) : ℤ⟦X⟧ :=
  mk fun n ↦ ((Nat.Partition.restricted n (eoHalfPred k)).card : ℤ)

private lemma constantCoeff_eoEvenFinInt (k : ℕ) : constantCoeff (eoEvenFinInt k) = 1 := by
  dsimp only [eoEvenFinInt]; rw [map_prod]; exact Finset.prod_eq_one fun r _ ↦ by simp

private lemma invOfUnit_eoEvenFinInt_zero : invOfUnit (eoEvenFinInt 0) 1 = 1 := by
  have he0 : eoEvenFinInt 0 = 1 := by dsimp only [eoEvenFinInt]; simp
  rw [he0]; refine (isUnit_one (M := ℤ⟦X⟧)).mul_left_cancel ?_
  rw [mul_invOfUnit (1 : ℤ⟦X⟧) 1 (by simp), one_mul]

private lemma summable_of_X_pow_dvd_int {u : ℕ → ℤ⟦X⟧}
    (hu : ∀ d k, d + 1 ≤ k → X ^ (d + 1) ∣ u k) : Summable u :=
  ((WithPiTopology.hasSum_iff_hasSum_coeff ℤ
    (g := mk fun d ↦ ∑ k ∈ Finset.range (d + 1), coeff d (u k))).mpr fun d ↦ by
    rw [coeff_mk]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ X_pow_dvd_iff.mp
      (hu d k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))) d (Nat.lt_succ_self d)).summable

private lemma tsum_sub_sum_range_dvd_int {u : ℕ → ℤ⟦X⟧}
    (hu : ∀ d k, d + 1 ≤ k → X ^ (d + 1) ∣ u k) (d N : ℕ)
    (hN : ∀ k, N ≤ k → X ^ (d + 1) ∣ u k) :
    X ^ (d + 1) ∣ (∑' k : ℕ, u k) - ∑ k ∈ Finset.range N, u k := by
  rw [X_pow_dvd_iff]; intro e he; rw [map_sub, sub_eq_zero, map_sum]
  refine ((hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_).unique
    ((WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp
      (summable_of_X_pow_dvd_int hu).hasSum e)).symm
  have hkN : N ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
  exact X_pow_dvd_iff.mp (hN k hkN) e he

private lemma eoOddProdInt_mul_eoF0Int : eoOddProdInt * eoF0Int = 1 := by
  let F : ℕ → ℤ⟦X⟧ :=
    fun r ↦ ∑' k : ℕ, (X : ℤ⟦X⟧) ^ ((2 * r + 1) * k) * invOfUnit (eoEvenFinInt k) 1
  have hF_step : ∀ r, (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * F r = F (r + 1) := by
    intro r
    have hpart : ∀ N,
        ∑ k ∈ Finset.range (N + 1),
            (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) *
              ((X : ℤ⟦X⟧) ^ ((2 * r + 1) * k) * invOfUnit (eoEvenFinInt k) 1) =
          (∑ k ∈ Finset.range (N + 1),
            (X : ℤ⟦X⟧) ^ ((2 * (r + 1) + 1) * k) * invOfUnit (eoEvenFinInt k) 1) -
            (X : ℤ⟦X⟧) ^ ((2 * r + 1) * (N + 1)) * invOfUnit (eoEvenFinInt N) 1 := by
      intro N; induction N with
      | zero => simp [invOfUnit_eoEvenFinInt_zero]
      | succ N ih =>
        rw [Finset.sum_range_succ _ (N + 1), ih, Finset.sum_range_succ _ (N + 1)]
        have hev_succ : eoEvenFinInt (N + 1) =
            eoEvenFinInt N * (1 - (X : ℤ⟦X⟧) ^ (2 * (N + 1))) := by
          dsimp only [eoEvenFinInt]; rw [Finset.prod_range_succ]
        have hinv_rel : invOfUnit (eoEvenFinInt N) 1 =
            (1 - (X : ℤ⟦X⟧) ^ (2 * (N + 1))) * invOfUnit (eoEvenFinInt (N + 1)) 1 := by
          refine (isUnit_iff_constantCoeff.mpr
            (constantCoeff_eoEvenFinInt N ▸ isUnit_one)).mul_left_cancel ?_
          rw [mul_invOfUnit _ 1 (constantCoeff_eoEvenFinInt N),
            show eoEvenFinInt N *
                  ((1 - (X : ℤ⟦X⟧) ^ (2 * (N + 1))) * invOfUnit (eoEvenFinInt (N + 1)) 1) =
              eoEvenFinInt (N + 1) * invOfUnit (eoEvenFinInt (N + 1)) 1 by rw [hev_succ]; ring,
            mul_invOfUnit _ 1 (constantCoeff_eoEvenFinInt (N + 1))]
        have hexp1 : (2 * r + 1) + (2 * r + 1) * (N + 1) = (2 * r + 1) * (N + 1 + 1) := by ring
        have hexp2 : (2 * r + 1) * (N + 1) + 2 * (N + 1) =
            (2 * (r + 1) + 1) * (N + 1) := by ring
        rw [hinv_rel, sub_mul, one_mul, sub_mul, one_mul, mul_sub]
        simp only [← mul_assoc, ← pow_add, hexp1, hexp2]
        ring
    ext d
    have hu1 : ∀ e k, e + 1 ≤ k → X ^ (e + 1) ∣
        (X : ℤ⟦X⟧) ^ ((2 * r + 1) * k) * invOfUnit (eoEvenFinInt k) 1 := fun e k hke ↦ by
      have hle : e + 1 ≤ (2 * r + 1) * k := by nlinarith
      exact dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) hle) _
    have hu2 : ∀ e k, e + 1 ≤ k → X ^ (e + 1) ∣
        (X : ℤ⟦X⟧) ^ ((2 * (r + 1) + 1) * k) * invOfUnit (eoEvenFinInt k) 1 := fun e k hke ↦ by
      have hle : e + 1 ≤ (2 * (r + 1) + 1) * k := by nlinarith
      exact dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) hle) _
    have hdvd1 := tsum_sub_sum_range_dvd_int hu1 d (d + 2) fun k hk ↦ hu1 d k (by omega)
    have hdvd2 := tsum_sub_sum_range_dvd_int hu2 d (d + 2) fun k hk ↦ hu2 d k (by omega)
    have hdvd_tail : X ^ (d + 1) ∣
        (X : ℤ⟦X⟧) ^ ((2 * r + 1) * (d + 2)) * invOfUnit (eoEvenFinInt (d + 1)) 1 := by
      have hle : d + 1 ≤ (2 * r + 1) * (d + 2) := by nlinarith
      exact dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) hle) _
    have heq1 : coeff d ((1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) * F r) =
        coeff d (∑ k ∈ Finset.range (d + 2),
          (1 - (X : ℤ⟦X⟧) ^ (2 * r + 1)) *
            ((X : ℤ⟦X⟧) ^ ((2 * r + 1) * k) * invOfUnit (eoEvenFinInt k) 1)) := by
      rw [← Finset.mul_sum]; refine coeff_eq_of_X_pow_dvd_sub_int ?_
      rw [← mul_sub]; exact dvd_mul_of_dvd_right hdvd1 _
    have heq2 : coeff d (F (r + 1)) =
        coeff d (∑ k ∈ Finset.range (d + 2),
          (X : ℤ⟦X⟧) ^ ((2 * (r + 1) + 1) * k) * invOfUnit (eoEvenFinInt k) 1) :=
      coeff_eq_of_X_pow_dvd_sub_int hdvd2
    rw [heq1, heq2, hpart (d + 1), map_sub,
      X_pow_dvd_iff.mp hdvd_tail d (Nat.lt_succ_self d), sub_zero]
  have hF_ind : ∀ N, eoOddFinInt N * F 0 = F N := fun N ↦ by
    induction N with
    | zero => simp [eoOddFinInt, F]
    | succ N ih =>
      rw [eoOddFinInt, Finset.prod_range_succ, ← eoOddFinInt,
        mul_comm _ (1 - _), mul_assoc, ih, hF_step]
  have hF0_eq : F 0 = eoF0Int := by dsimp only [F, eoF0Int]; congr 1; funext k; simp
  ext d
  have h1 : coeff d (eoOddProdInt * F 0) = coeff d (eoOddFinInt (d + 1) * F 0) := by
    have hdvd : X ^ (d + 1) ∣ eoOddProdInt - eoOddFinInt (d + 1) := by
      have hp_odd := WithPiTopology.hasProd_of_X_pow_dvd_sub_one
        (g := fun n : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))
        (fun e ↦ Finset.range (e + 1)) fun e n hn ↦ by
          rw [sub_sub_cancel_left]
          have := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
          exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))
      rw [X_pow_dvd_iff]; intro e he; dsimp only [eoOddProdInt]
      rw [map_sub, hp_odd.tprod_eq, coeff_mk, sub_eq_zero]
      refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
        (Finset.range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ he))) fun n hn ↦ ?_).symm
      rw [sub_sub_cancel_left]
      have := Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hn).2)
      exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))
    exact coeff_eq_of_X_pow_dvd_sub_int (by rw [← sub_mul]; exact dvd_mul_of_dvd_left hdvd _)
  have h2 : coeff d (F (d + 1)) = coeff d (1 : ℤ⟦X⟧) := by
    have hu : ∀ e k, e + 1 ≤ k → X ^ (e + 1) ∣
        (X : ℤ⟦X⟧) ^ ((2 * (d + 1) + 1) * k) * invOfUnit (eoEvenFinInt k) 1 := fun e k hke ↦ by
      have hle : e + 1 ≤ (2 * (d + 1) + 1) * k := by nlinarith
      exact dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) hle) _
    have hdvd := tsum_sub_sum_range_dvd_int hu d 1 fun k hk ↦ by
      have hle : d + 1 ≤ (2 * (d + 1) + 1) * k := by nlinarith
      exact dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) hle) _
    rw [coeff_eq_of_X_pow_dvd_sub_int hdvd, Finset.sum_range_one]
    simp [invOfUnit_eoEvenFinInt_zero]
  rw [← hF0_eq, h1, hF_ind (d + 1), h2]

private lemma eoGInt_mul_eoOddProdInt (k : ℕ) :
    eoGInt k * eoOddProdInt = eoOddFinInt k * invOfUnit (eoEvenFinInt k) 1 := by
  let invF : ℕ → ℤ⟦X⟧ :=
    fun i ↦ if eoHalfPred k (i + 1) then 1 - (X : ℤ⟦X⟧) ^ (i + 1) else 1
  have hdvd_invF : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ invF i - 1 := fun d ↦
    ⟨d + 1, fun i hi ↦ by
      dsimp only [invF]; split_ifs
      · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))
      · simp⟩
  have hG_invF : eoGInt k * (∏' i : ℕ, invF i) = 1 := by
    let fac : ℕ → ℤ⟦X⟧ :=
      fun i ↦ if eoHalfPred k (i + 1) then ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1
    have hmul_one : ∀ i, fac i * invF i = 1 := fun i ↦ by
      dsimp only [fac, invF]; split_ifs
      · simpa [pow_mul] using WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
          (by simp : constantCoeff ((X : ℤ⟦X⟧) ^ (i + 1)) = 0)
      · exact mul_one 1
    have hdvd_fac : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ fac i - 1 := fun d ↦ by
      obtain ⟨B, hB⟩ := hdvd_invF d
      refine ⟨B, fun i hi ↦ ?_⟩
      rw [show fac i - 1 = fac i * (1 - invF i) by rw [mul_sub, mul_one, hmul_one]]
      exact dvd_mul_of_dvd_right (dvd_neg.mp (by simpa using hB i hi)) _
    dsimp only [eoGInt]
    rw [Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (eoHalfPred k),
      tprod_mul_tprod hdvd_fac hdvd_invF]
    simp_rw [hmul_one]; exact tprod_one
  have hsplit_odd : (∏' n : ℕ, invF (2 * n + 1)) = eoEvenFinInt k := by
    ext d
    have hdvd := tprod_sub_prod_range_dvd_int
      (fun e ↦ ⟨(hdvd_invF e).choose, fun n hn ↦
        (hdvd_invF e).choose_spec (2 * n + 1) (by omega)⟩) d k fun n hn ↦ by
          have hnk : ¬ n < k := by omega
          have hp2 : ¬ eoHalfPred k (2 * n + 1 + 1) := by
            unfold eoHalfPred; split_ifs with hev
            · omega
            · exact absurd ⟨n + 1, by omega⟩ hev
          simp [invF, hp2]
    rw [coeff_eq_of_X_pow_dvd_sub_int hdvd]; dsimp only [eoEvenFinInt]; congr 1
    refine Finset.prod_congr rfl fun n hn ↦ ?_
    have hnk : n < k := Finset.mem_range.mp hn
    have hp2 : eoHalfPred k (2 * n + 1 + 1) := by
      unfold eoHalfPred; split_ifs with hev
      · omega
      · exact absurd ⟨n + 1, by omega⟩ hev
    dsimp only [invF]; split_ifs
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
  have hsplit_even : eoOddFinInt k * (∏' n : ℕ, invF (2 * n)) = eoOddProdInt := by
    ext d; set N := max k (d + 1)
    have hdN : d + 1 ≤ N := le_max_right k (d + 1)
    have hdvd1 := tprod_sub_prod_range_dvd_int
      (fun e ↦ ⟨(hdvd_invF e).choose, fun n hn ↦
        (hdvd_invF e).choose_spec (2 * n) (by omega)⟩) d N fun n hn ↦ by
          have hp2 : eoHalfPred k (2 * n + 1) := by
            unfold eoHalfPred; split_ifs with hev
            · obtain ⟨t, ht⟩ := hev; omega
            · omega
          simp only [invF, hp2, ↓reduceIte, sub_sub_cancel_left]
          exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))
    have hdvd2 := tprod_sub_prod_range_dvd_int (g := fun n : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))
      (fun e ↦ ⟨e + 1, fun n hn ↦ by
        rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))⟩) d N
      fun n hn ↦ by rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))
    dsimp only [eoOddProdInt]
    rw [coeff_eq_of_X_pow_dvd_sub_int (by rw [← mul_sub]; exact dvd_mul_of_dvd_right hdvd1 _),
      coeff_eq_of_X_pow_dvd_sub_int hdvd2]; congr 1
    have hsub : Finset.range k ⊆ Finset.range N := Finset.range_mono (le_max_left k (d + 1))
    rw [← Finset.prod_sdiff hsub]
    have hlow : (∏ i ∈ Finset.range N \ Finset.range k, invF (2 * i)) *
        (eoOddFinInt k * ∏ i ∈ Finset.range k, invF (2 * i)) =
        (∏ i ∈ Finset.range N \ Finset.range k, invF (2 * i)) * eoOddFinInt k := by
      congr 1
      have hk1 : (∏ i ∈ Finset.range k, invF (2 * i)) = 1 := Finset.prod_eq_one fun i hi ↦ by
        have hik : i < k := Finset.mem_range.mp hi
        have hp2 : ¬ eoHalfPred k (2 * i + 1) := by
          unfold eoHalfPred; split_ifs with hev
          · obtain ⟨t, ht⟩ := hev; omega
          · omega
        simp [invF, hp2]
      rw [hk1, mul_one]
    rw [mul_left_comm, hlow]; dsimp only [eoOddFinInt]; rw [← Finset.prod_sdiff hsub]; congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hik : k ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2)
    have hp2 : eoHalfPred k (2 * i + 1) := by
      unfold eoHalfPred; split_ifs with hev
      · obtain ⟨t, ht⟩ := hev; omega
      · omega
    simp [invF, hp2]
  have hsp := tprod_eq_prod_range_tprod_mul_add (NeZero.ne 2) hdvd_invF
  rw [Finset.prod_range_succ, Finset.prod_range_one] at hsp
  simp only [add_zero] at hsp
  have h1 := hG_invF; rw [hsp, hsplit_odd] at h1
  have h2 : eoGInt k * eoOddProdInt * eoEvenFinInt k = eoOddFinInt k := by
    calc eoGInt k * eoOddProdInt * eoEvenFinInt k
        = eoOddFinInt k * (eoGInt k * ((∏' n : ℕ, invF (2 * n)) * eoEvenFinInt k)) := by
          rw [← hsplit_even]; ring
      _ = eoOddFinInt k := by rw [h1, mul_one]
  calc eoGInt k * eoOddProdInt
      = (eoGInt k * eoOddProdInt * eoEvenFinInt k) * invOfUnit (eoEvenFinInt k) 1 := by
        rw [mul_assoc, mul_invOfUnit _ 1 (constantCoeff_eoEvenFinInt k), mul_one]
    _ = eoOddFinInt k * invOfUnit (eoEvenFinInt k) 1 := by rw [h2]

private noncomputable def eoAInt (k : ℕ) : ℤ⟦X⟧ :=
  (X : ℤ⟦X⟧) ^ k * invOfUnit (eoEvenFinInt k) 1

private noncomputable def eoBInt (m : ℕ) : ℤ⟦X⟧ :=
  (-1 : ℤ⟦X⟧) ^ m * (X : ℤ⟦X⟧) ^ (m * (m + 1)) * invOfUnit (eoEvenFinInt m) 1

private lemma eoBInt_hasSum : HasSum eoBInt (jacobiJ ℤ 2) := by
  have he := hasSum_euler_qExp_base (-(X : ℤ⟦X⟧) ^ 2) (q := (X : ℤ⟦X⟧) ^ 2) (by simp)
  rw [show (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ 2) * ((X : ℤ⟦X⟧) ^ 2) ^ n)) = jacobiJ ℤ 2 by
    rw [jacobiJ_eq_tprod]; congr 1; funext n
    rw [← pow_mul, neg_mul, ← pow_add, ← sub_eq_add_neg]; congr 2; omega] at he
  refine he.congr_fun fun m ↦ ?_
  have hev : (∏ i ∈ Finset.range m, (1 - ((X : ℤ⟦X⟧) ^ 2) ^ (i + 1))) = eoEvenFinInt m := by
    dsimp only [eoEvenFinInt]; refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [← pow_mul]
  have hexp : 2 * m + 2 * (m * (m - 1) / 2) = m * (m + 1) := by
    rcases m with _ | k
    · rfl
    · have h1 : 2 * ((k + 1) * k / 2) = (k + 1) * k := by
        rw [mul_comm (k + 1) k]
        exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
      simp only [Nat.add_sub_cancel] at h1 ⊢; linarith
  dsimp only [eoBInt]
  conv_rhs =>
    rw [hev, neg_pow, ← pow_mul, ← pow_mul, mul_assoc ((-1 : ℤ⟦X⟧) ^ m), ← pow_add, hexp]

private lemma pow_dvd_sum_range_mul_sub_tri {R : Type*} [CommRing R] (x : R)
    (fA fB : ℕ → R) (ha : ∀ k, x ^ k ∣ fA k) (hb : ∀ m, x ^ (m * (m + 1)) ∣ fB m) (d : ℕ) :
    x ^ (d + 1) ∣
      (∑ k ∈ Finset.range (d + 1), fA k) * (∑ m ∈ Finset.range (d + 1), fB m) -
        ∑ j ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (j + 1), fA (j - m) * fB m := by
  have hsplit : ∀ n : ℕ,
      ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1 - m), fA k * fB m =
        ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (j + 1), fA (j - m) * fB m := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ (fun j ↦ ∑ m ∈ Finset.range (j + 1), fA (j - m) * fB m), ← ih,
        Finset.sum_range_succ (fun m ↦ ∑ k ∈ Finset.range (n + 1 + 1 - m), fA k * fB m)]
      simp only [Nat.add_sub_cancel_left, Finset.range_one, Finset.sum_singleton]
      rw [Finset.sum_range_succ (fun m ↦ fA (n + 1 - m) * fB m)]
      simp only [Nat.sub_self, ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hsub : n + 1 + 1 - m = (n + 1 - m) + 1 := by omega
      rw [hsub, Finset.sum_range_succ]
  have hprod : (∑ k ∈ Finset.range (d + 1), fA k) * (∑ m ∈ Finset.range (d + 1), fB m) =
      (∑ m ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1 - m), fA k * fB m) +
        ∑ m ∈ Finset.range (d + 1), ∑ k ∈ Finset.Ico (d + 1 - m) (d + 1), fA k * fB m := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_range_add_sum_Ico fA (Nat.sub_le (d + 1) m), add_mul, Finset.sum_mul,
      Finset.sum_mul]
  rw [hprod, hsplit d, add_sub_cancel_left]
  refine Finset.dvd_sum fun m hm ↦ Finset.dvd_sum fun k hk ↦ ?_
  have hm_lt : m < d + 1 := Finset.mem_range.mp hm
  have hk_ge : d + 1 - m ≤ k := (Finset.mem_Ico.mp hk).1
  have hexp : d + 1 ≤ k + m * (m + 1) := by
    have : m ≤ m * (m + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  refine (pow_dvd_pow x hexp).trans ?_
  rw [pow_add]
  exact mul_dvd_mul (ha k) (hb m)

section
attribute [local irreducible] eoAInt eoBInt

private lemma eoAInt_mul_eoBInt_sum_sub_tri_dvd (d : ℕ) :
    X ^ (d + 1) ∣
      (∑ k ∈ Finset.range (d + 1), eoAInt k) * (∑ m ∈ Finset.range (d + 1), eoBInt m) -
        ∑ j ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (j + 1), eoAInt (j - m) * eoBInt m :=
  pow_dvd_sum_range_mul_sub_tri (X : ℤ⟦X⟧) eoAInt eoBInt
    (fun k ↦ by unfold eoAInt; exact dvd_mul_right ((X : ℤ⟦X⟧) ^ k) _)
    (fun m ↦ by
      unfold eoBInt
      exact dvd_mul_of_dvd_left (dvd_mul_left ((X : ℤ⟦X⟧) ^ (m * (m + 1))) _) _) d

end

private lemma coeff_eoF0Int_mul_jacobiJ_two (d : ℕ) :
    coeff d (eoF0Int * jacobiJ ℤ 2) =
      coeff d (∑ j ∈ Finset.range (d + 1),
        ∑ m ∈ Finset.range (j + 1), eoAInt (j - m) * eoBInt m) := by
  have ha_sum : HasSum eoAInt eoF0Int :=
    (summable_of_X_pow_dvd_int fun e k hke ↦
      dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) hke) _).hasSum
  have hdvd_a : X ^ (d + 1) ∣ (∑ k ∈ Finset.range (d + 1), eoAInt k) - eoF0Int := by
    rw [X_pow_dvd_iff]; intro e he; rw [map_sub, sub_eq_zero, map_sum]
    refine (hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_).unique
      ((WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp ha_sum e)
    have hkd : d + 1 ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
    exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) hkd) _) e he
  have hdvd_b : X ^ (d + 1) ∣ (∑ m ∈ Finset.range (d + 1), eoBInt m) - jacobiJ ℤ 2 := by
    rw [X_pow_dvd_iff]; intro e he; rw [map_sub, sub_eq_zero, map_sum]
    refine (hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_).unique
      ((WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp eoBInt_hasSum e)
    have hmd : d + 1 ≤ m := Nat.le_of_not_lt (Finset.mem_range.not.mp hm)
    have hle : d + 1 ≤ m * (m + 1) := by nlinarith
    exact X_pow_dvd_iff.mp
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (X : ℤ⟦X⟧) hle) _) _) e he
  have hdvd_prod : X ^ (d + 1) ∣
      (∑ k ∈ Finset.range (d + 1), eoAInt k) * (∑ m ∈ Finset.range (d + 1), eoBInt m) -
        eoF0Int * jacobiJ ℤ 2 := by
    rw [show (∑ k ∈ Finset.range (d + 1), eoAInt k) * (∑ m ∈ Finset.range (d + 1), eoBInt m) -
          eoF0Int * jacobiJ ℤ 2 =
        ((∑ k ∈ Finset.range (d + 1), eoAInt k) - eoF0Int) *
          (∑ m ∈ Finset.range (d + 1), eoBInt m) +
          eoF0Int * ((∑ m ∈ Finset.range (d + 1), eoBInt m) - jacobiJ ℤ 2) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hdvd_a _) (dvd_mul_of_dvd_right hdvd_b _)
  rw [← coeff_eq_of_X_pow_dvd_sub_int hdvd_prod,
    ← coeff_eq_of_X_pow_dvd_sub_int (eoAInt_mul_eoBInt_sum_sub_tri_dvd d)]

open QAnalogue in
private lemma eoHInt_mul_eoOddProdInt : eoHInt * eoOddProdInt = eoF0Int * jacobiJ ℤ 2 := by
  have hH_sum : HasSum (fun k : ℕ ↦ (X : ℤ⟦X⟧) ^ k * eoGInt k) eoHInt := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro m
    have hfin : ∑ k ∈ Finset.range (m + 1), coeff m ((X : ℤ⟦X⟧) ^ k * eoGInt k) =
        coeff m eoHInt := by
      dsimp only [eoHInt]
      rw [coeff_mk, eoBarCount_two_mul_eq_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [coeff_X_pow_mul']; split_ifs
      · exact coeff_mk _ _
    rw [← hfin]; refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hkm : ¬ k ≤ m := by have := Finset.mem_range.not.mp hk; omega
    rw [coeff_X_pow_mul']; split_ifs
    · rfl
  have hdiag : ∀ j, (X : ℤ⟦X⟧) ^ j * eoGInt j * eoOddProdInt =
      ∑ m ∈ Finset.range (j + 1), eoAInt (j - m) * eoBInt m := by
    intro j
    rw [mul_assoc, eoGInt_mul_eoOddProdInt j, ← mul_assoc, mul_comm ((X : ℤ⟦X⟧) ^ j)]
    have hodd_prod : eoOddFinInt j =
        ∏ i ∈ Finset.range j, (1 + (-X : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ 2) ^ i) := by
      dsimp only [eoOddFinInt]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_mul, neg_mul, ← pow_succ', ← sub_eq_add_neg]
    rw [hodd_prod, prod_one_add_mul_pow ((X : ℤ⟦X⟧) ^ 2) (-X) j, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hqb : qBinom ((X : ℤ⟦X⟧) ^ 2) j m * invOfUnit (eoEvenFinInt j) 1 =
        invOfUnit (eoEvenFinInt m) 1 * invOfUnit (eoEvenFinInt (j - m)) 1 := by
      have hmul := qBinom_mul_qPochhammer_mul_qPochhammer ((X : ℤ⟦X⟧) ^ 2) hmj
      have hqp : ∀ r, qPochhammer ((X : ℤ⟦X⟧) ^ 2) ((X : ℤ⟦X⟧) ^ 2) r = eoEvenFinInt r := fun r ↦ by
        rw [qPochhammer_self_eq_prod_range]; dsimp only [eoEvenFinInt]
        refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [← pow_mul]
      rw [hqp, hqp, hqp] at hmul
      have hu : IsUnit (eoEvenFinInt m * eoEvenFinInt (j - m)) := by
        rw [isUnit_iff_constantCoeff, map_mul, constantCoeff_eoEvenFinInt,
          constantCoeff_eoEvenFinInt, mul_one]
        exact isUnit_one
      refine hu.mul_left_cancel ?_
      rw [show eoEvenFinInt m * eoEvenFinInt (j - m) *
            (qBinom ((X : ℤ⟦X⟧) ^ 2) j m * invOfUnit (eoEvenFinInt j) 1) =
          (qBinom ((X : ℤ⟦X⟧) ^ 2) j m * eoEvenFinInt m * eoEvenFinInt (j - m)) *
            invOfUnit (eoEvenFinInt j) 1 by ring,
        hmul, mul_invOfUnit _ 1 (constantCoeff_eoEvenFinInt j),
        show eoEvenFinInt m * eoEvenFinInt (j - m) *
            (invOfUnit (eoEvenFinInt m) 1 * invOfUnit (eoEvenFinInt (j - m)) 1) =
          (eoEvenFinInt m * invOfUnit (eoEvenFinInt m) 1) *
            (eoEvenFinInt (j - m) * invOfUnit (eoEvenFinInt (j - m)) 1) by ring,
        mul_invOfUnit _ 1 (constantCoeff_eoEvenFinInt m),
        mul_invOfUnit _ 1 (constantCoeff_eoEvenFinInt (j - m)), mul_one]
    have hexp : 2 * (m * (m - 1) / 2) + m + j = (j - m) + m * (m + 1) := by
      rcases m with _ | k
      · simp
      · have h1 : 2 * ((k + 1) * k / 2) = (k + 1) * k := by
          rw [mul_comm (k + 1) k]
          exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
        have h2 : (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        simp only [Nat.add_sub_cancel] at h1 ⊢; omega
    dsimp only [eoAInt, eoBInt]
    calc qBinom ((X : ℤ⟦X⟧) ^ 2) j m * ((X : ℤ⟦X⟧) ^ 2) ^ (m * (m - 1) / 2) *
            (-X : ℤ⟦X⟧) ^ m * (X : ℤ⟦X⟧) ^ j * invOfUnit (eoEvenFinInt j) 1
        = (-1 : ℤ⟦X⟧) ^ m *
            ((X : ℤ⟦X⟧) ^ (2 * (m * (m - 1) / 2)) * (X : ℤ⟦X⟧) ^ m * (X : ℤ⟦X⟧) ^ j) *
            (qBinom ((X : ℤ⟦X⟧) ^ 2) j m * invOfUnit (eoEvenFinInt j) 1) := by
          rw [← pow_mul, neg_pow]; ring
      _ = (-1 : ℤ⟦X⟧) ^ m * (X : ℤ⟦X⟧) ^ ((j - m) + m * (m + 1)) *
            (invOfUnit (eoEvenFinInt m) 1 * invOfUnit (eoEvenFinInt (j - m)) 1) := by
          rw [← pow_add, ← pow_add, hexp, hqb]
      _ = (X : ℤ⟦X⟧) ^ (j - m) * invOfUnit (eoEvenFinInt (j - m)) 1 *
            ((-1 : ℤ⟦X⟧) ^ m * (X : ℤ⟦X⟧) ^ (m * (m + 1)) * invOfUnit (eoEvenFinInt m) 1) := by
          rw [pow_add]; ring
  have hsum1 := hH_sum.mul_right eoOddProdInt
  ext d
  have hdvd : X ^ (d + 1) ∣
      (∑ j ∈ Finset.range (d + 1), (X : ℤ⟦X⟧) ^ j * eoGInt j * eoOddProdInt) -
        eoHInt * eoOddProdInt := by
    rw [X_pow_dvd_iff]; intro e he; rw [map_sub, sub_eq_zero, map_sum]
    refine (hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_).unique
      ((WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hsum1 e)
    have hjd : d + 1 ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp hj)
    exact X_pow_dvd_iff.mp
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) hjd) _) _) e he
  rw [← coeff_eq_of_X_pow_dvd_sub_int hdvd, coeff_eoF0Int_mul_jacobiJ_two]; simp_rw [hdiag]

private lemma eoBarSeries_int_mul_jacobiJ_two_sq :
    eoBarSeries ℤ * jacobiJ ℤ 2 ^ 2 = jacobiJ ℤ 4 ^ 3 := by
  have hH_odd_sq : eoHInt * eoOddProdInt ^ 2 = jacobiJ ℤ 2 := by
    calc eoHInt * eoOddProdInt ^ 2 = (eoHInt * eoOddProdInt) * eoOddProdInt := by ring
      _ = (eoOddProdInt * eoF0Int) * jacobiJ ℤ 2 := by rw [eoHInt_mul_eoOddProdInt]; ring
      _ = jacobiJ ℤ 2 := by rw [eoOddProdInt_mul_eoF0Int, one_mul]
  have hexp_H : expand 2 (NeZero.ne 2) eoHInt = eoBarSeries ℤ := by
    ext n; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [coeff_expand_mul, coeff_eoBarSeries]; dsimp only [eoHInt]; rw [coeff_mk]
    · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by omega), coeff_eoBarSeries,
        eoBarCount_odd, Nat.cast_zero]
  have hexp_odd : expand 2 (NeZero.ne 2) eoOddProdInt =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (4 * n + 2)) := by
    have hm : Multipliable fun n : ℕ ↦ (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) :=
      (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun d n hn ↦ by
        rw [sub_sub_cancel_left]
        have := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
        exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))).multipliable
    dsimp only [eoOddProdInt]; rw [expand_tprod hm 2 (NeZero.ne 2)]; congr 1; funext n
    rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]; congr 2; omega
  have h_step2 := congrArg (expand 2 (NeZero.ne 2)) hH_odd_sq
  rw [map_mul, map_pow, hexp_H, hexp_odd, expand_jacobiJ] at h_step2
  have h42 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (4 * n + 2))) * jacobiJ ℤ 4 = jacobiJ ℤ 2 := by
    simpa [jacobiJ_def] using tprod_one_sub_four_add_two_mul_expand_four (R := ℤ)
  calc eoBarSeries ℤ * jacobiJ ℤ 2 ^ 2
      = (eoBarSeries ℤ * (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (4 * n + 2))) ^ 2) * jacobiJ ℤ 4 ^ 2 := by
        rw [← h42]; ring
    _ = jacobiJ ℤ 4 ^ 3 := by rw [h_step2]; ring

end GeneratingFunction

/-- Denominator-free generating function identity
$\left(\sum_{n=0}^{\infty} \overline{\mathcal{EO}}(n) X^n\right) J_2(X)^2 = J_4(X)^3$ over any
commutative ring $R$. -/
theorem eoBarSeries_mul_jacobiJ_two_sq (R : Type*) [CommRing R] :
    eoBarSeries R * jacobiJ R 2 ^ 2 = jacobiJ R 4 ^ 3 := by
  have h := congrArg (map (Int.castRingHom R)) eoBarSeries_int_mul_jacobiJ_two_sq
  simpa only [map_mul, map_pow, map_eoBarSeries, map_jacobiJ] using h

/-- Andrews' generating function identity
$\sum_{n=0}^{\infty} \overline{\mathcal{EO}}(n) X^n = J_4(X)^3 / J_2(X)^2$ (`\label{defn-EO-bar}`,
\cite[Eq. (3.2)]{Andrews-Ann-18}). -/
theorem eoBarSeries_eq_jacobiJ_div (R : Type*) [CommRing R] :
    eoBarSeries R = jacobiJ R 4 ^ 3 * invOfUnit (jacobiJ R 2 ^ 2) 1 := by
  refine ((isUnit_jacobiJ R 2).pow 2).mul_right_cancel ?_
  rw [eoBarSeries_mul_jacobiJ_two_sq, mul_assoc, invOfUnit_mul _ 1 (by simp), mul_one]

/-- Modulo-$4$ generating function reduction
$\sum_{n=0}^{\infty} \overline{\mathcal{EO}}(n) X^n \equiv J_2(X)^2 J_4(X) \pmod{4}$
(\cite[p.333]{Ray+Barman-NT-20}). -/
theorem eoBarSeries_zmod_four :
    eoBarSeries (ZMod 4) = jacobiJ (ZMod 4) 2 ^ 2 * jacobiJ (ZMod 4) 4 := by
  refine ((isUnit_jacobiJ (ZMod 4) 2).pow 2).mul_right_cancel ?_
  rw [eoBarSeries_mul_jacobiJ_two_sq]
  calc jacobiJ (ZMod 4) 4 ^ 3
      = jacobiJ (ZMod 4) 4 ^ 2 * jacobiJ (ZMod 4) 4 := by ring
    _ = jacobiJ (ZMod 4) 2 ^ 4 * jacobiJ (ZMod 4) 4 := by rw [jacobiJ_two_pow_four_zmod_four]
    _ = jacobiJ (ZMod 4) 2 ^ 2 * jacobiJ (ZMod 4) 4 * jacobiJ (ZMod 4) 2 ^ 2 := by ring

end Papers.arxiv_2110_12682
