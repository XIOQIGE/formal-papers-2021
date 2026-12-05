module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritram Dhar, "Proofs of Two Formulas of
   Vladeta Jovovic", arXiv:2112.07762, https://arxiv.org/abs/2112.07762. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07762.Basic
public import PaperLib.Analysis.QCalculus.QGauss

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Analytic Proof of Jovovic's Formula 1 and Generating Function Identities

This module formalizes the generating-function proof of Jovovic's first formula
$a(n) = 2 p(n) - p(n + 1)$ ($n \ge 1$) and the Section 6 generating function $G_m(q)$ from Aritram
Dhar's paper *"Proofs of Two Formulas of Vladeta Jovovic"* (`arXiv:2112.07762`, verified under
standard Lean axioms).

## Main declarations

- `Papers.arxiv_2112_07762.genFunGm`, `Papers.arxiv_2112_07762.genFunA`,
  `Papers.arxiv_2112_07762.genFunB`: complex generating functions $G_m(q)$, $A(q) = G_2(q)$, and
  $B(q)$ on the open unit disk.
- `Papers.arxiv_2112_07762.summable_pGe_mul_pow`, `Papers.arxiv_2112_07762.tsum_pGe_mul_pow`,
  `Papers.arxiv_2112_07762.summable_card_partition_mul_pow`,
  `Papers.arxiv_2112_07762.tsum_card_partition_mul_pow`: analytic generating functions for
  partitions with parts at least $k$ and unrestricted partitions.
- `Papers.arxiv_2112_07762.summable_aSeqM_mul_pow`, `Papers.arxiv_2112_07762.genFunGm_eq_tsum`,
  `Papers.arxiv_2112_07762.genFunA_eq_tsum`,
  `Papers.arxiv_2112_07762.genFunA_eq_qPochhammer_series`,
  `Papers.arxiv_2112_07762.genFunA_eq_heine`,
  `Papers.arxiv_2112_07762.genFunA_eq_cauchy_diff`,
  `Papers.arxiv_2112_07762.genFunA_eq_closed_form`,
  `Papers.arxiv_2112_07762.summable_bSeqInt_mul_pow`,
  `Papers.arxiv_2112_07762.genFunA_eq_genFunB`: generating-function identities via Heine's
  first transformation and Euler's first $q$-exponential identity.
- `Papers.arxiv_2112_07762.formula1_analytic_int`,
  `Papers.arxiv_2112_07762.formula1_analytic`: coefficient extraction yielding Formula 1 for all
  $n \ge 1$.

## Source correspondence

Formalizes the analytic arguments from `arXiv:2112.07762`:

- Section 3 (Analytic Proof of Formula 1): `genFunA`, `genFunB`, `summable_pGe_mul_pow`,
  `tsum_pGe_mul_pow`, `summable_card_partition_mul_pow`, `tsum_card_partition_mul_pow`,
  `genFunA_eq_tsum`, `genFunA_eq_qPochhammer_series`, `genFunA_eq_heine`,
  `genFunA_eq_cauchy_diff`, `genFunA_eq_closed_form`, `summable_bSeqInt_mul_pow`,
  `genFunA_eq_genFunB`, `formula1_analytic_int`, `formula1_analytic`.
- Section 6 (Conclusion): `genFunGm`, `summable_aSeqM_mul_pow`, `genFunGm_eq_tsum`,
  `genFunA_eq_genFunGm`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2112_07762

/-! ### Generating Functions -/

/-- The generating function $G_m(q) = \sum_{n=1}^\infty a_m(n) q^n$ for partitions of `n`
whose smallest part occurs at least `m` times. -/
noncomputable def genFunGm (m : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, (aSeqM m (n + 1) : ℂ) * q ^ (n + 1)

/-- Definitional unfolding of `genFunGm`. -/
theorem genFunGm_def (m : ℕ) (q : ℂ) :
    genFunGm m q = ∑' n : ℕ, (aSeqM m (n + 1) : ℂ) * q ^ (n + 1) :=
  rfl

@[simp]
theorem genFunGm_zero (m : ℕ) : genFunGm m 0 = 0 := by
  simp [genFunGm_def]

/-- The generating function $A(q) = \sum_{n=1}^\infty a(n) q^n$ for partitions whose smallest part
occurs at least twice. -/
noncomputable def genFunA (q : ℂ) : ℂ :=
  ∑' n : ℕ, (aSeq (n + 1) : ℂ) * q ^ (n + 1)

/-- Definitional unfolding of `genFunA`. -/
theorem genFunA_def (q : ℂ) :
    genFunA q = ∑' n : ℕ, (aSeq (n + 1) : ℂ) * q ^ (n + 1) :=
  rfl

@[simp]
theorem genFunA_zero : genFunA 0 = 0 := by
  simp [genFunA_def]

/-- Identification of `genFunA q` with the `m = 2` specialization `genFunGm 2 q`. -/
theorem genFunA_eq_genFunGm (q : ℂ) : genFunA q = genFunGm 2 q :=
  rfl

/-- The generating function $B(q) = \sum_{n=1}^\infty b(n) q^n$ for the partition difference
sequence $b(n) = 2 p(n) - p(n + 1)$. -/
noncomputable def genFunB (q : ℂ) : ℂ :=
  ∑' n : ℕ, (bSeqInt (n + 1) : ℂ) * q ^ (n + 1)

/-- Definitional unfolding of `genFunB`. -/
theorem genFunB_def (q : ℂ) :
    genFunB q = ∑' n : ℕ, (bSeqInt (n + 1) : ℂ) * q ^ (n + 1) :=
  rfl

@[simp]
theorem genFunB_zero : genFunB 0 = 0 := by
  simp [genFunB_def]

/-! ### Analytic Generating Function for Restricted and Unrestricted Partitions -/

private noncomputable def invOneSubXPow (a : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.invOfUnit (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) 1

private lemma constantCoeff_one_sub_X_pow (R : Type*) [CommRing R] {a : ℕ} (ha : 1 ≤ a) :
    PowerSeries.constantCoeff (1 - (PowerSeries.X : R⟦X⟧) ^ a) = 1 := by
  have ha0 : a ≠ 0 := by omega
  simp [ha0]

private lemma invOneSubXPow_eq_mk {a : ℕ} (ha : 1 ≤ a) :
    invOneSubXPow a = PowerSeries.mk fun n ↦ if a ∣ n then 1 else 0 := by
  have hcc : PowerSeries.constantCoeff (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) = 1 :=
    constantCoeff_one_sub_X_pow ℤ ha
  let g : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ if a ∣ n then 1 else 0
  have hmul : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) * g = 1 := by
    ext n
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
    simp only [g, PowerSeries.coeff_mk]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have ha0 : a ≠ 0 := by omega
      simp [ha0]
    · simp only [hn.ne', ↓reduceIte]
      by_cases han : a ≤ n
      · have hiff : a ∣ n ↔ a ∣ n - a := by
          constructor
          · rintro ⟨t, ht⟩
            refine ⟨t - 1, ?_⟩
            have ht1 : 1 ≤ t := by nlinarith
            have hmul_t : a * (t - 1) + a = a * t := by zify [ht1]; ring
            omega
          · rintro ⟨t, ht⟩
            refine ⟨t + 1, ?_⟩
            have hmul_t : a * (t + 1) = a * t + a := by ring
            omega
        by_cases hd : a ∣ n
        · simp [han, hd, hiff.mp hd]
        · simp [han, hd, mt hiff.mpr hd]
      · have hnd : ¬ a ∣ n := fun hd ↦ han (Nat.le_of_dvd hn hd)
        simp [han, hnd]
  exact (PowerSeries.isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)).mul_left_cancel
    ((PowerSeries.mul_invOfUnit _ 1 hcc).trans hmul.symm)

private lemma coeff_invOneSubXPow_nonneg {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (invOneSubXPow a) := by
  rw [invOneSubXPow_eq_mk ha, PowerSeries.coeff_mk]
  split_ifs <;> norm_num

private lemma constantCoeff_invOneSubXPow {a : ℕ} (ha : 1 ≤ a) :
    PowerSeries.constantCoeff (invOneSubXPow a) = 1 := by
  rw [invOneSubXPow_eq_mk ha, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
  simp

private lemma invOneSubXPow_real_hasSum {a : ℕ} (ha : 1 ≤ a) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n (invOneSubXPow a) : ℤ) : ℝ) * r ^ n)
      (1 - r ^ a)⁻¹ := by
  have hgeom := hasSum_geometric_of_lt_one (pow_nonneg hr0 a) (pow_lt_one₀ hr0 hr1 (by omega))
  have hinj : Function.Injective (a * ·) := fun x y h ↦ Nat.mul_left_cancel (by omega) h
  refine (hinj.hasSum_iff fun n hn ↦ ?_).mp (hgeom.congr_fun fun m ↦ ?_)
  · have hnd : ¬ a ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
    simp [invOneSubXPow_eq_mk ha, hnd]
  · simp [invOneSubXPow_eq_mk ha, pow_mul]

private lemma invOneSubXPow_complex_hasSum {a : ℕ} (ha : 1 ≤ a) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n (invOneSubXPow a) : ℤ) : ℂ) * q ^ n)
      (1 - q ^ a)⁻¹ := by
  have hqa : ‖q ^ a‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hgeom := hasSum_geometric_of_norm_lt_one hqa
  have hinj : Function.Injective (a * ·) := fun x y h ↦ Nat.mul_left_cancel (by omega) h
  refine (hinj.hasSum_iff fun n hn ↦ ?_).mp (hgeom.congr_fun fun m ↦ ?_)
  · have hnd : ¬ a ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
    simp [invOneSubXPow_eq_mk ha, hnd]
  · simp [invOneSubXPow_eq_mk ha, pow_mul]

private noncomputable def prodInvOneSubXPow (k N : ℕ) : ℤ⟦X⟧ :=
  ∏ j ∈ Finset.range N, invOneSubXPow (k + j)

private lemma coeff_prod_invOneSubXPow_nonneg {k : ℕ} (hk : 1 ≤ k) (s : Finset ℕ) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (∏ j ∈ s, invOneSubXPow (k + j)) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | insert j s hjs ih =>
    rw [Finset.prod_insert hjs, PowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun p _ ↦
      mul_nonneg (coeff_invOneSubXPow_nonneg (by omega) p.1) (ih p.2)

private lemma constantCoeff_prod_invOneSubXPow {k : ℕ} (hk : 1 ≤ k) (s : Finset ℕ) :
    PowerSeries.constantCoeff (∏ j ∈ s, invOneSubXPow (k + j)) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun j _ ↦ constantCoeff_invOneSubXPow (by omega)

private lemma coeff_prodInvOneSubXPow_le_of_le {k N M : ℕ} (hk : 1 ≤ k) (hNM : N ≤ M) (n : ℕ) :
    PowerSeries.coeff n (prodInvOneSubXPow k N) ≤
      PowerSeries.coeff n (prodInvOneSubXPow k M) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
  dsimp only [prodInvOneSubXPow]
  rw [Finset.prod_range_add]
  set B : ℤ⟦X⟧ := ∏ x ∈ Finset.range d, invOneSubXPow (k + (N + x))
  have hB : B = ∏ x ∈ Finset.range d, invOneSubXPow ((k + N) + x) :=
    Finset.prod_congr rfl fun x _ ↦ by ring_nf
  have hB_nonneg : ∀ m, 0 ≤ PowerSeries.coeff m B := fun m ↦ by
    simpa only [hB] using coeff_prod_invOneSubXPow_nonneg (by omega) (Finset.range d) m
  have hB0 : PowerSeries.coeff 0 B = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simpa only [hB] using constantCoeff_prod_invOneSubXPow (by omega) (Finset.range d)
  rw [PowerSeries.coeff_mul]
  have hle : PowerSeries.coeff n (∏ j ∈ Finset.range N, invOneSubXPow (k + j)) *
        PowerSeries.coeff 0 B ≤
      ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 (∏ j ∈ Finset.range N, invOneSubXPow (k + j)) *
          PowerSeries.coeff p.2 B :=
    Finset.single_le_sum
      (fun p _ ↦ mul_nonneg (coeff_prod_invOneSubXPow_nonneg hk (Finset.range N) p.1)
        (hB_nonneg p.2))
      (Finset.mem_antidiagonal.mpr (rfl : (n, 0).1 + (n, 0).2 = n))
  rw [hB0, mul_one] at hle
  exact hle

private lemma prodInvOneSubXPow_real_hasSum {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (N : ℕ) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n (prodInvOneSubXPow k N) : ℤ) : ℝ) * r ^ n)
      (TauCeti.qPochhammer (r ^ k) r N)⁻¹ := by
  induction N with
  | zero =>
    simp only [prodInvOneSubXPow, Finset.range_zero, Finset.prod_empty, TauCeti.qPochhammer_zero,
      inv_one]
    convert hasSum_single (0 : ℕ)
      (f := fun n : ℕ ↦ ((PowerSeries.coeff n (1 : ℤ⟦X⟧) : ℤ) : ℝ) * r ^ n) (fun n hn ↦ by
        rw [PowerSeries.coeff_one]; simp [hn]) using 1
    simp
  | succ N ih =>
    have hprod : prodInvOneSubXPow k (N + 1) =
        prodInvOneSubXPow k N * invOneSubXPow (k + N) := by
      dsimp only [prodInvOneSubXPow]
      exact Finset.prod_range_succ _ N
    have h1 := ih
    have h2 := invOneSubXPow_real_hasSum (a := k + N) (by omega) hr0 hr1
    have hn1 : Summable fun n : ℕ ↦
        ‖((PowerSeries.coeff n (prodInvOneSubXPow k N) : ℤ) : ℝ) * r ^ n‖ :=
      h1.summable.congr fun n ↦
        (Real.norm_of_nonneg (mul_nonneg
          (by exact_mod_cast coeff_prod_invOneSubXPow_nonneg hk (Finset.range N) n)
          (pow_nonneg hr0 n))).symm
    have hn2 : Summable fun n : ℕ ↦
        ‖((PowerSeries.coeff n (invOneSubXPow (k + N)) : ℤ) : ℝ) * r ^ n‖ :=
      h2.summable.congr fun n ↦
        (Real.norm_of_nonneg (mul_nonneg
          (by exact_mod_cast coeff_invOneSubXPow_nonneg (a := k + N) (by omega) n)
          (pow_nonneg hr0 n))).symm
    have hanti : ∀ n : ℕ,
        ((PowerSeries.coeff n (prodInvOneSubXPow k (N + 1)) : ℤ) : ℝ) * r ^ n =
          ∑ p ∈ Finset.antidiagonal n,
            (((PowerSeries.coeff p.1 (prodInvOneSubXPow k N) : ℤ) : ℝ) * r ^ p.1) *
              (((PowerSeries.coeff p.2 (invOneSubXPow (k + N)) : ℤ) : ℝ) * r ^ p.2) := fun n ↦ by
      rw [hprod, PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [Int.cast_mul, ← hp, pow_add]
      ring
    have hs := ((summable_norm_sum_mul_antidiagonal_of_summable_norm hn1 hn2).of_norm.congr
      fun n ↦ (hanti n).symm).hasSum
    have heq : (∑' n : ℕ, ((PowerSeries.coeff n (prodInvOneSubXPow k (N + 1)) : ℤ) : ℝ) * r ^ n) =
        (TauCeti.qPochhammer (r ^ k) r (N + 1))⁻¹ := by
      rw [tsum_congr hanti, ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hn1 hn2,
        h1.tsum_eq, h2.tsum_eq, TauCeti.qPochhammer_succ, mul_inv, ← pow_add]
    rwa [heq] at hs

private lemma prodInvOneSubXPow_complex_hasSum {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1)
    (N : ℕ) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n (prodInvOneSubXPow k N) : ℤ) : ℂ) * q ^ n)
      (TauCeti.qPochhammer (q ^ k) q N)⁻¹ := by
  induction N with
  | zero =>
    simp only [prodInvOneSubXPow, Finset.range_zero, Finset.prod_empty, TauCeti.qPochhammer_zero,
      inv_one]
    convert hasSum_single (0 : ℕ)
      (f := fun n : ℕ ↦ ((PowerSeries.coeff n (1 : ℤ⟦X⟧) : ℤ) : ℂ) * q ^ n) (fun n hn ↦ by
        rw [PowerSeries.coeff_one]; simp [hn]) using 1
    simp
  | succ N ih =>
    have hprod : prodInvOneSubXPow k (N + 1) =
        prodInvOneSubXPow k N * invOneSubXPow (k + N) := by
      dsimp only [prodInvOneSubXPow]
      exact Finset.prod_range_succ _ N
    have h1 := ih
    have h2 := invOneSubXPow_complex_hasSum (a := k + N) (by omega) hq
    have hr1 : Summable fun n : ℕ ↦
        ‖((PowerSeries.coeff n (prodInvOneSubXPow k N) : ℤ) : ℂ) * q ^ n‖ :=
      (prodInvOneSubXPow_real_hasSum hk (norm_nonneg q) hq N).summable.congr fun n ↦ by
        rw [norm_mul, norm_pow, Complex.norm_intCast,
          abs_of_nonneg (by exact_mod_cast coeff_prod_invOneSubXPow_nonneg hk (Finset.range N) n)]
    have hr2 : Summable fun n : ℕ ↦
        ‖((PowerSeries.coeff n (invOneSubXPow (k + N)) : ℤ) : ℂ) * q ^ n‖ :=
      (invOneSubXPow_real_hasSum (a := k + N) (by omega) (norm_nonneg q) hq).summable.congr
        fun n ↦ by
          rw [norm_mul, norm_pow, Complex.norm_intCast,
            abs_of_nonneg (by exact_mod_cast coeff_invOneSubXPow_nonneg (a := k + N) (by omega) n)]
    have hanti : ∀ n : ℕ,
        ((PowerSeries.coeff n (prodInvOneSubXPow k (N + 1)) : ℤ) : ℂ) * q ^ n =
          ∑ p ∈ Finset.antidiagonal n,
            (((PowerSeries.coeff p.1 (prodInvOneSubXPow k N) : ℤ) : ℂ) * q ^ p.1) *
              (((PowerSeries.coeff p.2 (invOneSubXPow (k + N)) : ℤ) : ℂ) * q ^ p.2) := fun n ↦ by
      rw [hprod, PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [Int.cast_mul, ← hp, pow_add]
      ring
    have hs := ((summable_norm_sum_mul_antidiagonal_of_summable_norm hr1 hr2).of_norm.congr
      fun n ↦ (hanti n).symm).hasSum
    have heq : (∑' n : ℕ, ((PowerSeries.coeff n (prodInvOneSubXPow k (N + 1)) : ℤ) : ℂ) * q ^ n) =
        (TauCeti.qPochhammer (q ^ k) q (N + 1))⁻¹ := by
      rw [tsum_congr hanti, ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hr1 hr2,
        h1.tsum_eq, h2.tsum_eq, TauCeti.qPochhammer_succ, mul_inv, ← pow_add]
    rwa [heq] at hs

private lemma eventually_coeff_prodInvOneSubXPow_eq_aux (R : Type*) [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∀ᶠ N in Filter.atTop,
      PowerSeries.coeff n (PowerSeries.map (Int.castRingHom R) (prodInvOneSubXPow k N)) =
        ((Nat.Partition.restricted n (k ≤ ·)).card : R) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hprod := Nat.Partition.hasProd_powerSeriesMk_card_restricted R (k ≤ ·)
  have hgeom : ∀ a : ℕ, 1 ≤ a →
      PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ a) 1 =
        ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ (a * j) := fun a ha ↦ by
    have hcc : PowerSeries.constantCoeff (1 - (PowerSeries.X : R⟦X⟧) ^ a) = 1 :=
      constantCoeff_one_sub_X_pow R ha
    have h0 : PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ a) = 0 := by
      have ha0 : a ≠ 0 := by omega
      simp [ha0]
    have hgs := PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero h0
    have hgs' : (1 - (PowerSeries.X : R⟦X⟧) ^ a) * ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ (a * j) =
        1 := by
      simpa only [← pow_mul] using hgs
    exact (PowerSeries.isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)).mul_left_cancel
      ((PowerSeries.mul_invOfUnit _ 1 hcc).trans hgs'.symm)
  have hmap : ∀ N : ℕ,
      (∏ i ∈ Finset.range (k - 1 + N),
        (if k ≤ i + 1 then ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * j) else 1)) =
        PowerSeries.map (Int.castRingHom R) (prodInvOneSubXPow k N) := fun N ↦ by
    rw [Finset.prod_range_add]
    have hpre : ∏ i ∈ Finset.range (k - 1),
        (if k ≤ i + 1 then ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * j) else 1) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hnot : ¬ (k ≤ i + 1) := by omega
      simp [hnot]
    rw [hpre, one_mul, prodInvOneSubXPow, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj_eq : k - 1 + j + 1 = k + j := by omega
    have hinv_map :
        PowerSeries.map (Int.castRingHom R) (invOneSubXPow (k + j)) =
          PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (k + j)) 1 := by
      have hcc : PowerSeries.constantCoeff (1 - (PowerSeries.X : R⟦X⟧) ^ (k + j)) = 1 :=
        constantCoeff_one_sub_X_pow R (by omega)
      have hmul : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (k + j)) * invOneSubXPow (k + j) = 1 :=
        PowerSeries.mul_invOfUnit _ 1 (constantCoeff_one_sub_X_pow ℤ (by omega))
      have hmulR := congrArg (PowerSeries.map (Int.castRingHom R)) hmul
      simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.map_X] at hmulR
      exact (PowerSeries.isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)).mul_left_cancel
        (hmulR.trans (PowerSeries.mul_invOfUnit _ 1 hcc).symm)
    rw [hj_eq]
    split_ifs with hkj
    · rw [hinv_map, hgeom (k + j) (by omega)]
    · omega
  have hrange : Filter.Tendsto (fun N : ℕ ↦ Finset.range (k - 1 + N))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro s
    rw [Filter.eventually_atTop]
    refine ⟨s.sup id + 1, fun N hN x hx ↦ ?_⟩
    rw [Finset.mem_range]
    have hx_le : x ≤ s.sup id := Finset.le_sup (f := id) hx
    omega
  have hcoeff := ((PowerSeries.WithPiTopology.continuous_coeff R n).tendsto _).comp
    (hprod.comp hrange)
  simp only [Function.comp_def, PowerSeries.coeff_mk] at hcoeff
  rw [nhds_discrete, Filter.tendsto_pure] at hcoeff
  refine hcoeff.mono fun N hN ↦ ?_
  simpa only [hmap N] using hN

private lemma eventually_coeff_prodInvOneSubXPow_eq_pGe {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∀ᶠ N in Filter.atTop, PowerSeries.coeff n (prodInvOneSubXPow k N) = (pGe k n : ℤ) := by
  have h := eventually_coeff_prodInvOneSubXPow_eq_aux ℤ hk n
  refine h.mono fun N hN ↦ ?_
  have hid : (Int.castRingHom ℤ) = RingHom.id ℤ := by
    ext x
    simp
  rw [hid, PowerSeries.map_id, id_eq] at hN
  rw [hN, pGe_def, restrictedGe_def]

private lemma coeff_prodInvOneSubXPow_le_pGe {k : ℕ} (hk : 1 ≤ k) (N n : ℕ) :
    PowerSeries.coeff n (prodInvOneSubXPow k N) ≤ (pGe k n : ℤ) := by
  obtain ⟨M, hMN, hMeq⟩ :=
    ((Filter.eventually_ge_atTop N).and (eventually_coeff_prodInvOneSubXPow_eq_pGe hk n)).exists
  exact (coeff_prodInvOneSubXPow_le_of_le hk hMN n).trans_eq hMeq

private lemma qPochhammerInf_pos_le_one {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < TauCeti.qPochhammerInf a r ∧ TauCeti.qPochhammerInf a r ≤ 1 := by
  have hpos_m : ∀ m : ℕ, 0 < TauCeti.qPochhammer a r m :=
    fun m ↦ TauCeti.qPochhammer_pos ha1 hr0 hr1.le m
  have hle_m : ∀ m : ℕ, TauCeti.qPochhammer a r m ≤ 1 := fun m ↦ by
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_le_one₀ (fun j _ ↦ (sub_pos.mpr ?_).le) (fun j _ ↦ ?_)
    · exact (mul_le_of_le_one_right ha0 (pow_le_one₀ hr0 hr1.le)).trans_lt ha1
    · exact sub_le_self 1 (mul_nonneg ha0 (pow_nonneg hr0 j))
  have htend := TauCeti.tendsto_qPochhammer (by rwa [Real.norm_of_nonneg hr0]) a
  have hne : TauCeti.qPochhammerInf a r ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
      (by rwa [Real.norm_of_nonneg hr0]) (by rwa [Real.norm_of_nonneg ha0])
  have hge0 : 0 ≤ TauCeti.qPochhammerInf a r :=
    ge_of_tendsto htend (Filter.Eventually.of_forall fun m ↦ (hpos_m m).le)
  have hle1 : TauCeti.qPochhammerInf a r ≤ 1 :=
    le_of_tendsto htend (Filter.Eventually.of_forall hle_m)
  exact ⟨lt_of_le_of_ne hge0 hne.symm, hle1⟩

private lemma summable_pGe_mul_pow_real {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ (pGe k n : ℝ) * r ^ n := by
  have hrk1 : r ^ k < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hqnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hinf_pos : 0 < TauCeti.qPochhammerInf (r ^ k) r :=
    (qPochhammerInf_pos_le_one (pow_nonneg hr0 k) hrk1 hr0 hr1).1
  refine summable_of_sum_range_le (c := (TauCeti.qPochhammerInf (r ^ k) r)⁻¹)
    (fun n ↦ by positivity) fun N₀ ↦ ?_
  have hev : ∀ n ∈ Finset.range N₀,
      ∀ᶠ M in Filter.atTop, PowerSeries.coeff n (prodInvOneSubXPow k M) = (pGe k n : ℤ) :=
    fun n _ ↦ eventually_coeff_prodInvOneSubXPow_eq_pGe hk n
  obtain ⟨M, hM⟩ := (Filter.eventually_all_finset (Finset.range N₀) |>.mpr hev).exists
  have hsum_M := (prodInvOneSubXPow_real_hasSum hk hr0 hr1 M).summable
  have hsum_le : ∑ n ∈ Finset.range N₀, (pGe k n : ℝ) * r ^ n ≤
      (TauCeti.qPochhammer (r ^ k) r M)⁻¹ := by
    calc ∑ n ∈ Finset.range N₀, (pGe k n : ℝ) * r ^ n
        = ∑ n ∈ Finset.range N₀,
            ((PowerSeries.coeff n (prodInvOneSubXPow k M) : ℤ) : ℝ) * r ^ n := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [hM n hn, Int.cast_natCast]
      _ ≤ ∑' n : ℕ, ((PowerSeries.coeff n (prodInvOneSubXPow k M) : ℤ) : ℝ) * r ^ n :=
          hsum_M.sum_le_tsum (Finset.range N₀) fun n _ ↦
            mul_nonneg (by exact_mod_cast coeff_prod_invOneSubXPow_nonneg hk (Finset.range M) n)
              (pow_nonneg hr0 n)
      _ = (TauCeti.qPochhammer (r ^ k) r M)⁻¹ :=
          (prodInvOneSubXPow_real_hasSum hk hr0 hr1 M).tsum_eq
  have htail_lt1 : r ^ k * r ^ M < 1 := by
    calc r ^ k * r ^ M ≤ r ^ k * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1.le) (pow_nonneg hr0 k)
      _ < 1 := by simpa using hrk1
  have htail := qPochhammerInf_pos_le_one (mul_nonneg (pow_nonneg hr0 k) (pow_nonneg hr0 M))
    htail_lt1 hr0 hr1
  have hq_le : TauCeti.qPochhammerInf (r ^ k) r ≤ TauCeti.qPochhammer (r ^ k) r M := by
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm (r ^ k) M]
    exact mul_le_of_le_one_right (TauCeti.qPochhammer_pos hrk1 hr0 hr1.le M).le htail.2
  exact hsum_le.trans (inv_anti₀ hinf_pos hq_le)

/-- Summability of the generating series $\sum_{n=0}^\infty p_{\ge k}(n) q^n$ for partitions
into parts at least `k ≥ 1` on `‖q‖ < 1`. -/
theorem summable_pGe_mul_pow {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (pGe k n : ℂ) * q ^ n := by
  refine (summable_pGe_mul_pow_real hk (norm_nonneg q) hq).of_norm_bounded fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast]

/-- Generating function for partitions into parts at least `k ≥ 1`:
$\sum_{n=0}^\infty p_{\ge k}(n) q^n = 1 / (q^k; q)_\infty$ for `‖q‖ < 1`. -/
theorem tsum_pGe_mul_pow {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (pGe k n : ℂ) * q ^ n) = 1 / TauCeti.qPochhammerInf (q ^ k) q := by
  have hdom : Filter.Tendsto
      (fun N : ℕ ↦ ∑' n : ℕ, ((PowerSeries.coeff n (prodInvOneSubXPow k N) : ℤ) : ℂ) * q ^ n)
      Filter.atTop (nhds (∑' n : ℕ, (pGe k n : ℂ) * q ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence
      (summable_pGe_mul_pow_real hk (norm_nonneg q) hq) (fun n ↦ ?_)
      (Filter.Eventually.of_forall fun N n ↦ ?_)
    · refine tendsto_const_nhds.congr' ?_
      refine (eventually_coeff_prodInvOneSubXPow_eq_pGe hk n).mono fun N hN ↦ ?_
      dsimp only
      rw [hN, Int.cast_natCast]
    · rw [norm_mul, norm_pow, Complex.norm_intCast]
      have h0 : 0 ≤ ((PowerSeries.coeff n (prodInvOneSubXPow k N) : ℤ) : ℝ) := by
        exact_mod_cast coeff_prod_invOneSubXPow_nonneg hk (Finset.range N) n
      have hle : ((PowerSeries.coeff n (prodInvOneSubXPow k N) : ℤ) : ℝ) ≤ (pGe k n : ℝ) := by
        exact_mod_cast coeff_prodInvOneSubXPow_le_pGe hk N n
      rw [abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg q) n)
  have hqk : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hne : TauCeti.qPochhammerInf (q ^ k) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqk
  have hlim : Filter.Tendsto (fun N : ℕ ↦ (TauCeti.qPochhammer (q ^ k) q N)⁻¹)
      Filter.atTop (nhds (1 / TauCeti.qPochhammerInf (q ^ k) q)) := by
    rw [one_div]
    exact (TauCeti.tendsto_qPochhammer hq (q ^ k)).inv₀ hne
  have hdom' : Filter.Tendsto (fun N : ℕ ↦ (TauCeti.qPochhammer (q ^ k) q N)⁻¹)
      Filter.atTop (nhds (∑' n : ℕ, (pGe k n : ℂ) * q ^ n)) :=
    hdom.congr fun N ↦ (prodInvOneSubXPow_complex_hasSum hk hq N).tsum_eq
  exact (tendsto_nhds_unique hdom' hlim)

/-- Summability of the partition generating function $\sum_{n=0}^\infty p(n) q^n$ for `‖q‖ < 1`. -/
theorem summable_card_partition_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (Fintype.card n.Partition : ℂ) * q ^ n := by
  simpa only [pGe_one] using summable_pGe_mul_pow (k := 1) le_rfl hq

/-- Euler's partition generating function $\sum_{n=0}^\infty p(n) q^n = 1 / (q; q)_\infty$ for
`‖q‖ < 1`. -/
theorem tsum_card_partition_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Fintype.card n.Partition : ℂ) * q ^ n) = 1 / TauCeti.qPochhammerInf q q := by
  simpa only [pGe_one, pow_one] using tsum_pGe_mul_pow (k := 1) le_rfl hq

/-! ### Section 6 and Section 3 Series Identities -/

private lemma aSeqM_le_card_partition (m n : ℕ) : aSeqM m n ≤ Fintype.card n.Partition := by
  rw [aSeqM_def, ← Finset.card_univ]
  exact Finset.card_le_card (Finset.subset_univ _)

private lemma summable_card_partition_mul_pow_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ (Fintype.card n.Partition : ℝ) * r ^ n := by
  simpa only [pGe_one] using summable_pGe_mul_pow_real (k := 1) le_rfl hr0 hr1

/-- Summability of the generating series $G_m(q) = \sum_{n=1}^\infty a_m(n) q^n$ for all
`m : ℕ` and `‖q‖ < 1`. -/
theorem summable_aSeqM_mul_pow {m : ℕ} {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (aSeqM m (n + 1) : ℂ) * q ^ (n + 1) := by
  have hpart := (summable_card_partition_mul_pow_real (norm_nonneg q) hq).comp_injective
    Nat.succ_injective
  refine hpart.of_norm_bounded fun n ↦ ?_
  simp only [Function.comp_apply, norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast aSeqM_le_card_partition m (n + 1))
    (pow_nonneg (norm_nonneg q) (n + 1))

/-- Section 6 generating function identity
$G_m(q) = \sum_{k=1}^\infty q^{m k} / (q^k; q)_\infty$ for `m ≥ 1` and `‖q‖ < 1`. -/
theorem genFunGm_eq_tsum {m : ℕ} (hm : 1 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    genFunGm m q = ∑' k : ℕ, q ^ (m * (k + 1)) / TauCeti.qPochhammerInf (q ^ (k + 1)) q := by
  let F : ℕ → ℕ → ℂ := fun k r ↦ (pGe (k + 1) r : ℂ) * q ^ (m * (k + 1) + r)
  let H : ℕ → ℕ → ℂ := fun n k ↦
    if m * (k + 1) ≤ n + 1 then (pGe (k + 1) (n + 1 - m * (k + 1)) : ℂ) * q ^ (n + 1) else 0
  have hF_sum : Summable (Function.uncurry F) := by
    have h1 := summable_card_partition_mul_pow_real (norm_nonneg q) hq
    have hqm : ‖q‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have h2 : Summable fun k : ℕ ↦ (‖q‖ ^ m) ^ (k + 1) :=
      (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) m) hqm).comp_injective
        Nat.succ_injective
    have hprod := h2.mul_of_nonneg h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine hprod.of_norm_bounded fun p ↦ ?_
    dsimp only [Function.uncurry, F]
    rw [norm_mul, norm_pow, Complex.norm_natCast, pow_add, pow_mul]
    have hpGe : (pGe (p.1 + 1) p.2 : ℝ) ≤ (Fintype.card p.2.Partition : ℝ) := by
      have hle : pGe (p.1 + 1) p.2 ≤ Fintype.card p.2.Partition := by
        rw [pGe_def, ← Finset.card_univ]
        exact Finset.card_le_card (Finset.subset_univ _)
      exact_mod_cast hle
    calc (pGe (p.1 + 1) p.2 : ℝ) * ((‖q‖ ^ m) ^ (p.1 + 1) * ‖q‖ ^ p.2)
        = (‖q‖ ^ m) ^ (p.1 + 1) * ((pGe (p.1 + 1) p.2 : ℝ) * ‖q‖ ^ p.2) := by ring
      _ ≤ (‖q‖ ^ m) ^ (p.1 + 1) * ((Fintype.card p.2.Partition : ℝ) * ‖q‖ ^ p.2) := by gcongr
  let φ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (m * (p.1 + 1) + p.2 - 1, p.1)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ h
    simp only [φ, Prod.mk.injEq] at h
    rcases h with ⟨hsum, rfl⟩
    have hpos₁ : 1 ≤ m * (k₁ + 1) + r₁ := by nlinarith
    have hpos₂ : 1 ≤ m * (k₁ + 1) + r₂ := by nlinarith
    ext <;> omega
  have hH_sum : Summable (Function.uncurry H) := by
    rw [← hφ_inj.summable_iff]
    · refine hF_sum.congr fun ⟨k, r⟩ ↦ ?_
      have hpos : 1 ≤ m * (k + 1) + r := by nlinarith
      have hexp : m * (k + 1) + r - 1 + 1 = m * (k + 1) + r := by omega
      dsimp only [Function.comp_apply, Function.uncurry_apply_pair, φ, H, F]
      rw [hexp]
      simp
    · rintro ⟨n, k⟩ hnk
      dsimp only [Function.uncurry, H]
      split_ifs with hle
      · exfalso
        apply hnk
        refine ⟨(k, n + 1 - m * (k + 1)), ?_⟩
        dsimp only [φ]
        exact Prod.ext (by omega) rfl
      · rfl
  have hcomm := hH_sum.tsum_comm
  have hL : (∑' n : ℕ, ∑' k : ℕ, H n k) = genFunGm m q := by
    rw [genFunGm_def]
    refine tsum_congr fun n ↦ ?_
    have hfin : (∑' k : ℕ, H n k) = ∑ k ∈ Finset.range (n + 1), H n k := by
      refine tsum_eq_sum fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      have hnot : ¬ (m * (k + 1) ≤ n + 1) := by nlinarith
      simp [H, hnot]
    rw [hfin]
    have hbij : (∑ k ∈ Finset.range (n + 1), H n k) =
        ∑ k ∈ Finset.Icc 1 (n + 1),
          (if m * k ≤ n + 1 then (pGe k (n + 1 - m * k) : ℂ) * q ^ (n + 1) else 0) := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ ?_)
        (fun k hk ↦ ?_) (fun k _ ↦ rfl)
      · rw [Finset.mem_range] at hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · omega
      · rw [Finset.mem_Icc] at hk
        refine ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    rw [hbij, aSeqM_eq_sum (by omega) hm, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  have hR : (∑' k : ℕ, ∑' n : ℕ, H n k) =
      ∑' k : ℕ, q ^ (m * (k + 1)) / TauCeti.qPochhammerInf (q ^ (k + 1)) q := by
    refine tsum_congr fun k ↦ ?_
    let ψ : ℕ → ℕ := fun r ↦ m * (k + 1) + r - 1
    have hψ_inj : Function.Injective ψ := fun r₁ r₂ h ↦ by
      have hpos₁ : 1 ≤ m * (k + 1) + r₁ := by nlinarith
      have hpos₂ : 1 ≤ m * (k + 1) + r₂ := by nlinarith
      dsimp only [ψ] at h
      omega
    have hsupp : Function.support (fun n ↦ H n k) ⊆ Set.range ψ := by
      intro n hn
      rw [Function.mem_support] at hn
      dsimp only [H] at hn
      split_ifs at hn with hle
      · refine ⟨n + 1 - m * (k + 1), ?_⟩
        dsimp only [ψ]
        omega
      · exact (hn rfl).elim
    have hinner : (∑' n : ℕ, H n k) = ∑' r : ℕ, F k r := by
      rw [← hψ_inj.tsum_eq hsupp]
      refine tsum_congr fun r ↦ ?_
      have hpos : 1 ≤ m * (k + 1) + r := by nlinarith
      have hexp : m * (k + 1) + r - 1 + 1 = m * (k + 1) + r := by omega
      dsimp only [H, F, ψ]
      rw [hexp]
      simp
    rw [hinner]
    have hsplit : (∑' r : ℕ, F k r) =
        q ^ (m * (k + 1)) * ∑' r : ℕ, (pGe (k + 1) r : ℂ) * q ^ r := by
      rw [← tsum_mul_left]
      refine tsum_congr fun r ↦ ?_
      dsimp only [F]
      rw [pow_add]
      ring
    rw [hsplit, tsum_pGe_mul_pow (by omega) hq, mul_one_div]
  rw [← hL, ← hR, hcomm]

/-- Series identity $A(q) = \sum_{k=1}^\infty q^{2k} / (q^k; q)_\infty$ for `‖q‖ < 1`. -/
theorem genFunA_eq_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    genFunA q = ∑' k : ℕ, q ^ (2 * (k + 1)) / TauCeti.qPochhammerInf (q ^ (k + 1)) q := by
  rw [genFunA_eq_genFunGm]
  exact genFunGm_eq_tsum (by omega) hq

private lemma one_sub_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) :
    1 - q ^ m ≠ 0 := by
  intro h
  have hlt : ‖q ^ m‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hm
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma qPochhammer_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    TauCeti.qPochhammer (q ^ m) q k ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j _ hj
  have hlt : ‖q ^ m * q ^ j‖ < 1 := by
    rw [← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [hj, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma qPochhammerInf_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) :
    TauCeti.qPochhammerInf (q ^ m) q ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm)

/-- Factoring out $1 / (q; q)_\infty$:
$A(q) = \frac{1}{(q; q)_\infty} \sum_{k=0}^\infty (q; q)_k q^{2k + 2}$ for `‖q‖ < 1`. -/
theorem genFunA_eq_qPochhammer_series {q : ℂ} (hq : ‖q‖ < 1) :
    genFunA q =
      (1 / TauCeti.qPochhammerInf q q) *
        ∑' k : ℕ, TauCeti.qPochhammer q q k * q ^ (2 * (k + 1)) := by
  rw [genFunA_eq_tsum hq, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q k
  rw [← pow_succ' q k] at hfac
  have hqk : TauCeti.qPochhammerInf (q ^ (k + 1)) q ≠ 0 :=
    qPochhammerInf_pow_ne_zero hq (Nat.succ_ne_zero k)
  have hqq : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hqqk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
  rw [hfac]
  field_simp [hqk, hqq, hqqk]

/-- Applying Heine's first ${}_2\phi_1$ transformation to $A(q)$ for `‖q‖ < 1`. -/
theorem genFunA_eq_heine {q : ℂ} (hq : ‖q‖ < 1) :
    genFunA q =
      (q ^ 2 * TauCeti.qPochhammerInf (q ^ 3) q / TauCeti.qPochhammerInf (q ^ 2) q) *
        ∑' k : ℕ,
          TauCeti.qPochhammer (q ^ 2) q k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ 3) q k) * q ^ k := by
  by_cases hq0 : q = 0
  · subst hq0
    simp
  · rw [genFunA_eq_qPochhammer_series hq]
    have hq2 : ‖q ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    have hphi : (∑' k : ℕ, TauCeti.qPochhammer q q k * q ^ (2 * (k + 1))) =
        q ^ 2 * QCalculus.phi21 q q 0 q (q ^ 2) := by
      rw [QCalculus.phi21_eq_tsum, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hqk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
      rw [TauCeti.qPochhammer_zero_left, mul_one, mul_div_cancel_right₀ _ hqk, ← pow_mul,
        show 2 * (k + 1) = 2 + 2 * k by omega, pow_add]
      ring
    have haz : ∀ k : ℕ, q * q ^ 2 * q ^ k ≠ 1 := fun k hk ↦ by
      have hlt : ‖q * q ^ 2 * q ^ k‖ < 1 := by
        rw [show q * q ^ 2 * q ^ k = q ^ (3 + k) by ring, norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
      rw [hk, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hheine := QCalculus.heine_first_transform (c := (0 : ℂ)) q hq hq2 hq hq0
      (fun _ ↦ by norm_num) haz
    rw [hphi, hheine, QCalculus.phi21_eq_tsum]
    have hinf_q : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hinf_q2 : TauCeti.qPochhammerInf (q ^ 2) q ≠ 0 :=
      qPochhammerInf_pow_ne_zero hq two_ne_zero
    have hsum_rew :
        (∑' k : ℕ,
          TauCeti.qPochhammer (0 / q) q k * TauCeti.qPochhammer (q ^ 2) q k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q * q ^ 2) q k) * q ^ k) =
        ∑' k : ℕ,
          TauCeti.qPochhammer (q ^ 2) q k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ 3) q k) * q ^ k := by
      refine tsum_congr fun k ↦ ?_
      rw [zero_div, TauCeti.qPochhammer_zero_left, one_mul, show q * q ^ 2 = q ^ 3 by ring]
    rw [hsum_rew, show q * q ^ 2 = q ^ 3 by ring, TauCeti.qPochhammerInf_zero_left, one_mul]
    calc (1 / TauCeti.qPochhammerInf q q) *
          (q ^ 2 *
            (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 3) q /
              TauCeti.qPochhammerInf (q ^ 2) q *
              ∑' k : ℕ,
                TauCeti.qPochhammer (q ^ 2) q k /
                  (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ 3) q k) * q ^ k))
        = ((1 / TauCeti.qPochhammerInf q q) *
            (q ^ 2 * (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q ^ 3) q /
              TauCeti.qPochhammerInf (q ^ 2) q))) *
            ∑' k : ℕ,
              TauCeti.qPochhammer (q ^ 2) q k /
                (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ 3) q k) * q ^ k := by ring
      _ = (q ^ 2 * TauCeti.qPochhammerInf (q ^ 3) q / TauCeti.qPochhammerInf (q ^ 2) q) *
            ∑' k : ℕ,
              TauCeti.qPochhammer (q ^ 2) q k /
                (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ 3) q k) * q ^ k := by
          field_simp [hinf_q, hinf_q2]

/-- Termwise algebraic decomposition for `genFunA_eq_cauchy_diff`. -/
private lemma genFunA_cauchy_term {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℕ) :
    (q ^ 2 * TauCeti.qPochhammerInf (q ^ 3) q / TauCeti.qPochhammerInf (q ^ 2) q) *
        (TauCeti.qPochhammer (q ^ 2) q k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ 3) q k) * q ^ k) =
      q ^ (k + 2) / TauCeti.qPochhammer q q (k + 2) -
        (1 / q) * ((q ^ 2) ^ (k + 2) / TauCeti.qPochhammer q q (k + 2)) := by
  have hinf3 : TauCeti.qPochhammerInf (q ^ 3) q ≠ 0 :=
    qPochhammerInf_pow_ne_zero (m := 3) hq (by norm_num)
  have hq2k : TauCeti.qPochhammer (q ^ 2) q k ≠ 0 :=
    qPochhammer_pow_ne_zero (m := 2) hq two_ne_zero k
  have h1qk1 : 1 - q ^ (k + 1) ≠ 0 := one_sub_pow_ne_zero hq (Nat.succ_ne_zero k)
  have hinf_shift : TauCeti.qPochhammerInf (q ^ 2) q =
      (1 - q ^ 2) * TauCeti.qPochhammerInf (q ^ 3) q := by
    have hs := TauCeti.qPochhammerInf_eq_mul_shift hq (q ^ 2)
    rwa [show q ^ 2 * q = q ^ 3 by ring] at hs
  have hq2_shift : (1 - q ^ 2) * TauCeti.qPochhammer (q ^ 3) q k =
      TauCeti.qPochhammer (q ^ 2) q k * (1 - q ^ (k + 2)) := by
    have hl := TauCeti.qPochhammer_succ_left (q ^ 2) q k
    have hr := TauCeti.qPochhammer_succ (q ^ 2) q k
    rw [show q ^ 2 * q = q ^ 3 by ring] at hl
    rw [show q ^ 2 * q ^ k = q ^ (k + 2) by ring] at hr
    exact hl.symm.trans hr
  have hqq2 : TauCeti.qPochhammer q q (k + 2) =
      TauCeti.qPochhammer q q k * (1 - q ^ (k + 1)) * (1 - q ^ (k + 2)) := by
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ← pow_succ' q k,
      ← pow_succ' q (k + 1)]
  have hpre :
      q ^ 2 * TauCeti.qPochhammerInf (q ^ 3) q / TauCeti.qPochhammerInf (q ^ 2) q =
        q ^ 2 / (1 - q ^ 2) := by
    rw [hinf_shift, mul_div_mul_right _ _ hinf3]
  have hleft :
      (q ^ 2 / (1 - q ^ 2)) *
        (TauCeti.qPochhammer (q ^ 2) q k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ 3) q k) * q ^ k) =
        q ^ (k + 2) / (TauCeti.qPochhammer q q k * (1 - q ^ (k + 2))) := by
    rw [mul_comm (TauCeti.qPochhammer (q ^ 2) q k / _) (q ^ k), mul_div_assoc', div_mul_div_comm,
      ← mul_assoc (q ^ 2) (q ^ k) (TauCeti.qPochhammer (q ^ 2) q k),
      show q ^ 2 * q ^ k = q ^ (k + 2) by rw [← pow_add, add_comm 2 k],
      mul_left_comm (1 - q ^ 2) (TauCeti.qPochhammer q q k) (TauCeti.qPochhammer (q ^ 3) q k),
      hq2_shift, mul_comm (TauCeti.qPochhammer (q ^ 2) q k) (1 - q ^ (k + 2)),
      ← mul_assoc (TauCeti.qPochhammer q q k) (1 - q ^ (k + 2)) (TauCeti.qPochhammer (q ^ 2) q k),
      mul_div_mul_right _ _ hq2k]
  have hq2k2 : (1 / q) * (q ^ 2) ^ (k + 2) = q ^ (k + 2) * q ^ (k + 1) := by
    have hp : (q ^ 2) ^ (k + 2) = q * (q ^ (k + 2) * q ^ (k + 1)) := by
      rw [← pow_mul, ← pow_add, ← pow_succ', show 2 * (k + 2) = (k + 2) + (k + 1) + 1 by omega]
    rw [hp, one_div, inv_mul_cancel_left₀ hq0]
  rw [hpre, hleft, hqq2, ← mul_div_mul_right _ _ h1qk1,
    mul_right_comm (TauCeti.qPochhammer q q k) (1 - q ^ (k + 2)) (1 - q ^ (k + 1)),
    mul_sub, mul_one, sub_div, ← hq2k2, ← mul_div_assoc']

private lemma genFunA_cauchy_sum1 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' k : ℕ, q ^ (k + 2) / TauCeti.qPochhammer q q (k + 2)) =
      1 / TauCeti.qPochhammerInf q q - 1 / (1 - q) := by
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq one_ne_zero
  have hs1 : Summable fun n : ℕ ↦ q ^ n / TauCeti.qPochhammer q q n :=
    (QCalculus.hasSum_inv_qPochhammer_mul_pow hq hq).summable
  have h := hs1.sum_add_tsum_nat_add 2
  rw [QCalculus.tsum_inv_qPochhammer_mul_pow hq hq] at h
  have hpre : (∑ i ∈ Finset.range 2, q ^ i / TauCeti.qPochhammer q q i) = 1 / (1 - q) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, TauCeti.qPochhammer_zero, div_one, pow_one, TauCeti.qPochhammer_one]
    rw [one_add_div h1q, sub_add_cancel]
  rw [hpre] at h
  exact eq_sub_of_add_eq' h

private lemma genFunA_cauchy_sum2 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' k : ℕ, (q ^ 2) ^ (k + 2) / TauCeti.qPochhammer q q (k + 2)) =
      1 / TauCeti.qPochhammerInf (q ^ 2) q - (1 - q + q ^ 2) / (1 - q) := by
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq one_ne_zero
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hs2 : Summable fun n : ℕ ↦ (q ^ 2) ^ n / TauCeti.qPochhammer q q n :=
    (QCalculus.hasSum_inv_qPochhammer_mul_pow hq hq2).summable
  have h := hs2.sum_add_tsum_nat_add 2
  rw [QCalculus.tsum_inv_qPochhammer_mul_pow hq hq2] at h
  have hpre : (∑ i ∈ Finset.range 2, (q ^ 2) ^ i / TauCeti.qPochhammer q q i) =
      (1 - q + q ^ 2) / (1 - q) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, TauCeti.qPochhammer_zero, div_one, pow_one, TauCeti.qPochhammer_one]
    rw [one_add_div h1q]
  rw [hpre] at h
  exact eq_sub_of_add_eq' h

private lemma genFunA_eq_heine_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    genFunA q =
      ∑' k : ℕ,
        (q ^ 2 * TauCeti.qPochhammerInf (q ^ 3) q / TauCeti.qPochhammerInf (q ^ 2) q) *
          (TauCeti.qPochhammer (q ^ 2) q k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ 3) q k) * q ^ k) := by
  rw [genFunA_eq_heine hq, ← tsum_mul_left]

/-- Difference of Cauchy $q$-exponential evaluations for $A(q)$ when `q ≠ 0` and `‖q‖ < 1`:
$A(q) = \left(\frac{1}{(q; q)_\infty} - \frac{1}{1 - q}\right)
- \frac{1}{q} \left(\frac{1}{(q^2; q)_\infty} - \frac{1 - q + q^2}{1 - q}\right)$. -/
theorem genFunA_eq_cauchy_diff {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    genFunA q =
      (1 / TauCeti.qPochhammerInf q q - 1 / (1 - q)) -
        (1 / q) * (1 / TauCeti.qPochhammerInf (q ^ 2) q - (1 - q + q ^ 2) / (1 - q)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hs1 : Summable fun k : ℕ ↦ q ^ (k + 2) / TauCeti.qPochhammer q q (k + 2) :=
    (summable_nat_add_iff 2).mpr (QCalculus.hasSum_inv_qPochhammer_mul_pow hq hq).summable
  have hs2 :
      Summable fun k : ℕ ↦
        (1 / q) * ((q ^ 2) ^ (k + 2) / TauCeti.qPochhammer q q (k + 2)) := by
    have h := (QCalculus.hasSum_inv_qPochhammer_mul_pow hq hq2).summable
    exact ((summable_nat_add_iff 2).mpr h).mul_left (1 / q)
  have h1 :
      (∑' k : ℕ,
        (q ^ 2 * TauCeti.qPochhammerInf (q ^ 3) q / TauCeti.qPochhammerInf (q ^ 2) q) *
          (TauCeti.qPochhammer (q ^ 2) q k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ 3) q k) * q ^ k)) =
      ∑' k : ℕ,
        (q ^ (k + 2) / TauCeti.qPochhammer q q (k + 2) -
          (1 / q) * ((q ^ 2) ^ (k + 2) / TauCeti.qPochhammer q q (k + 2))) :=
    tsum_congr fun k ↦ genFunA_cauchy_term hq0 hq k
  have h2 :
      (∑' k : ℕ,
        (q ^ (k + 2) / TauCeti.qPochhammer q q (k + 2) -
          (1 / q) * ((q ^ 2) ^ (k + 2) / TauCeti.qPochhammer q q (k + 2)))) =
      (∑' k : ℕ, q ^ (k + 2) / TauCeti.qPochhammer q q (k + 2)) -
        ∑' k : ℕ, (1 / q) * ((q ^ 2) ^ (k + 2) / TauCeti.qPochhammer q q (k + 2)) :=
    hs1.tsum_sub hs2
  have h3 :
      (∑' k : ℕ, (1 / q) * ((q ^ 2) ^ (k + 2) / TauCeti.qPochhammer q q (k + 2))) =
        (1 / q) * ∑' k : ℕ, (q ^ 2) ^ (k + 2) / TauCeti.qPochhammer q q (k + 2) :=
    tsum_mul_left
  exact (genFunA_eq_heine_tsum hq).trans (h1.trans (h2.trans (by
    rw [h3, genFunA_cauchy_sum1 hq, genFunA_cauchy_sum2 hq])))

/-- Closed-form generating function identity for $A(q)$ when `q ≠ 0` and `‖q‖ < 1`:
$A(q) = \frac{2}{(q; q)_\infty} - \frac{1}{q (q; q)_\infty} + \frac{1}{q} - 1$. -/
theorem genFunA_eq_closed_form {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    genFunA q =
      2 / TauCeti.qPochhammerInf q q - 1 / (q * TauCeti.qPochhammerInf q q) + 1 / q - 1 := by
  rw [genFunA_eq_cauchy_diff hq0 hq]
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq q
  rw [show q * q = q ^ 2 by ring] at hshift
  have hinf2 : TauCeti.qPochhammerInf (q ^ 2) q ≠ 0 := qPochhammerInf_pow_ne_zero hq two_ne_zero
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq one_ne_zero
  rw [hshift]
  field_simp [hq0, h1q, hinf2]
  ring

/-- Summability of the generating series $B(q) = \sum_{n=1}^\infty b(n) q^n$ for `‖q‖ < 1`. -/
theorem summable_bSeqInt_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (bSeqInt (n + 1) : ℂ) * q ^ (n + 1) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp
  · have hs : Summable fun n : ℕ ↦ (Fintype.card n.Partition : ℂ) * q ^ n :=
      summable_card_partition_mul_pow hq
    have hs1 : Summable fun n : ℕ ↦ 2 * ((Fintype.card (n + 1).Partition : ℂ) * q ^ (n + 1)) :=
      ((summable_nat_add_iff 1).mpr hs).mul_left 2
    have hs2 : Summable fun n : ℕ ↦
        (1 / q) * ((Fintype.card (n + 2).Partition : ℂ) * q ^ (n + 2)) :=
      ((summable_nat_add_iff 2).mpr hs).mul_left (1 / q)
    refine (hs1.sub hs2).congr fun n ↦ ?_
    rw [bSeqInt_def]
    push_cast
    rw [pow_succ q (n + 1)]
    field_simp [hq0]

/-- Equality of generating functions $A(q) = B(q)$ for all `q : ℂ` with `‖q‖ < 1`. -/
theorem genFunA_eq_genFunB {q : ℂ} (hq : ‖q‖ < 1) : genFunA q = genFunB q := by
  by_cases hq0 : q = 0
  · subst hq0
    simp
  · rw [genFunA_eq_closed_form hq0 hq, genFunB_def]
    have hs : Summable fun n : ℕ ↦ (Fintype.card n.Partition : ℂ) * q ^ n :=
      summable_card_partition_mul_pow hq
    have hts := tsum_card_partition_mul_pow hq
    have hs1 : Summable fun n : ℕ ↦ (Fintype.card (n + 1).Partition : ℂ) * q ^ (n + 1) :=
      (summable_nat_add_iff 1).mpr hs
    have hs2 : Summable fun n : ℕ ↦ (Fintype.card (n + 2).Partition : ℂ) * q ^ (n + 2) :=
      (summable_nat_add_iff 2).mpr hs
    have hsum1 : (∑' n : ℕ, (Fintype.card (n + 1).Partition : ℂ) * q ^ (n + 1)) =
        1 / TauCeti.qPochhammerInf q q - 1 := by
      have h := hs.sum_add_tsum_nat_add 1
      rw [hts, Finset.sum_range_one, Fintype.card_unique] at h
      simp only [Nat.cast_one, pow_zero, mul_one] at h
      exact eq_sub_of_add_eq' h
    have hsum2 : (∑' n : ℕ, (Fintype.card (n + 2).Partition : ℂ) * q ^ (n + 2)) =
        1 / TauCeti.qPochhammerInf q q - (1 + q) := by
      have h := hs.sum_add_tsum_nat_add 2
      rw [hts, Finset.sum_range_succ, Finset.sum_range_one, Fintype.card_unique,
        Fintype.card_unique] at h
      simp only [Nat.cast_one, pow_zero, mul_one, pow_one, one_mul] at h
      exact eq_sub_of_add_eq' h
    have hrew : (fun n : ℕ ↦ (bSeqInt (n + 1) : ℂ) * q ^ (n + 1)) = fun n : ℕ ↦
        2 * ((Fintype.card (n + 1).Partition : ℂ) * q ^ (n + 1)) -
          (1 / q) * ((Fintype.card (n + 2).Partition : ℂ) * q ^ (n + 2)) := by
      funext n
      rw [bSeqInt_def]
      push_cast
      rw [pow_succ q (n + 1)]
      field_simp [hq0]
    rw [hrew, (hs1.mul_left 2).tsum_sub (hs2.mul_left (1 / q)), tsum_mul_left, tsum_mul_left,
      hsum1, hsum2]
    have hinf : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    field_simp [hq0, hinf]
    ring

/-! ### Coefficient Extraction and Analytic Proof of Formula 1 -/

private lemma eq_zero_of_tsum_pow_eq_zero {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hsum : Summable fun n : ℕ ↦ ‖c n‖ * r ^ n)
    (hzero : ∀ q : ℝ, 0 < q → q < r → (∑' n : ℕ, c n * q ^ n) = 0) : ∀ n, c n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra hne
    have hpos : 0 < ‖c n‖ := norm_pos_iff.mpr hne
    have htail : Summable fun m : ℕ ↦ ‖c (n + 1 + m)‖ * (r / 2) ^ m := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        ((hsum.comp_injective (fun _ _ h ↦ by dsimp at h; omega :
          Function.Injective (fun m ↦ n + 1 + m))).mul_left (r ^ (n + 1))⁻¹)
      have hpow : (r / 2) ^ m ≤ r ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      calc _ ≤ ‖c (n + 1 + m)‖ * r ^ m := by gcongr
        _ = (r ^ (n + 1))⁻¹ * (‖c (n + 1 + m)‖ * r ^ (n + 1 + m)) := by
            rw [show r ^ (n + 1 + m) = r ^ (n + 1) * r ^ m by rw [pow_add],
              mul_left_comm (‖c (n + 1 + m)‖), ← mul_assoc,
              inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
    set B : ℝ := ∑' m : ℕ, ‖c (n + 1 + m)‖ * (r / 2) ^ m
    have hB0 : 0 ≤ B := tsum_nonneg fun _ ↦ by positivity
    set q : ℝ := min (r / 2) (‖c n‖ / (2 * (B + 1)))
    have hq0 : 0 < q := lt_min (by positivity) (by positivity)
    have hqr2 : q ≤ r / 2 := min_le_left _ _
    have hqr : q < r := lt_of_le_of_lt hqr2 (by linarith)
    have hbd : ∀ {a : ℕ → ℝ} {t : ℝ}, q ≤ t → (Summable fun m ↦ ‖a m‖ * t ^ m) →
        Summable (fun m ↦ ‖a m * q ^ m‖) := fun {a t} hqt hs ↦
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
        rw [norm_mul, norm_pow, Real.norm_of_nonneg hq0.le]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hqt m) (norm_nonneg _)) hs
    have hq_norm := hbd hqr.le hsum
    have hq_tail := hbd hqr2 htail
    have hz := hzero q hq0 hqr
    rw [← hq_norm.of_norm.sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ,
      Finset.sum_eq_zero fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), zero_mul], zero_add,
      show (∑' m : ℕ, c (m + (n + 1)) * q ^ (m + (n + 1))) =
        q ^ n * (q * ∑' m : ℕ, c (n + 1 + m) * q ^ m) by
          rw [← tsum_mul_left, ← tsum_mul_left]
          exact tsum_congr fun m ↦ by
            rw [show m + (n + 1) = n + 1 + m by omega, pow_add, pow_succ]
            ring,
      show c n * q ^ n + q ^ n * (q * ∑' m : ℕ, c (n + 1 + m) * q ^ m) =
        q ^ n * (c n + q * ∑' m : ℕ, c (n + 1 + m) * q ^ m) by ring] at hz
    have hcn_eq : c n = -(q * ∑' m : ℕ, c (n + 1 + m) * q ^ m) :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero n hq0.ne'))
    have hleB : ‖∑' m : ℕ, c (n + 1 + m) * q ^ m‖ ≤ B :=
      (norm_tsum_le_tsum_norm hq_tail).trans (hq_tail.tsum_le_tsum (fun m ↦ by
        rw [norm_mul, norm_pow, Real.norm_of_nonneg hq0.le]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hqr2 m) (norm_nonneg _)) htail)
    have hcn_le : ‖c n‖ ≤ q * B := by
      rw [hcn_eq, norm_neg, norm_mul, Real.norm_of_nonneg hq0.le]
      exact mul_le_mul_of_nonneg_left hleB hq0.le
    have hlt : q * B < ‖c n‖ := (mul_le_mul_of_nonneg_right (min_le_right _ _) hB0).trans_lt
      (by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith)
    linarith

/-- Analytic proof of Jovovic's Formula 1 in `ℤ`: for all `n ≥ 1`,
`(aSeq n : ℤ) = bSeqInt n`. -/
theorem formula1_analytic_int {n : ℕ} (hn : 1 ≤ n) : (aSeq n : ℤ) = bSeqInt n := by
  let c : ℕ → ℝ := fun k ↦ (((aSeq (k + 1) : ℤ) - bSeqInt (k + 1) : ℤ) : ℝ)
  have hpart := summable_card_partition_mul_pow_real (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hpart1 : Summable fun k : ℕ ↦ 6 * ((Fintype.card (k + 1).Partition : ℝ) *
      (1 / 2 : ℝ) ^ (k + 1)) :=
    (hpart.comp_injective Nat.succ_injective).mul_left 6
  have hpart2 : Summable fun k : ℕ ↦ 4 * ((Fintype.card (k + 2).Partition : ℝ) *
      (1 / 2 : ℝ) ^ (k + 2)) :=
    (hpart.comp_injective (add_left_injective 2)).mul_left 4
  have hsum : Summable fun k : ℕ ↦ ‖c k‖ * (1 / 2 : ℝ) ^ k := by
    refine (hpart1.add hpart2).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have ha_le : (aSeq (k + 1) : ℝ) ≤ (Fintype.card (k + 1).Partition : ℝ) := by
      exact_mod_cast aSeqM_le_card_partition 2 (k + 1)
    have hc_le : ‖c k‖ ≤ 3 * (Fintype.card (k + 1).Partition : ℝ) +
        (Fintype.card (k + 2).Partition : ℝ) := by
      have hc_eq : c k = (aSeq (k + 1) : ℝ) -
          (2 * (Fintype.card (k + 1).Partition : ℝ) - (Fintype.card (k + 2).Partition : ℝ)) := by
        simp only [c, bSeqInt_def]
        push_cast
        ring
      rw [hc_eq, Real.norm_eq_abs]
      have hp1 : 0 ≤ (Fintype.card (k + 1).Partition : ℝ) := Nat.cast_nonneg _
      have hp2 : 0 ≤ (Fintype.card (k + 2).Partition : ℝ) := Nat.cast_nonneg _
      have ha0 : 0 ≤ (aSeq (k + 1) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith
    have hpow1 : (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    have hpow2 : (1 / 2 : ℝ) ^ k = 4 * (1 / 2 : ℝ) ^ (k + 2) := by
      rw [pow_succ, pow_succ]; ring
    calc ‖c k‖ * (1 / 2 : ℝ) ^ k
        ≤ (3 * (Fintype.card (k + 1).Partition : ℝ) +
            (Fintype.card (k + 2).Partition : ℝ)) * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hc_le (by positivity)
      _ = 3 * (Fintype.card (k + 1).Partition : ℝ) * (2 * (1 / 2 : ℝ) ^ (k + 1)) +
            (Fintype.card (k + 2).Partition : ℝ) * (4 * (1 / 2 : ℝ) ^ (k + 2)) := by
          rw [add_mul]
          congr 1
          · rw [hpow1]
          · rw [hpow2]
      _ = 6 * ((Fintype.card (k + 1).Partition : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) +
            4 * ((Fintype.card (k + 2).Partition : ℝ) * (1 / 2 : ℝ) ^ (k + 2)) := by ring
  have hzero : ∀ q : ℝ, 0 < q → q < (1 / 2 : ℝ) → (∑' k : ℕ, c k * q ^ k) = 0 := by
    intro q hq0 hqr
    have hq_norm : ‖(q : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]
      linarith
    have hsum_q : Summable fun k : ℕ ↦ c k * q ^ k := by
      refine hsum.of_norm_bounded fun k ↦ ?_
      rw [norm_mul, norm_pow, Real.norm_of_nonneg hq0.le]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hqr.le k) (norm_nonneg _)
    have hmap : ((∑' k : ℕ, c k * q ^ k : ℝ) : ℂ) =
        ∑' k : ℕ, ((c k : ℂ) * (q : ℂ) ^ k) := by
      simpa using (hsum_q.hasSum.map Complex.ofRealHom Complex.continuous_ofReal).tsum_eq.symm
    have hmul : (q : ℂ) * ((∑' k : ℕ, c k * q ^ k : ℝ) : ℂ) = 0 := by
      rw [hmap, ← tsum_mul_left]
      have hterm : (fun k : ℕ ↦ (q : ℂ) * ((c k : ℂ) * (q : ℂ) ^ k)) = fun k : ℕ ↦
          (aSeq (k + 1) : ℂ) * (q : ℂ) ^ (k + 1) -
            (bSeqInt (k + 1) : ℂ) * (q : ℂ) ^ (k + 1) := by
        funext k
        dsimp only [c]
        push_cast
        rw [pow_succ']
        ring
      have hsa : Summable fun k : ℕ ↦ (aSeq (k + 1) : ℂ) * (q : ℂ) ^ (k + 1) := by
        simpa only [aSeq_eq_aSeqM] using summable_aSeqM_mul_pow (m := 2) hq_norm
      have hsb : Summable fun k : ℕ ↦ (bSeqInt (k + 1) : ℂ) * (q : ℂ) ^ (k + 1) :=
        summable_bSeqInt_mul_pow hq_norm
      rw [hterm, hsa.tsum_sub hsb]
      have hAB := genFunA_eq_genFunB hq_norm
      rw [genFunA_def, genFunB_def] at hAB
      exact sub_eq_zero.mpr hAB
    have hq_c : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
    have hzero_c : ((∑' k : ℕ, c k * q ^ k : ℝ) : ℂ) = 0 := (mul_eq_zero.mp hmul).resolve_left hq_c
    exact Complex.ofReal_eq_zero.mp hzero_c
  have hc0 := eq_zero_of_tsum_pow_eq_zero (by norm_num) hsum hzero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcm := hc0 m
  dsimp only [c] at hcm
  exact_mod_cast sub_eq_zero.mp (Int.cast_eq_zero.mp hcm)

/-- Analytic proof of Jovovic's Formula 1 in `ℕ`: for all `n ≥ 1`, `aSeq n = bSeq n`. -/
theorem formula1_analytic {n : ℕ} (hn : 1 ≤ n) : aSeq n = bSeq n := by
  have hint := formula1_analytic_int hn
  have hle : Fintype.card (n + 1).Partition ≤ 2 * Fintype.card n.Partition := by
    rw [bSeqInt_def] at hint
    omega
  have hcoe := coe_bSeq_eq_bSeqInt hle
  exact Int.ofNat.inj (hint.trans hcoe.symm)

end Papers.arxiv_2112_07762
