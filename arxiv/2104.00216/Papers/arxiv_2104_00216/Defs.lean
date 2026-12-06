module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yana Niu, Rong Ma, Haodong Wang, "On the
   difference between a D. H. Lehmer number and its inverse over short interval",
   arXiv:2104.00216, https://arxiv.org/abs/2104.00216. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import PaperLib.NumberTheory.Sieve.Kloosterman

/-!
# Definitions and Algebraic Reductions for Short-Interval D. H. Lehmer Power Moments

This module defines the arithmetic sums, exponential sums, and Kloosterman-type sums studied by
Yana Niu, Rong Ma, and Haodong Wang (`arXiv:2104.00216v1`), establishes their basic
identifications, parity and binomial decompositions, orthogonality relations, and bridges to
canonical `ZMod` additive characters, Dirichlet Gauss sums, and Kloosterman sums.

## Main declarations

- `Papers.arxiv_2104_00216.IsLehmerNumber`, `Papers.arxiv_2104_00216.lehmerCount`,
  `Papers.arxiv_2104_00216.lehmerCount_eq_card_isLehmerNumber`,
  `Papers.arxiv_2104_00216.lehmerFullSum`: D. H. Lehmer numbers modulo `q`, the Lehmer count
  `r(q)`, and the full-interval `2k`-th power moment `M(q, k)`.
- `Papers.arxiv_2104_00216.lehmerShortIntervalSum`,
  `Papers.arxiv_2104_00216.lehmerShortIntervalSum_eq_sum_modInvNat`,
  `Papers.arxiv_2104_00216.lehmerShortIntervalSum_one_eq_lehmerFullSum`,
  `Papers.arxiv_2104_00216.lehmerShortIntervalSum_one_zero_eq_lehmerCount`: the short-interval
  power moment `M(x, q, k)`, its reduction via `Nat.modInvNat`, and its `x = 1` specializations.
- `Papers.arxiv_2104_00216.inversePowerMoment`, `Papers.arxiv_2104_00216.altInversePowerMoment`,
  `Papers.arxiv_2104_00216.inversePowerMoment_eq_sum_modInvNat`,
  `Papers.arxiv_2104_00216.altInversePowerMoment_eq_sum_modInvNat`,
  `Papers.arxiv_2104_00216.lehmerShortIntervalSum_eq_binomial_sum`: mixed inverse power moments
  and the parity-binomial decomposition of `M(x, q, k)`.
- `Papers.arxiv_2104_00216.truncatedPowerExpSum`, `Papers.arxiv_2104_00216.powerExpSum`,
  `Papers.arxiv_2104_00216.truncatedAltPowerExpSum`, `Papers.arxiv_2104_00216.altPowerExpSum`:
  polynomial-weighted exponential sums `K(n, r)` and `H(n, r)` and their truncated versions.
- `Papers.arxiv_2104_00216.incompleteKloostermanSum`,
  `Papers.arxiv_2104_00216.incompleteKloostermanSum_one_eq_kloostermanSum`,
  `Papers.arxiv_2104_00216.coprimeIntervalExpSum`,
  `Papers.arxiv_2104_00216.coprimeIntervalExpSum_eq_sum_divisors`: the short-interval Kloosterman
  sum `S(x, m, n; q)` and coprime interval exponential sum with Möbius expansion.
- `Papers.arxiv_2104_00216.sum_Icc_stdExp_div_eq`,
  `Papers.arxiv_2104_00216.sum_Icc_stdExp_sub_div_eq`,
  `Papers.arxiv_2104_00216.gaussSum_mulShift_eq_sum_Icc`: additive orthogonality on
  `Finset.Icc 1 q` and bridge from `gaussSum` to `Finset.Icc 1 q` sums.

## Source correspondence

Anchored to `main.tex` (`arXiv:2104.00216v1`):

- Abstract and Section 1 (lines 26–80): `IsLehmerNumber`, `lehmerCount`, `lehmerFullSum`,
  `lehmerShortIntervalSum`.
- Section 2 Lemma 1 (lines 95–98): `powerExpSum`, `altPowerExpSum` (together with truncated
  analogues `truncatedPowerExpSum`, `truncatedAltPowerExpSum`).
- Section 2 Lemma 3 (lines 122–132): `coprimeIntervalExpSum`.
- Section 2 Lemma 4 (lines 168–170): `gaussSum_mulShift_eq_sum_Icc`.
- Section 2 Lemma 6 (lines 224–230): `incompleteKloostermanSum`.
- Section 2 Lemmas 7–8 (lines 306–430): `inversePowerMoment`, `altInversePowerMoment`.
- Section 3 (lines 436–465): `lehmerShortIntervalSum_eq_binomial_sum`.

## Formalization notes

None in this foundational definitions module; compiled-source discrepancies in downstream lemmas
and the main theorem are documented in `Papers/arxiv_2104_00216/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2104_00216

open Finset ArithmeticFunction
open scoped Moebius

/-! ### D. H. Lehmer numbers, short-interval power moments, and binomial reduction -/

/-- A natural number `a` is a D. H. Lehmer number modulo `q` if `1 ≤ a < q`, `gcd(a, q) = 1`,
and `a` and its modular inverse modulo `q` have opposite parity (`¬ 2 ∣ a + a⁻¹ mod q`). -/
@[nolint defsWithUnderscore]
def IsLehmerNumber (q a : ℕ) : Prop :=
  a ∈ Finset.Icc 1 (q - 1) ∧ a.Coprime q ∧ ¬ 2 ∣ a + Nat.modInvNat a q

/-- Definitional unfolding of `IsLehmerNumber`. -/
theorem isLehmerNumber_def (q a : ℕ) :
    IsLehmerNumber q a ↔
      a ∈ Finset.Icc 1 (q - 1) ∧ a.Coprime q ∧ ¬ 2 ∣ a + Nat.modInvNat a q :=
  Iff.rfl

/-- Characterization of opposite parity via `2 ∣ a + a⁻¹ + 1`. -/
theorem isLehmerNumber_iff_dvd (q a : ℕ) :
    IsLehmerNumber q a ↔
      a ∈ Finset.Icc 1 (q - 1) ∧ a.Coprime q ∧ 2 ∣ a + Nat.modInvNat a q + 1 := by
  simp only [isLehmerNumber_def]
  constructor <;> rintro ⟨hmem, hcop, hp⟩ <;> exact ⟨hmem, hcop, by omega⟩

/-- Classical decidability predicate for `IsLehmerNumber q`. -/
@[nolint defsWithUnderscore]
noncomputable instance instDecidablePredIsLehmerNumber (q : ℕ) :
    DecidablePred (IsLehmerNumber q) :=
  Classical.decPred _

/-- Count `r(q)` of D. H. Lehmer numbers modulo `q`. -/
@[nolint defsWithUnderscore]
noncomputable def lehmerCount (q : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 (q - 1)).filter
    fun a ↦ a.Coprime q ∧ 2 ∣ a + Nat.modInvNat a q + 1).card

/-- Definitional unfolding of `lehmerCount`. -/
theorem lehmerCount_def (q : ℕ) :
    lehmerCount q = by
      classical
      exact ((Finset.Icc 1 (q - 1)).filter
        fun a ↦ a.Coprime q ∧ 2 ∣ a + Nat.modInvNat a q + 1).card := by
  classical
  rfl

/-- Equivalence between `lehmerCount q` and the cardinality of `IsLehmerNumber q` on
`Finset.Icc 1 (q - 1)`. -/
theorem lehmerCount_eq_card_isLehmerNumber (q : ℕ) :
    lehmerCount q = ((Finset.Icc 1 (q - 1)).filter (IsLehmerNumber q)).card := by
  classical
  rw [lehmerCount_def]
  congr 1
  ext a
  simp only [Finset.mem_filter, isLehmerNumber_iff_dvd]
  tauto

/-- Full-interval `2k`-th power moment `M(q, k) = ∑' (a - \bar{a})^{2k}` over D. H. Lehmer numbers
modulo `q`. -/
@[nolint defsWithUnderscore]
noncomputable def lehmerFullSum (q k : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ Finset.Icc 1 q,
    if a.Coprime q ∧ 2 ∣ a + Nat.modInvNat a q + 1 then
      ((a : ℝ) - (Nat.modInvNat a q : ℝ)) ^ (2 * k)
    else 0

/-- Definitional unfolding of `lehmerFullSum`. -/
theorem lehmerFullSum_def (q k : ℕ) :
    lehmerFullSum q k = by
      classical
      exact ∑ a ∈ Finset.Icc 1 q,
        if a.Coprime q ∧ 2 ∣ a + Nat.modInvNat a q + 1 then
          ((a : ℝ) - (Nat.modInvNat a q : ℝ)) ^ (2 * k)
        else 0 := by
  classical
  rfl

/-- Short-interval `2k`-th power moment `M(x, q, k)` over pairs `1 ≤ a ≤ q`, `1 ≤ b ≤ ⌊xq⌋₊`
with `gcd(a, q) = gcd(b, q) = 1`, `ab ≡ 1 (mod q)`, and `2 ∣ a + b + 1`. -/
@[nolint defsWithUnderscore]
noncomputable def lehmerShortIntervalSum (x : ℝ) (q k : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ Finset.Icc 1 q, ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
    if a.Coprime q ∧ b.Coprime q ∧ 2 ∣ a + b + 1 ∧ a * b ≡ 1 [MOD q] then
      ((a : ℝ) - (b : ℝ)) ^ (2 * k)
    else 0

/-- Definitional unfolding of `lehmerShortIntervalSum`. -/
theorem lehmerShortIntervalSum_def (x : ℝ) (q k : ℕ) :
    lehmerShortIntervalSum x q k = by
      classical
      exact ∑ a ∈ Finset.Icc 1 q, ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
        if a.Coprime q ∧ b.Coprime q ∧ 2 ∣ a + b + 1 ∧ a * b ≡ 1 [MOD q] then
          ((a : ℝ) - (b : ℝ)) ^ (2 * k)
        else 0 := by
  classical
  rfl

/-- At `x ≤ 0`, `lehmerShortIntervalSum x q k` vanishes identically. -/
@[simp, grind =]
theorem lehmerShortIntervalSum_of_nonpos {x : ℝ} (hx : x ≤ 0) (q k : ℕ) :
    lehmerShortIntervalSum x q k = 0 := by
  classical
  have hfl : ⌊x * q⌋₊ = 0 := Nat.floor_eq_zero.mpr (by nlinarith)
  simp [lehmerShortIntervalSum_def, hfl]

/-- At `x = 0`, `lehmerShortIntervalSum 0 q k = 0`. -/
theorem lehmerShortIntervalSum_zero (q k : ℕ) : lehmerShortIntervalSum 0 q k = 0 :=
  lehmerShortIntervalSum_of_nonpos le_rfl q k

/-- `lehmerShortIntervalSum` is always nonnegative. -/
theorem lehmerShortIntervalSum_nonneg (x : ℝ) (q k : ℕ) : 0 ≤ lehmerShortIntervalSum x q k := by
  classical
  rw [lehmerShortIntervalSum_def]
  refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
  split_ifs
  · rw [mul_comm 2 k, pow_mul]
    exact sq_nonneg _
  · rfl

private lemma exists_unique_modInvNat_of_coprime {q b : ℕ} (hq : 2 ≤ q) (hb : b.Coprime q) :
    Nat.modInvNat b q ∈ Finset.Icc 1 q ∧
      (Nat.modInvNat b q).Coprime q ∧
      ∀ a ∈ Finset.Icc 1 q, a * b ≡ 1 [MOD q] ↔ a = Nat.modInvNat b q := by
  have : NeZero q := ⟨by omega⟩
  have hlt : Nat.modInvNat b q < q := Nat.modInvNat_lt b
  have hmul : b * Nat.modInvNat b q ≡ 1 [MOD q] := Nat.mul_modInvNat_modEq_one hb
  have hne0 : Nat.modInvNat b q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    have hq1 : q ∣ 1 := Nat.modEq_zero_iff_dvd.mp hmul.symm
    have := Nat.le_of_dvd one_pos hq1
    omega
  have hcop : (Nat.modInvNat b q).Coprime q := by
    rw [← ZMod.isUnit_iff_coprime, Nat.natCast_modInvNat]
    exact isUnit_iff_exists_inv.mpr ⟨(b : ZMod q), by rw [mul_comm, ZMod.coe_mul_inv_eq_one b hb]⟩
  refine ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne0, hlt.le⟩, hcop, fun a ha ↦ ?_⟩
  rw [Finset.mem_Icc] at ha
  constructor
  · intro hab
    have hza : (a : ZMod q) * (b : ZMod q) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff (a * b) 1 q).mpr hab
    have hzinv : (a : ZMod q) = (b : ZMod q)⁻¹ := by
      calc (a : ZMod q) = (a : ZMod q) * ((b : ZMod q) * (b : ZMod q)⁻¹) := by
            rw [ZMod.coe_mul_inv_eq_one b hb, mul_one]
        _ = ((a : ZMod q) * (b : ZMod q)) * (b : ZMod q)⁻¹ := by ring
        _ = (b : ZMod q)⁻¹ := by rw [hza, one_mul]
    have ha_lt : a < q := by
      rcases ha.2.lt_or_eq with h | haq
      · exact h
      · rw [haq, ZMod.natCast_self, zero_mul] at hza
        have hnt : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
        exact absurd hza zero_ne_one
    have hval := congrArg ZMod.val hzinv
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt] at hval
    rw [Nat.modInvNat_def]
    exact hval
  · rintro rfl
    simpa [mul_comm] using hmul

private lemma modInvNat_modInvNat_eq_self {q b : ℕ} (hq : 2 ≤ q)
    (hbmem : b ∈ Finset.Icc 1 q) (hbc : b.Coprime q) :
    Nat.modInvNat (Nat.modInvNat b q) q = b := by
  have hcop_inv := (exists_unique_modInvNat_of_coprime hq hbc).2.1
  obtain ⟨_, _, huniq⟩ := exists_unique_modInvNat_of_coprime hq hcop_inv
  have hmul : b * Nat.modInvNat b q ≡ 1 [MOD q] := Nat.mul_modInvNat_modEq_one hbc
  exact ((huniq b hbmem).mp hmul).symm

private lemma sum_Icc_coprime_mul_modEq_one {M : Type*} [AddCommMonoid M]
    (x : ℝ) {q : ℕ} (hq : 2 ≤ q) (f : ℕ → ℕ → M) :
    ∑ a ∈ Finset.Icc 1 q, ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
      (if a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q] then f a b else 0) =
    ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
      if b.Coprime q then f (Nat.modInvNat b q) b else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b.Coprime q
  · obtain ⟨hmem, hcop, huniq⟩ := exists_unique_modInvNat_of_coprime hq hb
    have hcongr : ∑ a ∈ Finset.Icc 1 q,
        (if a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q] then f a b else 0) =
        ∑ a ∈ Finset.Icc 1 q,
          if a = Nat.modInvNat b q then f (Nat.modInvNat b q) b else 0 := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      by_cases heq : a = Nat.modInvNat b q
      · subst heq
        rw [ite_eq_left ⟨hcop, hb, (huniq _ ha).mpr rfl⟩, ite_eq_left rfl]
      · have hnot : ¬ (a * b ≡ 1 [MOD q]) := mt (huniq a ha).mp heq
        rw [ite_eq_right (fun h ↦ hnot h.2.2), ite_eq_right heq]
    rw [hcongr, Finset.sum_ite_eq' (Finset.Icc 1 q) (Nat.modInvNat b q),
      ite_eq_left hmem, ite_eq_left hb]
  · simp [hb]

/-- Single-sum reduction of `lehmerShortIntervalSum` in terms of `Nat.modInvNat` for `q ≥ 2`. -/
theorem lehmerShortIntervalSum_eq_sum_modInvNat {x : ℝ} {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    lehmerShortIntervalSum x q k = by
      classical
      exact ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
        if b.Coprime q ∧ 2 ∣ Nat.modInvNat b q + b + 1 then
          ((Nat.modInvNat b q : ℝ) - (b : ℝ)) ^ (2 * k)
        else 0 := by
  classical
  rw [lehmerShortIntervalSum_def]
  have hcongr : ∑ a ∈ Finset.Icc 1 q, ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
      (if a.Coprime q ∧ b.Coprime q ∧ 2 ∣ a + b + 1 ∧ a * b ≡ 1 [MOD q] then
        ((a : ℝ) - (b : ℝ)) ^ (2 * k) else 0) =
      ∑ a ∈ Finset.Icc 1 q, ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
        if a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q] then
          (if 2 ∣ a + b + 1 then ((a : ℝ) - (b : ℝ)) ^ (2 * k) else 0)
        else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp_all
  rw [hcongr, sum_Icc_coprime_mul_modEq_one x hq]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> simp_all

/-- At `x = 1` and `q ≥ 2`, `lehmerShortIntervalSum 1 q k` coincides with the full-interval sum
`lehmerFullSum q k`. -/
theorem lehmerShortIntervalSum_one_eq_lehmerFullSum {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    lehmerShortIntervalSum 1 q k = lehmerFullSum q k := by
  classical
  rw [lehmerShortIntervalSum_eq_sum_modInvNat hq, lehmerFullSum_def, one_mul, Nat.floor_natCast]
  have h1 : ∑ b ∈ Finset.Icc 1 q,
      (if b.Coprime q ∧ 2 ∣ Nat.modInvNat b q + b + 1 then
        ((Nat.modInvNat b q : ℝ) - (b : ℝ)) ^ (2 * k) else 0) =
      ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        if 2 ∣ Nat.modInvNat b q + b + 1 then
          ((Nat.modInvNat b q : ℝ) - (b : ℝ)) ^ (2 * k) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp_all
  have h2 : ∑ a ∈ Finset.Icc 1 q,
      (if a.Coprime q ∧ 2 ∣ a + Nat.modInvNat a q + 1 then
        ((a : ℝ) - (Nat.modInvNat a q : ℝ)) ^ (2 * k) else 0) =
      ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        if 2 ∣ a + Nat.modInvNat a q + 1 then
          ((a : ℝ) - (Nat.modInvNat a q : ℝ)) ^ (2 * k) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp_all
  rw [h1, h2]
  refine Finset.sum_nbij' (Nat.modInvNat · q) (Nat.modInvNat · q) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_filter] at hb ⊢
    exact ⟨(exists_unique_modInvNat_of_coprime hq hb.2).1,
      (exists_unique_modInvNat_of_coprime hq hb.2).2.1⟩
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨(exists_unique_modInvNat_of_coprime hq ha.2).1,
      (exists_unique_modInvNat_of_coprime hq ha.2).2.1⟩
  · intro b hb
    rw [Finset.mem_filter] at hb
    exact modInvNat_modInvNat_eq_self hq hb.1 hb.2
  · intro a ha
    rw [Finset.mem_filter] at ha
    exact modInvNat_modInvNat_eq_self hq ha.1 ha.2
  · intro b hb
    rw [Finset.mem_filter] at hb
    rw [modInvNat_modInvNat_eq_self hq hb.1 hb.2]

/-- At `x = 1` and `k = 0` (`q ≥ 2`), `lehmerShortIntervalSum 1 q 0` equals
`(lehmerCount q : ℝ)`. -/
theorem lehmerShortIntervalSum_one_zero_eq_lehmerCount {q : ℕ} (hq : 2 ≤ q) :
    lehmerShortIntervalSum 1 q 0 = (lehmerCount q : ℝ) := by
  classical
  rw [lehmerShortIntervalSum_one_eq_lehmerFullSum hq, lehmerFullSum_def, lehmerCount_def]
  have hsub : Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnq : ¬ q.Coprime q := by
    rw [Nat.coprime_self]
    omega
  rw [hsub, Finset.sum_insert (by simp; omega), ite_eq_right (fun h ↦ hnq h.1), zero_add,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp

/-- Mixed inverse power moment `∑'_{a=1}^q ∑'_{b ≤ xq, ab ≡ 1 (mod q)} a^r b^s`. -/
@[nolint defsWithUnderscore]
noncomputable def inversePowerMoment (x : ℝ) (q r s : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ Finset.Icc 1 q, ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
    if a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q] then
      (a : ℝ) ^ r * (b : ℝ) ^ s
    else 0

/-- Definitional unfolding of `inversePowerMoment`. -/
theorem inversePowerMoment_def (x : ℝ) (q r s : ℕ) :
    inversePowerMoment x q r s = by
      classical
      exact ∑ a ∈ Finset.Icc 1 q, ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
        if a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q] then
          (a : ℝ) ^ r * (b : ℝ) ^ s
        else 0 := by
  classical
  rfl

/-- `inversePowerMoment` is nonnegative. -/
theorem inversePowerMoment_nonneg (x : ℝ) (q r s : ℕ) : 0 ≤ inversePowerMoment x q r s := by
  classical
  rw [inversePowerMoment_def]
  refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
  split_ifs <;> positivity

/-- Single-sum reduction of `inversePowerMoment` via `Nat.modInvNat` for `q ≥ 2`. -/
theorem inversePowerMoment_eq_sum_modInvNat {x : ℝ} {q : ℕ} (hq : 2 ≤ q) (r s : ℕ) :
    inversePowerMoment x q r s = by
      classical
      exact ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
        if b.Coprime q then
          (Nat.modInvNat b q : ℝ) ^ r * (b : ℝ) ^ s
        else 0 := by
  classical
  rw [inversePowerMoment_def]
  exact sum_Icc_coprime_mul_modEq_one x hq (fun a b ↦ (a : ℝ) ^ r * (b : ℝ) ^ s)

/-- Alternating mixed inverse power moment
`∑'_{a=1}^q ∑'_{b ≤ xq, ab ≡ 1 (mod q)} (-1)^{a+b} a^r b^s`. -/
@[nolint defsWithUnderscore]
noncomputable def altInversePowerMoment (x : ℝ) (q r s : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ Finset.Icc 1 q, ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
    if a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q] then
      (-1 : ℝ) ^ (a + b) * (a : ℝ) ^ r * (b : ℝ) ^ s
    else 0

/-- Definitional unfolding of `altInversePowerMoment`. -/
theorem altInversePowerMoment_def (x : ℝ) (q r s : ℕ) :
    altInversePowerMoment x q r s = by
      classical
      exact ∑ a ∈ Finset.Icc 1 q, ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
        if a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q] then
          (-1 : ℝ) ^ (a + b) * (a : ℝ) ^ r * (b : ℝ) ^ s
        else 0 := by
  classical
  rfl

/-- Single-sum reduction of `altInversePowerMoment` via `Nat.modInvNat` for `q ≥ 2`. -/
theorem altInversePowerMoment_eq_sum_modInvNat {x : ℝ} {q : ℕ} (hq : 2 ≤ q) (r s : ℕ) :
    altInversePowerMoment x q r s = by
      classical
      exact ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
        if b.Coprime q then
          (-1 : ℝ) ^ (Nat.modInvNat b q + b) * (Nat.modInvNat b q : ℝ) ^ r * (b : ℝ) ^ s
        else 0 := by
  classical
  rw [altInversePowerMoment_def]
  exact sum_Icc_coprime_mul_modEq_one x hq
    (fun a b ↦ (-1 : ℝ) ^ (a + b) * (a : ℝ) ^ r * (b : ℝ) ^ s)

private lemma parity_indicator_eq (a b : ℕ) :
    (if 2 ∣ a + b + 1 then (1 : ℝ) else 0) = (1 - (-1 : ℝ) ^ (a + b)) / 2 := by
  rcases Nat.even_or_odd (a + b) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hnd : ¬ 2 ∣ a + b + 1 := by omega
    rw [ite_eq_right hnd, hm, ← two_mul, pow_mul, neg_one_sq, one_pow, sub_self, zero_div]
  · have hd : 2 ∣ a + b + 1 := by omega
    rw [ite_eq_left hd, hm, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    norm_num

/-- Parity and binomial expansion decomposing `lehmerShortIntervalSum x q k` into linear
combinations of `inversePowerMoment` and `altInversePowerMoment`. -/
theorem lehmerShortIntervalSum_eq_binomial_sum (x : ℝ) (q k : ℕ) :
    lehmerShortIntervalSum x q k =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.range (2 * k + 1),
        (Nat.choose (2 * k) i : ℝ) * (-1 : ℝ) ^ i *
          (inversePowerMoment x q (2 * k - i) i - altInversePowerMoment x q (2 * k - i) i) := by
  classical
  rw [lehmerShortIntervalSum_def]
  have hterm : ∀ a b : ℕ,
      (if a.Coprime q ∧ b.Coprime q ∧ 2 ∣ a + b + 1 ∧ a * b ≡ 1 [MOD q] then
        ((a : ℝ) - (b : ℝ)) ^ (2 * k) else 0) =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.range (2 * k + 1),
        (Nat.choose (2 * k) i : ℝ) * (-1 : ℝ) ^ i *
          (if a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q] then
            (a : ℝ) ^ (2 * k - i) * (b : ℝ) ^ i -
              (-1 : ℝ) ^ (a + b) * (a : ℝ) ^ (2 * k - i) * (b : ℝ) ^ i
          else 0) := by
    intro a b
    have hbin : ((a : ℝ) - (b : ℝ)) ^ (2 * k) =
        ∑ i ∈ Finset.range (2 * k + 1),
          (Nat.choose (2 * k) i : ℝ) * (-1 : ℝ) ^ i * ((a : ℝ) ^ (2 * k - i) * (b : ℝ) ^ i) := by
      rw [sub_eq_add_neg, add_comm (a : ℝ) (-(b : ℝ)), add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [neg_eq_neg_one_mul (b : ℝ), mul_pow]
      ring
    by_cases hcond : a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q]
    · have hif : (if a.Coprime q ∧ b.Coprime q ∧ 2 ∣ a + b + 1 ∧ a * b ≡ 1 [MOD q] then
          ((a : ℝ) - (b : ℝ)) ^ (2 * k) else 0) =
          (if 2 ∣ a + b + 1 then (1 : ℝ) else 0) * ((a : ℝ) - (b : ℝ)) ^ (2 * k) := by
        split_ifs with h1 h2 <;> simp_all
      rw [hif, parity_indicator_eq, hbin, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ite_eq_left hcond]
      ring
    · have hnot : ¬ (a.Coprime q ∧ b.Coprime q ∧ 2 ∣ a + b + 1 ∧ a * b ≡ 1 [MOD q]) :=
        fun h ↦ hcond ⟨h.1, h.2.1, h.2.2.2⟩
      rw [ite_eq_right hnot]
      simp [hcond]
  simp_rw [hterm, ← Finset.mul_sum,
    Finset.sum_comm (s := Finset.Icc 1 ⌊x * q⌋₊) (t := Finset.range (2 * k + 1))]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [← Finset.mul_sum]
  congr 1
  simp_rw [inversePowerMoment_def, altInversePowerMoment_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> ring

/-! ### Exponential sums, incomplete Kloosterman sums, and orthogonality bridges -/

/-- Truncated polynomial-weighted exponential sum `K_M(n, r) = ∑_{a=1}^M a^r e(an/q)`. -/
@[nolint defsWithUnderscore]
noncomputable def truncatedPowerExpSum (M q : ℕ) (n : ℤ) (r : ℕ) : ℂ :=
  ∑ a ∈ Finset.Icc 1 M, (a : ℂ) ^ r * CircleMethod.stdExp ((a : ℝ) * n / q)

/-- Definitional unfolding of `truncatedPowerExpSum`. -/
theorem truncatedPowerExpSum_def (M q : ℕ) (n : ℤ) (r : ℕ) :
    truncatedPowerExpSum M q n r =
      ∑ a ∈ Finset.Icc 1 M, (a : ℂ) ^ r * CircleMethod.stdExp ((a : ℝ) * n / q) := by
  rfl

/-- At `M = 0`, `truncatedPowerExpSum 0 q n r = 0`. -/
@[simp, grind =]
theorem truncatedPowerExpSum_zero_left (q : ℕ) (n : ℤ) (r : ℕ) :
    truncatedPowerExpSum 0 q n r = 0 := by
  simp [truncatedPowerExpSum_def]

/-- Full polynomial-weighted exponential sum `K(n, r) = ∑_{a=1}^q a^r e(an/q)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def powerExpSum (q : ℕ) (n : ℤ) (r : ℕ) : ℂ :=
  truncatedPowerExpSum q q n r

/-- Definitional unfolding of `powerExpSum`. -/
theorem powerExpSum_def (q : ℕ) (n : ℤ) (r : ℕ) :
    powerExpSum q n r =
      ∑ a ∈ Finset.Icc 1 q, (a : ℂ) ^ r * CircleMethod.stdExp ((a : ℝ) * n / q) := by
  rfl

/-- Truncated alternating polynomial-weighted exponential sum
`H_M(n, r) = ∑_{a=1}^M (-1)^a a^r e(an/q)`. -/
@[nolint defsWithUnderscore]
noncomputable def truncatedAltPowerExpSum (M q : ℕ) (n : ℤ) (r : ℕ) : ℂ :=
  ∑ a ∈ Finset.Icc 1 M, (-1 : ℂ) ^ a * (a : ℂ) ^ r * CircleMethod.stdExp ((a : ℝ) * n / q)

/-- Definitional unfolding of `truncatedAltPowerExpSum`. -/
theorem truncatedAltPowerExpSum_def (M q : ℕ) (n : ℤ) (r : ℕ) :
    truncatedAltPowerExpSum M q n r =
      ∑ a ∈ Finset.Icc 1 M,
        (-1 : ℂ) ^ a * (a : ℂ) ^ r * CircleMethod.stdExp ((a : ℝ) * n / q) := by
  rfl

/-- At `M = 0`, `truncatedAltPowerExpSum 0 q n r = 0`. -/
@[simp, grind =]
theorem truncatedAltPowerExpSum_zero_left (q : ℕ) (n : ℤ) (r : ℕ) :
    truncatedAltPowerExpSum 0 q n r = 0 := by
  simp [truncatedAltPowerExpSum_def]

/-- Full alternating polynomial-weighted exponential sum
`H(n, r) = ∑_{a=1}^q (-1)^a a^r e(an/q)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def altPowerExpSum (q : ℕ) (n : ℤ) (r : ℕ) : ℂ :=
  truncatedAltPowerExpSum q q n r

/-- Definitional unfolding of `altPowerExpSum`. -/
theorem altPowerExpSum_def (q : ℕ) (n : ℤ) (r : ℕ) :
    altPowerExpSum q n r =
      ∑ a ∈ Finset.Icc 1 q,
        (-1 : ℂ) ^ a * (a : ℂ) ^ r * CircleMethod.stdExp ((a : ℝ) * n / q) := by
  rfl

/-- Short-interval incomplete Kloosterman sum
`S(x, m, n; q) = ∑'_{a=1}^q ∑'_{b ≤ xq, ab ≡ 1 (mod q)} e((am + bn)/q)`. -/
@[nolint defsWithUnderscore]
noncomputable def incompleteKloostermanSum (x : ℝ) (m n : ℤ) (q : ℕ) : ℂ := by
  classical
  exact ∑ a ∈ Finset.Icc 1 q, ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
    if a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q] then
      CircleMethod.stdExp (((a : ℝ) * m + (b : ℝ) * n) / q)
    else 0

/-- Definitional unfolding of `incompleteKloostermanSum`. -/
theorem incompleteKloostermanSum_def (x : ℝ) (m n : ℤ) (q : ℕ) :
    incompleteKloostermanSum x m n q = by
      classical
      exact ∑ a ∈ Finset.Icc 1 q, ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
        if a.Coprime q ∧ b.Coprime q ∧ a * b ≡ 1 [MOD q] then
          CircleMethod.stdExp (((a : ℝ) * m + (b : ℝ) * n) / q)
        else 0 := by
  classical
  rfl

/-- At `x ≤ 0`, `incompleteKloostermanSum x m n q = 0`. -/
@[simp, grind =]
theorem incompleteKloostermanSum_of_nonpos {x : ℝ} (hx : x ≤ 0) (m n : ℤ) (q : ℕ) :
    incompleteKloostermanSum x m n q = 0 := by
  classical
  have hfl : ⌊x * q⌋₊ = 0 := Nat.floor_eq_zero.mpr (by nlinarith)
  simp [incompleteKloostermanSum_def, hfl]

/-- At `x = 0`, `incompleteKloostermanSum 0 m n q = 0`. -/
theorem incompleteKloostermanSum_zero (m n : ℤ) (q : ℕ) :
    incompleteKloostermanSum 0 m n q = 0 :=
  incompleteKloostermanSum_of_nonpos le_rfl m n q

/-- Single-sum reduction of `incompleteKloostermanSum` via `Nat.modInvNat` for `q ≥ 2`. -/
theorem incompleteKloostermanSum_eq_sum_modInvNat {x : ℝ} {q : ℕ} (hq : 2 ≤ q) (m n : ℤ) :
    incompleteKloostermanSum x m n q = by
      classical
      exact ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
        if b.Coprime q then
          CircleMethod.stdExp (((Nat.modInvNat b q : ℝ) * m + (b : ℝ) * n) / q)
        else 0 := by
  classical
  rw [incompleteKloostermanSum_def]
  exact sum_Icc_coprime_mul_modEq_one x hq
    (fun a b ↦ CircleMethod.stdExp (((a : ℝ) * m + (b : ℝ) * n) / q))

/-- At `x = 1` and `q ≥ 2`, `incompleteKloostermanSum 1 m n q` equals `Int.kloostermanSum m n q`. -/
theorem incompleteKloostermanSum_one_eq_kloostermanSum {q : ℕ} (hq : 2 ≤ q) (m n : ℤ) :
    incompleteKloostermanSum 1 m n q = Int.kloostermanSum m n q := by
  classical
  have : NeZero q := ⟨by omega⟩
  rw [incompleteKloostermanSum_eq_sum_modInvNat hq, one_mul, Nat.floor_natCast,
    Int.kloostermanSum_comm, Int.kloostermanSum_eq_sum, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun (α : (ZMod q)ˣ) _ ↦ (α : ZMod q).val) ?_ ?_ ?_ ?_
  · intro α _
    have hcop : ((α : ZMod q).val).Coprime q := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact α.isUnit
    have hne0 : (α : ZMod q).val ≠ 0 := by
      intro h0
      have hnot : ¬ IsUnit (0 : ZMod q) := by
        rw [isUnit_zero_iff]
        have hnt : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
        exact zero_ne_one
      have h0z : (α : ZMod q) = 0 := ZMod.val_injective q (by simpa using h0)
      exact hnot (h0z ▸ α.isUnit)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne0, (ZMod.val_lt _).le⟩, hcop⟩
  · intro α₁ _ α₂ _ h
    exact Units.ext (ZMod.val_injective q h)
  · intro b hb
    rw [Finset.mem_filter, Finset.mem_Icc] at hb
    have hu : IsUnit (b : ZMod q) := (ZMod.isUnit_iff_coprime b q).mpr hb.2
    refine ⟨hu.unit, Finset.mem_univ _, ?_⟩
    have hb_lt : b < q := by
      rcases hb.1.2.lt_or_eq with hlt | hbq
      · exact hlt
      · have hnot : ¬ b.Coprime q := by rw [hbq, Nat.coprime_self]; omega
        exact absurd hb.2 hnot
    rw [IsUnit.unit_spec, ZMod.val_natCast, Nat.mod_eq_of_lt hb_lt]
  · intro α _
    have hzinv : (↑(α⁻¹) : ZMod q) = (↑α : ZMod q)⁻¹ := by
      calc (↑(α⁻¹) : ZMod q)
          = (↑(α⁻¹) : ZMod q) * ((↑α : ZMod q) * (↑α : ZMod q)⁻¹) := by
            conv_lhs => rw [← mul_one (↑(α⁻¹) : ZMod q)]
            congr 1
            simp
        _ = ((↑(α⁻¹ * α) : ZMod q)) * (↑α : ZMod q)⁻¹ := by push_cast; ring
        _ = (↑α : ZMod q)⁻¹ := by simp
    have hinv : ((α⁻¹ : (ZMod q)ˣ) : ZMod q).val = Nat.modInvNat (α : ZMod q).val q := by
      rw [Nat.modInvNat_def, ZMod.natCast_zmod_val, hzinv]
    have hcast : (n : ZMod q) * (α : ZMod q) + (m : ZMod q) * ↑α⁻¹ =
        ((n * ((α : ZMod q).val : ℤ) + m * (Nat.modInvNat (α : ZMod q).val q : ℤ) : ℤ) :
          ZMod q) := by
      push_cast
      rw [← hinv, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.stdExpChar_intCast]
    congr 1
    push_cast
    ring

/-- Short-interval coprime exponential sum `∑'_{1 ≤ b ≤ xq} e(bk/q)`. -/
@[nolint defsWithUnderscore]
noncomputable def coprimeIntervalExpSum (x : ℝ) (q : ℕ) (k : ℤ) : ℂ := by
  classical
  exact ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
    if b.Coprime q then CircleMethod.stdExp ((b : ℝ) * k / q) else 0

/-- Definitional unfolding of `coprimeIntervalExpSum`. -/
theorem coprimeIntervalExpSum_def (x : ℝ) (q : ℕ) (k : ℤ) :
    coprimeIntervalExpSum x q k = by
      classical
      exact ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
        if b.Coprime q then CircleMethod.stdExp ((b : ℝ) * k / q) else 0 := by
  classical
  rfl

/-- At `x ≤ 0`, `coprimeIntervalExpSum x q k = 0`. -/
@[simp, grind =]
theorem coprimeIntervalExpSum_of_nonpos {x : ℝ} (hx : x ≤ 0) (q : ℕ) (k : ℤ) :
    coprimeIntervalExpSum x q k = 0 := by
  classical
  have hfl : ⌊x * q⌋₊ = 0 := Nat.floor_eq_zero.mpr (by nlinarith)
  simp [coprimeIntervalExpSum_def, hfl]

/-- At `x = 0`, `coprimeIntervalExpSum 0 q k = 0`. -/
theorem coprimeIntervalExpSum_zero (q : ℕ) (k : ℤ) : coprimeIntervalExpSum 0 q k = 0 :=
  coprimeIntervalExpSum_of_nonpos le_rfl q k

/-- Corrected Möbius divisor expansion of `coprimeIntervalExpSum` (retaining `d` inside the
exponential argument `e(jd k / q)`). -/
theorem coprimeIntervalExpSum_eq_sum_divisors (x : ℝ) {q : ℕ} (hq : 1 ≤ q) (k : ℤ) :
    coprimeIntervalExpSum x q k =
      ∑ d ∈ q.divisors, (μ d : ℂ) *
        ∑ j ∈ Finset.Icc 1 (⌊x * q⌋₊ / d),
          CircleMethod.stdExp ((j : ℝ) * (d : ℝ) * (k : ℝ) / (q : ℝ)) := by
  classical
  have hq0 : q ≠ 0 := by omega
  have hmob : ∀ b : ℕ, (if b.Coprime q then (1 : ℂ) else 0) =
      ∑ d ∈ q.divisors, if d ∣ b then (μ d : ℂ) else 0 := by
    intro b
    have hdiv : q.divisors.filter (· ∣ b) = (b.gcd q).divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hq0, ne_eq,
        not_false_eq_true, and_true, Nat.gcd_eq_zero_iff]
      tauto
    rw [← Finset.sum_filter, hdiv]
    have hm : (μ * ArithmeticFunction.zeta : ArithmeticFunction ℤ) (b.gcd q) =
        (1 : ArithmeticFunction ℤ) (b.gcd q) := by
      rw [moebius_mul_coe_zeta]
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hm
    have hcast := congrArg (Int.cast (R := ℂ)) hm
    rw [Int.cast_sum] at hcast
    rw [hcast]
    by_cases hbc : b.Coprime q
    · rw [Nat.Coprime] at hbc
      simp [hbc]
    · rw [Nat.Coprime] at hbc
      simp [hbc]
  rw [coprimeIntervalExpSum_def]
  have hstep : ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊,
      (if b.Coprime q then CircleMethod.stdExp ((b : ℝ) * k / q) else 0) =
      ∑ b ∈ Finset.Icc 1 ⌊x * q⌋₊, ∑ d ∈ q.divisors,
        if d ∣ b then (μ d : ℂ) * CircleMethod.stdExp ((b : ℝ) * k / q) else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h1 : (if b.Coprime q then CircleMethod.stdExp ((b : ℝ) * k / q) else 0) =
        (if b.Coprime q then (1 : ℂ) else 0) * CircleMethod.stdExp ((b : ℝ) * k / q) := by
      split_ifs <;> ring
    rw [h1, hmob b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> ring
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  rw [← Finset.sum_filter, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun j _ ↦ d * j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hd_pos hj.1, by
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hd_pos).mp hj.2⟩, dvd_mul_right d j⟩
  · intro j₁ _ j₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hd_pos h
  · rintro b hb
    rw [Finset.mem_filter, Finset.mem_Icc] at hb
    rcases hb.2 with ⟨j, rfl⟩
    refine ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · rcases eq_or_ne j 0 with rfl | hj0
      · simp at hb
      · exact Nat.pos_of_ne_zero hj0
    · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hb.1.2)
  · intro j _
    push_cast
    ring_nf

private lemma sum_Icc_eq_sum_zmod {M : Type*} [AddCommMonoid M] {q : ℕ} [NeZero q]
    (f : ZMod q → M) :
    ∑ a ∈ Finset.Icc 1 q, f (a : ZMod q) = ∑ x : ZMod q, f x := by
  have hq : 1 ≤ q := NeZero.pos q
  refine Finset.sum_bij (fun a _ ↦ (a : ZMod q)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a₁ ha₁ a₂ ha₂ h
    rw [Finset.mem_Icc] at ha₁ ha₂
    by_cases h1 : a₁ = q <;> by_cases h2 : a₂ = q
    · exact h1.trans h2.symm
    · have h1z : (a₁ : ZMod q) = 0 := by rw [h1, ZMod.natCast_self]
      rw [h1z] at h
      have hz2 := congrArg ZMod.val h.symm
      rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hz2
      omega
    · have h2z : (a₂ : ZMod q) = 0 := by rw [h2, ZMod.natCast_self]
      rw [h2z] at h
      have hz1 := congrArg ZMod.val h
      rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hz1
      omega
    · have hz := congrArg ZMod.val h
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hz
  · intro x _
    by_cases hx : x = 0
    · exact ⟨q, Finset.mem_Icc.mpr ⟨hq, le_rfl⟩, by simp [hx]⟩
    · have hx_pos : 1 ≤ x.val :=
        Nat.pos_of_ne_zero (fun h0 ↦ hx (ZMod.val_injective q (by simpa using h0)))
      exact ⟨x.val, Finset.mem_Icc.mpr ⟨hx_pos, (ZMod.val_lt x).le⟩, ZMod.natCast_zmod_val x⟩
  · intro _ _; rfl

/-- Orthogonality of `CircleMethod.stdExp` over `Finset.Icc 1 q` for `q ≥ 1`. -/
theorem sum_Icc_stdExp_div_eq {q : ℕ} (hq : 1 ≤ q) (n : ℤ) :
    ∑ a ∈ Finset.Icc 1 q, CircleMethod.stdExp ((a : ℝ) * n / q) =
      if (q : ℤ) ∣ n then (q : ℂ) else 0 := by
  have : NeZero q := ⟨by omega⟩
  rw [← ZMod.sum_stdExpChar_intCast_mul q n, ← sum_Icc_eq_sum_zmod]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hmul : (n : ZMod q) * (a : ZMod q) = ((n * (a : ℤ) : ℤ) : ZMod q) := by push_cast; ring
  rw [hmul, ZMod.stdExpChar_intCast]
  congr 1
  push_cast
  ring

/-- Kronecker-delta orthogonality over `Finset.Icc 1 q` for `1 ≤ a, b ≤ q`. -/
theorem sum_Icc_stdExp_sub_div_eq {q a b : ℕ} (hq : 1 ≤ q)
    (ha : a ∈ Finset.Icc 1 q) (hb : b ∈ Finset.Icc 1 q) :
    ∑ m ∈ Finset.Icc 1 q, CircleMethod.stdExp ((m : ℝ) * ((a : ℤ) - b) / q) =
      if a = b then (q : ℂ) else 0 := by
  rw [Finset.mem_Icc] at ha hb
  have hdvd : (q : ℤ) ∣ ((a : ℤ) - b) ↔ a = b := by
    constructor
    · rintro ⟨k, hk⟩
      by_contra hne
      rcases le_or_gt k (-1) with hk_neg | hk_gt
      · have : (q : ℤ) * k ≤ -(q : ℤ) := by nlinarith
        omega
      · have hk1 : 1 ≤ k := by
          by_contra hk0
          have hk_eq0 : k = 0 := by omega
          rw [hk_eq0, mul_zero] at hk
          omega
        have : (q : ℤ) ≤ (q : ℤ) * k := by nlinarith
        omega
    · rintro rfl
      simp
  simpa [hdvd] using sum_Icc_stdExp_div_eq hq ((a : ℤ) - b)

/-- Bridges Mathlib's `gaussSum χ (ZMod.stdAddChar.mulShift n)` to the sum over `1 ≤ a ≤ q`
used in the source paper. -/
theorem gaussSum_mulShift_eq_sum_Icc {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℤ) :
    gaussSum χ (ZMod.stdAddChar.mulShift (n : ZMod q)) =
      ∑ a ∈ Finset.Icc 1 q, χ a * CircleMethod.stdExp ((n : ℝ) * a / q) := by
  rw [gaussSum, ← sum_Icc_eq_sum_zmod]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [AddChar.mulShift_apply]
  have hmul : (n : ZMod q) * (a : ZMod q) = ((n * (a : ℤ) : ℤ) : ZMod q) := by push_cast; ring
  rw [hmul, ← CircleMethod.stdExp_div_eq_stdAddChar]
  congr 2
  push_cast
  ring

/-! ### Small-modulus non-vacuity checks -/

/-- At `q = 3`, `1⁻¹ ≡ 1` and `2⁻¹ ≡ 2 (mod 3)`, so no unit has opposite parity and
`M(1, 3, 1) = 0`. -/
theorem lehmerShortIntervalSum_three_one : lehmerShortIntervalSum 1 3 1 = 0 := by
  classical
  rw [lehmerShortIntervalSum_def]
  norm_num [Finset.sum_Icc_succ_top, Nat.ModEq]

/-- At `q = 5, x = 1 / 2, k = 1`, the short-interval sum counts only `(a, b) = (3, 2)`, giving
`M(1/2, 5, 1) = (3 - 2)^2 = 1`. -/
theorem lehmerShortIntervalSum_five_half : lehmerShortIntervalSum (1 / 2) 5 1 = 1 := by
  classical
  rw [lehmerShortIntervalSum_def]
  have hfl : ⌊(1 / 2 : ℝ) * (5 : ℕ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [hfl]
  norm_num [Finset.sum_Icc_succ_top, Nat.ModEq]

/-- At `q = 5, x = 1, k = 1`, the Lehmer pairs are `(3, 2)` and `(2, 3)`, giving
`M(1, 5, 1) = 2`. -/
theorem lehmerShortIntervalSum_five_one : lehmerShortIntervalSum 1 5 1 = 2 := by
  classical
  rw [lehmerShortIntervalSum_def]
  norm_num [Finset.sum_Icc_succ_top, Nat.ModEq]

end Papers.arxiv_2104_00216
