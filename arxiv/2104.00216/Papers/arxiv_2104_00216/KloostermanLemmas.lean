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

public import Papers.arxiv_2104_00216.Defs
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

import Papers.arxiv_2104_00216.TrigLemmas
import PaperLib.NumberTheory.Kloosterman.CompositeBound
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Kloosterman Sums, Gauss-Sum Moments, and Incomplete Kloosterman Bounds

This module proves Lemma 5 and the repaired form of Lemma 6 for the short-interval D. H. Lehmer
power-moment paper of Yana Niu, Rong Ma, and Haodong Wang (`arXiv:2104.00216v1`).

## Main declarations

- `Papers.arxiv_2104_00216.sum_gaussSum_mulShift_eq`,
  `Papers.arxiv_2104_00216.norm_sum_gaussSum_mulShift_le`,
  `Papers.arxiv_2104_00216.exists_norm_sum_gaussSum_mulShift_le`: character-sum identity
  expressing `∑ χ, G(m, χ) G(l, χ)` via `φ(q) * S(m, l; q)`, together with the Estermann–Weil and
  `O_ε((m, l, q)^{1/2} q^{3/2 + ε})` bounds.
- `Papers.arxiv_2104_00216.norm_gaussSum_one_mulShift_le`,
  `Papers.arxiv_2104_00216.norm_gaussSum_one_mul_gaussSum_one_le`,
  `Papers.arxiv_2104_00216.norm_gaussSum_one_mul_gaussSum_one_le_rpow`: principal-character
  Gauss-sum bounds `‖G(m, χ₀)‖ ≤ (m, q)` and `‖G(m, χ₀) G(l, χ₀)‖ ≤ (m, q)(l, q) q^ε`.
- `Papers.arxiv_2104_00216.incompleteKloostermanSum_eq_sum_kloostermanSum`,
  `Papers.arxiv_2104_00216.norm_incompleteKloostermanSum_le_of_nonneg`,
  `Papers.arxiv_2104_00216.norm_incompleteKloostermanSum_le`,
  `Papers.arxiv_2104_00216.norm_incompleteKloostermanSum_le_odd`,
  `Papers.arxiv_2104_00216.exists_norm_incompleteKloostermanSum_le`,
  `Papers.arxiv_2104_00216.exists_norm_incompleteKloostermanSum_le_of_coprime`: completion of the
  incomplete Kloosterman sum `S(x, m, n; q)` into complete Kloosterman sums and repaired bounds
  retaining the explicit `(m, q)^{1/2}` and `(x + 1)` factors, together with the coprime
  specialization `O_ε(q^{1/2 + ε})` for `0 ≤ x ≤ 1`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2104.00216v1`):

- Section 2 Lemma 5, Eq. (5) (lines 178–212): `sum_gaussSum_mulShift_eq`,
  `norm_sum_gaussSum_mulShift_le`, `exists_norm_sum_gaussSum_mulShift_le`.
- Section 2 Lemma 5, Eq. (6) (lines 184–222): `norm_gaussSum_one_mulShift_le`,
  `norm_gaussSum_one_mul_gaussSum_one_le`, `norm_gaussSum_one_mul_gaussSum_one_le_rpow`.
- Section 2 Lemma 6, repaired (lines 224–305): `incompleteKloostermanSum_eq_sum_kloostermanSum`,
  `norm_incompleteKloostermanSum_le_of_nonneg`, `norm_incompleteKloostermanSum_le`,
  `norm_incompleteKloostermanSum_le_odd`, `exists_norm_incompleteKloostermanSum_le`,
  `exists_norm_incompleteKloostermanSum_le_of_coprime`.

## Formalization notes

In `main.tex` (`arXiv:2104.00216v1`, lines 224–230), Lemma 6 states
`S(x, m, n; q) ≪ q^{1/2 + ε}` uniformly for all integers `m`, `n` and `q > 2`, omitting the
`(m, q)^{1/2}` gcd factor and the `(x + 1)` dependence on `x` (for example, `m = q` and `x = 1`
give `S(1, q, 0; q) = φ(q)`). The repaired bounds in this module retain `Real.sqrt (Int.gcd m q)`
and `(x + 1)`, recovering the stated `O_ε(q^{1/2 + ε})` bound under `0 ≤ x ≤ 1` and
`Int.gcd m q = 1`.
-/

@[expose] public section

namespace Papers.arxiv_2104_00216

open Finset ArithmeticFunction
open scoped Moebius

/-! ### Private reindexing and arithmetic helpers -/

private lemma sum_range_eq_sum_zmod {M : Type*} [AddCommMonoid M] {q : ℕ} [NeZero q]
    (f : ZMod q → M) :
    ∑ t ∈ Finset.range q, f (t : ZMod q) = ∑ x : ZMod q, f x := by
  symm
  refine Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
    (fun _ _ _ _ h ↦ ZMod.val_injective q h)
    (fun t ht ↦ ⟨(t : ZMod q), Finset.mem_univ _,
      by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ht)]⟩)
    (fun x _ ↦ by rw [ZMod.natCast_zmod_val])

private lemma sum_Icc_eq_sum_zmod {M : Type*} [AddCommMonoid M] {q : ℕ} [NeZero q]
    (f : ZMod q → M) :
    ∑ a ∈ Finset.Icc 1 q, f (a : ZMod q) = ∑ x : ZMod q, f x := by
  have hq : 1 ≤ q := NeZero.pos q
  have hIcc : Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hRng : Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) := by
    ext a
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [← sum_range_eq_sum_zmod, hRng, Finset.sum_insert (by simp), Nat.cast_zero,
    hIcc, Finset.sum_insert (by simp; omega), ZMod.natCast_self]

private lemma totient_mul_le_left_mul_totient {g k : ℕ} (hk : 0 < k) :
    (g * k).totient ≤ g * k.totient := by
  rw [Nat.totient_eq_card_coprime, Nat.totient_eq_card_coprime]
  conv_rhs => rw [← Finset.card_range g, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun a ↦ (a / k, a % k)) (fun a ha ↦ ?_)
    (fun a₁ _ a₂ _ h ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_product] at ha ⊢
    have hcop_a : k.Coprime a := ha.2.coprime_dvd_left (Nat.dvd_mul_left k g)
    have hgcd : k.gcd (a % k) = 1 := by
      rw [Nat.gcd_comm, ← Nat.gcd_rec k a]
      exact hcop_a.gcd_eq_one
    exact ⟨Nat.div_lt_of_lt_mul (mul_comm g k ▸ ha.1), Nat.mod_lt a hk,
      Nat.coprime_iff_gcd_eq_one.mpr hgcd⟩
  · have h1 := Prod.ext_iff.mp h
    dsimp only at h1
    calc a₁ = k * (a₁ / k) + a₁ % k := (Nat.div_add_mod a₁ k).symm
      _ = k * (a₂ / k) + a₂ % k := by rw [h1.1, h1.2]
      _ = a₂ := Nat.div_add_mod a₂ k

private lemma gcd_intGcd_le_intGcd_left (m n : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    Nat.gcd (Int.gcd m n) q ≤ Int.gcd m q := by
  have hpos : 0 < Int.gcd m q := Nat.gcd_pos_of_pos_right m.natAbs hq
  refine Nat.le_of_dvd hpos (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
  exact (Nat.gcd_dvd_left _ _).trans (Int.ofNat_dvd_left.mp (Int.gcd_dvd_left m n))

private lemma sum_isUnit_eq_sum_units {M : Type*} [AddCommMonoid M] {q : ℕ} [NeZero q]
    [DecidablePred (IsUnit : ZMod q → Prop)] (f : ZMod q → M) :
    ∑ a ∈ Finset.univ.filter (IsUnit : ZMod q → Prop), f a =
      ∑ α : (ZMod q)ˣ, f (α : ZMod q) := by
  symm
  refine Finset.sum_bij (fun (α : (ZMod q)ˣ) _ ↦ (α : ZMod q))
    (fun α _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.isUnit⟩)
    (fun _ _ _ _ h ↦ Units.ext h)
    (fun a ha ↦ by
      obtain ⟨α, rfl⟩ := (Finset.mem_filter.mp ha).2
      exact ⟨α, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-! ### Character-sum identity and Kloosterman bounds for Gauss-sum products -/

/-- Orthogonality evaluation of the character sum `∑ χ, G(m, χ) G(l, χ)` as
`φ(q) * S(m, l; q)` for every `q ≥ 1` and `m, l : ℤ`. -/
theorem sum_gaussSum_mulShift_eq {q : ℕ} [NeZero q] (m l : ℤ) :
    ∑ χ : DirichletCharacter ℂ q,
      gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod q)) *
        gaussSum χ (ZMod.stdAddChar.mulShift (l : ZMod q)) =
      (q.totient : ℂ) * Int.kloostermanSum m l q := by
  classical
  have hlhs : ∑ χ : DirichletCharacter ℂ q,
        gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod q)) *
          gaussSum χ (ZMod.stdAddChar.mulShift (l : ZMod q)) =
      ∑ a : ZMod q, ∑ b : ZMod q,
        ZMod.stdAddChar ((m : ZMod q) * a) * ZMod.stdAddChar ((l : ZMod q) * b) *
          ∑ χ : DirichletCharacter ℂ q, χ (a * b) := by
    simp_rw [gaussSum, AddChar.mulShift_apply]
    calc ∑ χ : DirichletCharacter ℂ q,
          (∑ a : ZMod q, χ a * ZMod.stdAddChar ((m : ZMod q) * a)) *
            (∑ b : ZMod q, χ b * ZMod.stdAddChar ((l : ZMod q) * b))
        = ∑ χ : DirichletCharacter ℂ q, ∑ a : ZMod q, ∑ b : ZMod q,
            ZMod.stdAddChar ((m : ZMod q) * a) * ZMod.stdAddChar ((l : ZMod q) * b) *
              χ (a * b) := by
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [map_mul χ a b]
          ring
      _ = ∑ a : ZMod q, ∑ b : ZMod q, ∑ χ : DirichletCharacter ℂ q,
            ZMod.stdAddChar ((m : ZMod q) * a) * ZMod.stdAddChar ((l : ZMod q) * b) *
              χ (a * b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ a : ZMod q, ∑ b : ZMod q,
            ZMod.stdAddChar ((m : ZMod q) * a) * ZMod.stdAddChar ((l : ZMod q) * b) *
              ∑ χ : DirichletCharacter ℂ q, χ (a * b) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Finset.mul_sum]
  rw [hlhs]
  simp_rw [DirichletCharacter.sum_characters_eq ℂ]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (IsUnit : ZMod q → Prop)]
  have hnonunit : ∑ a ∈ Finset.univ.filter (fun x : ZMod q ↦ ¬ IsUnit x),
      ∑ b : ZMod q,
        ZMod.stdAddChar ((m : ZMod q) * a) * ZMod.stdAddChar ((l : ZMod q) * b) *
          (if a * b = 1 then (q.totient : ℂ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have hna : ¬ IsUnit a := (Finset.mem_filter.mp ha).2
    have hne1 : a * b ≠ 1 := fun hab ↦ hna (isUnit_iff_exists_inv.mpr ⟨b, hab⟩)
    rw [ite_eq_right hne1, mul_zero]
  rw [hnonunit, add_zero, sum_isUnit_eq_sum_units, Int.kloostermanSum_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have huniq : ∀ b : ZMod q, (α : ZMod q) * b = 1 ↔ b = ((α⁻¹ : (ZMod q)ˣ) : ZMod q) := by
    intro b
    constructor
    · intro hab
      calc b = ((α⁻¹ : (ZMod q)ˣ) : ZMod q) * ((α : ZMod q) * b) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ((α⁻¹ : (ZMod q)ˣ) : ZMod q) := by rw [hab, mul_one]
    · rintro rfl
      exact Units.mul_inv α
  have hcongr : ∑ b : ZMod q,
        ZMod.stdAddChar ((m : ZMod q) * (α : ZMod q)) * ZMod.stdAddChar ((l : ZMod q) * b) *
          (if (α : ZMod q) * b = 1 then (q.totient : ℂ) else 0) =
      ∑ b : ZMod q,
        if b = ((α⁻¹ : (ZMod q)ˣ) : ZMod q) then
          (q.totient : ℂ) *
            ZMod.stdExpChar q ((m : ZMod q) * (α : ZMod q) +
              (l : ZMod q) * ((α⁻¹ : (ZMod q)ˣ) : ZMod q))
        else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [huniq b]
    split_ifs with hb
    · subst hb
      rw [ZMod.stdExpChar_eq_stdAddChar, AddChar.map_add_eq_mul]
      ring
    · ring
  rw [hcongr, Finset.sum_ite_eq' Finset.univ _, ite_eq_left (Finset.mem_univ _)]

/-- Explicit composite-modulus Kloosterman bound on `∑ χ, G(m, χ) G(l, χ)`. -/
theorem norm_sum_gaussSum_mulShift_le {q : ℕ} [NeZero q] (m l : ℤ) :
    ‖∑ χ : DirichletCharacter ℂ q,
        gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod q)) *
          gaussSum χ (ZMod.stdAddChar.mulShift (l : ZMod q))‖ ≤
      (q.totient : ℝ) * (q.divisors.card : ℝ) * Real.sqrt (Nat.gcd (Int.gcd m l) q) *
        Real.sqrt q := by
  rw [sum_gaussSum_mulShift_eq, norm_mul, Complex.norm_natCast]
  have hkloo := Int.norm_kloostermanSum_le_card_divisors (NeZero.pos q) m l
  calc (q.totient : ℝ) * ‖Int.kloostermanSum m l q‖
      ≤ (q.totient : ℝ) *
          ((q.divisors.card : ℝ) * Real.sqrt (Nat.gcd (Int.gcd m l) q) * Real.sqrt q) :=
        mul_le_mul_of_nonneg_left hkloo (Nat.cast_nonneg _)
    _ = (q.totient : ℝ) * (q.divisors.card : ℝ) * Real.sqrt (Nat.gcd (Int.gcd m l) q) *
          Real.sqrt q := by ring

/-- Asymptotic `O_ε((m, l, q)^{1/2} q^{3/2 + ε})` bound on `∑ χ, G(m, χ) G(l, χ)`. -/
theorem exists_norm_sum_gaussSum_mulShift_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (q : ℕ) [NeZero q], 2 < q → ∀ m l : ℕ, 1 ≤ m → 1 ≤ l →
      ‖∑ χ : DirichletCharacter ℂ q,
          gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod q)) *
            gaussSum χ (ZMod.stdAddChar.mulShift (l : ZMod q))‖ ≤
        C * Real.sqrt (Nat.gcd (Nat.gcd m l) q) * (q : ℝ) ^ ((3 : ℝ) / 2 + ε) := by
  refine ⟨Nat.divisorRpowBoundConst ε, Nat.divisorRpowBoundConst_pos hε, ?_⟩
  intro q _ _ m l _ _
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hbase := norm_sum_gaussSum_mulShift_le (q := q) (m : ℤ) (l : ℤ)
  rw [Int.gcd_natCast_natCast, Int.cast_natCast, Int.cast_natCast] at hbase
  have hphi : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have htau : (q.divisors.card : ℝ) ≤ Nat.divisorRpowBoundConst ε * (q : ℝ) ^ ε :=
    Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε q
  have hrpow : (q : ℝ) * Real.sqrt q * (q : ℝ) ^ ε = (q : ℝ) ^ ((3 : ℝ) / 2 + ε) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => lhs; lhs; rw [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
    congr 1
    ring
  calc ‖∑ χ : DirichletCharacter ℂ q,
          gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod q)) *
            gaussSum χ (ZMod.stdAddChar.mulShift (l : ZMod q))‖
      ≤ (q.totient : ℝ) * (q.divisors.card : ℝ) * Real.sqrt (Nat.gcd (Nat.gcd m l) q) *
          Real.sqrt q := hbase
    _ ≤ (q : ℝ) * (Nat.divisorRpowBoundConst ε * (q : ℝ) ^ ε) *
          Real.sqrt (Nat.gcd (Nat.gcd m l) q) * Real.sqrt q := by gcongr
    _ = Nat.divisorRpowBoundConst ε * Real.sqrt (Nat.gcd (Nat.gcd m l) q) *
          ((q : ℝ) * Real.sqrt q * (q : ℝ) ^ ε) := by ring
    _ = Nat.divisorRpowBoundConst ε * Real.sqrt (Nat.gcd (Nat.gcd m l) q) *
          (q : ℝ) ^ ((3 : ℝ) / 2 + ε) := by rw [hrpow]

/-! ### Principal-character Gauss-sum bounds -/

/-- Upper bound `‖G(m, χ₀)‖ ≤ (m, q)` via Hölder's formula and totient submultiplicativity. -/
theorem norm_gaussSum_one_mulShift_le {q : ℕ} [NeZero q] (m : ℤ) :
    ‖gaussSum (1 : DirichletCharacter ℂ q) (ZMod.stdAddChar.mulShift (m : ZMod q))‖ ≤
      (Int.gcd m q : ℝ) := by
  rw [← ZMod.ramanujanSum_def, ZMod.ramanujanSum_intCast_eq_holder]
  set g := Int.gcd m q
  set k := q / g
  have hg_dvd : g ∣ q := Int.ofNat_dvd_left.mp (Int.gcd_dvd_right m q)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m.natAbs (NeZero.pos q)
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hg_dvd) hg_pos
  have hq_eq : q = g * k := (Nat.mul_div_cancel' hg_dvd).symm
  have htot_le : q.totient ≤ k.totient * g := by
    rw [hq_eq, mul_comm k.totient g]
    exact totient_mul_le_left_mul_totient hk_pos
  have hdiv_le : q.totient / k.totient ≤ g := Nat.div_le_of_le_mul htot_le
  have hmu : ‖(μ k : ℂ)‖ ≤ 1 := by
    by_cases hsq : Squarefree k
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
        Int.cast_one, norm_pow, norm_neg, norm_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, norm_zero]
      norm_num
  rw [norm_mul, Complex.norm_natCast]
  calc ‖(μ k : ℂ)‖ * ((q.totient / k.totient : ℕ) : ℝ)
      ≤ 1 * (g : ℝ) := mul_le_mul hmu (by exact_mod_cast hdiv_le) (Nat.cast_nonneg _) zero_le_one
    _ = (g : ℝ) := one_mul _

/-- Product bound `‖G(m, χ₀) G(l, χ₀)‖ ≤ (m, q)(l, q)` for principal Gauss sums. -/
theorem norm_gaussSum_one_mul_gaussSum_one_le {q : ℕ} [NeZero q] (m l : ℤ) :
    ‖gaussSum (1 : DirichletCharacter ℂ q) (ZMod.stdAddChar.mulShift (m : ZMod q)) *
        gaussSum (1 : DirichletCharacter ℂ q) (ZMod.stdAddChar.mulShift (l : ZMod q))‖ ≤
      (Int.gcd m q : ℝ) * (Int.gcd l q : ℝ) := by
  rw [norm_mul]
  exact mul_le_mul (norm_gaussSum_one_mulShift_le m) (norm_gaussSum_one_mulShift_le l)
    (norm_nonneg _) (Nat.cast_nonneg _)

/-- Weakened `q^ε` form `‖G(m, χ₀) G(l, χ₀)‖ ≤ (m, q)(l, q) q^ε` for `ε > 0`. -/
theorem norm_gaussSum_one_mul_gaussSum_one_le_rpow {q : ℕ} [NeZero q] (m l : ℤ) {ε : ℝ}
    (hε : 0 < ε) :
    ‖gaussSum (1 : DirichletCharacter ℂ q) (ZMod.stdAddChar.mulShift (m : ZMod q)) *
        gaussSum (1 : DirichletCharacter ℂ q) (ZMod.stdAddChar.mulShift (l : ZMod q))‖ ≤
      (Int.gcd m q : ℝ) * (Int.gcd l q : ℝ) * (q : ℝ) ^ ε := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  exact (norm_gaussSum_one_mul_gaussSum_one_le m l).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hq1 hε.le))

/-! ### Completion and repaired bounds for incomplete Kloosterman sums -/

/-- Exact completion identity expressing `S(x, m, n; q)` as a finite Fourier linear combination
of complete Kloosterman sums `S(m, n + t; q)` for `q ≥ 1`. -/
theorem incompleteKloostermanSum_eq_sum_kloostermanSum (x : ℝ) (m n : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    incompleteKloostermanSum x m n q =
      (q : ℂ)⁻¹ * ∑ t ∈ Finset.range q,
        (∑ c ∈ Finset.Icc 1 ⌊x * q⌋₊, CircleMethod.stdExp (-((t : ℝ) * c / q))) *
          Int.kloostermanSum m (n + t) q := by
  classical
  have : NeZero q := ⟨by omega⟩
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hsum_rhs :
      (q : ℂ)⁻¹ * ∑ t ∈ Finset.range q,
        (∑ c ∈ Finset.Icc 1 ⌊x * q⌋₊, CircleMethod.stdExp (-((t : ℝ) * c / q))) *
          Int.kloostermanSum m (n + t) q =
      ∑ c ∈ Finset.Icc 1 ⌊x * q⌋₊, ∑ α : (ZMod q)ˣ,
        (if ((α⁻¹ : (ZMod q)ˣ) : ZMod q) = (c : ZMod q) then
          ZMod.stdAddChar ((m : ZMod q) * (α : ZMod q) +
            (n : ZMod q) * ((α⁻¹ : (ZMod q)ˣ) : ZMod q))
        else 0) := by
    simp_rw [Int.kloostermanSum_eq_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.mul_sum]
    have hinner : ∑ t ∈ Finset.range q,
          CircleMethod.stdExp (-((t : ℝ) * c / q)) *
            ZMod.stdExpChar q ((m : ZMod q) * (α : ZMod q) +
              ((n + t : ℤ) : ZMod q) * ((α⁻¹ : (ZMod q)ˣ) : ZMod q)) =
        ZMod.stdAddChar ((m : ZMod q) * (α : ZMod q) +
            (n : ZMod q) * ((α⁻¹ : (ZMod q)ˣ) : ZMod q)) *
          ∑ t ∈ Finset.range q,
            ZMod.stdAddChar ((t : ZMod q) * (((α⁻¹ : (ZMod q)ˣ) : ZMod q) - (c : ZMod q))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hstd : CircleMethod.stdExp (-((t : ℝ) * c / q)) =
          ZMod.stdAddChar (-((t : ZMod q) * (c : ZMod q))) := by
        rw [show -((t : ℝ) * c / q) = (((-(t : ℤ) * (c : ℤ) : ℤ) : ℝ) / q) by push_cast; ring,
          CircleMethod.stdExp_div_eq_stdAddChar]
        congr 1
        push_cast
        ring
      rw [hstd, ZMod.stdExpChar_eq_stdAddChar,
        show (m : ZMod q) * (α : ZMod q) + ((n + t : ℤ) : ZMod q) * ((α⁻¹ : (ZMod q)ˣ) : ZMod q) =
          ((m : ZMod q) * (α : ZMod q) + (n : ZMod q) * ((α⁻¹ : (ZMod q)ˣ) : ZMod q)) +
            (t : ZMod q) * ((α⁻¹ : (ZMod q)ˣ) : ZMod q) by push_cast; ring,
        show (t : ZMod q) * (((α⁻¹ : (ZMod q)ˣ) : ZMod q) - (c : ZMod q)) =
          (t : ZMod q) * ((α⁻¹ : (ZMod q)ˣ) : ZMod q) + -((t : ZMod q) * (c : ZMod q)) by ring]
      simp only [AddChar.map_add_eq_mul]
      ring
    rw [hinner,
      sum_range_eq_sum_zmod
        (fun x : ZMod q ↦ ZMod.stdAddChar (x * (((α⁻¹ : (ZMod q)ˣ) : ZMod q) - (c : ZMod q)))),
      AddChar.sum_mulShift (((α⁻¹ : (ZMod q)ˣ) : ZMod q) - (c : ZMod q))
        (ZMod.isPrimitive_stdAddChar q),
      ZMod.card]
    simp only [sub_eq_zero]
    split_ifs with heq
    · rw [mul_left_comm, inv_mul_cancel₀ hq0, mul_one]
    · simp
  rw [hsum_rhs, incompleteKloostermanSum_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hzmod : ∑ a ∈ Finset.Icc 1 q,
        (if a.Coprime q ∧ c.Coprime q ∧ a * c ≡ 1 [MOD q] then
          CircleMethod.stdExp (((a : ℝ) * m + (c : ℝ) * n) / q)
        else 0) =
      ∑ x : ZMod q,
        if IsUnit x ∧ IsUnit (c : ZMod q) ∧ x * (c : ZMod q) = 1 then
          ZMod.stdAddChar ((m : ZMod q) * x + (n : ZMod q) * (c : ZMod q))
        else 0 := by
    rw [← sum_Icc_eq_sum_zmod]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcop_a : a.Coprime q ↔ IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).symm
    have hcop_c : c.Coprime q ↔ IsUnit (c : ZMod q) := (ZMod.isUnit_iff_coprime c q).symm
    have hmod : a * c ≡ 1 [MOD q] ↔ (a : ZMod q) * (c : ZMod q) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff (a * c) 1 q).symm
    have hexp : CircleMethod.stdExp (((a : ℝ) * m + (c : ℝ) * n) / q) =
        ZMod.stdAddChar ((m : ZMod q) * (a : ZMod q) + (n : ZMod q) * (c : ZMod q)) := by
      rw [show ((a : ℝ) * m + (c : ℝ) * n) / q =
          ((((a : ℤ) * m + (c : ℤ) * n : ℤ) : ℝ) / q) by push_cast; ring,
        CircleMethod.stdExp_div_eq_stdAddChar]
      congr 1
      push_cast
      ring
    simp only [hcop_a, hcop_c, hmod, hexp]
  rw [hzmod, ← Finset.sum_filter_add_sum_filter_not Finset.univ (IsUnit : ZMod q → Prop)]
  have hnonunit : ∑ x ∈ Finset.univ.filter (fun z : ZMod q ↦ ¬ IsUnit z),
      (if IsUnit x ∧ IsUnit (c : ZMod q) ∧ x * (c : ZMod q) = 1 then
        ZMod.stdAddChar ((m : ZMod q) * x + (n : ZMod q) * (c : ZMod q))
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hnx : ¬ IsUnit x := (Finset.mem_filter.mp hx).2
    rw [ite_eq_right (fun h ↦ hnx h.1)]
  rw [hnonunit, add_zero, sum_isUnit_eq_sum_units]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hcond : (IsUnit (α : ZMod q) ∧ IsUnit (c : ZMod q) ∧ (α : ZMod q) * (c : ZMod q) = 1) ↔
      ((α⁻¹ : (ZMod q)ˣ) : ZMod q) = (c : ZMod q) := by
    constructor
    · rintro ⟨_, _, hmul⟩
      calc ((α⁻¹ : (ZMod q)ˣ) : ZMod q) =
            ((α⁻¹ : (ZMod q)ˣ) : ZMod q) * ((α : ZMod q) * (c : ZMod q)) := by
            rw [hmul, mul_one]
        _ = (c : ZMod q) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    · intro heq
      refine ⟨α.isUnit, heq ▸ α⁻¹.isUnit, ?_⟩
      rw [← heq, Units.mul_inv]
  simp only [hcond]
  split_ifs with heq
  · rw [heq]
  · rfl

private lemma norm_incompleteKloostermanSum_le_of_bound {x B : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B)
    (m n : ℤ) {q : ℕ} (hq : 1 ≤ q)
    (hkloo : ∀ t ∈ Finset.range q, ‖Int.kloostermanSum m (n + t) q‖ ≤ B) :
    ‖incompleteKloostermanSum x m n q‖ ≤ B * (x + Real.log q + 1) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have htri : ‖incompleteKloostermanSum x m n q‖ ≤
      B * ((q : ℝ)⁻¹ * ∑ t ∈ Finset.range q,
        ‖∑ c ∈ Finset.Icc 1 ⌊x * q⌋₊, CircleMethod.stdExp (-((t : ℝ) * c / q))‖) := by
    rw [incompleteKloostermanSum_eq_sum_kloostermanSum x m n hq, norm_mul, norm_inv,
      Complex.norm_natCast]
    calc (q : ℝ)⁻¹ * ‖∑ t ∈ Finset.range q,
          (∑ c ∈ Finset.Icc 1 ⌊x * q⌋₊, CircleMethod.stdExp (-((t : ℝ) * c / q))) *
            Int.kloostermanSum m (n + t) q‖
        ≤ (q : ℝ)⁻¹ * ∑ t ∈ Finset.range q,
            ‖(∑ c ∈ Finset.Icc 1 ⌊x * q⌋₊, CircleMethod.stdExp (-((t : ℝ) * c / q))) *
              Int.kloostermanSum m (n + t) q‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (q : ℝ)⁻¹ * ∑ t ∈ Finset.range q,
            ‖∑ c ∈ Finset.Icc 1 ⌊x * q⌋₊, CircleMethod.stdExp (-((t : ℝ) * c / q))‖ * B := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ ?_) (by positivity)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hkloo t ht) (norm_nonneg _)
      _ = B * ((q : ℝ)⁻¹ * ∑ t ∈ Finset.range q,
            ‖∑ c ∈ Finset.Icc 1 ⌊x * q⌋₊, CircleMethod.stdExp (-((t : ℝ) * c / q))‖) := by
          rw [← Finset.sum_mul]
          ring
  have hRng : Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) := by
    ext t
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (q : ℝ)⁻¹ *
      ‖∑ c ∈ Finset.Icc 1 ⌊x * q⌋₊, CircleMethod.stdExp (-((0 : ℕ) * c / q))‖ ≤ x := by
    have hnorm0 : ‖∑ c ∈ Finset.Icc 1 ⌊x * q⌋₊, CircleMethod.stdExp (-((0 : ℕ) * c / q))‖ ≤
        (⌊x * q⌋₊ : ℝ) := by
      calc ‖∑ c ∈ Finset.Icc 1 ⌊x * q⌋₊, CircleMethod.stdExp (-((0 : ℕ) * c / q))‖
          ≤ ∑ _c ∈ Finset.Icc 1 ⌊x * q⌋₊, ‖CircleMethod.stdExp (-((0 : ℕ) * _c / q))‖ :=
            norm_sum_le _ _
        _ = (⌊x * q⌋₊ : ℝ) := by simp
    have hfl : (⌊x * q⌋₊ : ℝ) ≤ x * q := Nat.floor_le (by positivity)
    calc (q : ℝ)⁻¹ * ‖∑ c ∈ Finset.Icc 1 ⌊x * q⌋₊, CircleMethod.stdExp (-((0 : ℕ) * c / q))‖
        ≤ (q : ℝ)⁻¹ * (x * q) := mul_le_mul_of_nonneg_left (hnorm0.trans hfl) (by positivity)
      _ = x := by field_simp [hqR.ne']
  have hpos : (q : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (q - 1),
        ‖∑ c ∈ Finset.Icc 1 ⌊x * q⌋₊, CircleMethod.stdExp (-((t : ℝ) * c / q))‖ ≤
      Real.log q + 1 := by
    have hterm : ∑ t ∈ Finset.Icc 1 (q - 1),
          ‖∑ c ∈ Finset.Icc 1 ⌊x * q⌋₊, CircleMethod.stdExp (-((t : ℝ) * c / q))‖ ≤
        ∑ t ∈ Finset.Icc 1 (q - 1), (q : ℝ) / (2 * ((min t (q - t) : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [Finset.mem_Icc] at ht
      have hstar : ∑ c ∈ Finset.Icc 1 ⌊x * q⌋₊, CircleMethod.stdExp (-((t : ℝ) * c / q)) =
          star (∑ c ∈ Finset.Icc 1 ⌊x * q⌋₊, CircleMethod.stdExp (((t : ℝ) / q) * c)) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [CircleMethod.star_stdExp]
        congr 1
        ring
      rw [hstar, norm_star]
      have ht0 : 0 < (t : ℝ) / q := by
        have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht.1
        positivity
      have ht1 : (t : ℝ) / q < 1 := (div_lt_one hqR).mpr (by exact_mod_cast (by omega : t < q))
      have hdist : Real.distInt ((t : ℝ) / q) = ((min t (q - t) : ℕ) : ℝ) / q := by
        rw [distInt_eq_min_of_mem_Ioo ht0 ht1]
        have hsub : 1 - (t : ℝ) / q = ((q - t : ℕ) : ℝ) / q := by
          rw [Nat.cast_sub (by omega)]
          field_simp [hqR.ne']
        rw [hsub]
        by_cases hle : t ≤ q - t
        · rw [min_eq_left hle,
            min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast hle) hqR.le)]
        · have hgt : q - t ≤ t := by omega
          rw [min_eq_right hgt,
            min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast hgt) hqR.le)]
      have hmin_pos : 0 < min t (q - t) := lt_min ht.1 (by omega)
      have hne : Real.distInt ((t : ℝ) / q) ≠ 0 := by
        rw [hdist]
        exact ne_of_gt (by positivity)
      refine (norm_sum_Icc_stdExp_le ⌊x * q⌋₊ hne).trans ?_
      refine (min_le_right _ _).trans_eq ?_
      rw [hdist]
      field_simp [hqR.ne']
    have hmul_div : (q : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (q - 1),
          (q : ℝ) / (2 * ((min t (q - t) : ℕ) : ℝ)) =
        ∑ t ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / (2 * ((min t (q - t) : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      field_simp [hqR.ne']
    calc (q : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (q - 1),
          ‖∑ c ∈ Finset.Icc 1 ⌊x * q⌋₊, CircleMethod.stdExp (-((t : ℝ) * c / q))‖
        ≤ (q : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (q - 1), (q : ℝ) / (2 * ((min t (q - t) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hterm (by positivity)
      _ = ∑ t ∈ Finset.Icc 1 (q - 1), (1 : ℝ) / (2 * ((min t (q - t) : ℕ) : ℝ)) := hmul_div
      _ ≤ Real.log q + 1 := sum_Icc_one_div_two_min_le hq
  have hsum_split : (q : ℝ)⁻¹ * ∑ t ∈ Finset.range q,
        ‖∑ c ∈ Finset.Icc 1 ⌊x * q⌋₊, CircleMethod.stdExp (-((t : ℝ) * c / q))‖ ≤
      x + Real.log q + 1 := by
    rw [hRng, Finset.sum_insert (by simp), mul_add]
    linarith
  exact htri.trans (mul_le_mul_of_nonneg_left hsum_split hB)

/-- Explicit divisor-count upper bound on `S(x, m, n; q)` for `x ≥ 0` and `q ≥ 1`. -/
theorem norm_incompleteKloostermanSum_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) (m n : ℤ) {q : ℕ}
    (hq : 1 ≤ q) :
    ‖incompleteKloostermanSum x m n q‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (Int.gcd m q) * Real.sqrt q * (x + Real.log q + 1) := by
  refine norm_incompleteKloostermanSum_le_of_bound hx (by positivity) m n hq fun t _ ↦ ?_
  have h1 := Int.norm_kloostermanSum_le_card_divisors hq m (n + t)
  have hgcd : Real.sqrt (Nat.gcd (Int.gcd m (n + t)) q) ≤ Real.sqrt (Int.gcd m q) :=
    Real.sqrt_le_sqrt (by exact_mod_cast gcd_intGcd_le_intGcd_left m (n + t) hq)
  calc ‖Int.kloostermanSum m (n + t) q‖
      ≤ (q.divisors.card : ℝ) * Real.sqrt (Nat.gcd (Int.gcd m (n + t)) q) * Real.sqrt q := h1
    _ ≤ (q.divisors.card : ℝ) * Real.sqrt (Int.gcd m q) * Real.sqrt q := by gcongr

/-- Explicit divisor-count upper bound on `S(x, m, n; q)` for `0 ≤ x ≤ 1` and `q ≥ 1`. -/
theorem norm_incompleteKloostermanSum_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m n : ℤ)
    {q : ℕ} (hq : 1 ≤ q) :
    ‖incompleteKloostermanSum x m n q‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (Int.gcd m q) * Real.sqrt q * (Real.log q + 2) := by
  refine (norm_incompleteKloostermanSum_le_of_nonneg hx0 m n hq).trans ?_
  have hle : x + Real.log q + 1 ≤ Real.log q + 2 := by linarith
  gcongr

/-- Sharper prime-factor bound `2^{ω(q)}` on `S(x, m, n; q)` for odd `q ≥ 1` and `0 ≤ x ≤ 1`. -/
theorem norm_incompleteKloostermanSum_le_odd {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m n : ℤ)
    {q : ℕ} (hq : 1 ≤ q) (hodd : Odd q) :
    ‖incompleteKloostermanSum x m n q‖ ≤
      (2 : ℝ) ^ q.primeFactors.card * Real.sqrt (Int.gcd m q) * Real.sqrt q *
        (Real.log q + 2) := by
  have hbound : ‖incompleteKloostermanSum x m n q‖ ≤
      (2 : ℝ) ^ q.primeFactors.card * Real.sqrt (Int.gcd m q) * Real.sqrt q *
        (x + Real.log q + 1) := by
    refine norm_incompleteKloostermanSum_le_of_bound hx0 (by positivity) m n hq fun t _ ↦ ?_
    have h1 := Int.norm_kloostermanSum_le_two_pow_primeFactors_of_odd hq hodd m (n + t)
    have hgcd : Real.sqrt (Nat.gcd (Int.gcd m (n + t)) q) ≤ Real.sqrt (Int.gcd m q) :=
      Real.sqrt_le_sqrt (by exact_mod_cast gcd_intGcd_le_intGcd_left m (n + t) hq)
    calc ‖Int.kloostermanSum m (n + t) q‖
        ≤ (2 : ℝ) ^ q.primeFactors.card * Real.sqrt (Nat.gcd (Int.gcd m (n + t)) q) *
            Real.sqrt q := h1
      _ ≤ (2 : ℝ) ^ q.primeFactors.card * Real.sqrt (Int.gcd m q) * Real.sqrt q := by gcongr
  refine hbound.trans ?_
  have hle : x + Real.log q + 1 ≤ Real.log q + 2 := by linarith
  gcongr

/-- Repaired asymptotic estimate `S(x, m, n; q) ≪_ε (x + 1) (m, q)^{1/2} q^{1/2 + ε}` for all
`x ≥ 0`, `m, n : ℤ`, and `q > 2`. -/
theorem exists_norm_incompleteKloostermanSum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (x : ℝ), 0 ≤ x → ∀ (m n : ℤ) (q : ℕ), 2 < q →
      ‖incompleteKloostermanSum x m n q‖ ≤
        C * (x + 1) * Real.sqrt (Int.gcd m q) * (q : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let C₁ := Nat.divisorRpowBoundConst δ
  have hC₁ : 0 < C₁ := Nat.divisorRpowBoundConst_pos hδ
  refine ⟨C₁ * (δ⁻¹ + 1), by positivity, fun x hx m n q hq ↦ ?_⟩
  have hq1 : 1 ≤ q := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq_pos : (0 : ℝ) < q := by positivity
  have hbase := norm_incompleteKloostermanSum_le_of_nonneg hx m n hq1
  have htau : (q.divisors.card : ℝ) ≤ C₁ * (q : ℝ) ^ δ :=
    Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hδ q
  have hlog : Real.log q ≤ δ⁻¹ * (q : ℝ) ^ δ := log_le_inv_mul_rpow hqR hδ
  have hq_rpow_ge : (1 : ℝ) ≤ (q : ℝ) ^ δ := Real.one_le_rpow hqR hδ.le
  have hfac : x + Real.log q + 1 ≤ (x + 1) * ((δ⁻¹ + 1) * (q : ℝ) ^ δ) := by
    have h1 : x + 1 ≤ (x + 1) * (q : ℝ) ^ δ := le_mul_of_one_le_right (by linarith) hq_rpow_ge
    have h2 : Real.log q ≤ (x + 1) * (δ⁻¹ * (q : ℝ) ^ δ) :=
      hlog.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    nlinarith
  have hmul : (q.divisors.card : ℝ) * Real.sqrt (Int.gcd m q) * Real.sqrt q *
        (x + Real.log q + 1) ≤
      (C₁ * (q : ℝ) ^ δ) * Real.sqrt (Int.gcd m q) * Real.sqrt q *
        ((x + 1) * ((δ⁻¹ + 1) * (q : ℝ) ^ δ)) := by gcongr
  have hrpow : (q : ℝ) ^ δ * Real.sqrt q * (q : ℝ) ^ δ = (q : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    rw [Real.sqrt_eq_rpow, mul_comm ((q : ℝ) ^ δ), mul_assoc, ← Real.rpow_add hq_pos,
      ← Real.rpow_add hq_pos, show (1 : ℝ) / 2 + (δ + δ) = (1 : ℝ) / 2 + ε by
        dsimp [δ]; ring]
  refine hbase.trans (hmul.trans_eq ?_)
  calc C₁ * (q : ℝ) ^ δ * Real.sqrt (Int.gcd m q) * Real.sqrt q *
          ((x + 1) * ((δ⁻¹ + 1) * (q : ℝ) ^ δ))
      = C₁ * (δ⁻¹ + 1) * (x + 1) * Real.sqrt (Int.gcd m q) *
          ((q : ℝ) ^ δ * Real.sqrt q * (q : ℝ) ^ δ) := by ring
    _ = C₁ * (δ⁻¹ + 1) * (x + 1) * Real.sqrt (Int.gcd m q) *
          (q : ℝ) ^ ((1 : ℝ) / 2 + ε) := by rw [hrpow]

/-- Coprime short-interval specialization `S(x, m, n; q) ≪_ε q^{1/2 + ε}` for `0 ≤ x ≤ 1` and
`gcd(m, q) = 1`. -/
theorem exists_norm_incompleteKloostermanSum_le_of_coprime {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (x : ℝ), 0 ≤ x → x ≤ 1 → ∀ (m n : ℤ) (q : ℕ), 2 < q → Int.gcd m q = 1 →
      ‖incompleteKloostermanSum x m n q‖ ≤ C * (q : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_norm_incompleteKloostermanSum_le hε
  refine ⟨2 * C₀, by positivity, fun x hx0 hx1 m n q hq hgcd ↦ ?_⟩
  have h1 := hbound x hx0 m n q hq
  rw [hgcd, Nat.cast_one, Real.sqrt_one, mul_one] at h1
  have hx2 : x + 1 ≤ 2 := by linarith
  have hnn : 0 ≤ (q : ℝ) ^ ((1 : ℝ) / 2 + ε) := by positivity
  calc ‖incompleteKloostermanSum x m n q‖
      ≤ C₀ * (x + 1) * (q : ℝ) ^ ((1 : ℝ) / 2 + ε) := h1
    _ ≤ C₀ * 2 * (q : ℝ) ^ ((1 : ℝ) / 2 + ε) := by gcongr
    _ = (2 * C₀) * (q : ℝ) ^ ((1 : ℝ) / 2 + ε) := by ring

end Papers.arxiv_2104_00216
