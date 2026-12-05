module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Bovdi, Attila Maroti, "On partial
   augmentations of elements in integral group rings", arXiv:2108.06977,
   https://arxiv.org/abs/2108.06977, DOI: https://doi.org/10.1142/s0219498823501724. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.MonoidAlgebra.TorsionUnits
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2108_06977.CyclicCongruence

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.NormNum.Prime

/-!
# Partial-Augmentation Relations for Torsion Units and Rational Group-Ring Idempotents

This module completes the formalization of Victor Bovdi and Attila Maróti,
*On partial augmentations of elements in integral group rings* (`arXiv:2108.06977`,
`main.tex`) under standard Lean axioms, proving:

1. **Equations `(7)`–`(9)` and Theorem 1 (``, Equation `(1)`)**: combining Theorem 2
   at `q = n * p` (`equation7`) with Dirichlet's theorem on primes in arithmetic progression,
   Cohn–Livingstone's exponent theorem (`equation8`), the Hales–Luthar–Passi torsion
   partial-augmentation bound, and the `4n` double-divisor Möbius bound to establish Formula `(9)`
   (`formula9`) and Theorem 1 (`theorem1`) for torsion normalized units in `V(ℤG)` over a finite
   group `G`.
2. **Corollary 1 (``, Equation `(3)`)**: combining `u ^ r = β ^ (r - 1) • u` for integer
   multiples `u = β e ∈ ℤG` of an idempotent `e ∈ ℚG` with Theorem 2 and Fermat's little theorem to
   prove congruence `(3)` modulo `p` over arbitrary groups (`corollary1_modEq`), and combining the
   idempotent Cauchy–Schwarz and Weiss partial-augmentation bounds with the `4q'` double-divisor
   Möbius bound to prove exact equality over finite groups whenever `p > 4q' · |β| · |G|^(3/2)`
   (`corollary1_eq`).
3. **Intended-domain non-abelian `S₃` witnesses**: simultaneous hypothesis-inhabitation and
   non-vacuity checks on `Equiv.Perm (Fin 3)` for Theorem 1 / Formula `(9)`
   (`permFinThreeTorsion_theorem1_witness`) and Corollary 1 (`permFinThreeSwap_corollary1_witness`).

## Main declarations

* `Papers.arxiv_2108_06977.equation7`,
  `Papers.arxiv_2108_06977.equation8`,
  `Papers.arxiv_2108_06977.formula9`,
  `Papers.arxiv_2108_06977.theorem1`: Equations `(7)`–`(9)` and Theorem 1 (``).
* `Papers.arxiv_2108_06977.pow_eq_smul_of_map_eq_smul_idempotent`,
  `Papers.arxiv_2108_06977.corollary1_modEq`,
  `Papers.arxiv_2108_06977.corollary1_eq`: Corollary 1 (``, modular congruence over
  arbitrary groups and exact equality over finite groups).
* `Papers.arxiv_2108_06977.permFinThreeTorsion_theorem1_witness`,
  `Papers.arxiv_2108_06977.permFinThreeSwapInt`,
  `Papers.arxiv_2108_06977.permFinThreeSwap_corollary1_witness`: intended-domain witnesses on the
  non-abelian symmetric group `Equiv.Perm (Fin 3)`.

## Source correspondence

* Section 1, lines 105–115 (``, ``) and Section 2, lines 201–230
  (``, ``, ``):
  `equation7`, `equation8`, `formula9`, `theorem1`, `permFinThreeTorsion_theorem1_witness`.
* Section 1, lines 143–151 (``, ``) and Section 2, lines 233–243:
  `pow_eq_smul_of_map_eq_smul_idempotent`, `corollary1_modEq`, `corollary1_eq`,
  `permFinThreeSwap_corollary1_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06977

open MonoidAlgebra

/-! ### 1. Arithmetic, Exponent, and Real-Bound Helpers -/

section Helpers

private lemma ordProj_mul_prime {n p : ℕ} (hp : p.Prime) (hn : 0 < n) (hndvd : ¬ p ∣ n) :
    p = ordProj[p] (n * p) := by
  have h1 := Nat.ordProj_mul p hn.ne' hp.ne_zero
  have h2 : ordProj[p] n = 1 := by
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]
  have h3 : ordProj[p] p = p := by
    simpa using Nat.ordProj_self_pow (p := p) (k := 1) hp
  rw [h1, h2, h3, one_mul]

private lemma exponent_ne_zero_of_finite (G : Type*) [Group G] [Finite G] :
    Monoid.exponent G ≠ 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  exact ne_zero_of_dvd_ne_zero Fintype.card_ne_zero
    (Monoid.exponent_dvd_of_forall_pow_eq_one fun _ ↦ pow_card_eq_one)

private lemma group_pow_eq_of_modEq_exponent {G : Type*} [Group G] (g : G)
    {a b : ℕ} (hab : a ≡ b [MOD Monoid.exponent G]) : g ^ a = g ^ b := by
  have hdvd : orderOf g ∣ Monoid.exponent G :=
    orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one g)
  rw [← pow_mod_orderOf g a, ← pow_mod_orderOf g b, hab.of_dvd hdvd]

private lemma isOfFinOrder_coe_normalizedUnit {G : Type*} [Group G]
    {u : MonoidAlgebra.normalizedUnits ℤ G} (hu : IsOfFinOrder u) :
    IsOfFinOrder ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) := by
  obtain ⟨d, hd, hud⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd, ?_⟩
  have hval := congrArg (fun x : MonoidAlgebra.normalizedUnits ℤ G ↦
    ((x : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G)) hud
  simpa using hval

private lemma pow_eq_self_of_modEq_one {M : Type*} [Monoid M] (x : M) {a : ℕ}
    (ha : a ≡ 1 [MOD orderOf x]) : x ^ a = x := by
  rw [← pow_mod_orderOf x a, ha, pow_mod_orderOf x 1, pow_one]

private lemma eq_of_modEq_of_abs_sub_lt {p : ℕ} {a b : ℤ}
    (hmod : Int.ModEq p a b) (hlt : |a - b| < (p : ℤ)) : a = b := by
  have hdvd_int : (p : ℤ) ∣ a - b := Int.modEq_iff_dvd.mp hmod.symm
  have hdvd_nat : p ∣ (a - b).natAbs := Int.ofNat_dvd_left.mp hdvd_int
  have hlt_nat : (a - b).natAbs < p := by
    have hcast : ((a - b).natAbs : ℤ) < (p : ℤ) := by
      rwa [Int.natCast_natAbs]
    exact Nat.cast_lt.mp hcast
  have hzero : (a - b).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_nat hlt_nat
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hzero)

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  have h32 : ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 := by norm_num
  rw [h32, Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma abs_le_sqrt_of_sq_le_rat {x : ℚ} {N : ℕ} (h : x ^ 2 ≤ (N : ℚ)) :
    |(x : ℝ)| ≤ Real.sqrt N := by
  have hreal : (x : ℝ) ^ 2 ≤ (Real.sqrt N) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg N)]
    exact_mod_cast h
  exact abs_le.mpr (abs_le_of_sq_le_sq' hreal (Real.sqrt_nonneg N))

private lemma abs_int_le_sqrt_of_sq_le {x : ℤ} {N : ℕ} (h : x ^ 2 ≤ (N : ℤ)) :
    |(x : ℝ)| ≤ Real.sqrt N := by
  have hreal : (x : ℝ) ^ 2 ≤ (Real.sqrt N) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg N)]
    exact_mod_cast h
  exact abs_le.mpr (abs_le_of_sq_le_sq' hreal (Real.sqrt_nonneg N))

private lemma abs_moebius_double_sum_le {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (f : ℕ → ℕ → ℤ)
    (hf : ∀ t ∈ n.divisors, ∀ r ∈ t.divisors, |(f t r : ℝ)| ≤ B) :
    |((∑ t ∈ n.divisors, ∑ r ∈ t.divisors, ArithmeticFunction.moebius r * f t r : ℤ) : ℝ)| ≤
      4 * (n : ℝ) * B := by
  push_cast
  calc |∑ t ∈ n.divisors, ∑ r ∈ t.divisors, (ArithmeticFunction.moebius r : ℝ) * (f t r : ℝ)|
    _ ≤ ∑ t ∈ n.divisors, ∑ r ∈ t.divisors,
          |(ArithmeticFunction.moebius r : ℝ) * (f t r : ℝ)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ t ∈ n.divisors, ∑ r ∈ t.divisors,
          |(ArithmeticFunction.moebius r : ℝ)| * |(f t r : ℝ)| :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ t ∈ n.divisors, ∑ r ∈ t.divisors, |(ArithmeticFunction.moebius r : ℝ)| * B :=
      Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun r hr ↦
        mul_le_mul_of_nonneg_left (hf t ht r hr) (abs_nonneg _)
    _ = (∑ t ∈ n.divisors, ∑ r ∈ t.divisors, |(ArithmeticFunction.moebius r : ℝ)|) * B := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ (4 * (n : ℝ)) * B := by
      refine mul_le_mul_of_nonneg_right ?_ hB
      have hmoeb := sum_divisors_sum_divisors_abs_moebius_le n
      have hcast : ((∑ t ∈ n.divisors, ∑ r ∈ t.divisors, |ArithmeticFunction.moebius r| : ℤ) :
          ℝ) ≤ 4 * (n : ℝ) := by
        exact_mod_cast hmoeb
      simpa [Int.cast_abs] using hcast

end Helpers

/-! ### 2. Equations `(7)`–`(9)` and Proof of Theorem 1 -/

section Theorem1

/-- **Equation `(7)` (``)**: specialization of `theorem2` at `q' = n`, `m = p`, and
`q = n * p` for a prime `p` not dividing `n > 0`. -/
theorem equation7 {G : Type*} [Group G] (u : MonoidAlgebra ℤ G)
    {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hndvd : ¬ p ∣ n) (s : G) :
    Int.ModEq p (MonoidAlgebra.partialAugmentation s (u ^ (n * p)))
      (∑ t ∈ n.divisors, ∑ r ∈ t.divisors,
        ArithmeticFunction.moebius r *
          conjClassSumWhere (hasRootPowConj s (n * p * r / t) p) (u ^ n)) :=
  theorem2 u hp (Nat.mul_pos hn hp.pos) rfl (ordProj_mul_prime hp hn hndvd) hndvd s

/-- **Equation `(8)` (``)**: for a finite group `G`, a torsion normalized unit
`u : MonoidAlgebra.normalizedUnits ℤ G`, integers `k, n` with `0 < n`, and a prime `p` with
`¬ p ∣ n` and `p ≡ k [MOD Monoid.exponent G]`, combining `equation7` with
`g ^ Monoid.exponent G = 1` on `G` and Cohn–Livingstone's exponent theorem on `V(ℤG)` replaces `p`
by `k` in all exponents modulo `p`. -/
theorem equation8 {G : Type*} [Group G] [Finite G]
    (u : MonoidAlgebra.normalizedUnits ℤ G) (hu : IsOfFinOrder u)
    {k n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hndvd : ¬ p ∣ n)
    (hp_mod : p ≡ k [MOD Monoid.exponent G]) (s : G) :
    Int.ModEq p
      (MonoidAlgebra.partialAugmentation s
        (((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) ^ (n * k)))
      (∑ t ∈ n.divisors, ∑ r ∈ t.divisors,
        ArithmeticFunction.moebius r *
          conjClassSumWhere (hasRootPowConj s (n * k * r / t) k)
            (((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) ^ n)) := by
  let u_alg : MonoidAlgebra ℤ G := ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G)
  have heq7 := equation7 u_alg hn hp hndvd s
  have hu_pow : u_alg ^ (n * p) = u_alg ^ (n * k) := by
    have hunit : u ^ (n * p) = u ^ (n * k) :=
      MonoidAlgebra.normalizedUnit_pow_eq_of_modEq_exponent hu (hp_mod.mul_left n)
    have hval := congrArg (fun x : MonoidAlgebra.normalizedUnits ℤ G ↦
      ((x : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G)) hunit
    simpa [u_alg] using hval
  have hrhs_eq :
      (∑ t ∈ n.divisors, ∑ r ∈ t.divisors,
        ArithmeticFunction.moebius r *
          conjClassSumWhere (hasRootPowConj s (n * p * r / t) p) (u_alg ^ n)) =
      ∑ t ∈ n.divisors, ∑ r ∈ t.divisors,
        ArithmeticFunction.moebius r *
          conjClassSumWhere (hasRootPowConj s (n * k * r / t) k) (u_alg ^ n) := by
    refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun r _ ↦ congrArg _ ?_
    obtain ⟨d, hd⟩ := Nat.dvd_of_mem_divisors ht
    have ht_pos : 0 < t := Nat.pos_of_mem_divisors ht
    have hdiv_p : n * p * r / t = d * r * p := by
      rw [hd, show t * d * p * r = t * (d * r * p) by ring, Nat.mul_div_cancel_left _ ht_pos]
    have hdiv_k : n * k * r / t = d * r * k := by
      rw [hd, show t * d * k * r = t * (d * r * k) by ring, Nat.mul_div_cancel_left _ ht_pos]
    refine conjClassSumWhere_congr (fun x ↦ ?_) (u_alg ^ n)
    simp only [hasRootPowConj_def, hdiv_p, hdiv_k,
      group_pow_eq_of_modEq_exponent x hp_mod]
    refine and_congr_right fun _ ↦ exists_congr fun y ↦ ?_
    rw [group_pow_eq_of_modEq_exponent y (hp_mod.mul_left (d * r))]
  rwa [hu_pow, hrhs_eq] at heq7

/-- **Formula `(9)` (``)**: for any finite group `G`, torsion normalized unit
`u : MonoidAlgebra.normalizedUnits ℤ G`, `k, n : ℕ` with `0 < n` and `k` coprime to
`Monoid.exponent G` (generalizing the paper's positive-integer assumption on `k` to all `k : ℕ`),
and `s : G`:
`ν_s(u ^ (n * k)) = ∑_{t ∣ n} ∑_{r ∣ t} μ(r) * (∑_{x^G, ∃ y : y^((k*n*r)/t) = x^k ~ s} ν_x(u ^ n))`.
-/
theorem formula9 {G : Type*} [Group G] [Finite G]
    (u : MonoidAlgebra.normalizedUnits ℤ G) (hu : IsOfFinOrder u)
    {k n : ℕ} (hn : 0 < n) (hcop : Nat.Coprime k (Monoid.exponent G)) (s : G) :
    MonoidAlgebra.partialAugmentation s
        (((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) ^ (n * k)) =
      ∑ t ∈ n.divisors, ∑ r ∈ t.divisors,
        ArithmeticFunction.moebius r *
          conjClassSumWhere (hasRootPowConj s (k * n * r / t) k)
            (((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) ^ n) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  let u_alg : MonoidAlgebra ℤ G := ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G)
  have hu_fin : IsOfFinOrder u_alg := isOfFinOrder_coe_normalizedUnit hu
  have hG_pos : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have hG_ge_one : (1 : ℝ) ≤ Nat.card G := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.card_pos (α := G)))
  -- Hales–Luthar–Passi bound on LHS and on each conjugacy-class inner sum on RHS.
  have hlhs_bound : |((MonoidAlgebra.partialAugmentation s (u_alg ^ (n * k)) : ℤ) : ℝ)| ≤
      (Nat.card G : ℝ) ^ ((3 : ℝ) / 2) := by
    have h1 := abs_int_le_sqrt_of_sq_le
      (MonoidAlgebra.sq_partialAugmentation_int_le_card_of_isOfFinOrder
        (hu_fin.pow (n := n * k)) s)
    rw [rpow_three_halves_eq_mul_sqrt hG_pos]
    calc |((MonoidAlgebra.partialAugmentation s (u_alg ^ (n * k)) : ℤ) : ℝ)|
      _ ≤ 1 * Real.sqrt (Nat.card G) := by linarith
      _ ≤ (Nat.card G : ℝ) * Real.sqrt (Nat.card G) :=
        mul_le_mul_of_nonneg_right hG_ge_one (Real.sqrt_nonneg _)
  have hinner_bound : ∀ P : G → Prop,
      |((conjClassSumWhere P (u_alg ^ n) : ℤ) : ℝ)| ≤ (Nat.card G : ℝ) ^ ((3 : ℝ) / 2) := by
    intro P
    rw [conjClassSumWhere_eq_sum_fintype P (u_alg ^ n), rpow_three_halves_eq_mul_sqrt hG_pos]
    let filt := (Finset.univ : Finset (ConjClasses G)).filter
      fun C ↦ ∃ x : G, ConjClasses.mk x = C ∧ P x
    have hcard_le : filt.card ≤ Nat.card G := by
      calc filt.card
        _ ≤ Fintype.card (ConjClasses G) := Finset.card_le_univ filt
        _ ≤ Fintype.card G := Fintype.card_le_of_surjective ConjClasses.mk ConjClasses.mk_surjective
        _ = Nat.card G := Nat.card_eq_fintype_card.symm
    push_cast
    calc |∑ C ∈ filt, ((classTraceLinearMap ℤ G (u_alg ^ n) C : ℤ) : ℝ)|
      _ ≤ ∑ C ∈ filt, |((classTraceLinearMap ℤ G (u_alg ^ n) C : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ filt, Real.sqrt (Nat.card G) := by
        refine Finset.sum_le_sum fun C _ ↦ ?_
        obtain ⟨x, rfl⟩ := ConjClasses.exists_rep C
        rw [← MonoidAlgebra.partialAugmentation_def]
        exact abs_int_le_sqrt_of_sq_le
          (MonoidAlgebra.sq_partialAugmentation_int_le_card_of_isOfFinOrder
            (hu_fin.pow (n := n)) x)
      _ = (filt.card : ℝ) * Real.sqrt (Nat.card G) := by simp
      _ ≤ (Nat.card G : ℝ) * Real.sqrt (Nat.card G) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Real.sqrt_nonneg _)
  let rhs : ℤ := ∑ t ∈ n.divisors, ∑ r ∈ t.divisors,
    ArithmeticFunction.moebius r *
      conjClassSumWhere (hasRootPowConj s (n * k * r / t) k) (u_alg ^ n)
  have hrhs_bound : |(rhs : ℝ)| ≤ 4 * (n : ℝ) * (Nat.card G : ℝ) ^ ((3 : ℝ) / 2) :=
    abs_moebius_double_sum_le (Real.rpow_nonneg hG_pos.le _)
      (fun t r ↦ conjClassSumWhere (hasRootPowConj s (n * k * r / t) k) (u_alg ^ n))
      (fun t _ r _ ↦ hinner_bound _)
  -- Choose a prime `p ≡ k (mod exp(G))` exceeding both `n` and `(4n + 1) |G|^(3/2)`.
  let boundR : ℝ := (4 * (n : ℝ) + 1) * (Nat.card G : ℝ) ^ ((3 : ℝ) / 2)
  let N : ℕ := max n ⌈boundR⌉₊
  obtain ⟨p, hp_gt_N, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq N (exponent_ne_zero_of_finite G) hcop
  have hp_gt_n : n < p := lt_of_le_of_lt (le_max_left _ _) hp_gt_N
  have hndvd : ¬ p ∣ n := Nat.not_dvd_of_pos_of_lt hn hp_gt_n
  have heq8 := equation8 u hu hn hp_prime hndvd hp_mod s
  have hdiff_lt : |MonoidAlgebra.partialAugmentation s (u_alg ^ (n * k)) - rhs| < (p : ℤ) := by
    have hceil_lt : boundR < (p : ℝ) := by
      have hlt_ceil : ⌈boundR⌉₊ < p := lt_of_le_of_lt (le_max_right _ _) hp_gt_N
      exact (Nat.le_ceil boundR).trans_lt (by exact_mod_cast hlt_ceil)
    have hdiff_real :
        |((MonoidAlgebra.partialAugmentation s (u_alg ^ (n * k)) - rhs : ℤ) : ℝ)| < (p : ℝ) := by
      rw [Int.cast_sub]
      calc |((MonoidAlgebra.partialAugmentation s (u_alg ^ (n * k)) : ℤ) : ℝ) - (rhs : ℝ)|
        _ ≤ |((MonoidAlgebra.partialAugmentation s (u_alg ^ (n * k)) : ℤ) : ℝ)| + |(rhs : ℝ)| :=
          abs_sub _ _
        _ ≤ (Nat.card G : ℝ) ^ ((3 : ℝ) / 2) +
              4 * (n : ℝ) * (Nat.card G : ℝ) ^ ((3 : ℝ) / 2) :=
          add_le_add hlhs_bound hrhs_bound
        _ = boundR := by ring
        _ < (p : ℝ) := hceil_lt
    exact_mod_cast hdiff_real
  have heq_nk : MonoidAlgebra.partialAugmentation s (u_alg ^ (n * k)) = rhs :=
    eq_of_modEq_of_abs_sub_lt heq8 hdiff_lt
  rw [heq_nk]
  dsimp only [rhs]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_comm n k]

/-- **Theorem 1 (``, Equation `(1)`)**: let `G` be a finite group and let
`u : MonoidAlgebra.normalizedUnits ℤ G` be a torsion normalized unit (`IsOfFinOrder u`). If
`k, n : ℕ` satisfy `0 < n`, `k` is coprime to `Monoid.exponent G`, and both `n` and `k` are
congruent to `1` modulo `orderOf u` (generalizing the paper's `0 < k` assumption to all `k : ℕ`;
for `u ≠ 1`, `k ≡ 1 [MOD orderOf u]` implies `0 < k`), then for every `s : G`:
`ν_s(u) = ∑_{t ∣ n} ∑_{r ∣ t} μ(r) * (∑_{x^G, ∃ y : y^((k*n*r)/t) = x^k ~ s} ν_x(u))`. -/
theorem theorem1 {G : Type*} [Group G] [Finite G]
    (u : MonoidAlgebra.normalizedUnits ℤ G) (hu : IsOfFinOrder u)
    {k n : ℕ} (hn : 0 < n) (hcop : Nat.Coprime k (Monoid.exponent G))
    (hn_mod : n ≡ 1 [MOD orderOf u]) (hk_mod : k ≡ 1 [MOD orderOf u]) (s : G) :
    MonoidAlgebra.partialAugmentation s
        ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) =
      ∑ t ∈ n.divisors, ∑ r ∈ t.divisors,
        ArithmeticFunction.moebius r *
          conjClassSumWhere (hasRootPowConj s (k * n * r / t) k)
            ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) := by
  have hun : (((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) ^ n) =
      ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) := by
    have h1 : u ^ n = u := pow_eq_self_of_modEq_one u hn_mod
    have hval := congrArg (fun x : MonoidAlgebra.normalizedUnits ℤ G ↦
      ((x : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G)) h1
    simpa using hval
  have hunk : (((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) ^ (n * k)) =
      ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) := by
    have hnk_mod : n * k ≡ 1 [MOD orderOf u] := by simpa using hn_mod.mul hk_mod
    have h1 : u ^ (n * k) = u := pow_eq_self_of_modEq_one u hnk_mod
    have hval := congrArg (fun x : MonoidAlgebra.normalizedUnits ℤ G ↦
      ((x : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G)) h1
    simpa using hval
  have hf9 := formula9 u hu hn hcop s
  rwa [hunk, hun] at hf9

end Theorem1

/-! ### 3. Proof of Corollary 1 -/

section Corollary1

private lemma mapRingHom_intCast_rat_injective (G : Type*) [Group G] :
    Function.Injective (MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ)) := by
  intro x y hxy
  ext g
  have hg := congrArg (fun z : MonoidAlgebra ℚ G ↦ z.coeff g) hxy
  have hcoeff : ∀ w : MonoidAlgebra ℤ G,
      (MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ) w).coeff g = (w.coeff g : ℚ) := by
    intro w
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single h r =>
      classical
      simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [hcoeff x, hcoeff y] at hg
  exact Int.cast_injective hg

/-- If `e : MonoidAlgebra ℚ G` is an idempotent and `u : MonoidAlgebra ℤ G` satisfies
`mapRingHom G (Int.castRingHom ℚ) u = β • e` for `β : ℤ`, then `u ^ r = β ^ (r - 1) • u` in
`MonoidAlgebra ℤ G` for every positive integer `r > 0`. -/
theorem pow_eq_smul_of_map_eq_smul_idempotent {G : Type*} [Group G]
    {e : MonoidAlgebra ℚ G} (he : IsIdempotentElem e)
    {β : ℤ} {u : MonoidAlgebra ℤ G}
    (hu : MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ) u = β • e)
    {r : ℕ} (hr : 0 < r) :
    u ^ r = (β ^ (r - 1)) • u := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hr)
  rw [hd, add_comm 1 d]
  apply mapRingHom_intCast_rat_injective G
  have he_pow : ∀ k : ℕ, e ^ (k + 1) = e := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, he.eq]
  have hsmul_map : ∀ (m : ℤ) (w : MonoidAlgebra ℤ G),
      MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ) (m • w) =
        m • MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ) w :=
    fun m w ↦ map_zsmul (MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ)) m w
  rw [map_pow, hu, smul_pow, he_pow d, Nat.add_sub_cancel, hsmul_map, hu, smul_smul, ← pow_succ]

/-- **Corollary 1, modular congruence (``, Equation `(3)` modulo `p`)**: for any
(possibly infinite) group `G`, idempotent `e : MonoidAlgebra ℚ G`, integer `β : ℤ`, element
`u : MonoidAlgebra ℤ G` with `mapRingHom G (Int.castRingHom ℚ) u = β • e`, prime `p` not dividing
`β`, positive integer `q = q' * m` with `m = ordProj[p] q` and `¬ p ∣ q'`, and `s : G`:
`ν_s(u) ≡ ∑_{t ∣ q'} ∑_{r ∣ t} μ(r) * (∑_{x^G, ∃ y : y^(qr/t) = x^m ~ s} ν_x(u)) (mod p)`. -/
theorem corollary1_modEq {G : Type*} [Group G]
    {e : MonoidAlgebra ℚ G} (he : IsIdempotentElem e)
    {β : ℤ} {u : MonoidAlgebra ℤ G}
    (hu : MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ) u = β • e)
    {p q q' m : ℕ} (hp : p.Prime) (hq : 0 < q) (hqm : q = q' * m)
    (hm : m = ordProj[p] q) (hq' : ¬ p ∣ q') (hβ : ¬ (p : ℤ) ∣ β) (s : G) :
    Int.ModEq p (MonoidAlgebra.partialAugmentation s u)
      (∑ t ∈ q'.divisors, ∑ r ∈ t.divisors,
        ArithmeticFunction.moebius r *
          conjClassSumWhere (hasRootPowConj s (q * r / t) m) u) := by
  have : Fact p.Prime := ⟨hp⟩
  have hq'_pos : 0 < q' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hqm; omega
  have hu_q : u ^ q = (β ^ (q - 1)) • u :=
    pow_eq_smul_of_map_eq_smul_idempotent he hu hq
  have hu_q' : u ^ q' = (β ^ (q' - 1)) • u :=
    pow_eq_smul_of_map_eq_smul_idempotent he hu hq'_pos
  have hthm2 := theorem2 u hp hq hqm hm hq' s
  rw [hu_q, MonoidAlgebra.partialAugmentation_smul, smul_eq_mul, hu_q'] at hthm2
  have hrhs_smul :
      (∑ t ∈ q'.divisors, ∑ r ∈ t.divisors,
        ArithmeticFunction.moebius r *
          conjClassSumWhere (hasRootPowConj s (q * r / t) m) ((β ^ (q' - 1)) • u)) =
      β ^ (q' - 1) *
        ∑ t ∈ q'.divisors, ∑ r ∈ t.divisors,
          ArithmeticFunction.moebius r *
            conjClassSumWhere (hasRootPowConj s (q * r / t) m) u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [conjClassSumWhere_smul]
    ring
  rw [hrhs_smul, ← ZMod.intCast_eq_intCast_iff] at hthm2
  rw [← ZMod.intCast_eq_intCast_iff]
  let b : ZMod p := (β : ZMod p)
  have hb_ne : b ≠ 0 := by
    dsimp only [b]
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hbm : b ^ m = b := by
    rw [hm]
    exact pow_prime_pow_eq_self_zmod b (q.factorization p)
  have hbq_eq : b ^ (q - 1) = b ^ (q' - 1) := by
    apply mul_right_cancel₀ hb_ne
    have h1 : b ^ (q - 1) * b = b ^ q := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hq)]
    have h2 : b ^ (q' - 1) * b = b ^ q' := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hq'_pos)]
    rw [h1, h2, hqm, mul_comm q' m, pow_mul, hbm]
  rw [Int.cast_mul, Int.cast_pow, Int.cast_mul, Int.cast_pow] at hthm2
  change b ^ (q - 1) * ((MonoidAlgebra.partialAugmentation s u : ℤ) : ZMod p) =
    b ^ (q' - 1) * _ at hthm2
  rw [hbq_eq] at hthm2
  exact mul_left_cancel₀ (pow_ne_zero (q' - 1) hb_ne) hthm2

/-- **Corollary 1, exact equality over finite groups (``, Equation `(3)`)**: under the
hypotheses of `corollary1_modEq`, if `G` is finite and
`4 * (q' : ℝ) * |(β : ℝ)| * (Nat.card G : ℝ) ^ ((3 : ℝ) / 2) < (p : ℝ)`, then congruence `(3)` holds
with exact equality in `ℤ`. -/
theorem corollary1_eq {G : Type*} [Group G] [Finite G]
    {e : MonoidAlgebra ℚ G} (he : IsIdempotentElem e)
    {β : ℤ} {u : MonoidAlgebra ℤ G}
    (hu : MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ) u = β • e)
    {p q q' m : ℕ} (hp : p.Prime) (hq : 0 < q) (hqm : q = q' * m)
    (hm : m = ordProj[p] q) (hq' : ¬ p ∣ q') (hβ : ¬ (p : ℤ) ∣ β)
    (hp_gt : 4 * (q' : ℝ) * |(β : ℝ)| * (Nat.card G : ℝ) ^ ((3 : ℝ) / 2) < (p : ℝ)) (s : G) :
    MonoidAlgebra.partialAugmentation s u =
      ∑ t ∈ q'.divisors, ∑ r ∈ t.divisors,
        ArithmeticFunction.moebius r *
          conjClassSumWhere (hasRootPowConj s (q * r / t) m) u := by
  classical
  have hq'_pos : 0 < q' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hqm; omega
  have hG_pos_nat : 0 < Nat.card G := Nat.card_pos
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hG_pos_nat) with hcard1 | hcard_gt1
  · -- Trivial group `|G| = 1`: double-divisor Möbius sum collapses identically to `ν_s(u)`.
    have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hcard1.symm.le
    rw [sum_divisors_moebius_conjClassSumWhere_eq u hq'_pos hqm s]
    refine (conjClassSumWhere_eq_partialAugmentation s u).symm.trans ?_
    exact conjClassSumWhere_congr (fun x ↦ by rw [Subsingleton.elim (x ^ m) x]) u
  · -- Non-trivial finite group `|G| ≥ 2`: combine Cauchy–Schwarz/Weiss bounds with `4q'`.
    let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
    have hG_ge_two : (2 : ℝ) ≤ Nat.card G := by
      exact_mod_cast (Nat.succ_le_of_lt hcard_gt1)
    have hG_pos : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr hG_pos_nat
    have hq'_ge_one : (1 : ℝ) ≤ q' := by
      exact_mod_cast (Nat.succ_le_of_lt hq'_pos)
    have hlhs_bound : |((MonoidAlgebra.partialAugmentation s u : ℤ) : ℝ)| ≤
        |(β : ℝ)| * Real.sqrt (Nat.card G) := by
      have hrat : ((MonoidAlgebra.partialAugmentation s u : ℤ) : ℚ) =
          (β : ℚ) * MonoidAlgebra.partialAugmentation s e := by
        have hm1 := (MonoidAlgebra.partialAugmentation_mapRingHom (Int.castRingHom ℚ) s u).symm
        rw [eq_intCast] at hm1
        rw [hm1, hu, ← Int.cast_smul_eq_zsmul ℚ β e, MonoidAlgebra.partialAugmentation_smul,
          smul_eq_mul]
      have hcast_r : ((MonoidAlgebra.partialAugmentation s u : ℤ) : ℝ) =
          (β : ℝ) * ((MonoidAlgebra.partialAugmentation s e : ℚ) : ℝ) := by
        exact_mod_cast hrat
      rw [hcast_r, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_le_sqrt_of_sq_le_rat
          (MonoidAlgebra.sq_partialAugmentation_rat_le_card_of_isIdempotentElem he s))
        (abs_nonneg _)
    have hinner_bound : ∀ P : G → Prop,
        |((conjClassSumWhere P u : ℤ) : ℝ)| ≤ |(β : ℝ)| * Real.sqrt (Nat.card G) := by
      intro P
      let filt := (Finset.univ : Finset (ConjClasses G)).filter
        fun C ↦ ∃ x : G, ConjClasses.mk x = C ∧ P x
      have hrat : ((conjClassSumWhere P u : ℤ) : ℚ) =
          (β : ℚ) * ∑ C ∈ filt, classTraceLinearMap ℚ G e C := by
        rw [conjClassSumWhere_eq_sum_fintype P u, Int.cast_sum]
        have hstep : ∀ C ∈ filt, ((classTraceLinearMap ℤ G u C : ℤ) : ℚ) =
            (β : ℚ) * classTraceLinearMap ℚ G e C := by
          intro C _
          have hm1 :=
            (MonoidAlgebra.classTraceLinearMap_mapRingHom_apply (Int.castRingHom ℚ) u C).symm
          rw [eq_intCast] at hm1
          rw [hm1, hu, ← Int.cast_smul_eq_zsmul ℚ β e, map_smul, Finsupp.smul_apply, smul_eq_mul]
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
      have hcast_r : ((conjClassSumWhere P u : ℤ) : ℝ) =
          (β : ℝ) * ((∑ C ∈ filt, classTraceLinearMap ℚ G e C : ℚ) : ℝ) := by
        exact_mod_cast hrat
      rw [hcast_r, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_le_sqrt_of_sq_le_rat
          (MonoidAlgebra.sq_sum_classTrace_rat_le_card_of_isIdempotentElem he filt))
        (abs_nonneg _)
    let rhs : ℤ := ∑ t ∈ q'.divisors, ∑ r ∈ t.divisors,
      ArithmeticFunction.moebius r *
        conjClassSumWhere (hasRootPowConj s (q * r / t) m) u
    have hrhs_bound : |(rhs : ℝ)| ≤
        4 * (q' : ℝ) * (|(β : ℝ)| * Real.sqrt (Nat.card G)) :=
      abs_moebius_double_sum_le (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        (fun t r ↦ conjClassSumWhere (hasRootPowConj s (q * r / t) m) u)
        (fun t _ r _ ↦ hinner_bound _)
    have hmod := corollary1_modEq he hu hp hq hqm hm hq' hβ s
    refine eq_of_modEq_of_abs_sub_lt hmod ?_
    have hdiff_real :
        |((MonoidAlgebra.partialAugmentation s u - rhs : ℤ) : ℝ)| < (p : ℝ) := by
      rw [Int.cast_sub]
      have hcoef_le : 4 * (q' : ℝ) + 1 ≤ 4 * (q' : ℝ) * (Nat.card G : ℝ) := by
        nlinarith
      calc |((MonoidAlgebra.partialAugmentation s u : ℤ) : ℝ) - (rhs : ℝ)|
        _ ≤ |((MonoidAlgebra.partialAugmentation s u : ℤ) : ℝ)| + |(rhs : ℝ)| := abs_sub _ _
        _ ≤ |(β : ℝ)| * Real.sqrt (Nat.card G) +
              4 * (q' : ℝ) * (|(β : ℝ)| * Real.sqrt (Nat.card G)) :=
          add_le_add hlhs_bound hrhs_bound
        _ = (4 * (q' : ℝ) + 1) * (|(β : ℝ)| * Real.sqrt (Nat.card G)) := by ring
        _ ≤ (4 * (q' : ℝ) * (Nat.card G : ℝ)) * (|(β : ℝ)| * Real.sqrt (Nat.card G)) :=
          mul_le_mul_of_nonneg_right hcoef_le
            (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        _ = 4 * (q' : ℝ) * |(β : ℝ)| * ((Nat.card G : ℝ) * Real.sqrt (Nat.card G)) := by ring
        _ = 4 * (q' : ℝ) * |(β : ℝ)| * (Nat.card G : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [rpow_three_halves_eq_mul_sqrt hG_pos]
        _ < (p : ℝ) := hp_gt
    exact_mod_cast hdiff_real

end Corollary1

/-! ### 4. Intended-Domain Non-Abelian `S₃` Witnesses -/

section Witnesses

/-- Intended-domain witness for `theorem1` and `formula9` on the non-abelian symmetric group
`Equiv.Perm (Fin 3)` (`S₃`): `MonoidAlgebra.permFinThreeCycleNormalizedUnit` is a nontrivial
torsion unit of order `3` in `V(ℤ[S₃])` with `Monoid.exponent S₃ = 6`, and `k = 7`, `n = 4`
simultaneously satisfy all hypotheses of `theorem1`. -/
theorem permFinThreeTorsion_theorem1_witness (s : Equiv.Perm (Fin 3)) :
    let u := MonoidAlgebra.permFinThreeCycleNormalizedUnit
    IsOfFinOrder u ∧
      orderOf u = 3 ∧
      Nat.Coprime 7 (Monoid.exponent (Equiv.Perm (Fin 3))) ∧
      (4 : ℕ) ≡ 1 [MOD orderOf u] ∧
      (7 : ℕ) ≡ 1 [MOD orderOf u] ∧
      MonoidAlgebra.partialAugmentation s
          ((u : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ) :
            MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) =
        ∑ t ∈ (4 : ℕ).divisors, ∑ r ∈ t.divisors,
          ArithmeticFunction.moebius r *
            conjClassSumWhere (hasRootPowConj s (7 * 4 * r / t) 7)
              ((u : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ) :
                MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) := by
  dsimp only
  have hord : orderOf MonoidAlgebra.permFinThreeCycleNormalizedUnit = 3 :=
    MonoidAlgebra.orderOf_permFinThreeCycleNormalizedUnit.1
  have hfin : IsOfFinOrder MonoidAlgebra.permFinThreeCycleNormalizedUnit :=
    orderOf_pos_iff.mp (by omega)
  have hcop : Nat.Coprime 7 (Monoid.exponent (Equiv.Perm (Fin 3))) := by
    rw [MonoidAlgebra.exponent_permFinThree]
    decide
  have hn_mod : (4 : ℕ) ≡ 1 [MOD orderOf MonoidAlgebra.permFinThreeCycleNormalizedUnit] := by
    rw [hord]
    decide
  have hk_mod : (7 : ℕ) ≡ 1 [MOD orderOf MonoidAlgebra.permFinThreeCycleNormalizedUnit] := by
    rw [hord]
    decide
  exact ⟨hfin, hord, hcop, hn_mod, hk_mod,
    theorem1 MonoidAlgebra.permFinThreeCycleNormalizedUnit hfin
      (by decide : 0 < 4) hcop hn_mod hk_mod s⟩

/-- Integer multiple `1 + (0 1) = 2 • permFinThreeSwapIdempotent` in
`MonoidAlgebra ℤ (Equiv.Perm (Fin 3))` of the non-central rational idempotent
`(1 / 2) • (1 + (0 1)) ∈ ℚ[S₃]`. -/
noncomputable def permFinThreeSwapInt : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) :=
  1 + single (Equiv.swap (0 : Fin 3) 1) 1

/-- Explicit definition of `permFinThreeSwapInt`. -/
theorem permFinThreeSwapInt_def :
    permFinThreeSwapInt = 1 + single (Equiv.swap (0 : Fin 3) 1) (1 : ℤ) := by
  rfl

/-- Intended-domain witness for `corollary1_modEq` and `corollary1_eq` on non-abelian
`Equiv.Perm (Fin 3)`: `e = MonoidAlgebra.permFinThreeSwapIdempotent` is a nontrivial non-central
idempotent (`e ≠ 0`, `e ≠ 1`) in `ℚ[S₃]`, `u = permFinThreeSwapInt = 2 • e ∈ ℤ[S₃]`, and at
`p = 241`, `q' = 2`, `m = 241`, `q = 482` all hypotheses of both parts of Corollary 1 hold
simultaneously. -/
theorem permFinThreeSwap_corollary1_witness (s : Equiv.Perm (Fin 3)) :
    let e := MonoidAlgebra.permFinThreeSwapIdempotent
    IsIdempotentElem e ∧
      e ≠ 0 ∧
      e ≠ 1 ∧
      MonoidAlgebra.mapRingHom (Equiv.Perm (Fin 3)) (Int.castRingHom ℚ)
          permFinThreeSwapInt = (2 : ℤ) • e ∧
      4 * (2 : ℝ) * |((2 : ℤ) : ℝ)| *
          (Nat.card (Equiv.Perm (Fin 3)) : ℝ) ^ ((3 : ℝ) / 2) < (241 : ℝ) ∧
      MonoidAlgebra.partialAugmentation s permFinThreeSwapInt =
        ∑ t ∈ (2 : ℕ).divisors, ∑ r ∈ t.divisors,
          ArithmeticFunction.moebius r *
            conjClassSumWhere (hasRootPowConj s (482 * r / t) 241) permFinThreeSwapInt := by
  dsimp only
  obtain ⟨he, hpa1, _⟩ := MonoidAlgebra.isIdempotentElem_permFinThreeSwapIdempotent
  have he_ne0 : MonoidAlgebra.permFinThreeSwapIdempotent ≠ 0 := by
    intro h0
    rw [h0, MonoidAlgebra.partialAugmentation_zero] at hpa1
    norm_num at hpa1
  have he_ne1 : MonoidAlgebra.permFinThreeSwapIdempotent ≠ 1 := by
    intro h1
    rw [h1, MonoidAlgebra.partialAugmentation_one] at hpa1
    have hc1 : (1 : MonoidAlgebra ℚ (Equiv.Perm (Fin 3))).coeff 1 = 1 := by
      simp [one_def]
    rw [hc1] at hpa1
    norm_num at hpa1
  have hu : MonoidAlgebra.mapRingHom (Equiv.Perm (Fin 3)) (Int.castRingHom ℚ)
      permFinThreeSwapInt = (2 : ℤ) • MonoidAlgebra.permFinThreeSwapIdempotent := by
    rw [permFinThreeSwapInt_def, MonoidAlgebra.permFinThreeSwapIdempotent_def, map_add, map_one,
      MonoidAlgebra.mapRingHom_single, eq_intCast, Int.cast_one,
      ← Int.cast_smul_eq_zsmul ℚ (2 : ℤ), smul_smul]
    norm_num
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hp_prime : Nat.Prime 241 := by norm_num
  have hord : (241 : ℕ) = ordProj[241] 482 :=
    ordProj_mul_prime hp_prime (by decide : 0 < 2) (by decide : ¬ 241 ∣ 2)
  have hp_gt : 4 * (2 : ℝ) * |((2 : ℤ) : ℝ)| *
      (Nat.card (Equiv.Perm (Fin 3)) : ℝ) ^ ((3 : ℝ) / 2) < (241 : ℝ) := by
    rw [hcard]
    push_cast
    rw [rpow_three_halves_eq_mul_sqrt (by norm_num : (0 : ℝ) < 6),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqrt : Real.sqrt 6 < (5 : ℝ) / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  refine ⟨he, he_ne0, he_ne1, hu, hp_gt, ?_⟩
  exact corollary1_eq he hu hp_prime (by decide : 0 < 482) (by rfl : 482 = 2 * 241)
    hord (by decide : ¬ 241 ∣ 2) (by decide : ¬ (241 : ℤ) ∣ 2) hp_gt s

end Witnesses

end Papers.arxiv_2108_06977
