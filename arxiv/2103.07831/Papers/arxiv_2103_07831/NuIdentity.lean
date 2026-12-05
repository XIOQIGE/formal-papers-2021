module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "On Taylor series of zeros with general base function", arXiv:2103.07831 (v1),
https://arxiv.org/abs/2103.07831. Original paper copyright (c) 2021 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.IntegerBinomial
public import Papers.arxiv_2103_07831.LogSurface
public import Papers.arxiv_2103_07831.Partitions

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.PowerSeries.Binomial
import Papers.arxiv_2103_07831.DerivationIdentity

/-!
# Falling-Factorial Partition Identity and Taylor Coefficient Formula $F(x, r, a)$

This module formalizes two key components from Sections 2 and 3 of Mario DeFranco,
"On Taylor series of zeros with general base function" (`arXiv:2103.07831v1`,
`main.tex`):

1. **The $\nu$-partition falling-factorial identity
   (`sum_fallingFactorial_choose_eq_mul_sum_setPartitionsNat`)**:
   For `1 ≤ k ≤ H.card` over any field `K` of characteristic zero (with specializations to
   `setPartitionsNat N k`, `setPartitionsFin N k`, `Fin N → K`, `ℂ`, multivariate polynomials
   `MvPolynomial σ K`, and cleared-denominator commutative rings),
   $$
   \frac{1}{(k - 1)!} \sum_{r=0}^{k-1} (-1)^{k-1-r} \binom{k-1}{r}
     \bigl((r + 1)\nu - 1 + \sum_{i \in H} x_i\bigr)_{|H|-1}
   = \nu^{k-1} \sum_{s \in S(H, k)} \prod_{i=1}^{k}
     \bigl(\nu - 1 + \sum_{m \in s_i} x_m\bigr)_{|s_i|-1}.
   $$
   The proof proceeds by applying the formal power series iterated-derivation subset identity
   (`sum_powerset_iterate_powerSeries_derivative_prod`) to binomial power series
   `(1 + T)^c = PowerSeries.binomialSeries K c`, followed by forward-difference annihilation of
   low-degree falling factorials and the `k`-fold `Finpartition` splitting identity
   (`nsmul_sum_finpartition_insert_eq`).

2. **The Taylor zero coefficient function $F(x, r, a)$
   (`taylorZeroCoeffF`, `taylorZeroCoeffFInt`)**:
   Defined via canonical integer-indexed binomial coefficients `Combinatorics.zChoose x k` and
   finite composition sums over `compSeqFinset r`, together with boundary formulas at
   `(r, a) = (0, 1)`, vanishing for `r + 1 < a` and `r = -1`, and equivalence to the infinite
   `CompSeq r` series (`HasSum` / `∑' μ : CompSeq r, ...`).

## Main declarations

- `Papers.arxiv_2103_07831.sum_fallingFactorial_choose_eq_mul_sum_orderedSetPartition`
- `Papers.arxiv_2103_07831.sum_fallingFactorial_choose_eq_mul_sum_setPartitionsNat`
- `Papers.arxiv_2103_07831.sum_fallingFactorial_choose_eq_mul_sum_setPartitionsFin`
- `Papers.arxiv_2103_07831.sum_fallingFactorial_choose_eq_mul_sum_setPartitionsFin_vec`
- `Papers.arxiv_2103_07831.sum_fallingFactorial_choose_eq_mul_sum_setPartitionsNat_mvPolynomial`
- `Papers.arxiv_2103_07831.sum_fallingFactorial_choose_eq_mul_sum_setPartitionsNat_commRing`
- `Papers.arxiv_2103_07831.sum_fallingFactorial_choose_eq_mul_sum_setPartitionsNat_complex`
- `Papers.arxiv_2103_07831.taylorZeroCoeffF`, `taylorZeroCoeffFInt`
- `Papers.arxiv_2103_07831.taylorZeroCoeffF_zero_one`, `taylorZeroCoeffF_of_lt`
- `Papers.arxiv_2103_07831.hasSum_taylorZeroCoeffF`, `taylorZeroCoeffF_eq_tsum`

## Source correspondence

- `main.tex` (`arXiv:2103.07831v1`):
  - Theorem `\ref{t nu}` (`\eqref{nu 1}`–`\eqref{nu 2}`, lines 370–379):
    `sum_fallingFactorial_choose_eq_mul_sum_orderedSetPartition`,
    `sum_fallingFactorial_choose_eq_mul_sum_setPartitionsNat`,
    `sum_fallingFactorial_choose_eq_mul_sum_setPartitionsFin`,
    `sum_fallingFactorial_choose_eq_mul_sum_setPartitionsFin_vec`,
    `sum_fallingFactorial_choose_eq_mul_sum_setPartitionsNat_mvPolynomial`,
    `sum_fallingFactorial_choose_eq_mul_sum_setPartitionsNat_commRing`, and
    `sum_fallingFactorial_choose_eq_mul_sum_setPartitionsNat_complex`.
  - Section 3, Definition of $F(x, r, a)$ (lines 410–421): `taylorZeroCoeffF` (using canonical
    `Combinatorics.zChoose`), `taylorZeroCoeffFInt`, `taylorZeroCoeffFInt_ofNat`,
    `taylorZeroCoeffFInt_neg_one`, `taylorZeroCoeffF_zero_one`, `taylorZeroCoeffF_of_lt`,
    `hasSum_taylorZeroCoeffF`, and `taylorZeroCoeffF_eq_tsum`.

## Formalization Notes

- In `main.tex` line 415 (and the intermediate display at line 468), the exponent of $c_1$ in the
  denominator of $F(x, r, a)$ is printed as $r + 1 + \sum_{i \ge 2} \mu_2$, whereas later lines
  in the same proof (lines 500 and 507) and Theorem `\ref{t F prod}` (lines 566, 568, and 572)
  consistently match the summation index to the composition variable (`\mu_i`, `\nu_i`, `\mu_i'`);
  `taylorZeroCoeffF` uses the consistent tail sum `r + 1 + compTailSum μ` (see
  `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2103_07831

open scoped Finset
open Combinatorics (zChoose zChoose_natCast_right zChoose_of_neg)

/-! ### 1. PowerSeries binomial-derivation identity -/

section BinomialPowerSeries

private lemma smeval_descPochhammer_int {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (descPochhammer ℤ n).smeval x = (descPochhammer R n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast]
    simp

private lemma constantCoeff_iterate_derivative_binomialSeries {K : Type*} [Field K] [CharZero K]
    (c : K) (n : ℕ) :
    PowerSeries.constantCoeff
        ((PowerSeries.derivative (R := K)^[n]) (PowerSeries.binomialSeries K c)) =
      (descPochhammer K n).eval c := by
  rw [PowerSeries.constantCoeff_iterate_derivative, PowerSeries.binomialSeries_coeff,
    smul_eq_mul, mul_one, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    smeval_descPochhammer_int]

private lemma derivative_binomialSeries {K : Type*} [Field K] [CharZero K] (ν : K) :
    PowerSeries.derivative (R := K) (PowerSeries.binomialSeries K ν) =
      PowerSeries.C ν * PowerSeries.binomialSeries K (ν - 1) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.binomialSeries_coeff,
    PowerSeries.binomialSeries_coeff]
  simp only [smul_eq_mul, mul_one]
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_right_cancel₀ hfac
  have hlhs : Ring.choose ν (n + 1) * ((n : K) + 1) * (n.factorial : K) =
      (descPochhammer K (n + 1)).eval ν := by
    have hcast : (n : K) + 1 = ((n + 1 : ℕ) : K) := by norm_cast
    rw [hcast, mul_assoc, ← Nat.cast_mul, ← Nat.factorial_succ, mul_comm, ← nsmul_eq_mul,
      ← Ring.descPochhammer_eq_factorial_smul_choose, smeval_descPochhammer_int]
  have hrhs : ν * Ring.choose (ν - 1) n * (n.factorial : K) =
      ν * (descPochhammer K n).eval (ν - 1) := by
    rw [mul_assoc, mul_comm (Ring.choose (ν - 1) n), ← nsmul_eq_mul,
      ← Ring.descPochhammer_eq_factorial_smul_choose, smeval_descPochhammer_int]
  rw [hlhs, hrhs, descPochhammer_succ_left]
  simp

private lemma prod_binomialSeries {K ι : Type*} [Field K] [CharZero K] (s : Finset ι)
    (f : ι → K) :
    ∏ i ∈ s, PowerSeries.binomialSeries K (f i) =
      PowerSeries.binomialSeries K (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, PowerSeries.binomialSeries_add]

private lemma iterate_derivative_C_mul {K : Type*} [CommRing K] (c : K) (g : PowerSeries K) :
    ∀ n : ℕ, (PowerSeries.derivative (R := K)^[n]) (PowerSeries.C c * g) =
      PowerSeries.C c * (PowerSeries.derivative (R := K)^[n]) g
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', iterate_derivative_C_mul c g n, Derivation.leibniz,
      PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
      Function.iterate_succ_apply']

private lemma insert_erase_sdiff_eq {H w : Finset ℕ} {a : ℕ} (ha : a ∈ H)
    (hw : w ⊆ H.erase a) :
    insert a w = H \ ((H.erase a) \ w) := by
  ext m
  simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
  constructor
  · rintro (rfl | hm)
    · exact ⟨ha, fun h ↦ h.1.1 rfl⟩
    · have hme := hw hm
      exact ⟨(Finset.mem_erase.mp hme).2, fun h ↦ h.2 hm⟩
  · rintro ⟨hmH, hnot⟩
    by_cases hma : m = a
    · exact Or.inl hma
    · refine Or.inr ?_
      by_contra hmw
      exact hnot ⟨⟨hma, hmH⟩, hmw⟩

private lemma descPochhammer_add_sub_eq_sum_powerset {K : Type*} [Field K] [CharZero K]
    {H : Finset ℕ} {a : ℕ} (ha : a ∈ H) (y ν : K) (x : ℕ → K) :
    (descPochhammer K (H.card - 1)).eval (y + ν - 1 + ∑ i ∈ H, x i) -
      (descPochhammer K (H.card - 1)).eval (y - 1 + ∑ i ∈ H, x i) =
      ν * ∑ B ∈ (H.erase a).powerset.filter Finset.Nonempty,
        (descPochhammer K (B.card - 1)).eval (ν - 1 + ∑ m ∈ B, x m) *
          (descPochhammer K ((H \ B).card - 1)).eval (y - 1 + ∑ m ∈ H \ B, x m) := by
  let s : Finset ℕ := H.erase a
  let δ := PowerSeries.derivative (R := K)
  let fA : PowerSeries K := PowerSeries.binomialSeries K ν
  let fB : PowerSeries K := PowerSeries.binomialSeries K (y - 1 + x a)
  let f : ℕ → PowerSeries K := fun i ↦ PowerSeries.binomialSeries K (x i)
  have hid := congrArg PowerSeries.constantCoeff
    (sum_powerset_iterate_powerSeries_derivative_prod s fA fB f)
  have hrhs_arg : ν + (y - 1 + x a) + ∑ i ∈ s, x i = y + ν - 1 + ∑ i ∈ H, x i := by
    have hsum : x a + ∑ i ∈ s, x i = ∑ i ∈ H, x i := Finset.add_sum_erase H x ha
    rw [← hsum]; ring
  have hrhs : PowerSeries.constantCoeff ((δ^[s.card]) (fA * fB * ∏ i ∈ s, f i)) =
      (descPochhammer K (H.card - 1)).eval (y + ν - 1 + ∑ i ∈ H, x i) := by
    have hprod : fA * fB * ∏ i ∈ s, f i =
        PowerSeries.binomialSeries K (y + ν - 1 + ∑ i ∈ H, x i) := by
      simp only [fA, fB, f, prod_binomialSeries, ← PowerSeries.binomialSeries_add, hrhs_arg]
    rw [hprod, constantCoeff_iterate_derivative_binomialSeries, Finset.card_erase_of_mem ha]
  have hbase_arg : y - 1 + x a + ∑ i ∈ s, x i = y - 1 + ∑ i ∈ H, x i := by
    have hsum : x a + ∑ i ∈ s, x i = ∑ i ∈ H, x i := Finset.add_sum_erase H x ha
    rw [← hsum]; ring
  have hself : PowerSeries.constantCoeff
      (derivSetLeft δ s s fA f * (δ^[s.card]) (fB * ∏ i ∈ s, f i)) =
      (descPochhammer K (H.card - 1)).eval (y - 1 + ∑ i ∈ H, x i) := by
    have hprod : fB * ∏ i ∈ s, f i = PowerSeries.binomialSeries K (y - 1 + ∑ i ∈ H, x i) := by
      simp only [fB, f, prod_binomialSeries, ← PowerSeries.binomialSeries_add, hbase_arg]
    rw [derivSetLeft_self, map_mul, PowerSeries.binomialSeries_constantCoeff, one_mul, hprod,
      constantCoeff_iterate_derivative_binomialSeries, Finset.card_erase_of_mem ha]
  have hsplit : PowerSeries.constantCoeff
      (∑ w ∈ s.powerset, derivSetLeft δ s w fA f * (δ^[w.card]) (fB * ∏ i ∈ w, f i)) =
      (descPochhammer K (H.card - 1)).eval (y - 1 + ∑ i ∈ H, x i) +
        ∑ w ∈ s.powerset.erase s, PowerSeries.constantCoeff
          (derivSetLeft δ s w fA f * (δ^[w.card]) (fB * ∏ i ∈ w, f i)) := by
    nth_rw 1 [← Finset.insert_erase (Finset.mem_powerset_self s)]
    rw [Finset.sum_insert (Finset.notMem_erase s _), map_add, hself, map_sum]
  have hterm : ∀ w ∈ s.powerset.erase s,
      PowerSeries.constantCoeff
          (derivSetLeft δ s w fA f * (δ^[w.card]) (fB * ∏ i ∈ w, f i)) =
        ν * ((descPochhammer K ((s \ w).card - 1)).eval (ν - 1 + ∑ m ∈ s \ w, x m) *
          (descPochhammer K ((H \ (s \ w)).card - 1)).eval (y - 1 + ∑ m ∈ H \ (s \ w), x m)) := by
    intro w hw
    have hw_sub : w ⊆ s := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hw)
    have hw_ne : w ≠ s := Finset.ne_of_mem_erase hw
    have hw_ssub : w ⊂ s := ssubset_iff_subset_ne.mpr ⟨hw_sub, hw_ne⟩
    have h1 : PowerSeries.constantCoeff (derivSetLeft δ s w fA f) =
        ν * (descPochhammer K ((s \ w).card - 1)).eval (ν - 1 + ∑ m ∈ s \ w, x m) := by
      rw [derivSetLeft_of_ssubset δ hw_ssub, show δ fA = PowerSeries.C ν *
        PowerSeries.binomialSeries K (ν - 1) from derivative_binomialSeries ν, mul_assoc,
        prod_binomialSeries, ← PowerSeries.binomialSeries_add, iterate_derivative_C_mul, map_mul,
        PowerSeries.constantCoeff_C, constantCoeff_iterate_derivative_binomialSeries]
    have hins : insert a w = H \ (s \ w) := insert_erase_sdiff_eq ha hw_sub
    have ha_w : a ∉ w := fun haw ↦ (Finset.mem_erase.mp (hw_sub haw)).1 rfl
    have hcard_w : w.card = (H \ (s \ w)).card - 1 := by
      rw [← hins, Finset.card_insert_of_notMem ha_w, Nat.add_sub_cancel]
    have hsum_w : y - 1 + x a + ∑ m ∈ w, x m = y - 1 + ∑ m ∈ H \ (s \ w), x m := by
      rw [← hins, Finset.sum_insert ha_w]; ring
    have h2 : PowerSeries.constantCoeff ((δ^[w.card]) (fB * ∏ i ∈ w, f i)) =
        (descPochhammer K ((H \ (s \ w)).card - 1)).eval (y - 1 + ∑ m ∈ H \ (s \ w), x m) := by
      have hprod : fB * ∏ i ∈ w, f i =
          PowerSeries.binomialSeries K (y - 1 + ∑ m ∈ H \ (s \ w), x m) := by
        simp only [fB, f, prod_binomialSeries, ← PowerSeries.binomialSeries_add, hsum_w]
      rw [hprod, constantCoeff_iterate_derivative_binomialSeries, hcard_w]
    rw [map_mul, h1, h2, mul_assoc]
  have hbij :
      ∑ w ∈ s.powerset.erase s,
          (descPochhammer K ((s \ w).card - 1)).eval (ν - 1 + ∑ m ∈ s \ w, x m) *
            (descPochhammer K ((H \ (s \ w)).card - 1)).eval
              (y - 1 + ∑ m ∈ H \ (s \ w), x m) =
        ∑ B ∈ s.powerset.filter Finset.Nonempty,
          (descPochhammer K (B.card - 1)).eval (ν - 1 + ∑ m ∈ B, x m) *
            (descPochhammer K ((H \ B).card - 1)).eval (y - 1 + ∑ m ∈ H \ B, x m) := by
    refine Finset.sum_bij (fun w _ ↦ s \ w) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro w hw
      have hw_sub : w ⊆ s := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hw)
      have hw_ne : w ≠ s := Finset.ne_of_mem_erase hw
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
          Finset.sdiff_nonempty.mpr fun hsw ↦ hw_ne (Finset.Subset.antisymm hw_sub hsw)⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hw₁))
      have h2 := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hw₂))
      rw [← h1, ← h2, heq]
    · intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBs, hBne⟩
      have hBs' : B ⊆ s := Finset.mem_powerset.mp hBs
      refine ⟨s \ B, Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr Finset.sdiff_subset⟩,
        Finset.sdiff_sdiff_eq_self hBs'⟩
      intro heq
      obtain ⟨b, hb⟩ := hBne
      have hbs : b ∈ s := hBs' hb
      rw [← heq] at hbs
      exact (Finset.mem_sdiff.mp hbs).2 hb
  rw [hsplit, hrhs] at hid
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hbij] at hid
  exact (eq_sub_of_add_eq' hid).symm

end BinomialPowerSeries

/-! ### 2. Falling-factorial partition identity over fields and polynomial rings -/

section NuIdentity

open scoped fwdDiff

private lemma sum_orderedSetPartition_eq_sum_finpartition {H : Finset ℕ} {k : ℕ} {K : Type*}
    [CommSemiring K] (g : Finset ℕ → K) :
    ∑ s : OrderedSetPartition H k, ∏ i : Fin k, g (s.parts i) =
      ∑ P : { P : Finpartition H // P.parts.card = k }, ∏ B ∈ P.1.parts, g B := by
  refine Fintype.sum_equiv (orderedSetPartitionEquivFinpartition H k) _ _ fun s ↦ ?_
  exact prod_parts_orderedSetPartitionEquivFinpartition s g

private lemma sum_orderedSetPartition_one {H : Finset ℕ} (hH : 1 ≤ H.card) {K : Type*}
    [CommSemiring K] (g : Finset ℕ → K) :
    ∑ s : OrderedSetPartition H 1, ∏ i : Fin 1, g (s.parts i) = g H := by
  have hHne : H.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hH)
  let s₀ : OrderedSetPartition H 1 :=
    { parts := fun _ ↦ H
      nonempty := fun _ ↦ hHne
      pairwiseDisjoint := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
      biUnion_eq := by simp
      min_strictMono := fun i j hij ↦ (lt_irrefl i (Subsingleton.elim i j ▸ hij)).elim }
  have huniq : ∀ s : OrderedSetPartition H 1, s = s₀ := fun s ↦ by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hbi := s.biUnion_eq
    simp only [Finset.univ_unique, Fin.default_eq_zero] at hbi
    rw [Finset.singleton_biUnion] at hbi
    rw [hbi]
  have : Unique (OrderedSetPartition H 1) := ⟨⟨s₀⟩, huniq⟩
  rw [Fintype.sum_unique, Fin.prod_univ_one, huniq default]

private lemma sum_fallingFactorial_choose_eq_zero_of_card_lt {K : Type*} [Field K]
    {M k : ℕ} (hM : 1 ≤ M) (hMk : M < k) (ν c : K) :
    ∑ r ∈ Finset.range k,
      (-1 : K) ^ (k - 1 - r) * ((k - 1).choose r : K) *
        (descPochhammer K (M - 1)).eval (((r : K) + 1) * ν + c) = 0 := by
  have hk1 : 1 ≤ k := Nat.le_trans hM (Nat.le_of_lt hMk)
  have hdeg_lin : (Polynomial.C ν * (Polynomial.X + 1) + Polynomial.C c).natDegree ≤ 1 := by
    calc
      (Polynomial.C ν * (Polynomial.X + 1) + Polynomial.C c).natDegree
          = (Polynomial.C ν * (Polynomial.X + 1)).natDegree := Polynomial.natDegree_add_C
      _ ≤ (Polynomial.X + 1 : Polynomial K).natDegree := Polynomial.natDegree_C_mul_le ν _
      _ = 1 := Polynomial.natDegree_X_add_C 1
  let P : Polynomial K :=
    (descPochhammer K (M - 1)).comp (Polynomial.C ν * (Polynomial.X + 1) + Polynomial.C c)
  have hP_deg : P.natDegree < k - 1 := by
    have hcomp := Polynomial.natDegree_comp_le (p := descPochhammer K (M - 1))
      (q := Polynomial.C ν * (Polynomial.X + 1) + Polynomial.C c)
    rw [descPochhammer_natDegree] at hcomp
    have hle : (M - 1) * (Polynomial.C ν * (Polynomial.X + 1) + Polynomial.C c).natDegree ≤
        M - 1 := by
      simpa using Nat.mul_le_mul_left (M - 1) hdeg_lin
    exact lt_of_le_of_lt (hcomp.trans hle) (by omega)
  have hzero : Δ_[1]^[k - 1] P.eval 0 = 0 :=
    congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP_deg) 0
  rw [fwdDiff_iter_eq_sum_shift (1 : K) P.eval (k - 1) 0, Nat.sub_add_cancel hk1] at hzero
  rw [← hzero]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [P, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, zero_add, nsmul_eq_mul, zsmul_eq_mul, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, mul_one]
  congr 2
  ring

private lemma fwdDiff_sum_shift_nu {K : Type*} [CommRing K] (f : K → K) {k : ℕ} (hk : 1 ≤ k)
    (ν : K) :
    ∑ r ∈ Finset.range k, (-1 : K) ^ (k - 1 - r) * ((k - 1).choose r : K) *
        f (((r : K) + 1) * ν) =
      Δ_[ν]^[k - 1] f ν := by
  rw [fwdDiff_iter_eq_sum_shift ν f (k - 1) ν, Nat.sub_add_cancel hk]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, nsmul_eq_mul]
  rw [show ν + (r : K) * ν = ((r : K) + 1) * ν by ring]

private lemma prod_insert_finpartition_sdiff {H : Finset ℕ} {B : Finset ℕ} (hBne : B.Nonempty)
    (Q : Finpartition (H \ B)) {K : Type*} [CommMonoid K] (g : Finset ℕ → K) :
    ∏ C ∈ insert B Q.parts, g C = g B * ∏ C ∈ Q.parts, g C := by
  refine Finset.prod_insert fun hmem ↦ ?_
  obtain ⟨b, hb⟩ := hBne
  exact (Finset.mem_sdiff.mp (Q.le hmem hb)).2 hb

private lemma orderedSetPartition_step_term {K : Type*} [Field K] [CharZero K]
    {H B : Finset ℕ} {a k : ℕ} (ha : a ∈ H) (hk : 1 ≤ k)
    (hB : B ∈ (H.erase a).powerset.filter Finset.Nonempty) (ν : K) (x : ℕ → K)
    (ih : ∀ H' : Finset ℕ, H'.card < H.card → k ≤ H'.card →
      ((k - 1).factorial : K)⁻¹ *
        ∑ r ∈ Finset.range k,
          (-1 : K) ^ (k - 1 - r) * ((k - 1).choose r : K) *
            (descPochhammer K (H'.card - 1)).eval
              (((r : K) + 1) * ν - 1 + ∑ i ∈ H', x i) =
        ν ^ (k - 1) *
          ∑ s : OrderedSetPartition H' k,
            ∏ i : Fin k,
              (descPochhammer K ((s.parts i).card - 1)).eval
                (ν - 1 + ∑ m ∈ s.parts i, x m)) :
    Δ_[ν]^[k - 1]
        (fun y ↦ (descPochhammer K ((H \ B).card - 1)).eval (y - 1 + ∑ m ∈ H \ B, x m)) ν =
      ((k - 1).factorial : K) * ν ^ (k - 1) *
        ∑ Q : { Q : Finpartition (H \ B) // Q.parts.card = k },
          ∏ C ∈ Q.1.parts, (descPochhammer K (C.card - 1)).eval (ν - 1 + ∑ m ∈ C, x m) := by
  let dS : K → K := fun y ↦ (descPochhammer K ((H \ B).card - 1)).eval (y - 1 + ∑ m ∈ H \ B, x m)
  let g : Finset ℕ → K := fun S ↦
    (descPochhammer K (S.card - 1)).eval (ν - 1 + ∑ m ∈ S, x m)
  change Δ_[ν]^[k - 1] dS ν = _
  rw [← fwdDiff_sum_shift_nu dS hk ν]
  rcases Finset.mem_filter.mp hB with ⟨hBsub, hBne⟩
  have hBsub' : B ⊆ H := (Finset.mem_powerset.mp hBsub).trans (Finset.erase_subset a H)
  have ha_sdiff : a ∈ H \ B := Finset.mem_sdiff.mpr ⟨ha, fun haB ↦
    Finset.notMem_erase a H (Finset.mem_powerset.mp hBsub haB)⟩
  have hcard_pos : 1 ≤ (H \ B).card := Finset.card_pos.mpr ⟨a, ha_sdiff⟩
  have hcard_lt : (H \ B).card < H.card := by
    have hsub_card : (H \ B).card + B.card = H.card :=
      Finset.card_sdiff_add_card_eq_card hBsub'
    have hBpos : 0 < B.card := Finset.card_pos.mpr hBne
    omega
  by_cases hk_le : k ≤ (H \ B).card
  · have hih := ih (H \ B) hcard_lt hk_le
    have hfac_ne : ((k - 1).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
    have hih' :
        ∑ r ∈ Finset.range k,
            (-1 : K) ^ (k - 1 - r) * ((k - 1).choose r : K) * dS (((r : K) + 1) * ν) =
          ((k - 1).factorial : K) * (ν ^ (k - 1) *
            ∑ s : OrderedSetPartition (H \ B) k, ∏ i : Fin k, g (s.parts i)) := by
      have := congrArg (((k - 1).factorial : K) * ·) hih
      simpa [dS, g, ← mul_assoc, mul_inv_cancel₀ hfac_ne] using this
    rw [hih', ← mul_assoc, sum_orderedSetPartition_eq_sum_finpartition]
  · have hk_lt : (H \ B).card < k := lt_of_not_ge hk_le
    have hzero := sum_fallingFactorial_choose_eq_zero_of_card_lt hcard_pos hk_lt ν
      (-1 + ∑ m ∈ H \ B, x m)
    have hlhs0 : ∑ r ∈ Finset.range k,
        (-1 : K) ^ (k - 1 - r) * ((k - 1).choose r : K) * dS (((r : K) + 1) * ν) = 0 := by
      simpa [dS, add_sub_assoc, sub_eq_add_neg, add_assoc] using hzero
    have : IsEmpty (OrderedSetPartition (H \ B) k) := OrderedSetPartition.isEmpty_of_card_lt hk_lt
    have : IsEmpty { Q : Finpartition (H \ B) // Q.parts.card = k } :=
      (orderedSetPartitionEquivFinpartition (H \ B) k).symm.isEmpty
    rw [hlhs0, Fintype.sum_empty, mul_zero]

private lemma orderedSetPartition_step {K : Type*} [Field K] [CharZero K]
    (H : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) (hkH : k + 1 ≤ H.card) (ν : K) (x : ℕ → K)
    (ih : ∀ H' : Finset ℕ, H'.card < H.card → k ≤ H'.card →
      ((k - 1).factorial : K)⁻¹ *
        ∑ r ∈ Finset.range k,
          (-1 : K) ^ (k - 1 - r) * ((k - 1).choose r : K) *
            (descPochhammer K (H'.card - 1)).eval
              (((r : K) + 1) * ν - 1 + ∑ i ∈ H', x i) =
        ν ^ (k - 1) *
          ∑ s : OrderedSetPartition H' k,
            ∏ i : Fin k,
              (descPochhammer K ((s.parts i).card - 1)).eval
                (ν - 1 + ∑ m ∈ s.parts i, x m)) :
    ((k.factorial : K)⁻¹) *
      ∑ r ∈ Finset.range (k + 1),
        (-1 : K) ^ (k - r) * (k.choose r : K) *
          (descPochhammer K (H.card - 1)).eval
            (((r : K) + 1) * ν - 1 + ∑ i ∈ H, x i) =
      ν ^ k *
        ∑ s : OrderedSetPartition H (k + 1),
          ∏ i : Fin (k + 1),
            (descPochhammer K ((s.parts i).card - 1)).eval
              (ν - 1 + ∑ m ∈ s.parts i, x m) := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
  let d : Finset ℕ → K → K := fun S y ↦
    (descPochhammer K (S.card - 1)).eval (y - 1 + ∑ m ∈ S, x m)
  let g : Finset ℕ → K := fun S ↦ d S ν
  have hlhs_fwd :
      ∑ r ∈ Finset.range (k + 1),
        (-1 : K) ^ (k - r) * (k.choose r : K) * d H (((r : K) + 1) * ν) =
      Δ_[ν]^[k - 1] (Δ_[ν] (d H)) ν := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    calc
      ∑ r ∈ Finset.range (k + 1),
          (-1 : K) ^ (k - r) * (k.choose r : K) * d H (((r : K) + 1) * ν)
          = Δ_[ν]^[k] (d H) ν := fwdDiff_sum_shift_nu (d H) (Nat.le_add_left 1 k) ν
      _ = Δ_[ν]^[k - 1] (Δ_[ν] (d H)) ν := by
          nth_rw 1 [hk_eq]
          rw [Function.iterate_succ_apply]
  have hdiff_fun : Δ_[ν] (d H) =
      fun y : K ↦ ∑ B ∈ (H.erase a).powerset.filter Finset.Nonempty, (ν * g B) * d (H \ B) y := by
    ext y
    change d H (y + ν) - d H y = _
    have hsub := descPochhammer_add_sub_eq_sum_powerset ha y ν x
    have harg : y + ν - 1 + ∑ i ∈ H, x i = (y + ν) - 1 + ∑ i ∈ H, x i := by ring
    change (descPochhammer K (H.card - 1)).eval (y + ν - 1 + ∑ i ∈ H, x i) - d H y = _ at hsub
    rw [harg] at hsub
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    simp only [g, d]; ring
  have hiter_lin :
      Δ_[ν]^[k - 1] (Δ_[ν] (d H)) ν =
        ∑ B ∈ (H.erase a).powerset.filter Finset.Nonempty,
          (ν * g B) * Δ_[ν]^[k - 1] (d (H \ B)) ν := by
    rw [hdiff_fun, ← Finset.sum_fn, fwdDiff_iter_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    change Δ_[ν]^[k - 1] ((ν * g B) • d (H \ B)) ν = _
    rw [fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul]
  have hsplit_fp := nsmul_sum_finpartition_insert_eq (Finset.notMem_erase a H) k
    (fun Ps : Finset (Finset ℕ) ↦ ∏ C ∈ Ps, g C)
  rw [Finset.insert_erase ha] at hsplit_fp
  have hsplit_K :
      (k : K) * ∑ P : { P : Finpartition H // P.parts.card = k + 1 }, ∏ C ∈ P.1.parts, g C =
        ∑ B ∈ (H.erase a).powerset.filter Finset.Nonempty,
          g B * ∑ Q : { Q : Finpartition (H \ B) // Q.parts.card = k }, ∏ C ∈ Q.1.parts, g C := by
    rw [← nsmul_eq_mul, hsplit_fp]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hBne : B.Nonempty := (Finset.mem_filter.mp hB).2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    exact prod_insert_finpartition_sdiff hBne Q.1 g
  have hfac_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac_eq : (k.factorial : K) = (k : K) * ((k - 1).factorial : K) := by
    rw [← Nat.cast_mul, Nat.mul_factorial_pred (by omega)]
  change (k.factorial : K)⁻¹ *
      ∑ r ∈ Finset.range (k + 1),
        (-1 : K) ^ (k - r) * (k.choose r : K) * d H (((r : K) + 1) * ν) =
    ν ^ k * ∑ s : OrderedSetPartition H (k + 1), ∏ i : Fin (k + 1), g (s.parts i)
  rw [hlhs_fwd, hiter_lin]
  have hterm_rw :
      ∑ B ∈ (H.erase a).powerset.filter Finset.Nonempty, (ν * g B) * Δ_[ν]^[k - 1] (d (H \ B)) ν =
        ∑ B ∈ (H.erase a).powerset.filter Finset.Nonempty,
          (ν * g B) * (((k - 1).factorial : K) * ν ^ (k - 1) *
            ∑ Q : { Q : Finpartition (H \ B) // Q.parts.card = k }, ∏ C ∈ Q.1.parts, g C) :=
    Finset.sum_congr rfl fun B hB ↦ by rw [orderedSetPartition_step_term ha hk hB ν x ih]
  rw [hterm_rw]
  have hfactor :
      ∑ B ∈ (H.erase a).powerset.filter Finset.Nonempty,
          (ν * g B) * (((k - 1).factorial : K) * ν ^ (k - 1) *
            ∑ Q : { Q : Finpartition (H \ B) // Q.parts.card = k }, ∏ C ∈ Q.1.parts, g C) =
        ((k - 1).factorial : K) * ν ^ k *
          ∑ B ∈ (H.erase a).powerset.filter Finset.Nonempty,
            g B * ∑ Q : { Q : Finpartition (H \ B) // Q.parts.card = k }, ∏ C ∈ Q.1.parts, g C := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [show ν ^ k = ν * ν ^ (k - 1) by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']]
    ring
  rw [hfactor, ← hsplit_K, sum_orderedSetPartition_eq_sum_finpartition]
  calc
    (k.factorial : K)⁻¹ *
        (((k - 1).factorial : K) * ν ^ k *
          ((k : K) * ∑ P : { P : Finpartition H // P.parts.card = k + 1 }, ∏ C ∈ P.1.parts, g C))
        = ((k.factorial : K)⁻¹ * ((k : K) * ((k - 1).factorial : K))) *
            (ν ^ k * ∑ P : { P : Finpartition H // P.parts.card = k + 1 },
              ∏ C ∈ P.1.parts, g C) := by
          ring
    _ = ν ^ k * ∑ P : { P : Finpartition H // P.parts.card = k + 1 }, ∏ C ∈ P.1.parts, g C := by
          rw [← hfac_eq, inv_mul_cancel₀ hfac_ne, one_mul]

/-- General finite-set falling-factorial partition identity over any field `K` of characteristic
zero: for `1 ≤ k ≤ H.card`, `ν : K`, and `x : ℕ → K`, the normalized `(k - 1)`-th alternating
binomial difference of `(r + 1)ν - 1 + ∑_{i ∈ H} x_i` falling-factorials of order `|H| - 1`
equals `ν ^ (k - 1)` times the sum over ordered set partitions `s : OrderedSetPartition H k` of
the products of falling factorials over the blocks of `s`. -/
theorem sum_fallingFactorial_choose_eq_mul_sum_orderedSetPartition
    {K : Type*} [Field K] [CharZero K] {H : Finset ℕ} {k : ℕ} (hk : 1 ≤ k) (hkH : k ≤ H.card)
    (ν : K) (x : ℕ → K) :
    ((k - 1).factorial : K)⁻¹ *
      ∑ r ∈ Finset.range k,
        (-1 : K) ^ (k - 1 - r) * ((k - 1).choose r : K) *
          (descPochhammer K (H.card - 1)).eval
            (((r : K) + 1) * ν - 1 + ∑ i ∈ H, x i) =
      ν ^ (k - 1) *
        ∑ s : OrderedSetPartition H k,
          ∏ i : Fin k,
            (descPochhammer K ((s.parts i).card - 1)).eval
              (ν - 1 + ∑ m ∈ s.parts i, x m) := by
  have hmain : ∀ n : ℕ, ∀ H : Finset ℕ, H.card = n → ∀ k : ℕ, 1 ≤ k → k ≤ H.card →
      ((k - 1).factorial : K)⁻¹ *
        ∑ r ∈ Finset.range k,
          (-1 : K) ^ (k - 1 - r) * ((k - 1).choose r : K) *
            (descPochhammer K (H.card - 1)).eval
              (((r : K) + 1) * ν - 1 + ∑ i ∈ H, x i) =
        ν ^ (k - 1) *
          ∑ s : OrderedSetPartition H k,
            ∏ i : Fin k,
              (descPochhammer K ((s.parts i).card - 1)).eval
                (ν - 1 + ∑ m ∈ s.parts i, x m) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hHn k hk hkH
      rcases eq_or_lt_of_le hk with rfl | hk_gt
      · simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
          Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_self, CharP.cast_eq_zero,
          zero_add, mul_one]
        exact (sum_orderedSetPartition_one hkH
          (fun S ↦ (descPochhammer K (S.card - 1)).eval (ν - 1 + ∑ m ∈ S, x m))).symm
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hk' : 1 ≤ k' := by omega
        rw [Nat.succ_eq_add_one]
        simpa only [Nat.add_sub_cancel] using orderedSetPartition_step H k' hk' hkH ν x
          (fun H' hH' hkH' ↦ ih H'.card (hHn ▸ hH') H' rfl k' hk' hkH')
  exact hmain H.card H rfl k hk hkH

/-- Falling-factorial partition identity over any field `K` of characteristic zero for ordered set
partitions `setPartitionsNat N k` of `[1, N]`. -/
theorem sum_fallingFactorial_choose_eq_mul_sum_setPartitionsNat
    {K : Type*} [Field K] [CharZero K] {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (ν : K) (x : ℕ → K) :
    ((k - 1).factorial : K)⁻¹ *
      ∑ r ∈ Finset.range k,
        (-1 : K) ^ (k - 1 - r) * ((k - 1).choose r : K) *
          (descPochhammer K (N - 1)).eval
            (((r : K) + 1) * ν - 1 + ∑ i ∈ Finset.Icc 1 N, x i) =
      ν ^ (k - 1) *
        ∑ s : setPartitionsNat N k,
          ∏ i : Fin k,
            (descPochhammer K ((s.parts i).card - 1)).eval
              (ν - 1 + ∑ m ∈ s.parts i, x m) := by
  have hkH : k ≤ (Finset.Icc 1 N).card := by simpa [Nat.card_Icc] using hkN
  simpa [Nat.card_Icc] using
    sum_fallingFactorial_choose_eq_mul_sum_orderedSetPartition hk hkH ν x

/-- Falling-factorial partition identity over any field `K` of characteristic zero for ordered set
partitions `setPartitionsFin N k` of `Finset.range N = {0, ..., N - 1}`. -/
theorem sum_fallingFactorial_choose_eq_mul_sum_setPartitionsFin
    {K : Type*} [Field K] [CharZero K] {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (ν : K) (x : ℕ → K) :
    ((k - 1).factorial : K)⁻¹ *
      ∑ r ∈ Finset.range k,
        (-1 : K) ^ (k - 1 - r) * ((k - 1).choose r : K) *
          (descPochhammer K (N - 1)).eval
            (((r : K) + 1) * ν - 1 + ∑ i ∈ Finset.range N, x i) =
      ν ^ (k - 1) *
        ∑ s : setPartitionsFin N k,
          ∏ i : Fin k,
            (descPochhammer K ((s.parts i).card - 1)).eval
              (ν - 1 + ∑ m ∈ s.parts i, x m) := by
  have hkH : k ≤ (Finset.range N).card := by simpa using hkN
  simpa using sum_fallingFactorial_choose_eq_mul_sum_orderedSetPartition hk hkH ν x

/-- Vector-indexed specialization of the falling-factorial partition identity for `x : Fin N → K`
and `setPartitionsFin N k`. -/
theorem sum_fallingFactorial_choose_eq_mul_sum_setPartitionsFin_vec
    {K : Type*} [Field K] [CharZero K] {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (ν : K) (x : Fin N → K) :
    ((k - 1).factorial : K)⁻¹ *
      ∑ r ∈ Finset.range k,
        (-1 : K) ^ (k - 1 - r) * ((k - 1).choose r : K) *
          (descPochhammer K (N - 1)).eval
            (((r : K) + 1) * ν - 1 + ∑ i : Fin N, x i) =
      ν ^ (k - 1) *
        ∑ s : setPartitionsFin N k,
          ∏ i : Fin k,
            (descPochhammer K ((s.parts i).card - 1)).eval
              (ν - 1 + ∑ m ∈ (s.parts i).attach,
                x ⟨m.1, Finset.mem_range.mp (s.mem_of_mem_parts m.2)⟩) := by
  let x' : ℕ → K := fun m ↦ if hm : m < N then x ⟨m, hm⟩ else 0
  have hlhs_sum : ∑ i ∈ Finset.range N, x' i = ∑ i : Fin N, x i := by
    rw [Finset.sum_fin_eq_sum_range]
  have hrhs_sum : ∀ (s : setPartitionsFin N k) (i : Fin k),
      ∑ m ∈ s.parts i, x' m =
        ∑ m ∈ (s.parts i).attach, x ⟨m.1, Finset.mem_range.mp (s.mem_of_mem_parts m.2)⟩ := by
    intro s i
    rw [← Finset.sum_attach (s.parts i) x']
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [x', Finset.mem_range.mp (s.mem_of_mem_parts m.2)]
  have h := sum_fallingFactorial_choose_eq_mul_sum_setPartitionsFin hk hkN ν x'
  simpa [hlhs_sum, hrhs_sum] using h

/-- Multivariate polynomial specialization of the falling-factorial partition identity in
`MvPolynomial σ K` over any field `K` of characteristic zero, covering formal indeterminates `ν`
and `x_i`. -/
theorem sum_fallingFactorial_choose_eq_mul_sum_setPartitionsNat_mvPolynomial
    {σ K : Type*} [Field K] [CharZero K] {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (ν : MvPolynomial σ K) (x : ℕ → MvPolynomial σ K) :
    MvPolynomial.C (((k - 1).factorial : K)⁻¹) *
      ∑ r ∈ Finset.range k,
        (-1 : MvPolynomial σ K) ^ (k - 1 - r) * ((k - 1).choose r : MvPolynomial σ K) *
          (descPochhammer (MvPolynomial σ K) (N - 1)).eval
            (((r : MvPolynomial σ K) + 1) * ν - 1 + ∑ i ∈ Finset.Icc 1 N, x i) =
      ν ^ (k - 1) *
        ∑ s : setPartitionsNat N k,
          ∏ i : Fin k,
            (descPochhammer (MvPolynomial σ K) ((s.parts i).card - 1)).eval
              (ν - 1 + ∑ m ∈ s.parts i, x m) := by
  apply MvPolynomial.funext
  intro φ
  have hK := sum_fallingFactorial_choose_eq_mul_sum_setPartitionsNat hk hkN
    (MvPolynomial.eval φ ν) (fun i ↦ MvPolynomial.eval φ (x i))
  have heval_dp : ∀ (n : ℕ) (p : MvPolynomial σ K),
      MvPolynomial.eval φ ((descPochhammer (MvPolynomial σ K) n).eval p) =
        (descPochhammer K n).eval (MvPolynomial.eval φ p) := by
    intro n p
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
    simp
  simpa [map_mul, map_sum, map_prod, map_pow, map_sub, map_add, map_neg, map_one, map_natCast,
    MvPolynomial.eval_C, heval_dp] using hK

private lemma ringHom_eval_descPochhammer {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (n : ℕ) (a : A) :
    φ ((descPochhammer A n).eval a) = (descPochhammer B n).eval (φ a) := by
  rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
  simp

/-- Cleared-denominator form of the falling-factorial partition identity over an arbitrary
commutative ring `R` (in particular over `ℤ` and `MvPolynomial σ ℤ`). -/
theorem sum_fallingFactorial_choose_eq_mul_sum_setPartitionsNat_commRing
    {R : Type*} [CommRing R] {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (ν : R) (x : ℕ → R) :
    ∑ r ∈ Finset.range k,
        (-1 : R) ^ (k - 1 - r) * ((k - 1).choose r : R) *
          (descPochhammer R (N - 1)).eval
            (((r : R) + 1) * ν - 1 + ∑ i ∈ Finset.Icc 1 N, x i) =
      ((k - 1).factorial : R) * (ν ^ (k - 1) *
        ∑ s : setPartitionsNat N k,
          ∏ i : Fin k,
            (descPochhammer R ((s.parts i).card - 1)).eval
              (ν - 1 + ∑ m ∈ s.parts i, x m)) := by
  let xQ : ℕ → MvPolynomial (Option ℕ) ℚ := fun i ↦ MvPolynomial.X (some i)
  have hQ := sum_fallingFactorial_choose_eq_mul_sum_setPartitionsNat_mvPolynomial
    hk hkN (MvPolynomial.X none : MvPolynomial (Option ℕ) ℚ) xQ
  have hfacQ : (((k - 1).factorial : ℚ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
  have hQ' := congrArg (MvPolynomial.C ((k - 1).factorial : ℚ) * ·) hQ
  have hC_cancel : MvPolynomial.C ((k - 1).factorial : ℚ) *
      MvPolynomial.C (((k - 1).factorial : ℚ)⁻¹) = (1 : MvPolynomial (Option ℕ) ℚ) := by
    rw [← map_mul, mul_inv_cancel₀ hfacQ, map_one]
  rw [← mul_assoc, hC_cancel, one_mul] at hQ'
  let f : MvPolynomial (Option ℕ) ℤ →+* MvPolynomial (Option ℕ) ℚ :=
    MvPolynomial.map (Int.castRingHom ℚ)
  have hf_inj : Function.Injective f := MvPolynomial.map_injective _ Int.cast_injective
  have hZ :
      ∑ r ∈ Finset.range k,
          (-1 : MvPolynomial (Option ℕ) ℤ) ^ (k - 1 - r) *
            ((k - 1).choose r : MvPolynomial (Option ℕ) ℤ) *
            (descPochhammer (MvPolynomial (Option ℕ) ℤ) (N - 1)).eval
              (((r : MvPolynomial (Option ℕ) ℤ) + 1) * MvPolynomial.X none - 1 +
                ∑ i ∈ Finset.Icc 1 N, MvPolynomial.X (some i)) =
        ((k - 1).factorial : MvPolynomial (Option ℕ) ℤ) *
          ((MvPolynomial.X none : MvPolynomial (Option ℕ) ℤ) ^ (k - 1) *
            ∑ s : setPartitionsNat N k,
              ∏ i : Fin k,
                (descPochhammer (MvPolynomial (Option ℕ) ℤ) ((s.parts i).card - 1)).eval
                  (MvPolynomial.X none - 1 +
                    ∑ m ∈ s.parts i, MvPolynomial.X (some m))) := by
    apply hf_inj
    simp only [map_sum, map_prod, map_mul, map_pow, ringHom_eval_descPochhammer f, map_sub,
      map_add, map_neg, map_one, map_natCast]
    simpa [f, xQ, MvPolynomial.map_X] using hQ'
  let evalR : MvPolynomial (Option ℕ) ℤ →+* R :=
    (MvPolynomial.eval₂Hom (Int.castRingHom R) (Option.elim · ν x))
  have hres := congrArg evalR hZ
  simp only [map_sum, map_prod, map_mul, map_pow, ringHom_eval_descPochhammer evalR, map_sub,
    map_add, map_neg, map_one, map_natCast] at hres
  simpa [evalR] using hres

/-- Complex-number specialization of the falling-factorial partition identity for
`setPartitionsNat N k`. -/
theorem sum_fallingFactorial_choose_eq_mul_sum_setPartitionsNat_complex
    {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) (ν : ℂ) (x : ℕ → ℂ) :
    ((k - 1).factorial : ℂ)⁻¹ *
      ∑ r ∈ Finset.range k,
        (-1 : ℂ) ^ (k - 1 - r) * ((k - 1).choose r : ℂ) *
          (descPochhammer ℂ (N - 1)).eval
            (((r : ℂ) + 1) * ν - 1 + ∑ i ∈ Finset.Icc 1 N, x i) =
      ν ^ (k - 1) *
        ∑ s : setPartitionsNat N k,
          ∏ i : Fin k,
            (descPochhammer ℂ ((s.parts i).card - 1)).eval
              (ν - 1 + ∑ m ∈ s.parts i, x m) :=
  sum_fallingFactorial_choose_eq_mul_sum_setPartitionsNat hk hkN ν x

end NuIdentity

/-! ### 3. Definition and properties of `taylorZeroCoeffF` ($F(x, r, a)$) -/

section TaylorZeroCoeffF

/-- The Taylor zero coefficient building block $F(x, r, a)$ for `α : LogSurface`, base Taylor
coefficients `c : ℕ → ℂ`, exponent `x : ℂ`, and integers `r ≥ 0`, `a ≥ 1`. -/
noncomputable def taylorZeroCoeffF (α : LogSurface) (c : ℕ → ℂ) (x : ℂ) (r a : ℕ) : ℂ :=
  (-(α.cpow x) / ((a - 1).factorial : ℂ)) *
    ∑ μ ∈ compSeqFinset r,
      (-1 : ℂ) ^ (μ 1) * zChoose x ((r : ℤ) - compTailWeight μ - ((a : ℤ) - 1)) *
        ((r + compTailSum μ).factorial : ℂ) *
        (α.cpow (-((r : ℤ) - compTailWeight μ - ((a : ℤ) - 1))) /
          (c 1) ^ (r + 1 + compTailSum μ)) *
        ∏ i ∈ Finset.Icc 2 (r + 1), (c i ^ μ i / ((μ i).factorial : ℂ))

/-- Definitional formula for `taylorZeroCoeffF`. -/
theorem taylorZeroCoeffF_def (α : LogSurface) (c : ℕ → ℂ) (x : ℂ) (r a : ℕ) :
    taylorZeroCoeffF α c x r a =
      (-(α.cpow x) / ((a - 1).factorial : ℂ)) *
        ∑ μ ∈ compSeqFinset r,
          (-1 : ℂ) ^ (μ 1) * zChoose x ((r : ℤ) - compTailWeight μ - ((a : ℤ) - 1)) *
            ((r + compTailSum μ).factorial : ℂ) *
            (α.cpow (-((r : ℤ) - compTailWeight μ - ((a : ℤ) - 1))) /
              (c 1) ^ (r + 1 + compTailSum μ)) *
            ∏ i ∈ Finset.Icc 2 (r + 1), (c i ^ μ i / ((μ i).factorial : ℂ)) := rfl

/-- Integer-indexed extension of `taylorZeroCoeffF` returning `0` for `r < 0` (including
`F(x, -1, a) = 0`). -/
noncomputable def taylorZeroCoeffFInt (α : LogSurface) (c : ℕ → ℂ) (x : ℂ) (r : ℤ)
    (a : ℕ) : ℂ :=
  if r < 0 then 0 else taylorZeroCoeffF α c x r.toNat a

/-- Definitional formula for `taylorZeroCoeffFInt`. -/
theorem taylorZeroCoeffFInt_def (α : LogSurface) (c : ℕ → ℂ) (x : ℂ) (r : ℤ) (a : ℕ) :
    taylorZeroCoeffFInt α c x r a =
      if r < 0 then 0 else taylorZeroCoeffF α c x r.toNat a := rfl

@[simp, grind =]
theorem taylorZeroCoeffFInt_ofNat (α : LogSurface) (c : ℕ → ℂ) (x : ℂ) (r a : ℕ) :
    taylorZeroCoeffFInt α c x (r : ℤ) a = taylorZeroCoeffF α c x r a := by
  simp [taylorZeroCoeffFInt_def]

@[simp, grind =]
theorem taylorZeroCoeffFInt_of_neg (α : LogSurface) (c : ℕ → ℂ) (x : ℂ) {r : ℤ} (hr : r < 0)
    (a : ℕ) :
    taylorZeroCoeffFInt α c x r a = 0 := by
  simp [taylorZeroCoeffFInt_def, hr]

/-- Boundary convention $F(x, -1, a) = 0$. -/
theorem taylorZeroCoeffFInt_neg_one (α : LogSurface) (c : ℕ → ℂ) (x : ℂ) (a : ℕ) :
    taylorZeroCoeffFInt α c x (-1) a = 0 := by
  simp

/-- Base-case evaluation $F(x, 0, 1) = -\alpha^x / c_1$. -/
theorem taylorZeroCoeffF_zero_one (α : LogSurface) (c : ℕ → ℂ) (x : ℂ) :
    taylorZeroCoeffF α c x 0 1 = -(α.cpow x) / c 1 := by
  rw [taylorZeroCoeffF_def, compSeqFinset_zero, Finset.sum_singleton]
  have hwt : compTailWeight (0 : ℕ →₀ ℕ) = 0 := by simp [compTailWeight_def]
  have hsum : compTailSum (0 : ℕ →₀ ℕ) = 0 := by simp [compTailSum_def]
  simp [hwt, hsum, div_eq_mul_inv]

/-- Vanishing of `taylorZeroCoeffF` when `r + 1 < a`. -/
theorem taylorZeroCoeffF_of_lt (α : LogSurface) (c : ℕ → ℂ) (x : ℂ) {r a : ℕ}
    (hra : r + 1 < a) :
    taylorZeroCoeffF α c x r a = 0 := by
  rw [taylorZeroCoeffF_def]
  have hsum_zero :
      ∑ μ ∈ compSeqFinset r,
        (-1 : ℂ) ^ (μ 1) * zChoose x ((r : ℤ) - compTailWeight μ - ((a : ℤ) - 1)) *
          ((r + compTailSum μ).factorial : ℂ) *
          (α.cpow (-((r : ℤ) - compTailWeight μ - ((a : ℤ) - 1))) /
            (c 1) ^ (r + 1 + compTailSum μ)) *
          ∏ i ∈ Finset.Icc 2 (r + 1), (c i ^ μ i / ((μ i).factorial : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    have hk : (r : ℤ) - compTailWeight μ - ((a : ℤ) - 1) < 0 := by omega
    simp [zChoose_of_neg _ hk]
  rw [hsum_zero, mul_zero]

private lemma finprod_ge_two_eq_prod_Icc {c : ℕ → ℂ} {r : ℕ} {μ : ℕ →₀ ℕ}
    (hμ : μ ∈ compSeqFinset r) :
    (∏ᶠ (i) (_ : 2 ≤ i), (c i ^ μ i / ((μ i).factorial : ℂ))) =
      ∏ i ∈ Finset.Icc 2 (r + 1), (c i ^ μ i / ((μ i).factorial : ℂ)) := by
  refine finprod_cond_eq_prod_of_cond_iff (fun i ↦ c i ^ μ i / ((μ i).factorial : ℂ)) ?_
  intro i hi_ne
  have hi_supp : i ∈ μ.support := by
    by_contra hi_not
    rw [Finsupp.notMem_support_iff.mp hi_not] at hi_ne
    simp at hi_ne
  have hi_icc := (mem_compSeqFinset_iff.mp hμ).1 hi_supp
  rw [Finset.mem_Icc] at hi_icc ⊢
  omega

/-- The finite sum defining `taylorZeroCoeffF α c x r a` represents the convergent (`HasSum`)
infinite series over all compositions `μ : CompSeq r` when `1 ≤ a`. -/
theorem hasSum_taylorZeroCoeffF (α : LogSurface) (c : ℕ → ℂ) (x : ℂ) (r : ℕ)
    {a : ℕ} (ha : 1 ≤ a) :
    HasSum
      (fun μ : CompSeq r ↦
        (-(α.cpow x) / ((a - 1).factorial : ℂ)) *
          ((-1 : ℂ) ^ (μ.1 1) * zChoose x ((r : ℤ) - compTailWeight μ.1 - ((a : ℤ) - 1)) *
            ((r + compTailSum μ.1).factorial : ℂ) *
            (α.cpow (-((r : ℤ) - compTailWeight μ.1 - ((a : ℤ) - 1))) /
              (c 1) ^ (r + 1 + compTailSum μ.1)) *
            ∏ᶠ (i) (_ : 2 ≤ i), (c i ^ μ.1 i / ((μ.1 i).factorial : ℂ))))
      (taylorZeroCoeffF α c x r a) := by
  let g₀ : (ℕ →₀ ℕ) → ℂ := fun μ ↦
    (-(α.cpow x) / ((a - 1).factorial : ℂ)) *
      ((-1 : ℂ) ^ (μ 1) * zChoose x ((r : ℤ) - compTailWeight μ - ((a : ℤ) - 1)) *
        ((r + compTailSum μ).factorial : ℂ) *
        (α.cpow (-((r : ℤ) - compTailWeight μ - ((a : ℤ) - 1))) /
          (c 1) ^ (r + 1 + compTailSum μ)) *
        ∏ᶠ (i) (_ : 2 ≤ i), (c i ^ μ i / ((μ i).factorial : ℂ)))
  let g : CompSeq r → ℂ := fun μ ↦ g₀ μ.1
  let lift : { μ : ℕ →₀ ℕ // μ ∈ compSeqFinset r } → CompSeq r := fun μ ↦
    ⟨μ.1, by
      have hsub := (mem_compSeqFinset_iff.mp μ.2).1
      by_contra h0
      have h0mem : (0 : ℕ) ∈ μ.1.support := Finsupp.mem_support_iff.mpr h0
      have := Finset.mem_Icc.mp (hsub h0mem)
      omega, (mem_compSeqFinset_iff.mp μ.2).2⟩
  have hlift_inj : Function.Injective lift := fun x y h ↦
    Subtype.ext (congrArg (fun z : CompSeq r ↦ z.1) h)
  let S : Finset (CompSeq r) := (compSeqFinset r).attach.map ⟨lift, hlift_inj⟩
  have hzero_outside : ∀ μ : CompSeq r, μ ∉ S → g μ = 0 := by
    intro μ hμS
    have hnot : μ.1 ∉ compSeqFinset r := by
      intro hmem
      apply hμS
      refine Finset.mem_map.mpr ⟨⟨μ.1, hmem⟩, Finset.mem_attach _ _, ?_⟩
      exact Subtype.ext rfl
    have hwt : r < compTailWeight μ.1 := by
      by_contra hle
      exact hnot (μ.mem_compSeqFinset (not_lt.mp hle))
    have hk : (r : ℤ) - compTailWeight μ.1 - ((a : ℤ) - 1) < 0 := by omega
    simp [g, g₀, zChoose_of_neg _ hk]
  have hsum_eq : ∑ μ ∈ S, g μ = taylorZeroCoeffF α c x r a := by
    rw [Finset.sum_map]
    change ∑ μ ∈ (compSeqFinset r).attach, g₀ μ.1 = _
    rw [Finset.sum_attach (compSeqFinset r) g₀, taylorZeroCoeffF_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    simp only [g₀, finprod_ge_two_eq_prod_Icc hμ]
  rw [← hsum_eq]
  exact hasSum_sum_of_ne_finset_zero hzero_outside

/-- Infinite-series representation of `taylorZeroCoeffF α c x r a` over `CompSeq r` when
`1 ≤ a`. -/
theorem taylorZeroCoeffF_eq_tsum (α : LogSurface) (c : ℕ → ℂ) (x : ℂ) (r : ℕ)
    {a : ℕ} (ha : 1 ≤ a) :
    taylorZeroCoeffF α c x r a =
      (-(α.cpow x) / ((a - 1).factorial : ℂ)) *
        ∑' μ : CompSeq r,
          (-1 : ℂ) ^ (μ.1 1) * zChoose x ((r : ℤ) - compTailWeight μ.1 - ((a : ℤ) - 1)) *
            ((r + compTailSum μ.1).factorial : ℂ) *
            (α.cpow (-((r : ℤ) - compTailWeight μ.1 - ((a : ℤ) - 1))) /
              (c 1) ^ (r + 1 + compTailSum μ.1)) *
            ∏ᶠ (i) (_ : 2 ≤ i), (c i ^ μ.1 i / ((μ.1 i).factorial : ℂ)) := by
  rw [← (hasSum_taylorZeroCoeffF α c x r ha).tsum_eq, tsum_mul_left]

end TaylorZeroCoeffF

end Papers.arxiv_2103_07831
