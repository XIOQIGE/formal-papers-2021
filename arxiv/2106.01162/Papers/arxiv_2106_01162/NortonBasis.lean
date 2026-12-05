module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John McKay, Yang-Hui He, "Kashiwa Lectures
   on "New Approaches to the Monster"", arXiv:2106.01162 (v1), https://arxiv.org/abs/2106.01162.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.Adjoin.Basic
public import Papers.arxiv_2106_01162.Defs

import Mathlib.NumberTheory.Divisors

/-!
# Replicability, Cummins's Reduction, Norton's Basis Theorem, and Norton's Conjecture

This module formalizes §3.1, §3.2, and §3.4 of John McKay and Yang-Hui He,
*Kashiwa Lectures on "New Approaches to the Monster"* (`arXiv:2106.01162v1`), under standard Lean
axioms:

1. **Formal twisted Hecke replication and Norton's $(\gcd, \mathrm{lcm})$ condition**: exact
   $q$-expansion coefficients of `twistedHeckeLaurent` on normalized simple-pole Laurent series,
   equivalence with `ModularForm.IsReplicable`, and uniqueness of `ModularForm.replicateCoeff`.
2. **Cummins's reduction lemma and exactness of Norton's 12-element basis**: all four cases of
   Cummins's proof together with the finite non-reducibility converse on
   $B = \{1, 2, 3, 4, 5, 7, 8, 9, 11, 17, 19, 23\}$.
3. **Norton's Basis Theorem**: universal rational polynomials in the 12 basis variables expressing
   every coefficient $c_k$ ($k \ge 1$) of a replicable sequence, illustrated by
   $c_6 = c_4 + c_1 c_2$.
4. **Elastica symmetry of Norton's basis**: Matsutani's reflection symmetry
   $k \in B \iff 23 - k \notin B$ on $\{0, \dots, 23\} \setminus \{4, 10, 13, 19\}$.
5. **Norton's Conjecture and modular fictions**: unit modular fictions $c \in \{0, -1, 1\}$,
   separation of the finite-order hypothesis via $q^{-1} + 2q$, and the genus-zero principal
   modulus property of $j_0 = j - 744$.

## Main declarations

- `Papers.arxiv_2106_01162.coeff_twistedHeckeLaurent_of_simplePole`,
  `Papers.arxiv_2106_01162.twistedHeckeLaurent_eq_faber_iff`,
  `Papers.arxiv_2106_01162.eq_replicateCoeff_of_twistedHeckeLaurent_eq_faber`
- `Papers.arxiv_2106_01162.HasCumminsReduction`, `Papers.arxiv_2106_01162.cummins_reduction`,
  `Papers.arxiv_2106_01162.cummins_reduction_iff`
- `Papers.arxiv_2106_01162.exists_mvPolynomial_nortonGrunsky`,
  `Papers.arxiv_2106_01162.norton_basis_theorem`,
  `Papers.arxiv_2106_01162.norton_basis_adjoin`,
  `Papers.arxiv_2106_01162.norton_basis_coeff_six`
- `Papers.arxiv_2106_01162.nortonBasis_symmetry`
- `Papers.arxiv_2106_01162.nortonConjecture_unit_fictions_replicable`,
  `Papers.arxiv_2106_01162.nortonConjecture_fiction_two_separates_finite_order`,
  `Papers.arxiv_2106_01162.nortonConjecture_jNormalized_genusZero`

## Source correspondence

- `kashiwa-lect.tex` (`arXiv:2106.01162v1`):
  - §3.1 (Eq. (20), L785, L825–837, L859–876): twisted Hecke replication equivalence
  - §3.1 (L884–907): Cummins's reduction lemma, exactness of $B$, and Norton's Basis Theorem
  - §3.2 (L914–931): Elastica symmetry of $B$
  - §3.4 (L1025–1041): Norton's Conjecture, modular fictions, and $j_0$
-/

public section

open scoped LaurentSeries Polynomial

namespace Papers.arxiv_2106_01162

universe u

/-! ### Formal Twisted Hecke Replication and Norton's $(\gcd, \mathrm{lcm})$ Condition -/

section TwistedHeckeReplication

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Nonpositive $q$-coefficients of `twistedHeckeLaurent` on normalized simple-pole Laurent
series: the $q^{-n}$ coefficient is $n^{-1}$ and all other coefficients of exponent $m \le 0$
vanish. -/
theorem coeff_twistedHeckeLaurent_of_simplePole_of_nonpos (h : ℕ → ℕ → R)
    (hh0 : ∀ k, h k 0 = 0) {n : ℕ} (hn : 1 ≤ n) {m : ℤ} (hm : m ≤ 0) :
    (twistedHeckeLaurent n (fun a ↦ LaurentSeries.simplePoleLaurent (h a))).coeff m =
      if m = -(n : ℤ) then algebraMap ℚ R (n : ℚ)⁻¹ else 0 := by
  have hzero (a : ℕ) (ha : a ∈ n.divisors) (hne : ¬ (a = n ∧ m = -(n : ℤ))) :
      (((n / a : ℕ) : R) • adamsVLaurent a
        (atkinULaurent (n / a) (LaurentSeries.simplePoleLaurent (h a)))).coeff m = 0 := by
    have ha_dvd : a ∣ n := (Nat.mem_divisors.mp ha).1
    have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd (by omega)
    have hna_pos : 0 < n / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha_pos
    rw [HahnSeries.coeff_smul, smul_eq_mul, coeff_adamsVLaurent ha_pos]
    split_ifs with hdvd
    · rw [coeff_atkinULaurent hna_pos]
      rcases eq_or_lt_of_le hm with rfl | hm_neg
      · simp [LaurentSeries.coeff_simplePoleLaurent_zero, hh0]
      · have hmul_a : (a : ℤ) * (m / (a : ℤ)) = m := Int.mul_ediv_cancel' hdvd
        have hmul_n : (a : ℤ) * ((n / a : ℕ) : ℤ) = (n : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' ha_dvd
        have hna_z : (1 : ℤ) ≤ ((n / a : ℕ) : ℤ) := by exact_mod_cast hna_pos
        have hq_neg : m / (a : ℤ) ≤ -1 := by nlinarith
        have hprod_le : ((n / a : ℕ) : ℤ) * (m / (a : ℤ)) ≤ -1 := by nlinarith
        have hprod_ne : ((n / a : ℕ) : ℤ) * (m / (a : ℤ)) ≠ -1 := fun h1 ↦ by
          have hna_eq : ((n / a : ℕ) : ℤ) = 1 := by nlinarith
          have hq_eq : m / (a : ℤ) = -1 := by nlinarith
          have ha_eq : a = n := by rw [hna_eq, mul_one] at hmul_n; exact_mod_cast hmul_n
          exact hne ⟨ha_eq, by nlinarith⟩
        have hlt : ((n / a : ℕ) : ℤ) * (m / (a : ℤ)) < -1 := lt_of_le_of_ne hprod_le hprod_ne
        rw [LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one _ hlt, mul_zero]
    · rw [mul_zero]
  rw [twistedHeckeLaurent_def, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_sum]
  by_cases hmn : m = -(n : ℤ)
  · subst hmn
    have hsum :
        ∑ a ∈ n.divisors,
            (((n / a : ℕ) : R) • adamsVLaurent a
              (atkinULaurent (n / a) (LaurentSeries.simplePoleLaurent (h a)))).coeff (-(n : ℤ)) =
          1 := by
      rw [Finset.sum_eq_single n]
      · have hn_pos : 0 < n := by omega
        have hdiv : n / n = 1 := Nat.div_self hn_pos
        have hdvd : (n : ℤ) ∣ -(n : ℤ) := ⟨-1, by ring⟩
        have hquot : (-(n : ℤ)) / (n : ℤ) = -1 := by
          rw [Int.neg_ediv_of_dvd (dvd_refl _), Int.ediv_self (by omega)]
        rw [HahnSeries.coeff_smul, smul_eq_mul, coeff_adamsVLaurent hn_pos]
        simp [hdvd, hdiv, hquot, LaurentSeries.coeff_simplePoleLaurent_neg_one]
      · intro a ha han
        exact hzero a ha (fun h ↦ han h.1)
      · intro hn_mem
        exact absurd (Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩) hn_mem
    rw [hsum, mul_one, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hmn h).elim),
      Finset.sum_eq_zero fun a ha ↦ hzero a ha (fun h ↦ hmn h.2), mul_zero]

/-- Positive $q$-coefficients of `twistedHeckeLaurent` on simple-pole Laurent series: for
$m, n \ge 1$, the $q^m$ coefficient is $\sum_{d \mid \gcd(m, n)} d^{-1} h_{m n / d^2}^{(d)}$. -/
theorem coeff_twistedHeckeLaurent_of_simplePole_natCast (h : ℕ → ℕ → R)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (twistedHeckeLaurent n (fun a ↦ LaurentSeries.simplePoleLaurent (h a))).coeff (m : ℤ) =
      ∑ d ∈ (Nat.gcd m n).divisors, algebraMap ℚ R (d : ℚ)⁻¹ * h d (m * n / d ^ 2) := by
  rw [twistedHeckeLaurent_def, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_sum,
    Finset.mul_sum]
  have hsub : (Nat.gcd m n).divisors ⊆ n.divisors := fun d hd ↦
    Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 (Nat.gcd_dvd_right m n), by omega⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_gcd : d ∣ Nat.gcd m n := (Nat.mem_divisors.mp hd).1
    have hd_m : d ∣ m := dvd_trans hd_gcd (Nat.gcd_dvd_left m n)
    have hd_n : d ∣ n := dvd_trans hd_gcd (Nat.gcd_dvd_right m n)
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_n (by omega)
    have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_n) hd_pos
    have hdvd_int : (d : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hd_m
    rw [HahnSeries.coeff_smul, smul_eq_mul, coeff_adamsVLaurent hd_pos]
    simp only [hdvd_int, ↓reduceIte, coeff_atkinULaurent hnd_pos]
    have hidx : ((n / d : ℕ) : ℤ) * ((m : ℤ) / (d : ℤ)) = ((m * n / d ^ 2 : ℕ) : ℤ) := by
      have hdiv_int : (m : ℤ) / (d : ℤ) = ((m / d : ℕ) : ℤ) := by
        exact_mod_cast (rfl : m / d = m / d)
      rw [hdiv_int]
      norm_cast
      rcases hd_m with ⟨km, rfl⟩
      rcases hd_n with ⟨kn, rfl⟩
      have hd2_pos : 0 < d * d := Nat.mul_pos hd_pos hd_pos
      calc
        d * kn / d * (d * km / d) = kn * km := by
          rw [Nat.mul_div_right _ hd_pos, Nat.mul_div_right _ hd_pos]
        _ = d * km * (d * kn) / d ^ 2 := by
          rw [sq, show d * km * (d * kn) = (d * d) * (kn * km) by ring,
            Nat.mul_div_right _ hd2_pos]
    rw [hidx, LaurentSeries.coeff_simplePoleLaurent_natCast, ← mul_assoc]
    congr 1
    have hrat : (n : ℚ)⁻¹ * ((n / d : ℕ) : ℚ) = (d : ℚ)⁻¹ := by
      have hmul : (d : ℚ) * ((n / d : ℕ) : ℚ) = (n : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' hd_n
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hd_ne, hn_ne]; linarith
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, hrat]
  · intro a ha ha_not
    have ha_dvd_n : a ∣ n := (Nat.mem_divisors.mp ha).1
    have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd_n (by omega)
    have ha_not_m : ¬ a ∣ m := fun ha_m ↦ ha_not <|
      Nat.mem_divisors.mpr ⟨Nat.dvd_gcd ha_m ha_dvd_n,
        (Nat.gcd_pos_of_pos_left n (by omega)).ne'⟩
    have ha_not_int : ¬ ((a : ℤ) ∣ (m : ℤ)) := fun h ↦ ha_not_m (Int.natCast_dvd_natCast.mp h)
    rw [HahnSeries.coeff_smul, smul_eq_mul, coeff_adamsVLaurent ha_pos]
    simp [ha_not_int]

/-- Exact $q^m$-coefficient formula for `twistedHeckeLaurent` on normalized simple-pole Laurent
series over all $m \in \mathbb{Z}$: $0$ for $m < -n$ and $-n < m \le 0$, $n^{-1}$ for $m = -n$,
and $\sum_{d \mid \gcd(m, n)} d^{-1} h_{mn/d^2}^{(d)}$ for $m \ge 1$. -/
theorem coeff_twistedHeckeLaurent_of_simplePole (h : ℕ → ℕ → R) (hh0 : ∀ k, h k 0 = 0)
    {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    (twistedHeckeLaurent n (fun a ↦ LaurentSeries.simplePoleLaurent (h a))).coeff m =
      if m = -(n : ℤ) then algebraMap ℚ R (n : ℚ)⁻¹
      else if 1 ≤ m then
        ∑ d ∈ (Nat.gcd m.toNat n).divisors,
          algebraMap ℚ R (d : ℚ)⁻¹ * h d (m.toNat * n / d ^ 2)
      else 0 := by
  by_cases hm_pos : 1 ≤ m
  · have hmn : m ≠ -(n : ℤ) := by omega
    simp only [hmn, ↓reduceIte, hm_pos]
    have hm_cast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
    conv_lhs => rw [← hm_cast]
    exact coeff_twistedHeckeLaurent_of_simplePole_natCast h hn (by omega)
  · rw [coeff_twistedHeckeLaurent_of_simplePole_of_nonpos h hh0 hn (by omega)]
    split_ifs <;> simp_all

/-- If $c$ is replicable, then its replicate family `ModularForm.replicateCoeff c` satisfies
$\widehat{T}_n(f) = \frac{1}{n} F_n(f)$ for every $n \ge 1$. -/
theorem twistedHeckeLaurent_replicateCoeff_eq_faber {c : ℕ → R}
    (hrep : ModularForm.IsReplicable c) {n : ℕ} (hn : 1 ≤ n) :
    twistedHeckeLaurent n
        (fun a ↦ LaurentSeries.simplePoleLaurent (ModularForm.replicateCoeff c a)) =
      (algebraMap ℚ R (n : ℚ)⁻¹) •
        ((Polynomial.faberPoly c n).eval₂ HahnSeries.C (LaurentSeries.simplePoleLaurent c)) := by
  ext m
  rw [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases hm : m ≤ 0
  · rw [coeff_twistedHeckeLaurent_of_simplePole_of_nonpos _ (ModularForm.replicateCoeff_zero c)
      hn hm, Polynomial.coeff_eval₂_faberPoly_simplePoleLaurent_of_nonpos c n hm]
    split_ifs <;> simp
  · have hm_cast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
    have hm_nat : 1 ≤ m.toNat := by omega
    rw [← hm_cast, coeff_twistedHeckeLaurent_of_simplePole_natCast _ hn hm_nat,
      ← Polynomial.grunskyCoeff_def c n m.toNat, ← ModularForm.nortonGrunsky_def c m.toNat n]
    exact (ModularForm.nortonGrunsky_eq_sum_replicateCoeff hrep hm_nat hn).symm

/-- Converse and uniqueness of replicates: if $c_0 = 0$ and a normalized family $h$ satisfies
$\widehat{T}_n(f) = \frac{1}{n} F_n(f)$ for all $n \ge 1$, then $c$ is replicable and
$h_k(i) = h_i^{(k)}$ for all $k \ge 1$ and $i \in \mathbb{N}$. -/
theorem eq_replicateCoeff_of_twistedHeckeLaurent_eq_faber {c : ℕ → R} (hc0 : c 0 = 0)
    (h : ℕ → ℕ → R) (hh0 : ∀ k, h k 0 = 0)
    (heq : ∀ ⦃n : ℕ⦄, 1 ≤ n →
      twistedHeckeLaurent n (fun a ↦ LaurentSeries.simplePoleLaurent (h a)) =
        (algebraMap ℚ R (n : ℚ)⁻¹) •
          ((Polynomial.faberPoly c n).eval₂ HahnSeries.C (LaurentSeries.simplePoleLaurent c))) :
    ModularForm.IsReplicable c ∧
      ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ i : ℕ, h k i = ModularForm.replicateCoeff c k i := by
  have hsum : ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n →
      ModularForm.nortonGrunsky c m n =
        ∑ d ∈ (Nat.gcd m n).divisors, algebraMap ℚ R (d : ℚ)⁻¹ * h d (m * n / d ^ 2) := by
    intro m n hm hn
    have hcoeff := congrArg (fun s : R⸨X⸩ ↦ s.coeff (m : ℤ)) (heq hn)
    rw [coeff_twistedHeckeLaurent_of_simplePole_natCast h hn hm,
      HahnSeries.coeff_smul, smul_eq_mul, ← Polynomial.grunskyCoeff_def c n m,
      ← ModularForm.nortonGrunsky_def c m n] at hcoeff
    exact hcoeff.symm
  obtain ⟨hrep, huniq⟩ := ModularForm.isReplicable_of_exists_replicate_sum hc0 h hsum
  refine ⟨hrep, fun k hk i ↦ ?_⟩
  rcases eq_or_ne i 0 with rfl | hi
  · rw [hh0 k, ModularForm.replicateCoeff_zero]
  · exact huniq hk (Nat.pos_of_ne_zero hi)

/-- Equivalence of Norton's $(\gcd, \mathrm{lcm})$ replicability condition and the formal twisted
Hecke Faber equation $\widehat{T}_n(f) = \frac{1}{n} F_n(f)$ for all $n \ge 1$. -/
theorem twistedHeckeLaurent_eq_faber_iff {c : ℕ → R} (hc0 : c 0 = 0) :
    ModularForm.IsReplicable c ↔
      ∃ h : ℕ → ℕ → R, (∀ k, h k 0 = 0) ∧
        ∀ ⦃n : ℕ⦄, 1 ≤ n →
          twistedHeckeLaurent n (fun a ↦ LaurentSeries.simplePoleLaurent (h a)) =
            (algebraMap ℚ R (n : ℚ)⁻¹) •
              ((Polynomial.faberPoly c n).eval₂ HahnSeries.C
                (LaurentSeries.simplePoleLaurent c)) :=
  ⟨fun hrep ↦ ⟨ModularForm.replicateCoeff c, ModularForm.replicateCoeff_zero c,
      fun _ hn ↦ twistedHeckeLaurent_replicateCoeff_eq_faber hrep hn⟩,
    fun ⟨h, hh0, heq⟩ ↦ (eq_replicateCoeff_of_twistedHeckeLaurent_eq_faber hc0 h hh0 heq).1⟩

end TwistedHeckeReplication

/-! ### Cummins's Reduction Lemma and Exactness of Norton's Basis -/

/-- A positive integer $N$ admits a *Cummins reduction* if there exist positive integers
$m, n, m', n' \ge 1$ with $m + n = N$, $\mathrm{lcm}(m, n) = \mathrm{lcm}(m', n')$,
$\gcd(m, n) = \gcd(m', n')$, and $m' + n' < m + n$. -/
def HasCumminsReduction (N : ℕ) : Prop :=
  ∃ m n m' n' : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ 1 ≤ m' ∧ 1 ≤ n' ∧
    m + n = N ∧ Nat.lcm m n = Nat.lcm m' n' ∧ Nat.gcd m n = Nat.gcd m' n' ∧ m' + n' < m + n

/-- Explicit defining characterization of `HasCumminsReduction`. -/
theorem hasCumminsReduction_def (N : ℕ) :
    HasCumminsReduction N ↔
      ∃ m n m' n' : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ 1 ≤ m' ∧ 1 ≤ n' ∧
        m + n = N ∧ Nat.lcm m n = Nat.lcm m' n' ∧ Nat.gcd m n = Nat.gcd m' n' ∧
        m' + n' < m + n := Iff.rfl

/-- Scaling invariance of Cummins reductions: if $N$ admits a Cummins reduction and $k \ge 1$,
then $k N$ also admits a Cummins reduction. -/
theorem hasCumminsReduction_mul {N k : ℕ} (hN : HasCumminsReduction N) (hk : 1 ≤ k) :
    HasCumminsReduction (k * N) := by
  rcases hN with ⟨m, n, m', n', hm, hn, hm', hn', hsum, hlcm, hgcd, hlt⟩
  refine ⟨k * m, k * n, k * m', k * n', by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by rw [← mul_add, hsum], by rw [Nat.lcm_mul_left, Nat.lcm_mul_left, hlcm],
    by rw [Nat.gcd_mul_left, Nat.gcd_mul_left, hgcd],
    by rw [← mul_add, ← mul_add]; exact Nat.mul_lt_mul_of_pos_left hlt (by omega)⟩

/-- Helper: every positive natural number decomposes as $2^r \cdot u$ with $u$ odd. -/
private lemma exists_two_pow_mul_odd : ∀ k : ℕ, 0 < k → ∃ r u : ℕ, Odd u ∧ k = 2 ^ r * u := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases heven : 2 ∣ k
    · rcases heven with ⟨q, rfl⟩
      obtain ⟨r, u, hu, hq_eq⟩ := ih q (by omega) (by omega)
      exact ⟨r + 1, u, hu, by rw [hq_eq, pow_succ']; ring⟩
    · exact ⟨0, k, Nat.odd_iff.mpr (by omega), by simp⟩

/-- Helper: equal products and equal gcds imply equal lcms when $m \ge 1$. -/
private lemma lcm_eq_of_mul_eq_of_gcd_eq {m n m' n' : ℕ} (hm : 1 ≤ m)
    (hmul : m * n = m' * n') (hgcd : Nat.gcd m n = Nat.gcd m' n') :
    Nat.lcm m n = Nat.lcm m' n' := by
  have hgcd_pos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n (by omega)
  have h1 : Nat.gcd m n * Nat.lcm m n = Nat.gcd m n * Nat.lcm m' n' := by
    calc
      Nat.gcd m n * Nat.lcm m n = m * n := Nat.gcd_mul_lcm m n
      _ = m' * n' := hmul
      _ = Nat.gcd m' n' * Nat.lcm m' n' := (Nat.gcd_mul_lcm m' n').symm
      _ = Nat.gcd m n * Nat.lcm m' n' := by rw [hgcd]
  exact Nat.eq_of_mul_eq_mul_left hgcd_pos h1

/-- Base power-of-two Cummins reduction: $16$ reduces via $(1, 15) \mapsto (3, 5)$. -/
theorem hasCumminsReduction_sixteen : HasCumminsReduction 16 :=
  ⟨1, 15, 3, 5, by omega, by omega, by omega, by omega, rfl, by decide, by decide, by omega⟩

/-- Power-of-two case of Cummins's reduction: every $2^k$ with $k \ge 4$ admits a Cummins
reduction. -/
theorem hasCumminsReduction_two_pow {k : ℕ} (hk : 4 ≤ k) : HasCumminsReduction (2 ^ k) := by
  have heq : 2 ^ k = 2 ^ (k - 4) * 16 := by
    rw [show k = (k - 4) + 4 by omega, pow_add]; norm_num
  rw [heq]
  exact hasCumminsReduction_mul hasCumminsReduction_sixteen (Nat.one_le_pow _ _ (by omega))

/-- Odd case $N = 2^a + 1$ ($a \ge 4$) of Cummins's reduction: $(2^a - 2, 3) \mapsto
(2^{a-1} - 1, 6)$. -/
theorem hasCumminsReduction_two_pow_add_one {a : ℕ} (ha : 4 ≤ a) :
    HasCumminsReduction (2 ^ a + 1) := by
  have hpow : 8 ≤ 2 ^ (a - 1) := by
    have : 2 ^ 3 ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hpow_a : 2 ^ a = 2 * 2 ^ (a - 1) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
  let u := 2 ^ (a - 1) - 1
  have hu_ge : 7 ≤ u := by omega
  have hu_odd : Odd u := by
    have heven : Even (2 ^ (a - 1)) :=
      ⟨2 ^ (a - 2), by rw [show a - 1 = (a - 2) + 1 by omega, pow_succ']; ring⟩
    rcases heven with ⟨t, ht⟩
    exact ⟨t - 1, by omega⟩
  have hgcd : Nat.gcd (2 * u) 3 = Nat.gcd u 6 := by
    have hcop23 : Nat.Coprime 2 3 := by decide
    have hcop2u : Nat.Coprime 2 u := Nat.coprime_two_left.mpr hu_odd
    calc
      Nat.gcd (2 * u) 3 = Nat.gcd u 3 := hcop23.gcd_mul_left_cancel u
      _ = Nat.gcd u (2 * 3) := (hcop2u.gcd_mul_left_cancel_right 3).symm
      _ = Nat.gcd u 6 := by norm_num
  have hm_eq : 2 ^ a - 2 = 2 * u := by omega
  refine ⟨2 ^ a - 2, 3, u, 6, by omega, by omega, by omega, by omega, by omega, ?_, ?_, by omega⟩
  · rw [hm_eq]; exact lcm_eq_of_mul_eq_of_gcd_eq (by omega) (by ring) hgcd
  · rw [hm_eq]; exact hgcd

/-- General odd case of Cummins's reduction: every odd $N \ge 3$ not of the form $2^a + 1$
reduces via $N - 1 = 2^r u$ ($r \ge 1$, $u \ge 3$ odd) with $(m, n) = (N - 1, 1)$ and
$(m', n') = (u, 2^r)$. -/
theorem hasCumminsReduction_odd_ne_two_pow_add_one {N : ℕ} (hodd : Odd N) (hN : 3 ≤ N)
    (hne : ∀ a : ℕ, N ≠ 2 ^ a + 1) : HasCumminsReduction N := by
  obtain ⟨r, u, hu_odd, heq⟩ := exists_two_pow_mul_odd (N - 1) (by omega)
  have hr_ge : 1 ≤ r := by
    by_contra hr0
    have hr : r = 0 := by omega
    rw [hr, pow_zero, one_mul] at heq
    rcases hodd with ⟨t, ht⟩; rcases hu_odd with ⟨s, hs⟩; omega
  have hpow_ge : 2 ≤ 2 ^ r := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr_ge; omega
  have hu_ge : 3 ≤ u := by
    rcases hu_odd with ⟨s, hs⟩
    by_contra hlt
    have hu1 : u = 1 := by omega
    rw [hu1, mul_one] at heq
    exact hne r (by omega)
  have hcop : Nat.Coprime u (2 ^ r) :=
    ((Nat.coprime_two_left.mpr hu_odd).symm).pow_right r
  have hgcd : Nat.gcd (N - 1) 1 = Nat.gcd u (2 ^ r) := by
    rw [Nat.gcd_one_right, hcop.gcd_eq_one]
  refine ⟨N - 1, 1, u, 2 ^ r, by omega, by omega, by omega, by omega, by omega, ?_, hgcd, ?_⟩
  · exact lcm_eq_of_mul_eq_of_gcd_eq (by omega) (by rw [mul_one, heq, mul_comm]) hgcd
  · have hlt_mul : u + 2 ^ r < 2 ^ r * u + 1 := by nlinarith
    omega

/-- Odd-integer synthesis combining the $2^a + 1$ and general odd cases of Cummins's proof. -/
private lemma hasCumminsReduction_odd {N : ℕ} (hodd : Odd N) (hN : 3 ≤ N)
    (hnotB : N - 1 ∉ nortonBasis) : HasCumminsReduction N := by
  by_cases hpow : ∃ a : ℕ, N = 2 ^ a + 1
  · rcases hpow with ⟨a, rfl⟩
    have ha4 : 4 ≤ a := by
      by_contra hlt
      have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases ha_cases with rfl | rfl | rfl | rfl
      all_goals first | omega | exact hnotB (by simp [mem_nortonBasis_iff])
    exact hasCumminsReduction_two_pow_add_one ha4
  · push Not at hpow
    exact hasCumminsReduction_odd_ne_two_pow_add_one hodd hN hpow

/-- Even non-power-of-two case of Cummins's reduction: every even $N \ge 2$ that is not a power
of $2$ and satisfies $N - 1 \notin B$ admits a Cummins reduction, covering $40, 36, 72$ and
scaling from smaller reducible odd or power-of-two factors. -/
theorem hasCumminsReduction_even_non_pow_two {N : ℕ} (heven : Even N) (hN : 2 ≤ N)
    (hnpow : ∀ k : ℕ, N ≠ 2 ^ k) (hnotB : N - 1 ∉ nortonBasis) : HasCumminsReduction N := by
  obtain ⟨r, u, hu_odd, hdecomp⟩ := exists_two_pow_mul_odd N (by omega)
  have hr_ge : 1 ≤ r := by
    by_contra hr0
    have hr : r = 0 := by omega
    rw [hr, pow_zero, one_mul] at hdecomp
    rcases heven with ⟨t, ht⟩; rcases hu_odd with ⟨s, hs⟩; omega
  have hu_ge : 3 ≤ u := by
    rcases hu_odd with ⟨s, hs⟩
    by_contra hlt
    have hu1 : u = 1 := by omega
    rw [hu1, mul_one] at hdecomp; exact hnpow r hdecomp
  by_cases hr4 : 4 ≤ r
  · rw [hdecomp, mul_comm]
    exact hasCumminsReduction_mul (hasCumminsReduction_two_pow hr4) (by omega)
  · by_cases hu_small : u = 3 ∨ u = 5 ∨ u = 9
    · have h40 : HasCumminsReduction 40 :=
        ⟨1, 39, 3, 13, by omega, by omega, by omega, by omega,
          rfl, by decide, by decide, by omega⟩
      have h36 : HasCumminsReduction 36 :=
        ⟨1, 35, 5, 7, by omega, by omega, by omega, by omega, rfl, by decide, by decide, by omega⟩
      have h72 : HasCumminsReduction 72 := by
        simpa using hasCumminsReduction_mul h36 (k := 2) (by omega)
      have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hr_cases with rfl | rfl | rfl <;> rcases hu_small with rfl | rfl | rfl
      all_goals
        rw [hdecomp] at hnotB ⊢
        first | exact h36 | exact h40 | exact h72 |
          exact (hnotB (by simp [mem_nortonBasis_iff])).elim
    · have hu_notB : u - 1 ∉ nortonBasis := by
        rw [mem_nortonBasis_iff]; rcases hu_odd with ⟨s, hs⟩; omega
      rw [hdecomp]
      exact hasCumminsReduction_mul (hasCumminsReduction_odd hu_odd hu_ge hu_notB)
        (Nat.one_le_pow _ _ (by omega))

/-- Cummins's Reduction Lemma: every integer $N \ge 2$ with $N - 1 \notin B$ admits a Cummins
reduction. -/
theorem cummins_reduction (N : ℕ) (hN : 2 ≤ N) (hnotB : N - 1 ∉ nortonBasis) :
    HasCumminsReduction N := by
  by_cases heven : Even N
  · by_cases hpow : ∃ k : ℕ, N = 2 ^ k
    · rcases hpow with ⟨k, rfl⟩
      have hk4 : 4 ≤ k := by
        by_contra hlt
        have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk_cases with rfl | rfl | rfl | rfl
        all_goals first | omega | exact hnotB (by simp [mem_nortonBasis_iff])
      exact hasCumminsReduction_two_pow hk4
    · push Not at hpow
      exact hasCumminsReduction_even_non_pow_two heven hN hpow hnotB
  · have hodd : Odd N := Nat.not_even_iff_odd.mp heven
    exact hasCumminsReduction_odd hodd (by rcases hodd with ⟨t, ht⟩; omega) hnotB

/-- Finite bounded sufficient criterion for non-existence of a Cummins reduction at $N$. -/
private lemma not_hasCumminsReduction_of_bounded (N : ℕ)
    (hcheck : ∀ m : Fin (N / 2 + 1), ∀ m' : Fin (N / 2 + 1),
      1 ≤ m.1 → 1 ≤ m'.1 →
      m'.1 ∣ m.1 * (N - m.1) →
      Nat.gcd m.1 (N - m.1) = Nat.gcd m'.1 (m.1 * (N - m.1) / m'.1) →
      N ≤ m'.1 + m.1 * (N - m.1) / m'.1) :
    ¬ HasCumminsReduction N := by
  rintro ⟨m, n, m', n', hm, hn, hm', hn', hsum, hlcm, hgcd, hlt⟩
  have hord : ∀ a b : ℕ, Nat.gcd (min a b) (max a b) = Nat.gcd a b ∧ min a b * max a b = a * b :=
    fun a b ↦ by
      rcases le_total a b with h | h
      · rw [min_eq_left h, max_eq_right h]; exact ⟨rfl, rfl⟩
      · rw [min_eq_right h, max_eq_left h, Nat.gcd_comm, mul_comm]; exact ⟨rfl, rfl⟩
  let m₁ := min m n; let n₁ := max m n
  let m₁' := min m' n'; let n₁' := max m' n'
  have ⟨hgcd1, hmul1⟩ := hord m n
  have ⟨hgcd1', hmul1'⟩ := hord m' n'
  have hsum1 : m₁ + n₁ = N := by dsimp [m₁, n₁]; omega
  have hsum1' : m₁' + n₁' = m' + n' := by dsimp [m₁', n₁']; omega
  have hm1_le : m₁ ≤ n₁ := min_le_max
  have hm1'_le : m₁' ≤ n₁' := min_le_max
  have hn1_eq : N - m₁ = n₁ := by omega
  have hprod : m₁ * (N - m₁) = m₁' * n₁' := by
    rw [hn1_eq, hmul1, hmul1', ← Nat.gcd_mul_lcm m n, ← Nat.gcd_mul_lcm m' n', hgcd, hlcm]
  have hm1_pos : 1 ≤ m₁ := by dsimp [m₁]; omega
  have hm1'_pos : 1 ≤ m₁' := by dsimp [m₁']; omega
  have hdvd : m₁' ∣ m₁ * (N - m₁) := ⟨n₁', hprod⟩
  have hquot : m₁ * (N - m₁) / m₁' = n₁' := by rw [hprod, Nat.mul_div_right _ (by omega)]
  have hgcd_eq : Nat.gcd m₁ (N - m₁) = Nat.gcd m₁' (m₁ * (N - m₁) / m₁') := by
    rw [hquot, hn1_eq, hgcd1, hgcd1', hgcd]
  have hbound := hcheck ⟨m₁, by omega⟩ ⟨m₁', by omega⟩ hm1_pos hm1'_pos hdvd hgcd_eq
  dsimp only at hbound
  rw [hquot] at hbound
  omega

/-- Exactness of Norton's basis: for every $N \ge 2$, $N$ admits a Cummins reduction if and only
if $N - 1 \notin B = \{1, 2, 3, 4, 5, 7, 8, 9, 11, 17, 19, 23\}$. -/
theorem cummins_reduction_iff (N : ℕ) (hN : 2 ≤ N) :
    HasCumminsReduction N ↔ N - 1 ∉ nortonBasis := by
  refine ⟨fun hred hmem ↦ ?_, cummins_reduction N hN⟩
  rw [mem_nortonBasis_iff] at hmem
  have hcases :
      N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 8 ∨
        N = 9 ∨ N = 10 ∨ N = 12 ∨ N = 18 ∨ N = 20 ∨ N = 24 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact not_hasCumminsReduction_of_bounded _ (by decide) hred

/-! ### Norton's Basis Theorem -/

/-- Universal Grunsky polynomial $h_{r,s}(X) \in \mathbb{Q}[X_0, X_1, \dots]$. -/
private noncomputable def univGrunsky (r s : ℕ) : MvPolynomial ℕ ℚ :=
  ModularForm.nortonGrunsky (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ) r s

/-- Variables appearing in $h_{r,s}(X) - X_{r+s-1}$ lie strictly between $1$ and $r + s - 1$. -/
private lemma vars_univGrunsky_sub_X :
    ∀ d : ℕ, ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → r + s = d →
      ∀ v ∈ (univGrunsky r s - MvPolynomial.X (r + s - 1)).vars, 1 ≤ v ∧ v < r + s - 1 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro r s hr hs hd v hv
    have hrec := ModularForm.nortonGrunsky_rec
      (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ) hr hs
    have hsub :
        univGrunsky r s - MvPolynomial.X (r + s - 1) =
          MvPolynomial.C ((r + s : ℕ) : ℚ)⁻¹ *
            ∑ m ∈ Finset.Icc 1 (r - 1), ∑ n ∈ Finset.Icc 1 (s - 1),
              MvPolynomial.X (m + n - 1) * MvPolynomial.C ((r + s - m - n : ℕ) : ℚ) *
                univGrunsky (r - m) (s - n) := by
      rw [univGrunsky, hrec, add_sub_cancel_left]; rfl
    rw [hsub] at hv
    have hv1 := MvPolynomial.vars_mul _ _ hv
    rw [MvPolynomial.vars_C, Finset.empty_union] at hv1
    rcases Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hv1) with ⟨m, hm, hvm⟩
    rcases Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hvm) with ⟨n, hn, hvmn⟩
    rw [Finset.mem_Icc] at hm hn
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hvmn) with hv_left | hv_right
    · have hv5 := MvPolynomial.vars_mul _ _ hv_left
      rw [MvPolynomial.vars_C, Finset.union_empty, MvPolynomial.vars_X,
        Finset.mem_singleton] at hv5
      subst hv5; omega
    · have hdecomp :
          univGrunsky (r - m) (s - n) = MvPolynomial.X ((r - m) + (s - n) - 1) +
            (univGrunsky (r - m) (s - n) - MvPolynomial.X ((r - m) + (s - n) - 1)) := by ring
      rw [hdecomp] at hv_right
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hv_right) with hvX | hvQ
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvX; subst hvX; omega
      · have hih := ih ((r - m) + (s - n)) (by omega) (r - m) (s - n)
          (by omega) (by omega) rfl v hvQ
        omega

/-- Variables appearing in $h_{r,s}(X)$ lie in $[1, r + s - 1]$. -/
private lemma vars_univGrunsky {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∀ v ∈ (univGrunsky r s).vars, 1 ≤ v ∧ v ≤ r + s - 1 := by
  intro v hv
  have hdecomp :
      univGrunsky r s = MvPolynomial.X (r + s - 1) +
        (univGrunsky r s - MvPolynomial.X (r + s - 1)) := by ring
  rw [hdecomp] at hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hv) with hvX | hvQ
  · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvX; subst hvX; omega
  · have hlt := vars_univGrunsky_sub_X (r + s) r s hr hs rfl v hvQ; omega

/-- Evaluating `univGrunsky r s` at $c$ recovers `ModularForm.nortonGrunsky c r s`. -/
private lemma aeval_univGrunsky {R : Type u} [CommRing R] [Algebra ℚ R] (c : ℕ → R) (r s : ℕ) :
    MvPolynomial.aeval c (univGrunsky r s) = ModularForm.nortonGrunsky c r s := by
  rw [univGrunsky, ModularForm.map_nortonGrunsky (MvPolynomial.aeval c)]
  have hcomp : (MvPolynomial.aeval c : MvPolynomial ℕ ℚ →ₐ[ℚ] R) ∘ MvPolynomial.X = c := by
    ext k; simp
  rw [hcomp]

/-- For all $r, s \ge 1$, there exists a universal rational polynomial $Q \in \mathbb{Q}[X_1,
\dots, X_{r+s-2}]$ such that $h_{r,s}(c) = c_{r+s-1} + Q(c)$ over every commutative
$\mathbb{Q}$-algebra $R$ and every sequence $c : \mathbb{N} \to R$. -/
theorem exists_mvPolynomial_nortonGrunsky {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∃ Q : MvPolynomial ℕ ℚ, (∀ v ∈ Q.vars, 1 ≤ v ∧ v < r + s - 1) ∧
      ∀ {R : Type u} [CommRing R] [Algebra ℚ R] (c : ℕ → R),
        ModularForm.nortonGrunsky c r s = c (r + s - 1) + MvPolynomial.aeval c Q := by
  refine ⟨univGrunsky r s - MvPolynomial.X (r + s - 1),
    vars_univGrunsky_sub_X (r + s) r s hr hs rfl, fun c ↦ ?_⟩
  rw [map_sub, aeval_univGrunsky, MvPolynomial.aeval_X]
  ring

/-- Helper: `MvPolynomial.aeval` depends only on the values of the assignment on `P.vars`. -/
private lemma aeval_eq_of_eq_on_vars {σ : Type*} {R : Type u} [CommRing R] [Algebra ℚ R]
    (P : MvPolynomial σ ℚ) {f g : σ → R} (hfg : ∀ v ∈ P.vars, f v = g v) :
    MvPolynomial.aeval f P = MvPolynomial.aeval g P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun d hd ↦ congrArg _ (Finset.prod_congr rfl fun v hv ↦ ?_)
  rw [hfg v ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨d, hd, hv⟩)]

/-- Universal polynomial in the 12 Norton basis variables representing $c_k$ for every replicable
sequence, defined by well-founded recursion using Cummins's reduction lemma. -/
private noncomputable def nortonBasisPoly : ℕ → MvPolynomial nortonBasis ℚ :=
  WellFounded.fix Nat.lt_wfRel.wf fun k ih ↦
    if hk0 : 1 ≤ k then
      if hkB : k ∈ nortonBasis then MvPolynomial.X ⟨k, hkB⟩
      else
        let hred := cummins_reduction (k + 1) (by omega) (by simpa using hkB)
        let m := hred.choose
        let n := hred.choose_spec.choose
        let m' := hred.choose_spec.choose_spec.choose
        let n' := hred.choose_spec.choose_spec.choose_spec.choose
        let Q := univGrunsky m' n' - (univGrunsky m n - MvPolynomial.X k)
        MvPolynomial.aeval (fun j ↦ if hj : j < k then ih j hj else 0) Q
    else 0

/-- Evaluation property of `nortonBasisPoly` on every replicable sequence over any commutative
$\mathbb{Q}$-algebra. -/
private lemma aeval_nortonBasisPoly :
    ∀ k : ℕ, 1 ≤ k →
      ∀ {R : Type u} [CommRing R] [Algebra ℚ R] (c : ℕ → R),
        ModularForm.IsReplicable c →
          MvPolynomial.aeval (fun b : nortonBasis ↦ c b.1) (nortonBasisPoly k) = c k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk R _ _ c hrep
    rw [nortonBasisPoly, WellFounded.fix_eq]
    simp only [hk, ↓reduceDIte]
    by_cases hkB : k ∈ nortonBasis
    · simp [hkB]
    · simp only [hkB, ↓reduceDIte]
      set hred := cummins_reduction (k + 1) (by omega) (by simpa using hkB)
      set m := hred.choose
      set n := hred.choose_spec.choose
      set m' := hred.choose_spec.choose_spec.choose
      set n' := hred.choose_spec.choose_spec.choose_spec.choose
      rcases hred.choose_spec.choose_spec.choose_spec.choose_spec with
        ⟨hm, hn, hm', hn', hsum, hlcm, hgcd, hlt⟩
      set Q : MvPolynomial ℕ ℚ := univGrunsky m' n' - (univGrunsky m n - MvPolynomial.X k)
      set g : ℕ → MvPolynomial nortonBasis ℚ := fun j ↦ if j < k then nortonBasisPoly j else 0
      have hQ_vars : ∀ v ∈ Q.vars, 1 ≤ v ∧ v < k := by
        intro v hv
        dsimp only [Q] at hv
        rw [sub_eq_add_neg] at hv
        have hv1 := MvPolynomial.vars_add_subset _ _ hv
        rw [MvPolynomial.vars_neg] at hv1
        rcases Finset.mem_union.mp hv1 with hv_left | hv_right
        · have h1 := vars_univGrunsky hm' hn' v hv_left; omega
        · have hmn_eq : m + n - 1 = k := by omega
          rw [← hmn_eq] at hv_right
          have h2 := vars_univGrunsky_sub_X (m + n) m n hm hn rfl v hv_right; omega
      have hcomp_hom :
          (MvPolynomial.aeval (fun b : nortonBasis ↦ c b.1)).comp (MvPolynomial.aeval g) =
            MvPolynomial.aeval
              (fun j ↦ MvPolynomial.aeval (fun b : nortonBasis ↦ c b.1) (g j)) := by ext j; simp
      change MvPolynomial.aeval (fun b : nortonBasis ↦ c b.1) (MvPolynomial.aeval g Q) = c k
      rw [← AlgHom.comp_apply, hcomp_hom]
      have hcongr :
          MvPolynomial.aeval
              (fun j ↦ MvPolynomial.aeval (fun b : nortonBasis ↦ c b.1) (g j)) Q =
            MvPolynomial.aeval c Q := by
        refine aeval_eq_of_eq_on_vars Q fun v hv ↦ ?_
        obtain ⟨hv1, hvk⟩ := hQ_vars v hv
        simp only [g, hvk, ↓reduceIte]
        exact ih v hvk hv1 c hrep
      rw [hcongr]
      dsimp [Q]
      rw [map_sub, map_sub, aeval_univGrunsky, aeval_univGrunsky, MvPolynomial.aeval_X,
        ((ModularForm.isReplicable_def c).mp hrep).2 hm hn hm' hn' hgcd hlcm]
      ring

/-- **Norton's Basis Theorem**: for every $k \ge 1$, there exists a universal rational polynomial
$P \in \mathbb{Q}[X_b : b \in B]$ in the 12 Norton basis variables
$B = \{1, 2, 3, 4, 5, 7, 8, 9, 11, 17, 19, 23\}$ such that $P(\{c_b\}_{b \in B}) = c_k$ for every
replicable sequence $c : \mathbb{N} \to R$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem norton_basis_theorem :
    ∀ k : ℕ, 1 ≤ k → ∃ P : MvPolynomial nortonBasis ℚ,
      ∀ {R : Type u} [CommRing R] [Algebra ℚ R] (c : ℕ → R),
        ModularForm.IsReplicable c →
          MvPolynomial.aeval (fun b : nortonBasis ↦ c b.1) P = c k :=
  fun k hk ↦ ⟨nortonBasisPoly k, aeval_nortonBasisPoly k hk⟩

/-- Subalgebra corollary of Norton's Basis Theorem: for every replicable sequence $c$ over a
commutative $\mathbb{Q}$-algebra $R$ and every $k \ge 1$, $c_k$ lies in the
$\mathbb{Q}$-subalgebra generated by $\{c_b : b \in B\}$. -/
theorem norton_basis_adjoin {R : Type u} [CommRing R] [Algebra ℚ R] {c : ℕ → R}
    (hrep : ModularForm.IsReplicable c) {k : ℕ} (hk : 1 ≤ k) :
    c k ∈ Algebra.adjoin ℚ (c '' (nortonBasis : Set ℕ)) := by
  have hmem : ∀ P : MvPolynomial nortonBasis ℚ,
      MvPolynomial.aeval (fun b : nortonBasis ↦ c b.1) P ∈
        Algebra.adjoin ℚ (c '' (nortonBasis : Set ℕ)) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C]; exact algebraMap_mem _ a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p b hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact mul_mem hp (Algebra.subset_adjoin ⟨b.1, b.2, rfl⟩)
  obtain ⟨P, hP⟩ := norton_basis_theorem k hk
  rw [← hP c hrep]
  exact hmem P

/-- Concrete illustration of Norton's basis reduction at the first non-basis index $k = 6$:
comparing $(6, 1)$ and $(2, 3)$ yields $c_6 = c_4 + c_1 c_2$ for every replicable sequence $c$. -/
theorem norton_basis_coeff_six {R : Type*} [CommRing R] [Algebra ℚ R] {c : ℕ → R}
    (hrep : ModularForm.IsReplicable c) :
    c 6 = c 4 + c 1 * c 2 := by
  have heq : ModularForm.nortonGrunsky c 6 1 = ModularForm.nortonGrunsky c 2 3 :=
    ((ModularForm.isReplicable_def c).mp hrep).2 (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide)
  rw [ModularForm.nortonGrunsky_one_right c (by omega),
    ModularForm.nortonGrunsky_rec c (r := 2) (s := 3) (by omega) (by omega)] at heq
  have hIcc1 : Finset.Icc 1 (2 - 1) = {1} := by decide
  have hIcc2 : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  rw [hIcc1, hIcc2] at heq
  simp only [Finset.sum_singleton, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at heq
  norm_num at heq
  have hfive : algebraMap ℚ R (1 / 5 : ℚ) * (5 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 5, ← map_mul]; norm_num
  calc
    c 6 = c 4 + algebraMap ℚ R (1 / 5 : ℚ) * (c 1 * 3 * c 2 + c 2 * 2 * c 1) := heq
    _ = c 4 + (algebraMap ℚ R (1 / 5 : ℚ) * (5 : R)) * (c 1 * c 2) := by ring
    _ = c 4 + c 1 * c 2 := by rw [hfive, one_mul]

/-! ### Elastica Symmetry of Norton's Basis -/

/-- Matsutani's Elastica reflection symmetry: across $0 \le k \le 23$, membership in `nortonBasis`
is complemented under $k \mapsto 23 - k$ except at the four positions $\{4, 10, 13, 19\}$, where
both $4, 19 \in B$ and both $10, 13 \notin B$. -/
theorem nortonBasis_symmetry :
    (∀ k ≤ 23, k ∉ ({4, 10, 13, 19} : Finset ℕ) →
      (k ∈ nortonBasis ↔ 23 - k ∉ nortonBasis)) ∧
    (4 ∈ nortonBasis ∧ 19 ∈ nortonBasis) ∧
    (10 ∉ nortonBasis ∧ 13 ∉ nortonBasis) := by
  have hrange :
      ∀ k ∈ Finset.range 24, k ∉ ({4, 10, 13, 19} : Finset ℕ) →
        (k ∈ ({1, 2, 3, 4, 5, 7, 8, 9, 11, 17, 19, 23} : Finset ℕ) ↔
          23 - k ∉ ({1, 2, 3, 4, 5, 7, 8, 9, 11, 17, 19, 23} : Finset ℕ)) := by
    decide
  rw [nortonBasis_def]
  exact ⟨fun k hk hnot ↦ hrange k (Finset.mem_range.mpr (by omega)) hnot, by decide, by decide⟩

/-! ### Norton's Conjecture and Modular Fictions -/

/-- Unit modular fictions in Norton's Conjecture: each series $f(q) = q^{-1} + c q$ with
$c \in \{0, -1, 1\}$ is an integral unit modular fiction, is completely replicable over
$\mathbb{Q}$, and has only finitely many distinct replicates. -/
theorem nortonConjecture_unit_fictions_replicable {c : ℤ}
    (hc : c ∈ ({0, -1, 1} : Finset ℤ)) :
    ModularForm.IsIntegralUnitModularFiction (fun k ↦ if k = 1 then c else 0) ∧
      ModularForm.IsCompletelyReplicable (fun k ↦ if k = 1 then (c : ℚ) else 0) ∧
      (Set.range fun k : ℕ+ ↦
        ModularForm.replicateCoeff (fun j ↦ if j = 1 then (c : ℚ) else 0) k.1).Finite := by
  have hfic_int : ModularForm.IsModularFiction (fun k ↦ if k = 1 then c else 0) :=
    (ModularForm.isModularFiction_def _).mpr fun k hk ↦ by simp [hk]
  have hfic_rat : ModularForm.IsModularFiction (fun k ↦ if k = 1 then (c : ℚ) else 0) :=
    (ModularForm.isModularFiction_def _).mpr fun k hk ↦ by simp [hk]
  have hcomp :
      ((Int.cast : ℤ → ℚ) ∘ fun k ↦ if k = 1 then c else 0) =
        fun k ↦ if k = 1 then (c : ℚ) else 0 := by
    ext k; by_cases hk : k = 1 <;> simp [hk]
  refine ⟨(ModularForm.isIntegralUnitModularFiction_def _).mpr ⟨hfic_int, by simpa using hc⟩,
    ModularForm.isCompletelyReplicable_of_isModularFiction hfic_rat, ?_⟩
  rw [← hcomp]
  exact (ModularForm.isModularFiction_finite_replicates_iff hfic_int).mpr (by simpa using hc)

/-- Separation of the finite-order hypothesis in Norton's Conjecture: the integral modular fiction
$f(q) = q^{-1} + 2 q$ is completely replicable with integer coefficients, is not a unit modular
fiction ($2 \notin \{0, -1, 1\}$), has infinitely many distinct replicates, and is not a
genus-zero principal modulus. -/
theorem nortonConjecture_fiction_two_separates_finite_order :
    ModularForm.IsCompletelyReplicable
        ((Int.cast : ℤ → ℚ) ∘ fun k : ℕ ↦ if k = 1 then (2 : ℤ) else 0) ∧
      ¬ ModularForm.IsIntegralUnitModularFiction (fun k : ℕ ↦ if k = 1 then (2 : ℤ) else 0) ∧
      (Set.range fun k : ℕ+ ↦
        ModularForm.replicateCoeff
          ((Int.cast : ℤ → ℚ) ∘ fun j : ℕ ↦ if j = 1 then (2 : ℤ) else 0) k.1).Infinite ∧
      ¬ ModularForm.IsGenusZeroPrincipalModulus (fun k : ℕ ↦ if k = 1 then (2 : ℤ) else 0) := by
  have hfic_int : ModularForm.IsModularFiction (fun k : ℕ ↦ if k = 1 then (2 : ℤ) else 0) :=
    (ModularForm.isModularFiction_def _).mpr fun k hk ↦ by simp [hk]
  have hfic_rat :
      ModularForm.IsModularFiction
        ((Int.cast : ℤ → ℚ) ∘ fun k : ℕ ↦ if k = 1 then (2 : ℤ) else 0) :=
    (ModularForm.isModularFiction_def _).mpr fun k hk ↦ by simp [hk]
  have hnot_mem : (2 : ℤ) ∉ ({0, -1, 1} : Finset ℤ) := by decide
  refine ⟨ModularForm.isCompletelyReplicable_of_isModularFiction hfic_rat, ?_, ?_, ?_⟩
  · rw [ModularForm.isIntegralUnitModularFiction_def]
    rintro ⟨_, hmem⟩
    simp only [↓reduceIte] at hmem
    exact hnot_mem hmem
  · rw [Set.Infinite, ModularForm.isModularFiction_finite_replicates_iff hfic_int]
    simp only [↓reduceIte]
    exact hnot_mem
  · exact ModularForm.not_isGenusZeroPrincipalModulus_of_isModularFiction hfic_int

/-- Principal-modulus branch of Norton's Conjecture: the normalized modular invariant
$j_0 = j - 744$ is a genus-zero principal modulus for $\mathrm{PSL}_2(\mathbb{Z})$. -/
theorem nortonConjecture_jNormalized_genusZero :
    ModularForm.IsGenusZeroPrincipalModulus ModularForm.jNormalizedCoeff :=
  ModularForm.isGenusZeroPrincipalModulus_jNormalized

end Papers.arxiv_2106_01162
