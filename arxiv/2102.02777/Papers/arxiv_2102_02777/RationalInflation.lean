module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph L. Childress, "Recursive Prime
   Factorizations: Dyck Words as Numbers", arXiv:2102.02777 (v4),
   https://arxiv.org/abs/2102.02777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Find
public import Papers.arxiv_2102_02777.NaturalRPF

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Nth
import TauCeti.NumberTheory.PrimeCounting

/-!
# Rational Prime Factorizations, Dyck Inflations, and Trailing Empty Pairs

Formalization of Section 3.1 (`def:PrimeFactorizationOfRationalNumber`), Section 3.2
(`def:EmptyPair`), and foundational inflation/collapse/degree definitions from Section 3.3 of
Childress, *Recursive Prime Factorizations: Dyck Words as Numbers* (`arXiv:2102.02777v4`), under
standard Lean axioms.

## Main declarations

* `ratSupportPrimes`, `ratPrimeFactorization`, `ratPrimeFactorization_prod_eq`,
  `ratSupportPrimes_length_le_of_prod`, `ratSupportPrimes_length_eq_iff`: canonical rational prime
  factorization of nonzero rationals and shortest-subsequence uniqueness.
* `emptyPair`, `contiguousEmptyPairs`, `IsTrivialEmptyPairs`: empty parenthesis pairs and strings
  of contiguous empty pairs.
* `semilength_rpfNatSpellWord_rpfNatEval_le`, `IsInflationOf`, `IsInflation`, `IsDeflationOf`,
  `CollapsesTo`, `collapse_example_32`: minimal spelling length, inflations, deflations, and
  collapse to `𝒟_{r_min}`.
* `CanDeleteEmptyPairs`, `stdInfDegree`, `countLeadingEmpty`, `trailingEmptyCount`,
  `trailingEmptyCount_split`, `trailingEmptyCount_le_add_left`: standard inflationary degree and
  canonical trailing-empty-pair decomposition of `DyckWord`s.

## Source correspondence

* `RPFs.tex` Section 3.1 (`def:PrimeFactorizationOfRationalNumber`), Section 3.2 (`def:EmptyPair`),
  and Section 3.3 (`def:Inflation`, `def:deflation`, `def:Collapse`, `def:ContiguousEmptyPairs`,
  `def:InflationaryDegree`).

## Source notes

None for the items formalized in this module.
-/

public section

namespace Papers.arxiv_2102_02777

/-! ### Rational prime factorization and shortest-subsequence uniqueness -/

/-- Sorted list of prime numbers appearing with nonzero exponent in the reduced numerator or
denominator of `q : ℚ`. -/
def ratSupportPrimes (q : ℚ) : List ℕ :=
  (q.num.natAbs.primeFactors ∪ q.den.primeFactors).sort (· ≤ ·)

theorem ratSupportPrimes_def (q : ℚ) :
    ratSupportPrimes q = (q.num.natAbs.primeFactors ∪ q.den.primeFactors).sort (· ≤ ·) := by rfl

@[simp] theorem ratSupportPrimes_zero : ratSupportPrimes 0 = [] := by simp [ratSupportPrimes_def]
@[simp] theorem ratSupportPrimes_one : ratSupportPrimes 1 = [] := by simp [ratSupportPrimes_def]

/-- The rational prime factorization of `q : ℚ`, pairing its sign (`1` for `0 ≤ q`, `-1` for
`q < 0`) with the strictly increasing prime-exponent list `(p, padicValRat p q)`. -/
noncomputable def ratPrimeFactorization (q : ℚ) : ℤ × List (ℕ × ℤ) :=
  (if 0 ≤ q then 1 else -1, (ratSupportPrimes q).map fun p ↦ (p, padicValRat p q))

theorem ratPrimeFactorization_def (q : ℚ) :
    ratPrimeFactorization q =
      (if 0 ≤ q then 1 else -1, (ratSupportPrimes q).map fun p ↦ (p, padicValRat p q)) := by rfl

@[simp] theorem ratPrimeFactorization_fst (q : ℚ) :
    (ratPrimeFactorization q).1 = if 0 ≤ q then 1 else -1 := by rfl

@[simp] theorem ratPrimeFactorization_snd (q : ℚ) :
    (ratPrimeFactorization q).2 = (ratSupportPrimes q).map fun p ↦ (p, padicValRat p q) := by rfl

theorem ratPrimeFactorization_snd_map_fst (q : ℚ) :
    (ratPrimeFactorization q).2.map Prod.fst = ratSupportPrimes q := by
  rw [ratPrimeFactorization_snd, List.map_map]
  induction ratSupportPrimes q with
  | nil => rfl
  | cons a as ih => exact congrArg (a :: ·) ih

/-- Membership in `ratSupportPrimes q` for `q ≠ 0` holds iff `p` is prime and `padicValRat p q`
is nonzero. -/
theorem mem_ratSupportPrimes_iff {q : ℚ} (hq : q ≠ 0) (p : ℕ) :
    p ∈ ratSupportPrimes q ↔ p.Prime ∧ padicValRat p q ≠ 0 := by
  rw [ratSupportPrimes_def, Finset.mem_sort, Finset.mem_union]
  refine ⟨fun h ↦ ?_, fun ⟨hp, hval⟩ ↦ ?_⟩
  · have hp : p.Prime :=
      h.elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
    refine ⟨hp, ?_⟩
    rw [padicValRat_eq_factorization_sub p hp q]
    have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
    rcases h with h1 | h2
    · have hpos : 0 < q.num.natAbs.factorization p :=
        hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq))
          (Nat.dvd_of_mem_primeFactors h1)
      have hzero : q.den.factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]; right; left; intro hd
        exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h1) hd)
      omega
    · have hpos : 0 < q.den.factorization p :=
        hp.factorization_pos_of_dvd q.den_nz (Nat.dvd_of_mem_primeFactors h2)
      have hzero : q.num.natAbs.factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]; right; left; intro hd
        exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors h2))
      omega
  · rw [padicValRat_eq_factorization_sub p hp q] at hval
    by_cases h1 : q.num.natAbs.factorization p = 0
    · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_of_factorization_pos (by omega),
        q.den_nz⟩)
    · exact Or.inl (Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_of_factorization_pos h1,
        Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)⟩)

private lemma pairwise_lt_of_le_of_nodup :
    ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | _ :: _, hle, hnd =>
    let ⟨ha_le, has_le⟩ := List.pairwise_cons.mp hle
    let ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
    List.pairwise_cons.mpr ⟨fun b hb ↦ lt_of_le_of_ne (ha_le b hb) (fun heq ↦ ha_not (heq ▸ hb)),
      pairwise_lt_of_le_of_nodup has_le has_nd⟩

/-- `ratSupportPrimes q` is pairwise strictly increasing. -/
theorem ratSupportPrimes_pairwise_lt (q : ℚ) : (ratSupportPrimes q).Pairwise (· < ·) := by
  rw [ratSupportPrimes_def]
  exact pairwise_lt_of_le_of_nodup (Finset.pairwise_sort _ (· ≤ ·)) (Finset.sort_nodup _ (· ≤ ·))

/-- The primes in `(ratPrimeFactorization q).2` form a strictly increasing chain. -/
theorem ratPrimeFactorization_primes_isChain (q : ℚ) :
    List.IsChain (· < ·) ((ratPrimeFactorization q).2.map Prod.fst) := by
  rw [ratPrimeFactorization_snd_map_fst]
  exact List.Pairwise.isChain (ratSupportPrimes_pairwise_lt q)

/-- For every nonzero rational `q`, every pair `(p, b)` in `(ratPrimeFactorization q).2` consists
of a prime `p` and a nonzero integer exponent `b`. -/
theorem mem_ratPrimeFactorization_prime_and_ne_zero {q : ℚ} (hq : q ≠ 0) {p : ℕ} {b : ℤ}
    (hmem : (p, b) ∈ (ratPrimeFactorization q).2) : p.Prime ∧ b ≠ 0 := by
  rw [ratPrimeFactorization_snd, List.mem_map] at hmem
  rcases hmem with ⟨p', hp', hpair⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  exact (mem_ratSupportPrimes_iff hq p').mp hp'

/-- Evaluating the prime-power product of `(ratPrimeFactorization q).2` yields `|q|` for `q ≠ 0`. -/
theorem ratPrimeFactorization_abs_prod_eq {q : ℚ} (hq : q ≠ 0) :
    (((ratPrimeFactorization q).2.map fun pb ↦ (pb.1 : ℚ) ^ pb.2).prod) = |q| := by
  rw [ratPrimeFactorization_snd, List.map_map]
  set s := q.num.natAbs.primeFactors ∪ q.den.primeFactors
  have hfn : ((fun pb : ℕ × ℤ ↦ (pb.1 : ℚ) ^ pb.2) ∘ fun p : ℕ ↦ (p, padicValRat p q)) =
      fun p : ℕ ↦ (p : ℚ) ^ padicValRat p q := rfl
  rw [ratSupportPrimes_def, hfn]
  have hprod_sort : (((s.sort (· ≤ ·)).map fun p : ℕ ↦ (p : ℚ) ^ padicValRat p q).prod) =
      ∏ p ∈ s, (p : ℚ) ^ padicValRat p q := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
  rw [hprod_sort, ← prod_nthPrime_zpow_padicValRat hq]
  set T := (Finset.range (ratMaxPrimeCount q)).image (Nat.nth Nat.Prime)
  have hinj : Set.InjOn (Nat.nth Nat.Prime) (Finset.range (ratMaxPrimeCount q) : Set ℕ) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.injOn
  rw [(Finset.prod_image (f := fun p : ℕ ↦ (p : ℚ) ^ padicValRat p q)
    (fun x hx y hy hxy ↦ hinj hx hy hxy)).symm]
  have hsub : s ⊆ T := fun p hp ↦ by
    rw [Finset.mem_image]
    have hp_p : p.Prime :=
      (Finset.mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
    refine ⟨Nat.primeCounting' p, Finset.mem_range.mpr ?_, Nat.nth_count hp_p⟩
    rw [ratMaxPrimeCount_def]
    exact (Finset.mem_union.mp hp).elim
      (fun h1 ↦ lt_of_lt_of_le (mem_primeFactors_lt_maxPrimeCount h1) (le_max_left _ _))
      (fun h2 ↦ lt_of_lt_of_le (mem_primeFactors_lt_maxPrimeCount h2) (le_max_right _ _))
  refine Finset.prod_subset hsub fun p hpT hpnot ↦ ?_
  rcases Finset.mem_image.mp hpT with ⟨i, _, rfl⟩
  have hval0 : padicValRat (Nat.nth Nat.Prime i) q = 0 := by
    by_contra hnz
    have hmem := (mem_ratSupportPrimes_iff hq _).mpr ⟨Nat.prime_nth_prime i, hnz⟩
    rw [ratSupportPrimes_def, Finset.mem_sort] at hmem
    exact hpnot hmem
  rw [hval0, zpow_zero]

/-- Signed evaluation of `ratPrimeFactorization q` recovers `q` for every nonzero rational `q`. -/
theorem ratPrimeFactorization_prod_eq {q : ℚ} (hq : q ≠ 0) :
    ((ratPrimeFactorization q).1 : ℚ) *
      (((ratPrimeFactorization q).2.map fun pb ↦ (pb.1 : ℚ) ^ pb.2).prod) = q := by
  rw [ratPrimeFactorization_abs_prod_eq hq, ratPrimeFactorization_fst]
  split_ifs with h0
  · simp [abs_of_nonneg h0]
  · simp [abs_of_neg (lt_of_not_ge h0)]

private lemma padicValRat_prime_zpow {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (b : ℤ) :
    padicValRat r ((p : ℚ) ^ b) = if p = r then b else 0 := by
  let _ : Fact r.Prime := ⟨hr⟩
  rw [padicValRat.zpow (p : ℚ)]
  by_cases hpr : p = r
  · subst hpr; simp
  · simp only [hpr, ↓reduceIte]
    rw [padicValRat_eq_factorization_sub r hr (p : ℚ), show (p : ℚ).num.natAbs = p by simp,
      Rat.den_natCast p, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
    have hfz : p.factorization r = 0 :=
      (Nat.factorization_eq_zero_iff p r).mpr (.inr (.inl fun hd ↦
        hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd).symm))
    simp [hfz]

private lemma padicValRat_zip_prod {r : ℕ} (hr : r.Prime) :
    ∀ {ps : List ℕ} {bs : List ℤ}, ps.length = bs.length → (∀ p ∈ ps, p.Prime) →
      ps.Pairwise (· < ·) →
      padicValRat r (((ps.zip bs).map fun pb ↦ (pb.1 : ℚ) ^ pb.2).prod) =
        match ps.idxOf? r with | some i => bs[i]?.getD 0 | none => 0
  | [], [], _, _, _ => by let _ : Fact r.Prime := ⟨hr⟩; simp
  | p :: ps, b :: bs, hlen, hprime, hpw => by
    let _ : Fact r.Prime := ⟨hr⟩
    have hp := hprime p List.mem_cons_self
    have hps_p : ∀ q ∈ ps, q.Prime := fun q hq ↦ hprime q (List.mem_cons_of_mem p hq)
    obtain ⟨hlt_all, hpw_t⟩ := List.pairwise_cons.mp hpw
    have hp_nz : ((p : ℚ) ^ b) ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hrest_nz : (((ps.zip bs).map fun pb ↦ (pb.1 : ℚ) ^ pb.2).prod) ≠ 0 :=
      List.prod_ne_zero fun hx ↦ by
        rcases List.mem_map.mp hx with ⟨⟨q, c⟩, hqc, h0⟩
        exact zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hps_p q (List.of_mem_zip hqc).1).ne_zero) h0
    simp only [List.zip_cons_cons, List.map_cons, List.prod_cons]
    rw [padicValRat.mul hp_nz hrest_nz, padicValRat_prime_zpow hr hp,
      padicValRat_zip_prod hr (Nat.succ.inj hlen) hps_p hpw_t, List.idxOf?_cons]
    by_cases hpr : p = r
    · subst hpr
      simp [List.idxOf?_eq_none_iff.mpr (fun hm ↦ lt_irrefl p (hlt_all p hm))]
    · simp only [hpr, ↓reduceIte, beq_false_of_ne hpr, zero_add]
      cases ps.idxOf? r <;> simp

private lemma ratSupportPrimes_toFinset_subset {q : ℚ} (hq : q ≠ 0) {ps : List ℕ} {bs : List ℤ}
    (hlen : ps.length = bs.length) (hprime : ∀ p ∈ ps, p.Prime) (hinc : ps.Pairwise (· < ·))
    (hprod : (((ps.zip bs).map fun pb ↦ (pb.1 : ℚ) ^ pb.2).prod) = |q|) :
    (ratSupportPrimes q).toFinset ⊆ ps.toFinset := by
  intro r hr
  rw [List.mem_toFinset] at hr ⊢
  obtain ⟨hr_p, hr_val⟩ := (mem_ratSupportPrimes_iff hq r).mp hr
  have hval_abs : padicValRat r |q| = padicValRat r q := by
    let _ : Fact r.Prime := ⟨hr_p⟩
    rcases le_total 0 q with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, padicValRat.neg]
  have hpv := padicValRat_zip_prod hr_p hlen hprime hinc
  rw [hprod, hval_abs] at hpv
  by_contra hnot
  rw [List.idxOf?_eq_none_iff.mpr hnot] at hpv
  exact hr_val hpv

/-- Shortest-subsequence bound: any strictly increasing prime sequence `ps` and integer exponent
sequence `bs` of equal length whose prime-power product equals `|q|` (`q ≠ 0`) has length at least
`(ratSupportPrimes q).length`. -/
theorem ratSupportPrimes_length_le_of_prod {q : ℚ} (hq : q ≠ 0) {ps : List ℕ} {bs : List ℤ}
    (hlen : ps.length = bs.length) (hprime : ∀ p ∈ ps, p.Prime) (hinc : ps.Pairwise (· < ·))
    (hprod : (((ps.zip bs).map fun pb ↦ (pb.1 : ℚ) ^ pb.2).prod) = |q|) :
    (ratSupportPrimes q).length ≤ ps.length := by
  rw [← List.toFinset_card_of_nodup ((ratSupportPrimes_pairwise_lt q).imp ne_of_lt),
    ← List.toFinset_card_of_nodup (hinc.imp ne_of_lt)]
  exact Finset.card_le_card (ratSupportPrimes_toFinset_subset hq hlen hprime hinc hprod)

/-- Shortest-subsequence uniqueness: under the hypotheses of `ratSupportPrimes_length_le_of_prod`,
`ps` achieves minimal length `(ratSupportPrimes q).length` iff `ps.zip bs = (ratPrimeFactorization
q).2`. -/
theorem ratSupportPrimes_length_eq_iff {q : ℚ} (hq : q ≠ 0) {ps : List ℕ} {bs : List ℤ}
    (hlen : ps.length = bs.length) (hprime : ∀ p ∈ ps, p.Prime) (hinc : ps.Pairwise (· < ·))
    (hprod : (((ps.zip bs).map fun pb ↦ (pb.1 : ℚ) ^ pb.2).prod) = |q|) :
    (ratSupportPrimes q).length = ps.length ↔ ps.zip bs = (ratPrimeFactorization q).2 := by
  refine ⟨fun heq_len ↦ ?_, fun hzip ↦ ?_⟩
  · have hsub := ratSupportPrimes_toFinset_subset hq hlen hprime hinc hprod
    have hnodup_sup : (ratSupportPrimes q).Nodup := (ratSupportPrimes_pairwise_lt q).imp ne_of_lt
    have hnodup_ps : ps.Nodup := hinc.imp ne_of_lt
    have hfinset_eq : (ratSupportPrimes q).toFinset = ps.toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [List.toFinset_card_of_nodup hnodup_sup, List.toFinset_card_of_nodup hnodup_ps, heq_len])
    have hperm : ps.Perm (ratSupportPrimes q) :=
      (List.perm_ext_iff_of_nodup hnodup_ps hnodup_sup).mpr fun a ↦ by
        simpa using (Finset.ext_iff.mp hfinset_eq a).symm
    have hps_eq : ps = ratSupportPrimes q :=
      hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm (le_of_lt h1) (le_of_lt h2))
        hinc (ratSupportPrimes_pairwise_lt q)
    subst hps_eq
    rw [ratPrimeFactorization_snd]
    refine List.ext_getElem (by simp [hlen]) fun i hi1 _ ↦ ?_
    have hi_ps : i < (ratSupportPrimes q).length := by simpa [hlen] using hi1
    have hi_bs : i < bs.length := hlen ▸ hi_ps
    rw [List.getElem_zip, List.getElem_map]
    refine Prod.ext rfl ?_
    set r := (ratSupportPrimes q)[i]
    have hr_prime := ((mem_ratSupportPrimes_iff hq r).mp (List.getElem_mem hi_ps)).1
    have hpv := padicValRat_zip_prod hr_prime hlen hprime hinc
    have hval_abs : padicValRat r |q| = padicValRat r q := by
      let _ : Fact r.Prime := ⟨hr_prime⟩
      rcases le_total 0 q with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, padicValRat.neg]
    rw [hprod, hval_abs, List.idxOf?_eq_some_iff.mpr ⟨hi_ps, rfl,
      fun j hj hne ↦ hnodup_sup.getElem_inj_iff.not.mpr (ne_of_lt hj) hne⟩] at hpv
    simpa [hi_bs] using hpv.symm
  · have h1 := congrArg (List.map Prod.fst) hzip
    rw [ratPrimeFactorization_snd_map_fst, List.map_fst_zip (le_of_eq hlen)] at h1
    exact congrArg List.length h1.symm

/-- Rational prime factorization identity `28 / 5 = 2 ^ 2 * 5 ^ (-1) * 7 ^ 1`. -/
theorem twenty_eight_div_five_rat_factorization :
    (28 / 5 : ℚ) = (2 : ℚ) ^ (2 : ℤ) * (5 : ℚ) ^ (-1 : ℤ) * (7 : ℚ) ^ (1 : ℤ) := by norm_num

/-- Nonexistence of a natural number `k` of factors of `5` satisfying `2 * 2 * 5 ^ k * 7 = 28 / 5`.
-/
theorem not_exists_nat_pow_five_eq_twenty_eight_div_five :
    ¬ ∃ k : ℕ, ((2 : ℚ) * 2 * (5 : ℚ) ^ k * 7 : ℚ) = 28 / 5 := by
  rintro ⟨k, hk⟩
  have h1 : (28 : ℚ) * (5 : ℚ) ^ (k + 1) = 28 := by rw [pow_succ]; linarith
  have h2 : 5 ^ (k + 1) = 1 := by exact_mod_cast (by linarith : (5 : ℚ) ^ (k + 1) = 1)
  have h3 := Nat.le_self_pow (Nat.succ_ne_zero k) 5
  omega

/-! ### Empty pairs, contiguous empty pairs, minimal spelling length, inflations, and collapse -/

/-- An empty parenthesis pair `()` as a `DyckWord`. -/
def emptyPair : DyckWord := (0 : DyckWord).nest

theorem emptyPair_def : emptyPair = (0 : DyckWord).nest := by rfl

@[simp] theorem emptyPair_toList : emptyPair.toList = [DyckStep.U, DyckStep.D] := by rfl
@[simp] theorem emptyPair_semilength : emptyPair.semilength = 1 := by simp [emptyPair_def]
@[simp] theorem emptyPair_ne_zero : emptyPair ≠ 0 := DyckWord.nest_ne_zero
@[simp] theorem dyckChunks_emptyPair : dyckChunks emptyPair = [emptyPair] := by simp [emptyPair_def]
@[simp] theorem dyckDim_emptyPair : dyckDim emptyPair = 1 := by simp [emptyPair_def]
@[simp] theorem insidePart_emptyPair : emptyPair.insidePart = 0 := by simp [emptyPair_def]
@[simp] theorem outsidePart_emptyPair : emptyPair.outsidePart = 0 := by simp [emptyPair_def]
@[simp] theorem rpfNatEval_of_emptyPair : rpfNatEval emptyPair = 1 := by simp [emptyPair_def]

/-- The string of `k` contiguous empty pairs `()⋯()` as a `DyckWord`. -/
def contiguousEmptyPairs (k : ℕ) : DyckWord := k • emptyPair

theorem contiguousEmptyPairs_def (k : ℕ) : contiguousEmptyPairs k = k • emptyPair := by rfl

/-- A string of `k` contiguous empty pairs is trivial when `k = 0`. -/
def IsTrivialEmptyPairs (k : ℕ) : Prop := k = 0

theorem isTrivialEmptyPairs_def (k : ℕ) : IsTrivialEmptyPairs k = (k = 0) := by rfl

@[simp] theorem isTrivialEmptyPairs_iff (k : ℕ) : IsTrivialEmptyPairs k ↔ k = 0 := by rfl
@[simp] theorem contiguousEmptyPairs_zero : contiguousEmptyPairs 0 = 0 := by
  simp [contiguousEmptyPairs_def]
@[simp] theorem contiguousEmptyPairs_one : contiguousEmptyPairs 1 = emptyPair := by
  simp [contiguousEmptyPairs_def]

theorem contiguousEmptyPairs_succ (k : ℕ) :
    contiguousEmptyPairs (k + 1) = contiguousEmptyPairs k + emptyPair := by
  rw [contiguousEmptyPairs_def, contiguousEmptyPairs_def, succ_nsmul]

theorem contiguousEmptyPairs_succ_left (k : ℕ) :
    contiguousEmptyPairs (k + 1) = emptyPair + contiguousEmptyPairs k := by
  rw [contiguousEmptyPairs_def, contiguousEmptyPairs_def, succ_nsmul']

theorem contiguousEmptyPairs_add (m n : ℕ) :
    contiguousEmptyPairs (m + n) = contiguousEmptyPairs m + contiguousEmptyPairs n := by
  rw [contiguousEmptyPairs_def, contiguousEmptyPairs_def, contiguousEmptyPairs_def, add_nsmul]

@[simp] theorem semilength_contiguousEmptyPairs (k : ℕ) :
    (contiguousEmptyPairs k).semilength = k := by
  induction k with
  | zero => simp
  | succ k ih => rw [contiguousEmptyPairs_succ, DyckWord.semilength_add, ih, emptyPair_semilength]

@[simp] theorem length_toList_contiguousEmptyPairs (k : ℕ) :
    (contiguousEmptyPairs k).toList.length = 2 * k := by
  rw [← DyckWord.two_mul_semilength_eq_length, semilength_contiguousEmptyPairs]

@[simp] theorem contiguousEmptyPairs_eq_zero_iff (k : ℕ) : contiguousEmptyPairs k = 0 ↔ k = 0 :=
  ⟨fun h ↦ by simpa using congrArg DyckWord.semilength h, fun h ↦ h ▸ contiguousEmptyPairs_zero⟩

@[simp] theorem dyckChunks_contiguousEmptyPairs (k : ℕ) :
    dyckChunks (contiguousEmptyPairs k) = List.replicate k emptyPair := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [contiguousEmptyPairs_succ, dyckChunks_add, ih, dyckChunks_emptyPair, List.replicate_succ']

/-- `bigOPlus` representation `(contiguousEmptyPairs k).toList = ⨁_{i = 1}^k "()"`. -/
theorem contiguousEmptyPairs_toList_eq_bigOPlus (k : ℕ) :
    (contiguousEmptyPairs k).toList = bigOPlus 1 k (fun _ ↦ [DyckStep.U, DyckStep.D]) := by
  induction k with
  | zero => rw [contiguousEmptyPairs_zero, bigOPlus_of_lt (by omega : 0 < 1)]; rfl
  | succ k ih =>
    rw [contiguousEmptyPairs_succ, bigOPlus_succ_right (by omega : 1 ≤ k + 1), ← ih]; rfl

@[simp] theorem rpfNatEval_contiguousEmptyPairs (k : ℕ) :
    rpfNatEval (contiguousEmptyPairs k) = if k = 0 then 0 else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [contiguousEmptyPairs_succ, emptyPair_def, rpfNatEval_append_emptyPair (by simp), ih]; simp

@[simp] theorem rpfNatEval_add_contiguousEmptyPairs {w : DyckWord} (hw : w ≠ 0) (k : ℕ) :
    rpfNatEval (w + contiguousEmptyPairs k) = rpfNatEval w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [contiguousEmptyPairs_succ, ← add_assoc, emptyPair_def,
      rpfNatEval_append_emptyPair (by simp [hw]), ih]

/-- List of natural evaluations `rpfNatEval c.insidePart` across the outer chunks of `w`. -/
noncomputable def chunkExps (w : DyckWord) : List ℕ :=
  (dyckChunks w).map fun c ↦ rpfNatEval c.insidePart

theorem chunkExps_def (w : DyckWord) :
    chunkExps w = (dyckChunks w).map fun c ↦ rpfNatEval c.insidePart := by rfl

@[simp] theorem chunkExps_add (p q : DyckWord) :
    chunkExps (p + q) = chunkExps p ++ chunkExps q := by
  simp [chunkExps_def]

@[simp] theorem chunkExps_nest (d : DyckWord) : chunkExps d.nest = [rpfNatEval d] := by
  simp [chunkExps_def]

private lemma prod_fin_eq_len_eq_local {n m : ℕ} (h : n = m) (f : Fin n → ℕ) (g : Fin m → ℕ)
    (hf : ∀ i (hi : i < n), f ⟨i, hi⟩ = g ⟨i, h ▸ hi⟩) :
    (∏ i : Fin n, f i) = ∏ i : Fin m, g i := by
  subst h; congr 1; funext i; exact hf i.1 i.2

/-- Product formula for `rpfNatEval w` (`w ≠ 0`) in terms of `chunkExps w`. -/
theorem rpfNatEval_eq_prod_chunkExps {w : DyckWord} (hw : w ≠ 0) :
    rpfNatEval w = ∏ i : Fin (chunkExps w).length, (Nat.nth Nat.Prime i.1) ^ (chunkExps w)[i] := by
  rw [rpfNatEval_of_ne_zero hw]
  exact prod_fin_eq_len_eq_local (by simp [chunkExps_def]) _ _ fun _ _ ↦ by simp [chunkExps_def]

/-- Two nonzero `DyckWord`s with identical `chunkExps` have identical `rpfNatEval`. -/
theorem rpfNatEval_eq_of_chunkExps_eq {a b : DyckWord} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : chunkExps a = chunkExps b) : rpfNatEval a = rpfNatEval b := by
  rw [rpfNatEval_eq_prod_chunkExps ha, rpfNatEval_eq_prod_chunkExps hb]
  exact prod_fin_eq_len_eq_local (congrArg List.length h) _ _ fun i _ ↦ by simp [h]

private lemma factorization_prod_nthPrime_local {exps : List ℕ} {j : ℕ} :
    (∏ i : Fin exps.length, (Nat.nth Nat.Prime i.1) ^ exps[i]).factorization
        (Nat.nth Nat.Prime j) = exps[j]?.getD 0 := by
  have hnz : ∀ i ∈ (Finset.univ : Finset (Fin exps.length)),
      (Nat.nth Nat.Prime i.1) ^ exps[i] ≠ 0 := fun i _ ↦
    pow_ne_zero _ (Nat.prime_nth_prime i.1).ne_zero
  rw [Nat.factorization_prod_apply hnz]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hterm : ∀ i : Fin exps.length,
      exps[i] * ((Nat.nth Nat.Prime i.1).factorization (Nat.nth Nat.Prime j)) =
        if i.1 = j then exps[i] else 0 := fun i ↦ by
    by_cases hij : i.1 = j
    · simp only [hij, ↓reduceIte, (Nat.prime_nth_prime j).factorization_self, mul_one]
    · simp only [hij, ↓reduceIte]
      have hne : Nat.nth Nat.Prime i.1 ≠ Nat.nth Nat.Prime j :=
        fun heq ↦ hij ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective heq)
      have hfz : (Nat.nth Nat.Prime i.1).factorization (Nat.nth Nat.Prime j) = 0 :=
        (Nat.factorization_eq_zero_iff (Nat.nth Nat.Prime i.1) (Nat.nth Nat.Prime j)).mpr
          (.inr (.inl fun hdvd ↦ hne
            ((Nat.prime_dvd_prime_iff_eq (Nat.prime_nth_prime j)
              (Nat.prime_nth_prime i.1)).mp hdvd).symm))
      rw [hfz, mul_zero]
  simp_rw [hterm]
  by_cases hj : j < exps.length
  · rw [List.getElem?_eq_getElem hj, Option.getD_some, Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro i _ hi; simp [show i.1 ≠ j from fun h ↦ hi (Fin.ext h)]
    · simp
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [show i.1 ≠ j from fun h ↦ hj (h ▸ i.2)]

/-- Prime factorization exponent of `rpfNatEval w` (`w ≠ 0`) at the `j`-th prime. -/
theorem rpfNatEval_factorization_nthPrime {w : DyckWord} (hw : w ≠ 0) (j : ℕ) :
    (rpfNatEval w).factorization (Nat.nth Nat.Prime j) = (chunkExps w)[j]?.getD 0 := by
  rw [rpfNatEval_eq_prod_chunkExps hw, factorization_prod_nthPrime_local]

private lemma semilength_sum_eq (xs : List DyckWord) :
    xs.sum.semilength = (xs.map DyckWord.semilength).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, DyckWord.semilength_add, ih]

private lemma semilength_eq_zero_iff_zero {p : DyckWord} : p.semilength = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ DyckWord.toList_eq_nil.mp ?_, fun h ↦ h ▸ DyckWord.semilength_zero⟩
  rw [← List.length_eq_zero_iff, ← DyckWord.two_mul_semilength_eq_length, h]

/-- Every outer chunk `c ∈ dyckChunks w` equals `c.insidePart.nest`. -/
theorem chunk_eq_insidePart_nest {w c : DyckWord} (hc : c ∈ dyckChunks w) :
    c = c.insidePart.nest := by
  have hnest := mem_dyckChunks_isNested hc
  have h1 := DyckWord.nest_insidePart_add_outsidePart hnest.1
  have h2 : c.outsidePart = 0 := by rw [← DyckWord.nest_denest _ hnest, DyckWord.outsidePart_nest]
  simpa [h2] using h1.symm

/-- Every element of a list of `DyckWord`s has semilength at most that of the list's sum. -/
theorem semilength_mem_sum_le_of_mem :
    ∀ {cs : List DyckWord} {c : DyckWord}, c ∈ cs → c.semilength ≤ cs.sum.semilength
  | [], _, hc => by simp at hc
  | a :: as, c, hc => by
    rw [List.sum_cons, DyckWord.semilength_add]
    exact (List.mem_cons.mp hc).elim (fun h ↦ h ▸ Nat.le_add_right _ _)
      (fun has ↦ le_trans (semilength_mem_sum_le_of_mem has) (Nat.le_add_left _ _))

private lemma list_range_map_sum_eq_finset_sum (r : ℕ) (f : ℕ → ℕ) :
    ((List.range r).map f).sum = ∑ i ∈ Finset.range r, f i := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private lemma spell_eval_semilength_aux :
    ∀ k : ℕ, ∀ w : DyckWord, w.semilength = k →
      (rpfNatSpellWord (rpfNatEval w)).semilength ≤ w.semilength ∧
        ((rpfNatSpellWord (rpfNatEval w)).semilength = w.semilength →
          w = rpfNatSpellWord (rpfNatEval w)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hlen
    by_cases hw : w = 0
    · subst hw; simp
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt (rpfNatEval_pos hw)) with heq1 | hgt1
      · rw [← heq1, rpfNatSpellWord_one]
        have hw_d := (DyckWord.nest_insidePart_add_outsidePart hw).symm
        have hsemi : w.semilength = w.insidePart.semilength + 1 + w.outsidePart.semilength := by
          conv_lhs => rw [hw_d]; simp [DyckWord.semilength_add]
        refine ⟨by simp; omega, fun h1 ↦ ?_⟩
        simp only [DyckWord.semilength_nest, DyckWord.semilength_zero, zero_add] at h1
        have hin0 : w.insidePart = 0 := semilength_eq_zero_iff_zero.mp (by omega)
        have hout0 : w.outsidePart = 0 := semilength_eq_zero_iff_zero.mp (by omega)
        rw [hw_d, hin0, hout0, add_zero]
      · set n := rpfNatEval w with hn_def
        set cs := dyckChunks w with hcs_def
        set m := maxPrimeCount n with hm_def
        have hfac : ∀ j : ℕ, n.factorization (Nat.nth Nat.Prime j) =
            if hj : j < cs.length then rpfNatEval cs[j].insidePart else 0 := fun j ↦ by
          rw [hn_def, rpfNatEval_factorization_nthPrime hw j]
          by_cases hj : j < cs.length
          · simp [chunkExps_def, ← hcs_def, hj]
          · simp [chunkExps_def, ← hcs_def, hj]
        have hm_le : m ≤ cs.length := by
          by_contra hnot
          have hlast := last_prime_factorization_ne_zero hgt1
          rw [← hm_def, hfac (m - 1)] at hlast
          simp [show ¬ m - 1 < cs.length by omega] at hlast
        have hspell_semi' : (rpfNatSpellWord n).semilength = ∑ i ∈ Finset.range m,
            if hi : i < cs.length then
              (rpfNatSpellWord (rpfNatEval cs[i].insidePart)).semilength + 1 else 0 := by
          rw [rpfNatSpellWord_of_one_lt hgt1, ← hm_def, semilength_sum_eq, List.map_map,
            list_range_map_sum_eq_finset_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hlt := lt_of_lt_of_le (Finset.mem_range.mp hi) hm_le
          dsimp only [Function.comp_apply]; rw [DyckWord.semilength_nest, hfac i]; simp [hlt]
        have hw_semi : w.semilength = ∑ i ∈ Finset.range cs.length,
            if hi : i < cs.length then cs[i].insidePart.semilength + 1 else 0 := by
          conv_lhs => rw [← dyckChunks_sum w]
          rw [← hcs_def, semilength_sum_eq, show cs.map DyckWord.semilength =
              (List.range cs.length).map fun i ↦
                if hi : i < cs.length then cs[i].insidePart.semilength + 1 else 0 from
            List.ext_getElem (by simp) fun i hi1 _ ↦ by
              have hi : i < cs.length := by simpa using hi1
              simp only [List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
              have hmem_i : cs[i] ∈ dyckChunks w := by rw [← hcs_def]; exact List.getElem_mem hi
              rw [chunk_eq_insidePart_nest (c := cs[i]) hmem_i]
              simp,
            list_range_map_sum_eq_finset_sum]
        have hchild_ih : ∀ (i : ℕ) (hi : i < cs.length),
            (rpfNatSpellWord (rpfNatEval cs[i].insidePart)).semilength ≤
              cs[i].insidePart.semilength ∧
            ((rpfNatSpellWord (rpfNatEval cs[i].insidePart)).semilength =
              cs[i].insidePart.semilength →
              cs[i].insidePart = rpfNatSpellWord (rpfNatEval cs[i].insidePart)) := fun i hi ↦ by
          have hmem : cs[i] ∈ dyckChunks w := by rw [← hcs_def]; exact List.getElem_mem hi
          have hlt_k : cs[i].insidePart.semilength < k := by
            rw [← hlen, ← dyckChunks_sum w]
            exact lt_of_lt_of_le (DyckWord.semilength_insidePart_lt (mem_dyckChunks_ne_zero hmem))
              (semilength_mem_sum_le_of_mem hmem)
          exact ih cs[i].insidePart.semilength hlt_k cs[i].insidePart rfl
        have hsum_split := Finset.sum_range_add_sum_Ico
          (fun i ↦ if hi : i < cs.length then cs[i].insidePart.semilength + 1 else 0) hm_le
        have hterm_le : (∑ i ∈ Finset.range m, if hi : i < cs.length then
            (rpfNatSpellWord (rpfNatEval cs[i].insidePart)).semilength + 1 else 0) ≤
            ∑ i ∈ Finset.range m, if hi : i < cs.length then cs[i].insidePart.semilength + 1
              else 0 := Finset.sum_le_sum fun i hi ↦ by
          have hlt := lt_of_lt_of_le (Finset.mem_range.mp hi) hm_le
          simp only [hlt, ↓reduceDIte]; exact Nat.add_le_add_right (hchild_ih i hlt).1 1
        refine ⟨by rw [hspell_semi', hw_semi, ← hsum_split]; omega, fun heq ↦ ?_⟩
        rw [hspell_semi', hw_semi, ← hsum_split] at heq
        have htail_zero : (∑ i ∈ Finset.Ico m cs.length,
            if hi : i < cs.length then cs[i].insidePart.semilength + 1 else 0) = 0 := by omega
        have hm_eq : m = cs.length := by
          by_contra hne_m
          have hlt_m : m < cs.length := lt_of_le_of_ne hm_le hne_m
          have hz := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp htail_zero m
            (Finset.mem_Ico.mpr ⟨le_rfl, hlt_m⟩)
          simp [hlt_m] at hz
        have hsum_eq : (∑ i ∈ Finset.range m, if hi : i < cs.length then
            (rpfNatSpellWord (rpfNatEval cs[i].insidePart)).semilength + 1 else 0) =
            ∑ i ∈ Finset.range m, if hi : i < cs.length then cs[i].insidePart.semilength + 1
              else 0 := by omega
        rw [rpfNatSpellWord_of_one_lt hgt1, ← hm_def, ← dyckChunks_sum w, ← hcs_def]
        congr 1
        refine List.ext_getElem (by simp [hm_eq]) fun i hi1 hi2 ↦ ?_
        rw [List.getElem_map, List.getElem_range]
        have hi : i < m := by simpa using hi2
        have hi_cs : i < cs.length := hm_eq ▸ hi
        have hpt := (Finset.sum_eq_sum_iff_of_le fun j hj ↦ by
          have hj_cs := lt_of_lt_of_le (Finset.mem_range.mp hj) hm_le
          simp only [hj_cs, ↓reduceDIte]
          exact Nat.add_le_add_right (hchild_ih j hj_cs).1 1).mp hsum_eq i (Finset.mem_range.mpr hi)
        simp only [hi_cs, ↓reduceDIte, Nat.add_right_cancel_iff] at hpt
        rw [hfac i]; simp only [hi_cs, ↓reduceDIte, ← (hchild_ih i hi_cs).2 hpt]
        exact chunk_eq_insidePart_nest (by rw [← hcs_def]; exact List.getElem_mem hi_cs)

/-- For every `DyckWord` `w`, the minimal natural RPF spelling of `rpfNatEval w` has semilength at
most `w.semilength`. -/
theorem semilength_rpfNatSpellWord_rpfNatEval_le (w : DyckWord) :
    (rpfNatSpellWord (rpfNatEval w)).semilength ≤ w.semilength :=
  (spell_eval_semilength_aux w.semilength w rfl).1

/-- `(rpfNatSpellWord (rpfNatEval w)).semilength = w.semilength` holds iff `w` equals the minimal
natural RPF spelling of its evaluation. -/
theorem semilength_rpfNatSpellWord_rpfNatEval_eq_iff (w : DyckWord) :
    (rpfNatSpellWord (rpfNatEval w)).semilength = w.semilength ↔
      w = rpfNatSpellWord (rpfNatEval w) :=
  ⟨(spell_eval_semilength_aux w.semilength w rfl).2, fun h ↦ by rw [← h]⟩

/-- A `DyckWord` `w` equals `rpfNatSpellWord (rpfNatEval w)` iff `w.toList ∈ stdMinNatRPFLang`. -/
theorem eq_rpfNatSpellWord_rpfNatEval_iff_mem_stdMinNatRPFLang (w : DyckWord) :
    w = rpfNatSpellWord (rpfNatEval w) ↔ w.toList ∈ stdMinNatRPFLang :=
  ⟨fun h ↦ h ▸ rpfNatSpellWord_mem_stdMinNatRPFLang _, fun h ↦ (rpfNatSpellWord_rpfNatEval h).symm⟩

/-- `IsInflationOf d d'` holds when `d` and `d'` have the same standard natural evaluation and `d`
is strictly longer than `d'`. -/
def IsInflationOf (d d' : DyckWord) : Prop :=
  rpfNatEval d = rpfNatEval d' ∧ d'.toList.length < d.toList.length

theorem isInflationOf_def (d d' : DyckWord) :
    IsInflationOf d d' = (rpfNatEval d = rpfNatEval d' ∧ d'.toList.length < d.toList.length) := by
  rfl

@[simp, grind =] theorem isInflationOf_iff (d d' : DyckWord) :
    IsInflationOf d d' ↔ rpfNatEval d = rpfNatEval d' ∧ d'.toList.length < d.toList.length := by rfl

/-- `IsInflation d` holds when `d` is an inflation of some `DyckWord`. -/
def IsInflation (d : DyckWord) : Prop := ∃ w : DyckWord, IsInflationOf d w

theorem isInflation_def (d : DyckWord) : IsInflation d = ∃ w : DyckWord, IsInflationOf d w := by rfl
@[simp] theorem isInflation_iff (d : DyckWord) :
    IsInflation d ↔ ∃ w : DyckWord, IsInflationOf d w := by rfl

/-- `w` is an inflation iff `w ≠ rpfNatSpellWord (rpfNatEval w)`. -/
theorem isInflation_iff_ne_spell (w : DyckWord) :
    IsInflation w ↔ w ≠ rpfNatSpellWord (rpfNatEval w) := by
  refine ⟨?_, fun hne ↦ ⟨rpfNatSpellWord (rpfNatEval w), (rpfNatEval_rpfNatSpellWord _).symm, ?_⟩⟩
  · rintro ⟨d', heval, hlen⟩ heq
    rw [← DyckWord.two_mul_semilength_eq_length, ← DyckWord.two_mul_semilength_eq_length] at hlen
    have hle := heval ▸ semilength_rpfNatSpellWord_rpfNatEval_le d'
    have : w.semilength ≤ d'.semilength := by simpa [← heq] using hle
    omega
  · rw [← DyckWord.two_mul_semilength_eq_length, ← DyckWord.two_mul_semilength_eq_length]
    have hle := semilength_rpfNatSpellWord_rpfNatEval_le w
    have hne_s := mt (semilength_rpfNatSpellWord_rpfNatEval_eq_iff w).mp hne
    omega

/-- `w` is an inflation iff `w.toList ∉ stdMinNatRPFLang`. -/
theorem isInflation_iff_not_mem_stdMinNatRPFLang (w : DyckWord) :
    IsInflation w ↔ w.toList ∉ stdMinNatRPFLang := by
  rw [isInflation_iff_ne_spell, not_iff_not]
  exact eq_rpfNatSpellWord_rpfNatEval_iff_mem_stdMinNatRPFLang w

/-- `IsDeflationOf d' d` holds when `d` is an inflation of `d'`. -/
def IsDeflationOf (d' d : DyckWord) : Prop := IsInflationOf d d'

theorem isDeflationOf_def (d' d : DyckWord) : IsDeflationOf d' d = IsInflationOf d d' := by rfl
@[simp, grind =] theorem isDeflationOf_iff (d' d : DyckWord) :
    IsDeflationOf d' d ↔ IsInflationOf d d' := by rfl

/-- `CollapsesTo w w'` holds when `w ≠ w'`, `rpfNatEval w = rpfNatEval w'`, and `w'` belongs to
`stdMinNatRPFLang`. -/
def CollapsesTo (w w' : DyckWord) : Prop :=
  w ≠ w' ∧ rpfNatEval w = rpfNatEval w' ∧ w'.toList ∈ stdMinNatRPFLang

theorem collapsesTo_def (w w' : DyckWord) :
    CollapsesTo w w' = (w ≠ w' ∧ rpfNatEval w = rpfNatEval w' ∧ w'.toList ∈ stdMinNatRPFLang) := by
  rfl

@[simp, grind =] theorem collapsesTo_iff_mem (w w' : DyckWord) :
    CollapsesTo w w' ↔ w ≠ w' ∧ rpfNatEval w = rpfNatEval w' ∧ w'.toList ∈ stdMinNatRPFLang := by
  rfl

/-- `w` collapses to `w'` iff `w.toList ∉ stdMinNatRPFLang` and
`w' = rpfNatSpellWord (rpfNatEval w)`. -/
theorem collapsesTo_iff (w w' : DyckWord) :
    CollapsesTo w w' ↔ w.toList ∉ stdMinNatRPFLang ∧ w' = rpfNatSpellWord (rpfNatEval w) := by
  rw [collapsesTo_iff_mem]
  refine ⟨fun ⟨hne, heval, hmem⟩ ↦ ?_, fun ⟨hnot, hw'⟩ ↦ ?_⟩
  · have hw' : w' = rpfNatSpellWord (rpfNatEval w) := by rw [heval, rpfNatSpellWord_rpfNatEval hmem]
    exact ⟨fun hw_m ↦ hne (by rw [hw', rpfNatSpellWord_rpfNatEval hw_m]), hw'⟩
  · subst hw'
    exact ⟨fun heq ↦ hnot (heq ▸ rpfNatSpellWord_mem_stdMinNatRPFLang _),
      (rpfNatEval_rpfNatSpellWord _).symm, rpfNatSpellWord_mem_stdMinNatRPFLang _⟩

/-- `w = (()()(())()())()()()` collapses to `w' = (()()(()))`, with both evaluating to `32`. -/
theorem collapse_example_32 :
    let w5 := emptyPair + emptyPair + emptyPair.nest
    let w := (w5 + contiguousEmptyPairs 2).nest + contiguousEmptyPairs 3
    let w' := w5.nest
    CollapsesTo w w' ∧ rpfNatEval w = 32 ∧ rpfNatEval w' = 32 := by
  dsimp only
  set w5 := emptyPair + emptyPair + emptyPair.nest
  have hp2 : Nat.nth Nat.Prime 2 = 5 := by
    rw [← (by decide : Nat.count Nat.Prime 5 = 2)]; exact Nat.nth_count (by decide)
  have hw5_spell : rpfNatSpellWord 5 = w5 := by
    have h := rpfNatSpellWord_prod_nthPrime (exps := [0, 0, 1]) (by simp) (by simp)
    simpa [Fin.prod_univ_three, Nat.nth_prime_zero_eq_two, hp2, w5, emptyPair_def, add_assoc]
      using h
  have hw5_eval : rpfNatEval w5 = 5 := by rw [← hw5_spell, rpfNatEval_rpfNatSpellWord]
  have hw'_spell : rpfNatSpellWord 32 = w5.nest := by
    have h := rpfNatSpellWord_prod_nthPrime (exps := [5]) (by simp) (by simp)
    simpa [Fin.prod_univ_one, Nat.nth_prime_zero_eq_two, hw5_spell] using h
  have hw_eval : rpfNatEval ((w5 + contiguousEmptyPairs 2).nest + contiguousEmptyPairs 3) = 32 := by
    rw [rpfNatEval_add_contiguousEmptyPairs DyckWord.nest_ne_zero, rpfNatEval_nest,
      rpfNatEval_add_contiguousEmptyPairs (by simp [w5]), hw5_eval]; norm_num
  have hw'_eval : rpfNatEval w5.nest = 32 := by rw [rpfNatEval_nest, hw5_eval]; norm_num
  refine ⟨⟨fun heq ↦ ?_, hw_eval.trans hw'_eval.symm,
    hw'_spell ▸ rpfNatSpellWord_mem_stdMinNatRPFLang 32⟩, hw_eval, hw'_eval⟩
  have hs := congrArg DyckWord.semilength heq
  simp [w5, DyckWord.semilength_add] at hs

/-! ### Standard inflationary degree, tree formula, and quasiminimal language `𝒟_{r_qmin}` -/

/-- `CanDeleteEmptyPairs w n` holds when deleting a substring of `n` contiguous empty pairs from
`w` yields a `DyckWord` `w'` with `rpfNatEval w' = rpfNatEval w`. -/
def CanDeleteEmptyPairs (w : DyckWord) (n : ℕ) : Prop :=
  ∃ (x y : List DyckStep) (w' : DyckWord),
    w.toList = x ++ (contiguousEmptyPairs n).toList ++ y ∧
      w'.toList = x ++ y ∧ rpfNatEval w' = rpfNatEval w

theorem canDeleteEmptyPairs_def (w : DyckWord) (n : ℕ) :
    CanDeleteEmptyPairs w n = ∃ (x y : List DyckStep) (w' : DyckWord),
      w.toList = x ++ (contiguousEmptyPairs n).toList ++ y ∧
        w'.toList = x ++ y ∧ rpfNatEval w' = rpfNatEval w := by rfl

/-- Deleting `0` contiguous empty pairs is always valid (`w' = w`). -/
@[simp] theorem canDeleteEmptyPairs_zero (w : DyckWord) : CanDeleteEmptyPairs w 0 :=
  ⟨[], w.toList, w, by rw [contiguousEmptyPairs_zero]; rfl, rfl, rfl⟩

/-- Any deletable block of `n` contiguous empty pairs satisfies `n ≤ w.semilength`. -/
theorem le_semilength_of_canDeleteEmptyPairs {w : DyckWord} {n : ℕ}
    (h : CanDeleteEmptyPairs w n) : n ≤ w.semilength := by
  rcases h with ⟨x, y, _, hlen_eq, _, _⟩
  have hl := congrArg List.length hlen_eq
  rw [← DyckWord.two_mul_semilength_eq_length, List.length_append, List.length_append,
    length_toList_contiguousEmptyPairs] at hl
  omega

/-- The standard inflationary degree `dinf_r(w)` of a `DyckWord` `w`. -/
noncomputable def stdInfDegree (w : DyckWord) : ℕ :=
  @Nat.findGreatest (CanDeleteEmptyPairs w) (Classical.decPred _) w.semilength

theorem stdInfDegree_def (w : DyckWord) :
    stdInfDegree w =
      @Nat.findGreatest (CanDeleteEmptyPairs w) (Classical.decPred _) w.semilength := by rfl

theorem stdInfDegree_le_semilength (w : DyckWord) : stdInfDegree w ≤ w.semilength := by
  let _ : DecidablePred (CanDeleteEmptyPairs w) := Classical.decPred _
  exact Nat.findGreatest_le w.semilength

/-- `CanDeleteEmptyPairs w (stdInfDegree w)` always holds. -/
theorem canDeleteEmptyPairs_stdInfDegree (w : DyckWord) :
    CanDeleteEmptyPairs w (stdInfDegree w) := by
  let _ : DecidablePred (CanDeleteEmptyPairs w) := Classical.decPred _
  exact Nat.findGreatest_spec (Nat.zero_le w.semilength) (canDeleteEmptyPairs_zero w)

/-- Every `n` with `CanDeleteEmptyPairs w n` satisfies `n ≤ stdInfDegree w`. -/
theorem le_stdInfDegree_of_canDeleteEmptyPairs {w : DyckWord} {n : ℕ}
    (h : CanDeleteEmptyPairs w n) : n ≤ stdInfDegree w := by
  let _ : DecidablePred (CanDeleteEmptyPairs w) := Classical.decPred _
  exact Nat.le_findGreatest (le_semilength_of_canDeleteEmptyPairs h) h

/-- Characterization of `stdInfDegree w = m` as the maximum `n` satisfying `CanDeleteEmptyPairs w
n`. -/
theorem stdInfDegree_eq_iff (w : DyckWord) (m : ℕ) :
    stdInfDegree w = m ↔ CanDeleteEmptyPairs w m ∧ ∀ n, m < n → ¬ CanDeleteEmptyPairs w n := by
  refine ⟨fun hm ↦ hm ▸ ⟨canDeleteEmptyPairs_stdInfDegree w,
    fun n hlt hn ↦ Nat.not_le_of_lt hlt (le_stdInfDegree_of_canDeleteEmptyPairs hn)⟩,
    fun ⟨hm, hmax⟩ ↦ le_antisymm ?_ (le_stdInfDegree_of_canDeleteEmptyPairs hm)⟩
  by_contra hlt
  exact hmax _ (Nat.lt_of_not_ge hlt) (canDeleteEmptyPairs_stdInfDegree w)

@[simp] theorem stdInfDegree_zero : stdInfDegree 0 = 0 :=
  Nat.eq_zero_of_le_zero (DyckWord.semilength_zero ▸ stdInfDegree_le_semilength 0)

/-- Number of leading `emptyPair` elements in a list of `DyckWord`s. -/
def countLeadingEmpty : List DyckWord → ℕ
  | [] => 0
  | c :: cs => if c.toList = [DyckStep.U, DyckStep.D] then countLeadingEmpty cs + 1 else 0

private lemma countLeadingEmpty_replicate (k : ℕ) :
    countLeadingEmpty (List.replicate k emptyPair) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, countLeadingEmpty, ih]

private lemma countLeadingEmpty_replicate_append (k : ℕ) {c : DyckWord} (hc : c ≠ emptyPair)
    (rest : List DyckWord) :
    countLeadingEmpty (List.replicate k emptyPair ++ c :: rest) = k := by
  induction k with
  | zero =>
    have hne : c.toList ≠ [DyckStep.U, DyckStep.D] := fun h ↦ hc (DyckWord.ext h)
    simp [countLeadingEmpty, hne]
  | succ k ih => simp [List.replicate_succ, countLeadingEmpty, ih]

private lemma leadingEmpty_decomp :
    ∀ l : List DyckWord, l = List.replicate l.length emptyPair ∨
      ∃ c rest, c ≠ emptyPair ∧ l = List.replicate (countLeadingEmpty l) emptyPair ++ c :: rest
  | [] => Or.inl rfl
  | a :: as => by
    by_cases ha : a.toList = [DyckStep.U, DyckStep.D]
    · have ha_eq : a = emptyPair := DyckWord.ext ha
      rcases leadingEmpty_decomp as with has | ⟨c, rest, hc, has⟩
      · left; simpa [ha_eq, List.replicate_succ] using has
      · right; refine ⟨c, rest, hc, ?_⟩
        simp only [countLeadingEmpty, ha, ↓reduceIte]
        simpa [ha_eq, List.replicate_succ] using has
    · right
      refine ⟨a, as, fun h ↦ ha (h ▸ emptyPair_toList), ?_⟩
      simp [countLeadingEmpty, ha]

private lemma sum_replicate_emptyPair (k : ℕ) :
    (List.replicate k emptyPair).sum = contiguousEmptyPairs k := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.sum_cons, ih, contiguousEmptyPairs_succ_left]

/-- Number of trailing `emptyPair` chunks in `dyckChunks w` removable without changing
`rpfNatEval w`. -/
def trailingEmptyCount (w : DyckWord) : ℕ :=
  let r := countLeadingEmpty (dyckChunks w).reverse
  if r = (dyckChunks w).length then r - 1 else r

theorem trailingEmptyCount_def (w : DyckWord) :
    trailingEmptyCount w =
      let r := countLeadingEmpty (dyckChunks w).reverse
      if r = (dyckChunks w).length then r - 1 else r := by rfl

@[simp] theorem trailingEmptyCount_zero : trailingEmptyCount 0 = 0 := by
  rw [trailingEmptyCount_def]; simp [countLeadingEmpty]

@[simp] theorem trailingEmptyCount_contiguousEmptyPairs (k : ℕ) :
    trailingEmptyCount (contiguousEmptyPairs k) = k - 1 := by
  rw [trailingEmptyCount_def, dyckChunks_contiguousEmptyPairs, List.reverse_replicate,
    countLeadingEmpty_replicate, List.length_replicate]
  simp

/-- For nonzero `u` whose last chunk is not `emptyPair`, `trailingEmptyCount (u +
contiguousEmptyPairs k) = k`. -/
theorem trailingEmptyCount_add_contiguousEmptyPairs {u : DyckWord} (hu : u ≠ 0)
    (hlast : (dyckChunks u).getLast (by simpa using hu) ≠ emptyPair) (k : ℕ) :
    trailingEmptyCount (u + contiguousEmptyPairs k) = k := by
  have hne_cs : dyckChunks u ≠ [] := by simpa using hu
  have hrev_u : (dyckChunks u).reverse =
      (dyckChunks u).getLast hne_cs :: (dyckChunks u).dropLast.reverse := by
    conv_lhs => rw [← List.dropLast_append_getLast hne_cs]
    simp
  have hrev : (dyckChunks (u + contiguousEmptyPairs k)).reverse =
      List.replicate k emptyPair ++
        (dyckChunks u).getLast hne_cs :: (dyckChunks u).dropLast.reverse := by
    rw [dyckChunks_add, dyckChunks_contiguousEmptyPairs, List.reverse_append,
      List.reverse_replicate, hrev_u]
  rw [trailingEmptyCount_def, hrev, countLeadingEmpty_replicate_append k hlast]
  have hlen : (dyckChunks (u + contiguousEmptyPairs k)).length = (dyckChunks u).length + k := by
    simp
  have hpos : 0 < (dyckChunks u).length := List.length_pos_iff.mpr hne_cs
  dsimp only
  rw [hlen, ite_eq_right_iff]
  intro h; omega

/-- Canonical trailing-empty-pair dichotomy for any `DyckWord`. -/
theorem trailingEmptyCount_split (w : DyckWord) :
    (∃ k : ℕ, w = contiguousEmptyPairs k ∧ trailingEmptyCount w = k - 1) ∨
      ∃ (u : DyckWord) (hu : u ≠ 0),
        (dyckChunks u).getLast (by simpa using hu) ≠ emptyPair ∧
          w = u + contiguousEmptyPairs (trailingEmptyCount w) := by
  rcases leadingEmpty_decomp (dyckChunks w).reverse with hall | ⟨c, rest, hc, hdecomp⟩
  · left
    set k := (dyckChunks w).length
    have hcs : dyckChunks w = List.replicate k emptyPair := by
      have hr := congrArg List.reverse hall
      simpa [k] using hr
    have hw : w = contiguousEmptyPairs k := by
      rw [← dyckChunks_sum w, hcs, sum_replicate_emptyPair]
    exact ⟨k, hw, hw ▸ trailingEmptyCount_contiguousEmptyPairs k⟩
  · right
    set k := countLeadingEmpty (dyckChunks w).reverse
    have hcs : dyckChunks w = (rest.reverse ++ [c]) ++ List.replicate k emptyPair := by
      have hr := congrArg List.reverse hdecomp
      simpa [List.reverse_append, List.append_assoc] using hr
    set u := (rest.reverse ++ [c]).sum
    have hnest_u : ∀ d ∈ rest.reverse ++ [c], d.IsNested := fun d hd ↦
      mem_dyckChunks_isNested (hcs ▸ List.mem_append_left _ hd)
    have hchunks_u : dyckChunks u = rest.reverse ++ [c] := dyckChunks_sum_of_forall_isNested hnest_u
    have hu_ne : u ≠ 0 := by intro h0; simp [h0] at hchunks_u
    have hlast_u : (dyckChunks u).getLast (by simpa using hu_ne) ≠ emptyPair := by
      simpa [hchunks_u] using hc
    have hw_eq : w = u + contiguousEmptyPairs k := by
      rw [← dyckChunks_sum w, hcs, List.sum_append, sum_replicate_emptyPair]
    have htec : trailingEmptyCount w = k := by
      rw [hw_eq, trailingEmptyCount_add_contiguousEmptyPairs hu_ne hlast_u k]
    exact ⟨u, hu_ne, hlast_u, htec ▸ hw_eq⟩

/-- Prepending `p` on the left cannot decrease `trailingEmptyCount`. -/
theorem trailingEmptyCount_le_add_left (p rest : DyckWord) :
    trailingEmptyCount rest ≤ trailingEmptyCount (p + rest) := by
  by_cases hp : p = 0
  · subst hp; simp
  · rcases trailingEmptyCount_split rest with ⟨k, rfl, _⟩ | ⟨u, hu, hlast, hrest⟩
    · rcases trailingEmptyCount_split p with ⟨m, rfl, _⟩ | ⟨u, hu, hlast, hp_eq⟩
      · rw [← contiguousEmptyPairs_add, trailingEmptyCount_contiguousEmptyPairs,
          trailingEmptyCount_contiguousEmptyPairs]; omega
      · conv_rhs => rw [hp_eq]
        rw [add_assoc, ← contiguousEmptyPairs_add,
          trailingEmptyCount_add_contiguousEmptyPairs hu hlast,
          trailingEmptyCount_contiguousEmptyPairs]; omega
    · conv_rhs => rw [hrest, ← add_assoc]
      have hpu : p + u ≠ 0 := by simp [hp]
      have hlast_pu : (dyckChunks (p + u)).getLast (by simpa using hpu) ≠ emptyPair := by
        have hne_u : dyckChunks u ≠ [] := by simpa using hu
        simpa [dyckChunks_add, List.getLast_append_of_ne_nil _ hne_u] using hlast
      rw [trailingEmptyCount_add_contiguousEmptyPairs hpu hlast_pu]

end Papers.arxiv_2102_02777
