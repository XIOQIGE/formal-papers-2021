module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson,
   "The Bose-Chowla argument for Sidon sets", arXiv:2104.12711,
   https://arxiv.org/abs/2104.12711 (DOI: https://doi.org/10.1016/j.jnt.2021.08.005).
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0);
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2104_12711.BoseChowla
public import Papers.arxiv_2104_12711.SidonSystemBounds

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factors
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.PrimesCongruent
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Constructing Large $\varphi$-Sidon Systems

This module formalizes Section 5 of Melvyn B. Nathanson,
*The Bose-Chowla argument for Sidon sets* (`arXiv:2104.12711`), together with the open problems
recorded in Section 6, under standard Lean axioms:
* **Lemma 1 (`BC-Sidon:lemma:uh-1`)**: for a prime `p` and `h ≥ 2`, there exists an integer `u`
  with $\gcd(u, p) = \gcd(u^h - 1, p) = 1$ if and only if $p - 1 \nmid h$.
* **Lemma 2 (`BC-Sidon:lemma:qh-1`)**: let $\mathcal{P}(h)$ be the finite set of primes $p$ such
  that $p - 1 \mid h$, and let $\varphi = c_1 x_1 + \cdots + c_h x_h$ have nonzero integer
  coefficients satisfying $\gcd(c_i, p) = 1$ for all $i$ and all $p \in \mathcal{P}(h)$. Then
  there exist positive integers $u, Q$ with $\gcd(u, Q) = 1$ such that every prime $q \equiv u
  \pmod Q$ satisfies $\gcd(q^h - 1, c_i) = 1$ for all $i$.
* **Theorem 3 (`BC-Sidon:theorem:BCN-1`)**: if $q$ is a prime (in fact any prime power) with
  $\gcd(q^h - 1, c_i) = 1$ for all $i \in \{1, \dots, h\}$, then there exists a $\varphi$-Sidon
  system $\mathcal{A} = (A_1, \dots, A_h)$ of multiplicity at most $h!$ with
  $A_i \subseteq \{1, \dots, q^h - 2\}$ and $|A_i| = q$ for all $i$; equivalently,
  $F_{\varphi, h!}(q^h - 2) \ge q$.
* **Theorem 4 (`BC-Sidon:theorem:BCN`)**: for $h \ge 2$ and nonzero coefficients $c_1, \dots, c_h$
  with $\gcd(c_i, p) = 1$ for all $i$ and all $p \in \mathcal{P}(h)$,
  $\liminf_{n \to \infty} \frac{F_{\varphi, h!}(n)}{n^{1/h}} \ge 1$.
  Note: the compiled LaTeX of Theorem 4 contains a minor typographical omission of the clause
  `$\gcd(c_i, p) = 1$` right before `for all $i \in \{1, \dots, h\}$ and $p \in \mathcal{P}(h)$`
  (clearly intended from the abstract, Lemma 2, and the proof of Theorem 4); we prove Theorem 4
  with this coprimality condition unconditionally under standard Lean axioms using Dirichlet's
  Prime Number Theorem in arithmetic progressions
  (`NumberField.Chebotarev.tendsto_primeCount_primesCongruent`), which already yields primes in
  intervals $((1 - \delta) y, y]$ for every fixed $\delta > 0$ — without needing the deeper
  Baker–Harman–Pintz short-interval exponent.

All declarations live in `namespace Papers.arxiv_2104_12711`.

## Main declarations

* `badPrimes`, `badPrimes_def`, `mem_badPrimes_iff`: the finite set $\mathcal{P}(h)$ of primes
  $p$ with $p - 1 \mid h$.
* `exists_coprime_and_pow_sub_one_coprime_iff`: Lemma 1 (`BC-Sidon:lemma:uh-1`).
* `exists_prog_coprime_pow_sub_one`: Lemma 2 (`BC-Sidon:lemma:qh-1`).
* `exists_linearFormSidon_of_prime_coprime_pow_sub_one`,
  `le_maxLinearFormSidonCard_prime_pow_sub_two`: Theorem 3 (`BC-Sidon:theorem:BCN-1`).
* `exists_prime_in_ap_window`: prime existence in $((1 - \delta) y, y]$ for any fixed
  $\delta \in (0, 1)$ and coprime progression $u \pmod Q$, deduced directly from
  `NumberField.Chebotarev.tendsto_primeCount_primesCongruent`.
* `one_le_liminf_maxLinearFormSidonCard_div_rpow`: Theorem 4 (`BC-Sidon:theorem:BCN`).
* `largeSidonSystems_hyp_witness`: unconditional non-degenerate joint-hypothesis witness at
  $h = 2$, $c = (5, 7)$, and $q = 17$.
* `OpenProblemI`, `OpenProblemI_def`, `OpenProblemII`, `OpenProblemII_def`,
  `OpenProblemIII`, `OpenProblemIII_def`: formal statements of the three open problems from
  Section 6.

## Source correspondence

Corresponds to Sections 5 and 6 of `main.tex` inside
`Papers.arxiv_2104_12711`:
* ``, ``:
  `exists_coprime_and_pow_sub_one_coprime_iff`.
* ``: `badPrimes`, `exists_prog_coprime_pow_sub_one`.
* ``, ``:
  `exists_linearFormSidon_of_prime_coprime_pow_sub_one`,
  `le_maxLinearFormSidonCard_prime_pow_sub_two`.
* ``: `one_le_liminf_maxLinearFormSidonCard_div_rpow`.
* Section 6 (lines 853–878): `OpenProblemI`, `OpenProblemII`, `OpenProblemIII`.

## Formalization Notes

See `README.md#formalization-notes` for the typographical omission of `$\gcd(c_i, p) = 1$`
in the statement of Theorem 4 (``).
-/

public section

namespace Papers.arxiv_2104_12711

open Finset Filter Polynomial
open scoped Topology NumberField

/-! ### The Finite Set $\mathcal{P}(h)$ of Primes with $p - 1 \mid h$ -/

/-- The finite set $\mathcal{P}(h)$ of primes `p` such that `p - 1` divides `h` (for `h ≥ 1`,
every such prime satisfies `p ≤ h + 1`). -/
def badPrimes (h : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (h + 1)).filter fun p ↦ p.Prime ∧ p - 1 ∣ h

/-- Definitional unfolding of `badPrimes`. -/
theorem badPrimes_def (h : ℕ) :
    badPrimes h = (Finset.Icc 2 (h + 1)).filter fun p ↦ p.Prime ∧ p - 1 ∣ h := by
  rw [badPrimes]

/-- Membership characterization for `badPrimes` when `1 ≤ h`:
`p ∈ badPrimes h ↔ p.Prime ∧ p - 1 ∣ h`. -/
@[simp, grind =]
theorem mem_badPrimes_iff {h p : ℕ} (hh : 1 ≤ h) :
    p ∈ badPrimes h ↔ p.Prime ∧ p - 1 ∣ h := by
  rw [badPrimes_def, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact fun ⟨_, hp⟩ ↦ hp
  · rintro ⟨hp, hdvd⟩
    have hle : p - 1 ≤ h := Nat.le_of_dvd hh hdvd
    have hp2 : 2 ≤ p := hp.two_le
    exact ⟨⟨hp2, by omega⟩, hp, hdvd⟩

/-! ### Coprime Residues and Arithmetic Progressions for $q^h - 1$ -/

/-- For a prime number `p` and any natural number `h`, there exists an integer `u` such that
`Int.gcd u p = 1` and `Int.gcd (u ^ h - 1) p = 1` if and only if `¬ (p - 1 ∣ h)`. -/
theorem exists_coprime_and_pow_sub_one_coprime_iff {p h : ℕ} (hp : p.Prime) :
    (∃ u : ℤ, Int.gcd u p = 1 ∧ Int.gcd (u ^ h - 1) p = 1) ↔ ¬ (p - 1 ∣ h) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨u, hu_cop, huh_cop⟩ ⟨t, ht⟩
    have hne0 : (u : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : (p : ℤ) ∣ u := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp h0
      have hgcd : p ∣ Int.gcd u p :=
        Nat.dvd_gcd (Int.natCast_dvd.mp hdvd) (dvd_refl p)
      rw [hu_cop] at hgcd
      exact hp.ne_one (Nat.dvd_one.mp hgcd)
    have hflt : (u : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne0
    have hpow : ((u ^ h - 1 : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [ht, pow_mul, hflt, one_pow, sub_self]
    have hdvd : (p : ℤ) ∣ u ^ h - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (u ^ h - 1) p).mp hpow
    have hgcd : p ∣ Int.gcd (u ^ h - 1) p :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hdvd) (dvd_refl p)
    rw [huh_cop] at hgcd
    exact hp.ne_one (Nat.dvd_one.mp hgcd)
  · intro hndvd
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
      have h1 : orderOf g = Nat.card (Subgroup.zpowers g) := (Nat.card_zpowers g).symm
      rw [h1, htop]
      calc
        Nat.card (⊤ : Subgroup (ZMod p)ˣ) = Nat.card (ZMod p)ˣ :=
          Nat.card_congr Subgroup.topEquiv.toEquiv
        _ = Fintype.card (ZMod p)ˣ := Nat.card_eq_fintype_card
        _ = p - 1 := ZMod.card_units p
    have hgh_ne : g ^ h ≠ 1 := by
      intro h1
      have hdvd : orderOf g ∣ h := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hdvd
      exact hndvd hdvd
    let u : ℤ := ((g : ZMod p).val : ℤ)
    have hu_cast : (u : ZMod p) = (g : ZMod p) := by
      simp [u]
    have hcop_iff : ∀ z : ℤ, Int.gcd z p = 1 ↔ (z : ZMod p) ≠ 0 := by
      intro z
      constructor
      · intro hcop h0
        have hdvd : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h0
        have h1 : p ∣ Int.gcd z p := Nat.dvd_gcd (Int.natCast_dvd.mp hdvd) (dvd_refl p)
        rw [hcop] at h1
        exact hp.ne_one (Nat.dvd_one.mp h1)
      · intro hnz
        have hndvd' : ¬ (p ∣ z.natAbs) := by
          intro hdv
          have hdvz : (p : ℤ) ∣ z := Int.natCast_dvd.mpr hdv
          exact hnz ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mpr hdvz)
        exact (hp.coprime_iff_not_dvd.mpr hndvd').symm
    refine ⟨u, (hcop_iff u).mpr ?_, (hcop_iff (u ^ h - 1)).mpr ?_⟩
    · rw [hu_cast]
      exact g.ne_zero
    · push_cast
      rw [hu_cast, sub_ne_zero]
      intro heq
      apply hgh_ne
      apply Units.ext
      simpa using heq

/-- Chinese Remainder Theorem for a finite set of distinct primes: given residues `r p : ℕ` for
each prime `p ∈ S`, there exists `u : ℕ` with `u ≡ r p [MOD p]` for all `p ∈ S`. -/
private lemma exists_modEq_of_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (r : ℕ → ℕ) :
    ∃ u : ℕ, ∀ p ∈ S, u ≡ r p [MOD p] := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨u₀, hu₀⟩ := ih hS'
    set M := ∏ q ∈ S, q
    have hcop : Nat.Coprime p M := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hq_prime : q.Prime := hS' q hq
      have hne : p ≠ q := fun h ↦ hpS (h ▸ hq)
      exact (Nat.coprime_primes hp hq_prime).mpr hne
    let u := (Nat.chineseRemainder hcop (r p) u₀).1
    have hu_p : u ≡ r p [MOD p] := (Nat.chineseRemainder hcop (r p) u₀).2.1
    have hu_M : u ≡ u₀ [MOD M] := (Nat.chineseRemainder hcop (r p) u₀).2.2
    refine ⟨u, fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · exact hu_p
    · exact (hu_M.of_dvd (Finset.dvd_prod_of_mem id hqS)).trans (hu₀ q hqS)

/-- Let `h ≥ 2` and let $\varphi = c_1 x_1 + \cdots + c_h x_h$ have nonzero integer coefficients
such that `Int.gcd (c i) p = 1` for all `i` and all `p ∈ badPrimes h`. Then there exist
positive integers `u` and `Q` with `Nat.Coprime u Q` such that every prime `q` with
`q ≡ u [MOD Q]` satisfies `Int.gcd ((q : ℤ) ^ h - 1) (c i) = 1` for all `i`. -/
theorem exists_prog_coprime_pow_sub_one {h : ℕ} (hh : 2 ≤ h) {c : Fin h → ℤ}
    (hc : ∀ i, c i ≠ 0)
    (hcop : ∀ i, ∀ p ∈ badPrimes h, Int.gcd (c i) p = 1) :
    ∃ u Q : ℕ, 0 < u ∧ 0 < Q ∧ Nat.Coprime u Q ∧
      ∀ q : ℕ, q.Prime → q ≡ u [MOD Q] → ∀ i : Fin h, Int.gcd ((q : ℤ) ^ h - 1) (c i) = 1 := by
  classical
  have hh1 : 1 ≤ h := by omega
  let P : Finset ℕ := Finset.univ.biUnion fun i : Fin h ↦ (c i).natAbs.primeFactors
  have hP_prime : ∀ p ∈ P, p.Prime := by
    intro p hp
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors hpi
  have hP_not_bad : ∀ p ∈ P, ¬ (p - 1 ∣ h) := by
    intro p hp hdvd
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpi
    have hpdvd : p ∣ (c i).natAbs := Nat.dvd_of_mem_primeFactors hpi
    have hbad : p ∈ badPrimes h := (mem_badPrimes_iff hh1).mpr ⟨hprime, hdvd⟩
    have h1 : Int.gcd (c i) p = 1 := hcop i p hbad
    have h2 : p ∣ Int.gcd (c i) p := Nat.dvd_gcd hpdvd (dvd_refl p)
    rw [h1] at h2
    exact hprime.ne_one (Nat.dvd_one.mp h2)
  have hex : ∀ p ∈ P, ∃ u_p : ℤ, Int.gcd u_p p = 1 ∧ Int.gcd (u_p ^ h - 1) p = 1 := fun p hp ↦
    (exists_coprime_and_pow_sub_one_coprime_iff (hP_prime p hp)).mpr (hP_not_bad p hp)
  let r : ℕ → ℕ := fun p ↦
    if hp : p ∈ P then ((hex p hp).choose % (p : ℤ)).toNat else 1
  obtain ⟨u₀, hu₀⟩ := exists_modEq_of_primes P hP_prime r
  let Q : ℕ := ∏ p ∈ P, p
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp ↦ (hP_prime p hp).pos
  let u : ℕ := u₀ + Q
  have hu_pos : 0 < u := by omega
  have hu_mod : ∀ (p : ℕ) (hp : p ∈ P), (u : ℤ) ≡ (hex p hp).choose [ZMOD p] := by
    intro p hp
    have hp_prime : p.Prime := hP_prime p hp
    have hu_p : u ≡ r p [MOD p] := by
      have h1 : u ≡ u₀ [MOD p] := by
        have hQ_dvd : p ∣ Q := Finset.dvd_prod_of_mem id hp
        have hadd : u₀ + Q ≡ u₀ + 0 [MOD p] :=
          Nat.ModEq.add_left u₀ (Nat.modEq_zero_iff_dvd.mpr hQ_dvd)
        simpa [u] using hadd
      exact h1.trans (hu₀ p hp)
    have hr_eq : (r p : ℤ) = (hex p hp).choose % (p : ℤ) := by
      have hrp : r p = ((hex p hp).choose % (p : ℤ)).toNat := by simp [r, hp]
      rw [hrp]
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hp_prime.ne_zero))
    have h2 : (u : ℤ) ≡ (r p : ℤ) [ZMOD p] := Int.natCast_modEq_iff.mpr hu_p
    rw [hr_eq] at h2
    exact h2.trans (Int.mod_modEq _ _)
  have hu_cop_Q : Nat.Coprime u Q := by
    refine Nat.Coprime.prod_right fun p hp ↦ ?_
    have hp_prime : p.Prime := hP_prime p hp
    have hmod := hu_mod p hp
    have hspec := (hex p hp).choose_spec.1
    have hndvd : ¬ (p ∣ u) := by
      intro hdv
      have hdvz : (p : ℤ) ∣ (u : ℤ) := Int.natCast_dvd_natCast.mpr hdv
      have h0 : (u : ℤ) ≡ 0 [ZMOD p] := Int.modEq_zero_iff_dvd.mpr hdvz
      have hup0 : (hex p hp).choose ≡ 0 [ZMOD p] := hmod.symm.trans h0
      have hdv_up : (p : ℤ) ∣ (hex p hp).choose := Int.modEq_zero_iff_dvd.mp hup0
      have h1 : p ∣ Int.gcd (hex p hp).choose p :=
        Nat.dvd_gcd (Int.natCast_dvd.mp hdv_up) (dvd_refl p)
      rw [hspec] at h1
      exact hp_prime.ne_one (Nat.dvd_one.mp h1)
    exact (hp_prime.coprime_iff_not_dvd.mpr hndvd).symm
  refine ⟨u, Q, hu_pos, hQ_pos, hu_cop_Q, ?_⟩
  intro q _ hq_mod i
  have hcop_nat : Nat.Coprime ((q : ℤ) ^ h - 1).natAbs (c i).natAbs := by
    refine Nat.coprime_of_dvd fun p hp hpdvd1 hpdvd2 ↦ ?_
    have hp_mem : p ∈ P := by
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      exact Nat.mem_primeFactors.mpr ⟨hp, hpdvd2, Int.natAbs_ne_zero.mpr (hc i)⟩
    have hq_p : (q : ℤ) ≡ (u : ℤ) [ZMOD p] :=
      Int.natCast_modEq_iff.mpr (hq_mod.of_dvd (Finset.dvd_prod_of_mem id hp_mem))
    have hq_up : (q : ℤ) ≡ (hex p hp_mem).choose [ZMOD p] := hq_p.trans (hu_mod p hp_mem)
    have hpow_mod : ((q : ℤ) ^ h - 1) ≡ ((hex p hp_mem).choose ^ h - 1) [ZMOD p] :=
      (hq_up.pow h).sub_right 1
    have hdv_q : (p : ℤ) ∣ (q : ℤ) ^ h - 1 := Int.natCast_dvd.mpr hpdvd1
    have hdv_up : (p : ℤ) ∣ (hex p hp_mem).choose ^ h - 1 :=
      Int.modEq_zero_iff_dvd.mp (hpow_mod.symm.trans (Int.modEq_zero_iff_dvd.mpr hdv_q))
    have h1 : p ∣ Int.gcd ((hex p hp_mem).choose ^ h - 1) p :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hdv_up) (dvd_refl p)
    rw [(hex p hp_mem).choose_spec.2] at h1
    exact hp.ne_one (Nat.dvd_one.mp h1)
  exact hcop_nat

/-! ### Bose–Chowla Construction for Linear Forms -/

/-- If `θ` generates a finite cyclic group `Lˣ` of order `m = Nat.card L - 1` and
`Int.gcd (Nat.card L - 1 : ℕ) c = 1`, then `θ ^ c` also generates `Lˣ`. -/
private lemma zpowers_zpow_eq_top_of_coprime {L : Type*} [Field L] [Finite L]
    {θ : Lˣ} (hθ : Subgroup.zpowers θ = ⊤) {c : ℤ}
    (hcop : Int.gcd (Nat.card L - 1 : ℕ) c = 1) :
    Subgroup.zpowers (θ ^ c) = ⊤ := by
  have hord : orderOf θ = Nat.card L - 1 :=
    orderOf_eq_natCard_sub_one_of_zpowers_eq_top hθ
  have hcop' : IsCoprime (orderOf θ : ℤ) c := by
    rw [hord]
    exact Int.isCoprime_iff_gcd_eq_one.mpr hcop
  obtain ⟨r, s, hrs⟩ := hcop'
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Subgroup.zpowers θ := hθ.symm ▸ Subgroup.mem_top x
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨s * k, ?_⟩
  have hcs : c * s = 1 - (orderOf θ : ℤ) * r := by linarith
  have h1 : θ ^ (c * s) = θ := by
    rw [hcs, zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, inv_one,
      mul_one]
  have hexp : c * (s * k) = (c * s) * k := by ring
  rw [← zpow_mul, hexp, zpow_mul, h1]

/-- **Bose–Chowla construction for linear forms**:
let `h ≥ 2`, let $\varphi = c_1 x_1 + \cdots + c_h x_h$ have integer coefficients, and let
`q` be a prime such that `Int.gcd ((q : ℤ) ^ h - 1) (c i) = 1` for all `i : Fin h` (which
automatically forces `c i ≠ 0` since `q ^ h - 1 ≥ 3`).
Then there exists an $h$-tuple $\mathcal{A} = (A_1, \dots, A_h)$ of finite sets of integers with
$A_i \subseteq \{1, \dots, q^h - 2\}$ and $|A_i| = q$ for all `i`, such that $\mathcal{A}$ is a
$\varphi$-Sidon system of multiplicity `h!`. -/
theorem exists_linearFormSidon_of_prime_coprime_pow_sub_one {h q : ℕ} (hh : 2 ≤ h)
    {c : Fin h → ℤ} (hq : q.Prime)
    (hcop : ∀ i : Fin h, Int.gcd ((q : ℤ) ^ h - 1) (c i) = 1) :
    ∃ A : Fin h → Finset ℤ,
      (∀ i, ∀ a ∈ A i, (1 : ℤ) ≤ a ∧ a ≤ (q ^ h - 2 : ℕ)) ∧
      (∀ i, (A i).card = q) ∧
      IsLinearFormSidon c (fun i ↦ (A i : Set ℤ)) h.factorial := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero h := ⟨by omega⟩
  let K := ZMod q
  let L := GaloisField q h
  have hcardK : Nat.card K = q := by rw [Nat.card_eq_fintype_card, ZMod.card q]
  have hfinrank : Module.finrank K L = h := GaloisField.finrank q (by omega)
  have hhL : 2 ≤ Module.finrank K L := hfinrank.symm ▸ hh
  have hcardL : Nat.card L = q ^ h := GaloisField.card q h (by omega)
  obtain ⟨θ, hθ_gen⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hθ : Subgroup.zpowers θ = ⊤ := eq_top_iff.mpr fun x _ ↦ hθ_gen x
  have hgen_ci : ∀ i : Fin h, Subgroup.zpowers (θ ^ (c i)) = ⊤ := fun i ↦ by
    refine zpowers_zpow_eq_top_of_coprime hθ ?_
    rw [hcardL]
    have hqh1 : 1 ≤ q ^ h := Nat.one_le_pow h q hq.pos
    have hcast : ((q ^ h - 1 : ℕ) : ℤ) = (q : ℤ) ^ h - 1 := by
      rw [Nat.cast_sub hqh1, Nat.cast_pow, Nat.cast_one]
    simpa [hcast] using hcop i
  let aExp : Fin h → K → ℤ := fun i lam ↦
    ((existsUnique_boseChowla_exp_of_gen (K := K) (L := L)
      hhL hθ (hgen_ci i) lam).choose : ℤ)
  have haExp_spec : ∀ i lam,
      (1 : ℤ) ≤ aExp i lam ∧ aExp i lam ≤ (q ^ h - 2 : ℕ) ∧
        (((θ ^ (c i) : Lˣ) : L) ^ (aExp i lam).toNat = (θ : L) - algebraMap K L lam) := by
    intro i lam
    have hsp := (existsUnique_boseChowla_exp_of_gen (K := K) (L := L)
      hhL hθ (hgen_ci i) lam).choose_spec.1
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [aExp]; exact_mod_cast hsp.1
    · dsimp only [aExp]; rw [← hcardL]; exact_mod_cast hsp.2.1
    · simp only [aExp, Int.toNat_natCast]; exact hsp.2.2
  have haExp_inj : ∀ i, Function.Injective (aExp i) := by
    intro i lam₁ lam₂ heq
    have h1 := (haExp_spec i lam₁).2.2
    have h2 := (haExp_spec i lam₂).2.2
    rw [heq] at h1
    exact (algebraMap K L).injective (sub_right_inj.mp (h1.symm.trans h2))
  let A : Fin h → Finset ℤ := fun i ↦ Finset.univ.image (aExp i)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro i a ha
    obtain ⟨lam, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨(haExp_spec i lam).1, (haExp_spec i lam).2.1⟩
  · intro i
    rw [Finset.card_image_of_injective _ (haExp_inj i), Finset.card_univ, ZMod.card q]
  · rw [isLinearFormSidon_def, isLinearFormSidonOn_def]
    intro w _ F hF
    rcases F.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · simp
    have hlift : ∀ a : Fin h → ℤ, (∀ i, a i ∈ (A i : Set ℤ)) →
        ∃ lam : Fin h → K, ∀ i, aExp i (lam i) = a i := fun a ha ↦ by
      have h' : ∀ i, ∃ lam : K, aExp i lam = a i := fun i ↦ by
        obtain ⟨lam, _, hlam⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (ha i))
        exact ⟨lam, hlam⟩
      exact ⟨fun i ↦ (h' i).choose, fun i ↦ (h' i).choose_spec⟩
    obtain ⟨lam₀, hlam₀⟩ := hlift a₀ (hF a₀ ha₀).1
    have hprod_eval : ∀ (a : Fin h → ℤ) (lam : Fin h → K),
        (∀ i, aExp i (lam i) = a i) →
        Polynomial.aeval (θ : L) (∏ i : Fin h, (Polynomial.X - Polynomial.C (lam i))) =
          ((θ ^ (Papers.arxiv_2104_12711.linearFormEval c a) : Lˣ) : L) := by
      intro a lam hlam
      rw [map_prod, Papers.arxiv_2104_12711.linearFormEval_def]
      have hfac : ∀ i : Fin h,
          Polynomial.aeval (θ : L) (Polynomial.X - Polynomial.C (lam i)) =
            ((θ ^ (c i * a i) : Lˣ) : L) := by
        intro i
        simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        have hsp := haExp_spec i (lam i)
        have hnn : 0 ≤ a i := by linarith [hsp.1, hlam i]
        rw [← hsp.2.2, hlam i]
        have hcast : ((a i).toNat : ℤ) = a i := Int.toNat_of_nonneg hnn
        have hz : ((θ ^ (c i) : Lˣ) : L) ^ (a i).toNat = ((θ ^ (c i * a i) : Lˣ) : L) := by
          rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, hcast, ← zpow_mul]
        exact hz
      simp_rw [hfac]
      have hprod_coe : (∏ i : Fin h, ((θ ^ (c i * a i) : Lˣ) : L)) =
          (((∏ i : Fin h, θ ^ (c i * a i) : Lˣ) : L)) :=
        (map_prod (Units.coeHom L) (fun i : Fin h ↦ θ ^ (c i * a i)) Finset.univ).symm
      have hprod_zpow : ∏ i : Fin h, θ ^ (c i * a i) = θ ^ (∑ i : Fin h, c i * a i) := by
        induction (Finset.univ : Finset (Fin h)) using Finset.cons_induction with
        | empty => simp
        | cons i s hi ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add, ih]
      rw [hprod_coe, hprod_zpow]
    have hmon : ∀ lam : Fin h → K,
        (∏ i : Fin h, (Polynomial.X - Polynomial.C (lam i))).Monic := fun lam ↦
      Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (lam i)
    have hdeg : ∀ lam : Fin h → K,
        (∏ i : Fin h, (Polynomial.X - Polynomial.C (lam i))).natDegree = Module.finrank K L :=
      fun lam ↦ by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (lam i),
          hfinrank]
        simp
    let liftFun : (Fin h → ℤ) → (Fin h → K) := fun a ↦
      if ha : a ∈ F then (hlift a (hF a ha).1).choose else lam₀
    have hliftFun_spec : ∀ a (ha : a ∈ F), ∀ i, aExp i (liftFun a i) = a i := by
      intro a ha i
      have heq : liftFun a = (hlift a (hF a ha).1).choose := by simp [liftFun, ha]
      rw [heq]
      exact (hlift a (hF a ha).1).choose_spec i
    have hmaps : ∀ a ∈ F, liftFun a ∈ tuplePermOrbit lam₀ := by
      intro a ha
      have heval_a :
          Polynomial.aeval (θ : L) (∏ i : Fin h, (Polynomial.X - Polynomial.C (liftFun a i))) =
            Polynomial.aeval (θ : L) (∏ i : Fin h, (Polynomial.X - Polynomial.C (lam₀ i))) := by
        rw [hprod_eval a (liftFun a) (hliftFun_spec a ha), hprod_eval a₀ lam₀ hlam₀,
          (hF a ha).2, (hF a₀ ha₀).2]
      have hpoly_eq :
          (∏ i : Fin h, (Polynomial.X - Polynomial.C (liftFun a i))) =
            ∏ i : Fin h, (Polynomial.X - Polynomial.C (lam₀ i)) :=
        eq_of_monic_of_natDegree_eq_finrank_of_aeval_eq hθ
          (hmon (liftFun a)) (hmon lam₀) (hdeg (liftFun a)) (hdeg lam₀) heval_a
      have hsym : tupleToSym (liftFun a) = tupleToSym lam₀ :=
        tupleToSym_eq_of_prod_X_sub_C_eq hpoly_eq
      rw [tuplePermOrbit_def]
      exact tuplePermEquiv_iff_tupleToSym_eq.mpr hsym.symm
    have hinj : Set.InjOn liftFun (F : Set (Fin h → ℤ)) := by
      intro a₁ ha₁ a₂ ha₂ heq
      have h1 := hliftFun_spec a₁ (Finset.mem_coe.mp ha₁)
      have h2 := hliftFun_spec a₂ (Finset.mem_coe.mp ha₂)
      ext i
      rw [← h1 i, heq, h2 i]
    calc
      F.card = (F.image liftFun).card := (Finset.card_image_of_injOn hinj).symm
      _ = ((F.image liftFun : Finset (Fin h → K)) : Set (Fin h → K)).ncard :=
          (Set.ncard_coe_finset _).symm
      _ ≤ (tuplePermOrbit lam₀).ncard := by
          refine Set.ncard_le_ncard ?_ (finite_tuplePermOrbit lam₀)
          intro lam hlam
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hlam)
          exact hmaps a ha
      _ ≤ h.factorial := ncard_tuplePermOrbit_le_factorial lam₀

/-- Extremal lower bound for linear forms at prime powers: for `h ≥ 2` and a prime `q` with
`Int.gcd ((q : ℤ) ^ h - 1) (c i) = 1` for all `i`, $F_{\varphi, h!}(q^h - 2) \ge q$. -/
theorem le_maxLinearFormSidonCard_prime_pow_sub_two {h q : ℕ} (hh : 2 ≤ h)
    {c : Fin h → ℤ} (hq : q.Prime)
    (hcop : ∀ i : Fin h, Int.gcd ((q : ℤ) ^ h - 1) (c i) = 1) :
    q ≤ maxLinearFormSidonCard c h.factorial (q ^ h - 2) := by
  obtain ⟨A, hA_sub, hA_card, hS⟩ :=
    exists_linearFormSidon_of_prime_coprime_pow_sub_one hh hq hcop
  exact le_maxLinearFormSidonCard (by omega : 1 ≤ h) hA_sub hA_card hS

/-! ### Primes in Multiplicative Windows of an Arithmetic Progression & Asymptotic Lower Bound -/

/-- Auxiliary bridge identifying the count of primes `p ≤ x` congruent to `u` modulo `Q` with
`TauCeti.primeCount ℚ` over height-one spectra of `𝓞 ℚ`. -/
private lemma card_primes_modEq_eq_primeCount (Q u : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (((Finset.Ioc 0 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % Q = u % Q)).card : ℝ) =
      TauCeti.primeCount ℚ
        {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal % Q = u % Q} x := by
  classical
  rw [TauCeti.primeCount_eq_card]
  congr 1
  symm
  refine Finset.card_bij (fun v _ ↦ Ideal.absNorm v.asIdeal) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hv ⊢
    have hle : (Ideal.absNorm v.asIdeal : ℝ) ≤ x :=
      (TauCeti.mem_normLE
        (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm w.asIdeal)).mp hv.1
    have hp : (Ideal.absNorm v.asIdeal).Prime := by
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact Rat.HeightOneSpectrum.prime_natGenerator v
    exact ⟨Finset.mem_Ioc.mpr ⟨hp.pos, Nat.le_floor hle⟩, hp, hv.2⟩
  · intro v₁ _ v₂ _ heq
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.absNorm_asIdeal] at heq
    have hpeq : Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v₁ =
        Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v₂ := Subtype.ext heq
    exact (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective hpeq
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp.2.1
    refine ⟨v, Finset.mem_filter.mpr ⟨(TauCeti.mem_normLE
      (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm w.asIdeal)).mpr ?_, ?_⟩,
      hv⟩
    · rw [hv]
      exact (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le hx)
    · change Ideal.absNorm v.asIdeal % Q = u % Q
      rw [hv]
      exact hp.2.2

/-- **Primes in multiplicative windows of an arithmetic progression** (from Dirichlet's Prime Number
Theorem in arithmetic progressions): for any positive coprime `u, Q` and any `δ ∈ (0, 1)`, for all
sufficiently large `y : ℝ` there exists a prime `p ≡ u [MOD Q]` with `(1 - δ) * y < p ≤ y`. -/
theorem exists_prime_in_ap_window {u Q : ℕ} (hQ : 0 < Q) (hcop : Nat.Coprime u Q)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ y : ℝ in atTop,
      ∃ p : ℕ, p.Prime ∧ p ≡ u [MOD Q] ∧ (1 - δ) * y < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have hu_unit : IsUnit (u : ZMod Q) := (ZMod.isUnit_iff_coprime u Q).mpr hcop
  set c : ℝ := 1 / (Q.totient : ℝ)
  have hc_pos : 0 < c := by
    have hφ : (0 : ℝ) < Q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQ)
    positivity
  set α : ℝ := 1 - δ
  have hα_pos : 0 < α := by linarith
  have hα_lt : α < 1 := by linarith
  set π : ℝ → ℝ := fun x ↦
    (((Finset.Ioc 0 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % Q = u % Q)).card : ℝ)
  have htend : Tendsto (fun x : ℝ ↦ π x / (x / Real.log x)) atTop (𝓝 c) := by
    refine (NumberField.Chebotarev.tendsto_primeCount_primesCongruent Q u hu_unit).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    dsimp only [π]
    rw [card_primes_modEq_eq_primeCount Q u (by linarith)]
  have hα_top : Tendsto (fun y : ℝ ↦ α * y) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hα_pos tendsto_id
  have htend_α : Tendsto (fun y : ℝ ↦ π (α * y) / (α * y / Real.log (α * y))) atTop (𝓝 c) :=
    htend.comp hα_top
  have hlog_ratio : Tendsto (fun y : ℝ ↦ Real.log y / Real.log (α * y)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun y : ℝ ↦ Real.log (α * y) / Real.log y) atTop (𝓝 1) := by
      have h0 : Tendsto (fun y : ℝ ↦ Real.log α / Real.log y) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      have h1 : Tendsto (fun y : ℝ ↦ Real.log α / Real.log y + 1) atTop (𝓝 1) := by
        simpa using h0.add tendsto_const_nhds
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
      have hlogy : Real.log y ≠ 0 := (Real.log_pos hy).ne'
      rw [Real.log_mul hα_pos.ne' (by linarith), add_div, div_self hlogy]
    have h1 : Tendsto (fun y : ℝ ↦ (Real.log (α * y) / Real.log y)⁻¹) atTop (𝓝 1⁻¹) :=
      hinv.inv₀ one_ne_zero
    simpa [inv_div] using h1
  have hratio_α : Tendsto (fun y : ℝ ↦ π (α * y) / (y / Real.log y)) atTop (𝓝 (c * α)) := by
    have hprod : Tendsto
        (fun y : ℝ ↦ (π (α * y) / (α * y / Real.log (α * y))) * α *
          (Real.log y / Real.log (α * y)))
        atTop (𝓝 (c * α * 1)) :=
      (htend_α.mul_const α).mul hlog_ratio
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (max 2 (2 / α))] with y hy
    have hy2 : 2 < y := (le_max_left _ _).trans_lt hy
    have hαy2 : 2 < α * y := by
      have h1 : 2 / α < y := (le_max_right _ _).trans_lt hy
      have := (div_lt_iff₀ hα_pos).mp h1
      linarith
    have hlogy_ne : Real.log y ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlogαy_ne : Real.log (α * y) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hy_ne : y ≠ 0 := by linarith
    field_simp [hy_ne, hα_pos.ne', hlogy_ne, hlogαy_ne]
  have hdiff : Tendsto (fun y : ℝ ↦ (π y - π (α * y)) / (y / Real.log y)) atTop
      (𝓝 (c - c * α)) := by
    simpa [sub_div] using htend.sub hratio_α
  have hlim_pos : 0 < c - c * α := by nlinarith
  filter_upwards [eventually_gt_atTop (max 2 (2 / α)),
    hdiff.eventually (Ioi_mem_nhds hlim_pos)] with y hy hpos
  have hy2 : 2 < y := (le_max_left _ _).trans_lt hy
  have hαy0 : 0 < α * y := mul_pos hα_pos (by linarith)
  have hden_pos : 0 < y / Real.log y := div_pos (by linarith) (Real.log_pos (by linarith))
  have hπ_lt : π (α * y) < π y := by
    have h1 : 0 < (π y - π (α * y)) / (y / Real.log y) := by linarith
    have h2 : 0 < π y - π (α * y) := (div_pos_iff_of_pos_right hden_pos).mp h1
    linarith
  have hcard_lt :
      ((Finset.Ioc 0 ⌊α * y⌋₊).filter (fun p ↦ p.Prime ∧ p % Q = u % Q)).card <
        ((Finset.Ioc 0 ⌊y⌋₊).filter (fun p ↦ p.Prime ∧ p % Q = u % Q)).card := by
    exact Nat.cast_lt.mp hπ_lt
  obtain ⟨p, hp_in, hp_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp_in
  refine ⟨p, hp_in.2.1, hp_in.2.2, ?_,
    (Nat.cast_le.mpr hp_in.1.2).trans (Nat.floor_le (by linarith))⟩
  have hgt_floor : ⌊α * y⌋₊ < p := by
    by_contra hle
    push Not at hle
    exact hp_not (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_in.1.1, hle⟩, hp_in.2⟩)
  exact (Nat.floor_lt hαy0.le).mp hgt_floor

/-- **Asymptotic lower bound for $\varphi$-Sidon systems of multiplicity $h!$**:
let `h ≥ 2` and let $\varphi = c_1 x_1 + \cdots + c_h x_h$ be a linear form with nonzero integer
coefficients satisfying `Int.gcd (c i) p = 1` for all `i : Fin h` and all `p ∈ badPrimes h`.
Then $\liminf_{n \to \infty} \frac{F_{\varphi, h!}(n)}{n^{1/h}} \ge 1$ in `EReal`. -/
theorem one_le_liminf_maxLinearFormSidonCard_div_rpow {h : ℕ} (hh : 2 ≤ h)
    {c : Fin h → ℤ} (hc : ∀ i, c i ≠ 0)
    (hcop : ∀ i, ∀ p ∈ badPrimes h, Int.gcd (c i) p = 1) :
    (1 : EReal) ≤
      Filter.liminf
        (fun n : ℕ ↦
          (((maxLinearFormSidonCard c h.factorial n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) : EReal))
        atTop := by
  have hh1 : 1 ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨u, Q, _, hQ_pos, hcop_uQ, hprog⟩ := exists_prog_coprime_pow_sub_one hh hc hcop
  suffices hlim : ∀ ε : ℝ, 0 < ε →
      ((1 - ε : ℝ) : EReal) ≤
        Filter.liminf
          (fun n : ℕ ↦
            (((maxLinearFormSidonCard c h.factorial n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) :
              EReal))
          atTop by
    by_contra hlt
    push Not at hlt
    set L := Filter.liminf
      (fun n : ℕ ↦
        (((maxLinearFormSidonCard c h.factorial n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) : EReal))
      atTop
    cases hL : L using EReal.rec with
    | bot =>
      have h1 := hlim 1 zero_lt_one
      rw [hL] at h1
      exact absurd h1 (by simp)
    | top =>
      rw [hL] at hlt
      exact absurd hlt (by simp)
    | coe r =>
      rw [hL] at hlt
      have hr : r < 1 := EReal.coe_lt_coe_iff.mp hlt
      have h1 := hlim ((1 - r) / 2) (by linarith)
      rw [hL, EReal.coe_le_coe_iff] at h1
      linarith
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_le_ε : δ ≤ ε := (min_le_left _ _).trans (by linarith)
  have hrpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / h)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < (1 : ℝ) / h)).comp tendsto_natCast_atTop_atTop
  have hwin : ∀ᶠ n : ℕ in atTop,
      ∃ p : ℕ, p.Prime ∧ p ≡ u [MOD Q] ∧
        (1 - δ) * (n : ℝ) ^ ((1 : ℝ) / h) < (p : ℝ) ∧ (p : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / h) :=
    hrpow_top.eventually (exists_prime_in_ap_window hQ_pos hcop_uQ hδ0 hδ1)
  have hev : ∀ᶠ n : ℕ in atTop,
      ((1 - ε : ℝ) : EReal) ≤
        (((maxLinearFormSidonCard c h.factorial n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1, hwin] with n hn ⟨p, hp_prime, hp_mod, hp_gt, hp_le⟩
    rw [EReal.coe_le_coe_iff]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    set y : ℝ := (n : ℝ) ^ ((1 : ℝ) / h)
    have hy_pos : 0 < y := Real.rpow_pos_of_pos hn_pos _
    have hp_pow_le_n : p ^ h ≤ n := by
      have h1 : ((p : ℝ)) ^ h ≤ y ^ h := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le h
      have hyh : y ^ h = (n : ℝ) := by
        dsimp only [y]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hh_pos.ne',
          Real.rpow_one]
      rw [hyh] at h1
      exact_mod_cast h1
    have hp_le_F : p ≤ maxLinearFormSidonCard c h.factorial n := by
      calc
        p ≤ maxLinearFormSidonCard c h.factorial (p ^ h - 2) :=
          le_maxLinearFormSidonCard_prime_pow_sub_two hh hp_prime (hprog p hp_prime hp_mod)
        _ ≤ maxLinearFormSidonCard c h.factorial (p ^ h) :=
          maxLinearFormSidonCard_mono hh1 c h.factorial (Nat.sub_le _ _)
        _ ≤ maxLinearFormSidonCard c h.factorial n :=
          maxLinearFormSidonCard_mono hh1 c h.factorial hp_pow_le_n
    have hp_cast_le : (p : ℝ) ≤ (maxLinearFormSidonCard c h.factorial n : ℝ) :=
      Nat.cast_le.mpr hp_le_F
    rw [le_div_iff₀ hy_pos]
    calc
      (1 - ε) * y ≤ (1 - δ) * y := by nlinarith
      _ ≤ (p : ℝ) := hp_gt.le
      _ ≤ (maxLinearFormSidonCard c h.factorial n : ℝ) := hp_cast_le
  exact Filter.le_liminf_of_le (by isBoundedDefault) hev

/-- Unconditional non-degenerate joint-hypothesis witness for `exists_prog_coprime_pow_sub_one`,
`exists_linearFormSidon_of_prime_coprime_pow_sub_one`,
`le_maxLinearFormSidonCard_prime_pow_sub_two`, and
`one_le_liminf_maxLinearFormSidonCard_div_rpow` on the linear form $5 x_1 + 7 x_2$ ($h = 2$,
$c = (5, 7)$, $q = 17$). -/
theorem largeSidonSystems_hyp_witness :
    2 ≤ (2 : ℕ) ∧
    (∀ i : Fin 2, (![5, 7] : Fin 2 → ℤ) i ≠ 0) ∧
    (∀ i : Fin 2, ∀ p ∈ badPrimes 2, Int.gcd ((![5, 7] : Fin 2 → ℤ) i) p = 1) ∧
    (17 : ℕ).Prime ∧
    (∀ i : Fin 2, Int.gcd ((17 : ℤ) ^ 2 - 1) ((![5, 7] : Fin 2 → ℤ) i) = 1) := by
  refine ⟨le_rfl, ?_, ?_, by decide, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i p hp
    rw [badPrimes_def, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_cases : p = 2 ∨ p = 3 := by omega
    rcases hp_cases with rfl | rfl <;> fin_cases i <;> decide
  · intro i; fin_cases i <;> decide

/-! ### Open Problems -/

/-- Unrestricted multiplicity-$h!$ lower-bound problem: does
$\liminf_{n \to \infty} \frac{F_{\varphi, h!}(n)}{n^{1/h}} > 0$ hold for every linear form
$\varphi = \sum_{i=1}^h c_i x_i$ (`h ≥ 2`, nonzero integer coefficients) with no divisibility
condition on the coefficients $c_i$? -/
def OpenProblemI : Prop :=
  ∀ (h : ℕ), 2 ≤ h → ∀ (c : Fin h → ℤ), (∀ i, c i ≠ 0) →
    (0 : EReal) <
      Filter.liminf
        (fun n : ℕ ↦
          (((maxLinearFormSidonCard c h.factorial n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) : EReal))
        atTop

/-- Definitional unfolding of `OpenProblemI`. -/
theorem OpenProblemI_def :
    OpenProblemI =
      (∀ (h : ℕ), 2 ≤ h → ∀ (c : Fin h → ℤ), (∀ i, c i ≠ 0) →
        (0 : EReal) <
          Filter.liminf
            (fun n : ℕ ↦
              (((maxLinearFormSidonCard c h.factorial n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) :
                EReal))
            atTop) := by
  rw [OpenProblemI]

/-- Divisibility-restricted multiplicity-$1$ lower-bound problem: for every `h ≥ 2`, does there
exist a finite set of primes `P` such that whenever no coefficient $c_i$ is divisible by any prime
in `P`, $\liminf_{N \to \infty} \frac{F_{\varphi, 1}(N)}{N^{1/h}} > 0$? -/
def OpenProblemII : Prop :=
  ∀ (h : ℕ), 2 ≤ h →
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧
      ∀ (c : Fin h → ℤ), (∀ i, c i ≠ 0) → (∀ i, ∀ p ∈ P, Int.gcd (c i) p = 1) →
        (0 : EReal) <
          Filter.liminf
            (fun n : ℕ ↦
              (((maxLinearFormSidonCard c 1 n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) : EReal))
            atTop

/-- Definitional unfolding of `OpenProblemII`. -/
theorem OpenProblemII_def :
    OpenProblemII =
      (∀ (h : ℕ), 2 ≤ h →
        ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧
          ∀ (c : Fin h → ℤ), (∀ i, c i ≠ 0) → (∀ i, ∀ p ∈ P, Int.gcd (c i) p = 1) →
            (0 : EReal) <
              Filter.liminf
                (fun n : ℕ ↦
                  (((maxLinearFormSidonCard c 1 n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) : EReal))
                atTop) := by
  rw [OpenProblemII]

/-- Unrestricted multiplicity-$1$ lower-bound problem: does
$\liminf_{N \to \infty} \frac{F_{\varphi, 1}(N)}{N^{1/h}} > 0$ hold for every linear form
$\varphi = \sum_{i=1}^h c_i x_i$ (`h ≥ 2`, nonzero integer coefficients) with no divisibility
condition on the coefficients $c_i$? -/
def OpenProblemIII : Prop :=
  ∀ (h : ℕ), 2 ≤ h → ∀ (c : Fin h → ℤ), (∀ i, c i ≠ 0) →
    (0 : EReal) <
      Filter.liminf
        (fun n : ℕ ↦
          (((maxLinearFormSidonCard c 1 n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) : EReal))
        atTop

/-- Definitional unfolding of `OpenProblemIII`. -/
theorem OpenProblemIII_def :
    OpenProblemIII =
      (∀ (h : ℕ), 2 ≤ h → ∀ (c : Fin h → ℤ), (∀ i, c i ≠ 0) →
        (0 : EReal) <
          Filter.liminf
            (fun n : ℕ ↦
              (((maxLinearFormSidonCard c 1 n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) : EReal))
            atTop) := by
  rw [OpenProblemIII]

end Papers.arxiv_2104_12711
