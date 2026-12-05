module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Girstmair, "On the equality of
   Dedekind sums", arXiv:2102.06374v2, https://arxiv.org/abs/2102.06374. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06374.Criterion

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Prime-Product Families and Equal-Value Multiplicities for Dedekind Sums

This module formalizes Theorem 3, Corollary 1, non-vanishing, and $2$-power equal-value
multiplicities from Sections 1 and 3 of Kurt Girstmair's *On the equality of Dedekind sums*
(`arXiv:2102.06374`), under standard Lean axioms:

- `theorem3`: prime-product moduli $b = p_1 \cdots p_r$ with $p_1, \dots, p_k \equiv \pm 1 \pmod 5$
  and $p_{k+1}, \dots, p_r \equiv 1 \pmod{b_0}$ yield $2^k$ coprime arguments $c \in \{1, \dots,
  b - 1\}$ with $S(c, b) = (t^2 + 2) / b - 3$.
- `theorem3_value_ne_zero`: non-vanishing $(t^2 + 2) / b - 3 \ne 0$ for the common value.
- `corollary1`: specialization $k = r$ giving $2^r$ arguments with $S(c, b) = 3 / b - 3$.
- `theorem3_equalValueCount`: existence of a coprime residue $c \in \{1, \dots, b - 1\}$ with
  equal-value count $N(c, b) = 2^k$ for $1 \le k \le r$.
- `theorem3_253_witness` and `corollary1_r3_11_19_29_witness`: intended-domain non-vacuity
  witnesses for `theorem3` ($k = 1, r = 2, p = [11, 23]$) and `corollary1`
  ($r = 3, p = [11, 19, 29]$).

## Source correspondence

- `main.tex` (Sections 1 and 3):
  - Theorem 3 (`\label{t3}`, lines 277–285; proof lines 484–517): `theorem3`.
  - Non-vanishing remark (line 299): `theorem3_value_ne_zero`.
  - Corollary 1 (`\label{c1}`, lines 290–296): `corollary1`.
  - Two-power values $N(c, b) = 2^k$ for $1 \le k \le r$ (lines 310–311, 520–522):
    `theorem3_equalValueCount`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06374

open Finset
open scoped Function

section Helpers

/-- Any prime $q \equiv \pm 1 \pmod 5$ satisfies $11 \le q$. -/
theorem eleven_le_of_prime_mod5 {q : ℕ} (hq : q.Prime)
    (hq5 : (q : ℤ) ≡ 1 [ZMOD 5] ∨ (q : ℤ) ≡ -1 [ZMOD 5]) : 11 ≤ q := by
  by_contra hlt
  have hlt11 : q < 11 := by omega
  interval_cases q
  all_goals
    first
    | exact absurd hq (by decide)
    | (rcases hq5 with h | h <;> exact absurd h (by decide))

private lemma exists_roots_mod_prime {q : ℕ} (hq : q.Prime)
    (hq5 : (q : ℤ) ≡ 1 [ZMOD 5] ∨ (q : ℤ) ≡ -1 [ZMOD 5]) :
    ∃ u v : ZMod q, u * v = 1 ∧ u ≠ v ∧ (u - 1) * (u - 2) = 1 ∧ (v - 1) * (v - 2) = 1 := by
  have h4 : (-1 : ZMod 5) = 2 * 2 := by decide
  have hq11 : 11 ≤ q := eleven_le_of_prime_mod5 hq hq5
  have hq2 : q ≠ 2 := by omega
  have hsq5 : IsSquare ((q : ℕ) : ZMod 5) := by
    rcases hq5 with h | h
    · have hz : ((q : ℤ) : ZMod 5) = (1 : ZMod 5) := (ZMod.intCast_eq_intCast_iff _ _ 5).mpr h
      refine ⟨1, ?_⟩
      simpa using hz
    · have hz : ((q : ℤ) : ZMod 5) = (-1 : ZMod 5) :=
        (ZMod.intCast_eq_intCast_iff _ _ 5).mpr h
      refine ⟨2, ?_⟩
      simpa [h4] using hz
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hsqq : IsSquare (5 : ZMod q) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := q) (by decide) hq2).mp hsq5
  rcases hsqq with ⟨α, hα⟩
  have hα_sq : α ^ 2 = 5 := by rw [sq, ← hα]
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  have h5ne : (5 : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp h0
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hα_sq
    exact h5ne hα_sq.symm
  refine ⟨(3 + α) / 2, (3 - α) / 2, ?_, ?_, ?_, ?_⟩
  · field_simp
    linear_combination -hα_sq
  · intro huv
    have heq : 3 + α = 3 - α := by
      have hmul := congrArg (· * (2 : ZMod q)) huv
      field_simp at hmul
      exact hmul
    have h2α : (2 : ZMod q) * α = 0 := by linear_combination heq
    rcases mul_eq_zero.mp h2α with h | h
    · exact h2ne h
    · exact hα_ne h
  · field_simp
    linear_combination hα_sq
  · field_simp
    linear_combination hα_sq

/-- The product of the prime factors of a square-free natural number equals the number itself. -/
theorem squarefree_prod_primeFactors {b : ℕ} (hb : Squarefree b) :
    ∏ p ∈ b.primeFactors, p = b := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hb.ne_zero]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp1 : b.factorization p = 1 := by
    have hle : b.factorization p ≤ 1 := hb.natFactorization_le_one p
    have hne : b.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (Nat.support_factorization b ▸ hp)
    omega
  rw [hp1, pow_one]

/-- If $b$ is square-free and $d_0 \in \{1, \dots, b - 1\}$ satisfies $\gcd(d_0, b) = 1$,
$S(d_0, b) = S(c, b)$, and $d_0^2 \equiv 1 \pmod b$, then $d_0$ is the unique element of the
equal-value set for $c$ modulo $b$. -/
theorem eq_of_mem_equalValue_of_sq_modEq_one {b : ℕ} (hb : Squarefree b) {c : ℤ}
    {d₀ e : ℕ}
    (hd₀ : d₀ ∈ (Icc 1 (b - 1)).filter fun d : ℕ ↦
      Nat.Coprime d b ∧ normalizedDedekindSum (d : ℤ) b = normalizedDedekindSum c b)
    (he : e ∈ (Icc 1 (b - 1)).filter fun d : ℕ ↦
      Nat.Coprime d b ∧ normalizedDedekindSum (d : ℤ) b = normalizedDedekindSum c b)
    (hsq : (d₀ : ℤ) ^ 2 ≡ 1 [ZMOD (b : ℤ)]) : e = d₀ := by
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
  have hd₀_mem := mem_filter.mp hd₀
  have he_mem := mem_filter.mp he
  have hd₀_icc := mem_Icc.mp hd₀_mem.1
  have he_icc := mem_Icc.mp he_mem.1
  have hd₀_cop : IsCoprime (d₀ : ℤ) (b : ℤ) := Nat.Coprime.isCoprime hd₀_mem.2.1
  have he_cop : IsCoprime (e : ℤ) (b : ℤ) := Nat.Coprime.isCoprime he_mem.2.1
  have hSeq : normalizedDedekindSum (d₀ : ℤ) b = normalizedDedekindSum (e : ℤ) b :=
    hd₀_mem.2.2.trans he_mem.2.2.symm
  have hdvd_b := normalizedDedekindSum_dvd_of_eq hb_pos hd₀_cop he_cop hSeq
  have hdvd_p : ∀ p ∈ b.primeFactors, (p : ℤ) ∣ (e : ℤ) - (d₀ : ℤ) := by
    intro p hp
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have hp_b : (p : ℤ) ∣ (b : ℤ) := mod_cast Nat.dvd_of_mem_primeFactors hp
    have hp_prod := dvd_trans hp_b hdvd_b
    have hp_sq : (p : ℤ) ∣ (d₀ : ℤ) ^ 2 - 1 := dvd_trans hp_b hsq.symm.dvd
    have hz_prod :
        ((d₀ : ZMod p) - (e : ZMod p)) * ((d₀ : ZMod p) * (e : ZMod p) - 1) = 0 := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_prod
    have hz_sq : (d₀ : ZMod p) ^ 2 = 1 := by
      have h0 : (((d₀ : ℤ) ^ 2 - 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_sq
      push_cast at h0
      exact sub_eq_zero.mp h0
    have hz_d₀ : (d₀ : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hz_sq
      exact zero_ne_one hz_sq
    have hz_eq : (e : ZMod p) = (d₀ : ZMod p) := by
      rcases mul_eq_zero.mp hz_prod with h1 | h2
      · exact (sub_eq_zero.mp h1).symm
      · have hfac : (d₀ : ZMod p) * (e : ZMod p) - 1 =
            (d₀ : ZMod p) * ((e : ZMod p) - (d₀ : ZMod p)) := by
          linear_combination hz_sq
        rw [hfac] at h2
        rcases mul_eq_zero.mp h2 with h0 | hdiff
        · exact absurd h0 hz_d₀
        · exact sub_eq_zero.mp hdiff
    have h0 : (((e : ℤ) - (d₀ : ℤ) : ℤ) : ZMod p) = 0 := by
      push_cast
      exact sub_eq_zero.mpr hz_eq
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
  have hcop_pair : (b.primeFactors : Set ℕ).Pairwise fun p q ↦ IsCoprime (p : ℤ) (q : ℤ) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq |>.isCoprime
  have hprod_dvd : (∏ p ∈ b.primeFactors, (p : ℤ)) ∣ (e : ℤ) - (d₀ : ℤ) :=
    Finset.prod_dvd_of_coprime hcop_pair hdvd_p
  have hb_dvd : (b : ℤ) ∣ (e : ℤ) - (d₀ : ℤ) := by
    have hcast : (∏ p ∈ b.primeFactors, (p : ℤ)) = (b : ℤ) := by
      simpa [Int.cast_prod] using congrArg (Nat.cast : ℕ → ℤ) (squarefree_prod_primeFactors hb)
    rwa [hcast] at hprod_dvd
  obtain ⟨m, hm⟩ := hb_dvd
  have hbZ : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb_pos
  have hd₀1 : (1 : ℤ) ≤ (d₀ : ℤ) := by omega
  have hd₀2 : (d₀ : ℤ) ≤ (b : ℤ) - 1 := by omega
  have he1 : (1 : ℤ) ≤ (e : ℤ) := by omega
  have he2 : (e : ℤ) ≤ (b : ℤ) - 1 := by omega
  have hm0 : m = 0 := by nlinarith
  rw [hm0, mul_zero, sub_eq_zero] at hm
  exact Int.ofNat.inj hm

/-- A finite set of natural numbers admitting a fixed-point-free involution has even cardinality.
-/
theorem even_card_of_fixedPointFree_invol (S : Finset ℕ) (g : ℕ → ℕ)
    (hg_mem : ∀ d ∈ S, g d ∈ S) (hg_invol : ∀ d ∈ S, g (g d) = d)
    (hg_ne : ∀ d ∈ S, g d ≠ d) : Even S.card := by
  let S₁ := S.filter fun d ↦ d < g d
  let S₂ := S.filter fun d ↦ g d < d
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    have h1 := (mem_filter.mp hd1).2
    have h2 := (mem_filter.mp hd2).2
    omega
  have hunion : S₁ ∪ S₂ = S := by
    ext d
    simp only [S₁, S₂, mem_union, mem_filter]
    constructor
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    · intro hd
      have hne := hg_ne d hd
      rcases lt_or_gt_of_ne hne.symm with hlt | hgt
      · left; exact ⟨hd, hlt⟩
      · right; exact ⟨hd, hgt⟩
  have hcard_eq : S₁.card = S₂.card := by
    refine Finset.card_bij (fun d _ ↦ g d) ?_ ?_ ?_
    · intro d hd
      have hdm := mem_filter.mp hd
      exact mem_filter.mpr ⟨hg_mem d hdm.1, by rw [hg_invol d hdm.1]; exact hdm.2⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 := (mem_filter.mp hd₁).1
      have h2 := (mem_filter.mp hd₂).1
      rw [← hg_invol d₁ h1, heq, hg_invol d₂ h2]
    · intro d hd
      have hdm := mem_filter.mp hd
      refine ⟨g d, mem_filter.mpr ⟨hg_mem d hdm.1, ?_⟩, hg_invol d hdm.1⟩
      rw [hg_invol d hdm.1]
      exact hdm.2
  refine ⟨S₁.card, ?_⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq]

/-- In $\mathbb{Z}/p\mathbb{Z}$ for a prime $p$, $a b = 1$ implies $a^{-1} = b$. -/
theorem zmod_inv_eq_of_mul_eq_one {p : ℕ} (hp : p.Prime) {a b : ZMod p}
    (h : a * b = 1) : a⁻¹ = b := by
  have : Fact p.Prime := ⟨hp⟩
  exact inv_eq_of_mul_eq_one_right h

/-- If $p \mid b$ for a prime $p$ and $b \mid (c - d)(c d - 1)$, then $d \bmod p$ lies in
$\{c \bmod p, (c \bmod p)^{-1}\}$. -/
theorem zmod_mem_pair_of_dvd {b p : ℕ} (hp : p.Prime) {c : ℤ} {d : ℕ}
    (hdiv : (p : ℤ) ∣ (b : ℤ)) (hdvd : (b : ℤ) ∣ (c - (d : ℤ)) * (c * (d : ℤ) - 1)) :
    (d : ZMod p) ∈ ({(c : ZMod p), (c : ZMod p)⁻¹} : Finset (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd := dvd_trans hdiv hdvd
  have hz : ((c : ZMod p) - (d : ZMod p)) * ((c : ZMod p) * (d : ZMod p) - 1) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd
  rw [mem_insert, mem_singleton]
  rcases mul_eq_zero.mp hz with h1 | h2
  · left; exact (sub_eq_zero.mp h1).symm
  · right
    have hmul : (c : ZMod p) * (d : ZMod p) = 1 := sub_eq_zero.mp h2
    exact eq_inv_of_mul_eq_one_right hmul

end Helpers

/-! ### 1. Prime-product families and non-vanishing -/

section Theorem3AndCorollaries

/-- For distinct primes $p_1, \dots, p_r$ with $1 \le k \le r$,
$p_i \equiv \pm 1 \pmod 5$ for $i < k$, and $p_i \equiv 1 \pmod{b_0}$ for $i \ge k$
where $b_0 = \prod_{i < k} p_i$, $b = \prod_i p_i$, and $t = \prod_{i \ge k} p_i$,
exactly $2^k$ coprime residues $c \in \{1, \dots, b - 1\}$ satisfy
$S(c, b) = (t^2 + 2) / b - 3$. -/
theorem theorem3 {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) (p : Fin r → ℕ)
    (hp_prime : ∀ i : Fin r, (p i).Prime) (hp_inj : Function.Injective p)
    (hp_mod5 : ∀ i : Fin r, (i : ℕ) < k →
      ((p i : ℤ) ≡ 1 [ZMOD 5] ∨ (p i : ℤ) ≡ -1 [ZMOD 5]))
    (hp_modb0 : ∀ i : Fin r, k ≤ (i : ℕ) →
      (p i : ℤ) ≡ 1 [ZMOD ((∏ j : Fin r, if (j : ℕ) < k then p j else 1 : ℕ) : ℤ)]) :
    let b := ∏ i : Fin r, p i
    let t := ∏ i : Fin r, if k ≤ (i : ℕ) then p i else 1
    ((Finset.Icc 1 (b - 1)).filter fun c : ℕ ↦
        Nat.Coprime c b ∧
          normalizedDedekindSum (c : ℤ) b = ((t : ℝ) ^ 2 + 2) / (b : ℝ) - 3).card = 2 ^ k := by
  classical
  dsimp only
  set b₀ : ℕ := ∏ j : Fin r, if (j : ℕ) < k then p j else 1
  set t : ℕ := ∏ j : Fin r, if k ≤ (j : ℕ) then p j else 1
  set b : ℕ := ∏ i : Fin r, p i
  have hb_eq : b₀ * t = b := by
    simp only [b₀, t, b, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < k
    · have hle : ¬ k ≤ (i : ℕ) := by omega
      simp [hi, hle]
    · have hle : k ≤ (i : ℕ) := by omega
      simp [hi, hle]
  have hb₀_pos : 0 < b₀ := Finset.prod_pos fun i _ ↦ by
    split_ifs
    · exact (hp_prime i).pos
    · exact zero_lt_one
  have ht_pos : 0 < t := Finset.prod_pos fun i _ ↦ by
    split_ifs
    · exact (hp_prime i).pos
    · exact zero_lt_one
  have hb_pos : 0 < b := hb_eq ▸ mul_pos hb₀_pos ht_pos
  have : NeZero b := ⟨hb_pos.ne'⟩
  have hr_pos : 0 < r := Nat.le_trans hk1 hkr
  let i₀ : Fin r := ⟨0, hr_pos⟩
  have hi₀ : (i₀ : ℕ) < k := hk1
  have hp_ge11 : ∀ i : Fin r, (i : ℕ) < k → 11 ≤ p i :=
    fun i hi ↦ eleven_le_of_prime_mod5 (hp_prime i) (hp_mod5 i hi)
  have hb₀_ge11 : 11 ≤ b₀ := by
    calc 11 ≤ p i₀ := hp_ge11 i₀ hi₀
      _ ≤ b₀ := by
          refine Nat.le_of_dvd hb₀_pos ?_
          simpa [b₀, i₀, hi₀] using Finset.dvd_prod_of_mem
            (fun j : Fin r ↦ if (j : ℕ) < k then p j else 1) (Finset.mem_univ i₀)
  have hp_cop : Pairwise (Nat.Coprime on p) := fun i j hij ↦
    (Nat.coprime_primes (hp_prime i) (hp_prime j)).mpr (hp_inj.ne hij)
  let E : ZMod b ≃+* ∀ i : Fin r, ZMod (p i) := ZMod.prodEquivPi p hp_cop
  let hroot (i : Fin r) (hi : (i : ℕ) < k) :=
    exists_roots_mod_prime (hp_prime i) (hp_mod5 i hi)
  let u (i : Fin r) (hi : (i : ℕ) < k) : ZMod (p i) := (hroot i hi).choose
  let v (i : Fin r) (hi : (i : ℕ) < k) : ZMod (p i) := (hroot i hi).choose_spec.choose
  have hu_mul_v (i : Fin r) (hi : (i : ℕ) < k) : u i hi * v i hi = 1 :=
    (hroot i hi).choose_spec.choose_spec.1
  have hu_ne_v (i : Fin r) (hi : (i : ℕ) < k) : u i hi ≠ v i hi :=
    (hroot i hi).choose_spec.choose_spec.2.1
  have hu_eq (i : Fin r) (hi : (i : ℕ) < k) : (u i hi - 1) * (u i hi - 2) = 1 :=
    (hroot i hi).choose_spec.choose_spec.2.2.1
  have hv_eq (i : Fin r) (hi : (i : ℕ) < k) : (v i hi - 1) * (v i hi - 2) = 1 :=
    (hroot i hi).choose_spec.choose_spec.2.2.2
  have hE_cast (d : ℕ) (i : Fin r) : E (d : ZMod b) i = (d : ZMod (p i)) := by
    rw [ZMod.prodEquivPi_apply]
    simp
  let T : Finset ℕ := (Finset.Icc 1 (b - 1)).filter fun d : ℕ ↦
    (∀ i : Fin r, ∀ hi : (i : ℕ) < k, (d : ZMod (p i)) = u i hi ∨ (d : ZMod (p i)) = v i hi) ∧
    (∀ i : Fin r, k ≤ (i : ℕ) → (d : ZMod (p i)) = 1)
  have ht_mod_b0 : (t : ℤ) ≡ 1 [ZMOD (b₀ : ℤ)] := by
    have ht_prod : (t : ℤ) = ∏ j : Fin r, (if k ≤ (j : ℕ) then (p j : ℤ) else 1) := by
      simp only [t, Nat.cast_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [ht_prod]
    refine Finset.prod_induction (fun j : Fin r ↦ if k ≤ (j : ℕ) then (p j : ℤ) else 1)
      (fun x : ℤ ↦ x ≡ 1 [ZMOD (b₀ : ℤ)])
      (fun _ _ ha hb ↦ by simpa using Int.ModEq.mul ha hb) rfl fun j _ ↦ ?_
    split_ifs with hj
    · exact hp_modb0 j hj
    · rfl
  have hT_good : ∀ d ∈ T, Nat.Coprime d b ∧
      normalizedDedekindSum (d : ℤ) b = ((t : ℝ) ^ 2 + 2) / (b : ℝ) - 3 := by
    intro d hdT
    have hd_mem := mem_filter.mp hdT
    have hduv := hd_mem.2.1
    have hd1 := hd_mem.2.2
    have hcop_d : Nat.Coprime d b := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
      have hqd : q ∣ d := dvd_trans hq_dvd (Nat.gcd_dvd_left d b)
      have hqb : q ∣ b := dvd_trans hq_dvd (Nat.gcd_dvd_right d b)
      obtain ⟨i, _, hqi⟩ := (hq_prime.prime.dvd_finsetProd_iff p).mp hqb
      have hq_eq : q = p i := (Nat.prime_dvd_prime_iff_eq hq_prime (hp_prime i)).mp hqi
      have hpid : p i ∣ d := hq_eq ▸ hqd
      have hz0 : (d : ZMod (p i)) = 0 := (ZMod.natCast_eq_zero_iff d (p i)).mpr hpid
      have : Fact (p i).Prime := ⟨hp_prime i⟩
      by_cases hi : (i : ℕ) < k
      · rcases hduv i hi with h | h
        · have huv := hu_mul_v i hi
          rw [← h, hz0, zero_mul] at huv
          exact zero_ne_one huv
        · have huv := hu_mul_v i hi
          rw [← h, hz0, mul_zero] at huv
          exact zero_ne_one huv
      · have hle : k ≤ (i : ℕ) := by omega
        have h1 := hd1 i hle
        rw [hz0] at h1
        exact zero_ne_one h1
    refine ⟨hcop_d, ?_⟩
    let m : ℤ := (d : ℤ) - 1
    let mStar : ℤ := (d : ℤ) - 2
    have hdvd_p_b0 : ∀ i ∈ Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < k),
        (p i : ℤ) ∣ m * mStar - 1 := by
      intro i hi_mem
      have hi : (i : ℕ) < k := (mem_filter.mp hi_mem).2
      have hdm : ((d : ZMod (p i)) - 1) * ((d : ZMod (p i)) - 2) = 1 := by
        rcases hduv i hi with h | h
        · rw [h]; exact hu_eq i hi
        · rw [h]; exact hv_eq i hi
      have hz0 : ((m * mStar - 1 : ℤ) : ZMod (p i)) = 0 := by
        simp only [m, mStar, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one,
          Int.cast_ofNat]
        exact sub_eq_zero.mpr hdm
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p i)).mp hz0
    have hcop_b0 : (Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < k) : Set (Fin r)).Pairwise
        fun i j ↦ IsCoprime (p i : ℤ) (p j : ℤ) := fun i _ j _ hij ↦
      (hp_cop hij).isCoprime
    have hb0_prod_eq :
        ∏ i ∈ Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < k), (p i : ℤ) = (b₀ : ℤ) := by
      have hnat : ∏ i ∈ Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < k), p i = b₀ := by
        simp only [b₀, Finset.prod_filter]
      simpa [Int.cast_prod] using congrArg (Nat.cast : ℕ → ℤ) hnat
    have hm_inv : m * mStar ≡ 1 [ZMOD (b₀ : ℤ)] := by
      rw [Int.ModEq, ← sub_eq_zero]
      have hdvd := Finset.prod_dvd_of_coprime hcop_b0 hdvd_p_b0
      rw [hb0_prod_eq] at hdvd
      obtain ⟨q, hq⟩ := hdvd
      have heq : (1 : ℤ) ≡ m * mStar [ZMOD (b₀ : ℤ)] := Int.modEq_iff_dvd.mpr ⟨q, hq⟩
      exact sub_eq_zero.mpr heq.symm
    obtain ⟨q₀, hq₀⟩ := Int.modEq_iff_dvd.mp hm_inv
    have hm_cop : IsCoprime m (b₀ : ℤ) := ⟨mStar, q₀, by linear_combination -hq₀⟩
    have hmStar_cop : IsCoprime mStar (b₀ : ℤ) := ⟨m, q₀, by linear_combination -hq₀⟩
    have h12 : (b₀ : ℤ) ∣ (m - mStar) * (m * mStar - 1) := by
      have hdiv : (b₀ : ℤ) ∣ m * mStar - 1 := hm_inv.symm.dvd
      exact dvd_mul_of_dvd_right hdiv _
    have ht_mod : (t : ℤ) ≡ m - mStar [ZMOD (b₀ : ℤ)] := by
      have hmm : m - mStar = 1 := by simp only [m, mStar]; ring
      rwa [hmm]
    have hS_eq : normalizedDedekindSum m b₀ = normalizedDedekindSum mStar b₀ :=
      normalizedDedekindSum_eq_of_mul_modEq_one hm_inv
    have hcrit := (theorem1 hb₀_pos hm_cop hmStar_cop h12 ht_pos ht_mod).mp hS_eq
    have hdvd_p_t : ∀ i ∈ Finset.univ.filter (fun j : Fin r ↦ k ≤ (j : ℕ)),
        (p i : ℤ) ∣ (d : ℤ) - 1 := by
      intro i hi_mem
      have hi : k ≤ (i : ℕ) := (mem_filter.mp hi_mem).2
      have h0 : (((d : ℤ) - 1 : ℤ) : ZMod (p i)) = 0 := by
        push_cast
        exact sub_eq_zero.mpr (hd1 i hi)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p i)).mp h0
    have hcop_t : (Finset.univ.filter (fun j : Fin r ↦ k ≤ (j : ℕ)) : Set (Fin r)).Pairwise
        fun i j ↦ IsCoprime (p i : ℤ) (p j : ℤ) := fun i _ j _ hij ↦
      (hp_cop hij).isCoprime
    have ht_prod_eq :
        ∏ i ∈ Finset.univ.filter (fun j : Fin r ↦ k ≤ (j : ℕ)), (p i : ℤ) = (t : ℤ) := by
      have hnat : ∏ i ∈ Finset.univ.filter (fun j : Fin r ↦ k ≤ (j : ℕ)), p i = t := by
        simp only [t, Finset.prod_filter]
      simpa [Int.cast_prod] using congrArg (Nat.cast : ℕ → ℤ) hnat
    have ht_dvd : (t : ℤ) ∣ (d : ℤ) - 1 := by
      have hdvd := Finset.prod_dvd_of_coprime hcop_t hdvd_p_t
      rwa [ht_prod_eq] at hdvd
    have hb0_dvd_t : (b₀ : ℤ) ∣ (t : ℤ) - 1 := ht_mod_b0.symm.dvd
    have hcongr_b : 1 + m * (t : ℤ) ≡ (d : ℤ) [ZMOD (b : ℤ)] := by
      have hid : (d : ℤ) - (1 + m * (t : ℤ)) = -(((d : ℤ) - 1) * ((t : ℤ) - 1)) := by
        simp only [m]; ring
      rw [Int.modEq_iff_dvd, hid, ← hb_eq]
      push_cast
      rw [mul_comm (b₀ : ℤ) (t : ℤ)]
      exact dvd_neg.mpr (mul_dvd_mul ht_dvd hb0_dvd_t)
    have hS_congr := normalizedDedekindSum_congr hcongr_b
    rw [hb_eq] at hcrit
    rw [← hS_congr, hcrit]
    have hb_cast : ((b₀ : ℝ) * (t : ℝ)) = (b : ℝ) := by exact_mod_cast hb_eq
    rw [hb_cast]
    ring
  let g₀ : ∀ i : Fin r, ZMod (p i) := fun i ↦ if hi : (i : ℕ) < k then u i hi else 1
  let PiSet : Finset (∀ i : Fin r, ZMod (p i)) := Fintype.piFinset fun i : Fin r ↦
    if hi : (i : ℕ) < k then ({u i hi, v i hi} : Finset (ZMod (p i))) else {1}
  have hg₀_mem : g₀ ∈ PiSet := by
    rw [Fintype.mem_piFinset]
    intro i
    by_cases hi : (i : ℕ) < k
    · simp [g₀, hi]
    · simp [g₀, hi]
  have hlift_mem_T : ∀ g ∈ PiSet,
      (E.symm g).val ∈ T ∧ ∀ i : Fin r, ((E.symm g).val : ZMod (p i)) = g i := by
    intro g hg
    set d := (E.symm g).val
    have hd_lt : d < b := ZMod.val_lt _
    have hd_E : ∀ i : Fin r, (d : ZMod (p i)) = g i := by
      intro i
      rw [← hE_cast d i]
      have hval : (d : ZMod b) = E.symm g := ZMod.natCast_zmod_val _
      rw [hval, E.apply_symm_apply]
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have h0i := hd_E i₀
      rw [hd0, Nat.cast_zero] at h0i
      have hg_i0 := (Fintype.mem_piFinset.mp hg) i₀
      simp only [hi₀, ↓reduceDIte, mem_insert, mem_singleton] at hg_i0
      have : Fact (p i₀).Prime := ⟨hp_prime i₀⟩
      have huv := hu_mul_v i₀ hi₀
      rcases hg_i0 with h | h
      · rw [← h, ← h0i, zero_mul] at huv; exact zero_ne_one huv
      · rw [← h, ← h0i, mul_zero] at huv; exact zero_ne_one huv
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd_pos, Nat.le_pred_of_lt hd_lt⟩, ?_, ?_⟩, hd_E⟩
    · intro i hi
      have hgi := (Fintype.mem_piFinset.mp hg) i
      simp only [hi, ↓reduceDIte, mem_insert, mem_singleton] at hgi
      rwa [hd_E i]
    · intro i hi
      have hni : ¬ (i : ℕ) < k := by omega
      have hgi := (Fintype.mem_piFinset.mp hg) i
      simp only [hni, ↓reduceDIte, mem_singleton] at hgi
      rw [hd_E i, hgi]
  let c₀ : ℕ := (E.symm g₀).val
  have hc₀_T : c₀ ∈ T := (hlift_mem_T g₀ hg₀_mem).1
  have hc₀_res : ∀ i : Fin r, (c₀ : ZMod (p i)) = g₀ i := (hlift_mem_T g₀ hg₀_mem).2
  have hc₀_good := hT_good c₀ hc₀_T
  have hfilt_eq : (Finset.Icc 1 (b - 1)).filter (fun c : ℕ ↦
      Nat.Coprime c b ∧ normalizedDedekindSum (c : ℤ) b = ((t : ℝ) ^ 2 + 2) / (b : ℝ) - 3) =
      T := by
    ext d
    constructor
    · intro hd
      have hdm := mem_filter.mp hd
      have hd_cop : IsCoprime (d : ℤ) (b : ℤ) := Nat.Coprime.isCoprime hdm.2.1
      have hc₀_cop : IsCoprime (c₀ : ℤ) (b : ℤ) := Nat.Coprime.isCoprime hc₀_good.1
      have hSeq : normalizedDedekindSum (c₀ : ℤ) b = normalizedDedekindSum (d : ℤ) b :=
        hc₀_good.2.trans hdm.2.2.symm
      have hdvd_b := normalizedDedekindSum_dvd_of_eq hb_pos hc₀_cop hd_cop hSeq
      refine mem_filter.mpr ⟨hdm.1, ?_, ?_⟩
      · intro i hi
        have hpi_b : (p i : ℤ) ∣ (b : ℤ) := mod_cast Finset.dvd_prod_of_mem p (Finset.mem_univ i)
        have hmem := zmod_mem_pair_of_dvd (hp_prime i) hpi_b hdvd_b
        simp only [Int.cast_natCast] at hmem
        have hci : (c₀ : ZMod (p i)) = u i hi := by simp [hc₀_res i, g₀, hi]
        have hinv : (u i hi)⁻¹ = v i hi :=
          zmod_inv_eq_of_mul_eq_one (hp_prime i) (hu_mul_v i hi)
        rw [hci, hinv, mem_insert, mem_singleton] at hmem
        exact hmem
      · intro i hi
        have hpi_b : (p i : ℤ) ∣ (b : ℤ) := mod_cast Finset.dvd_prod_of_mem p (Finset.mem_univ i)
        have hmem := zmod_mem_pair_of_dvd (hp_prime i) hpi_b hdvd_b
        simp only [Int.cast_natCast] at hmem
        have hni : ¬ (i : ℕ) < k := by omega
        have hci : (c₀ : ZMod (p i)) = 1 := by simp [hc₀_res i, g₀, hni]
        have h1inv : (1 : ZMod (p i))⁻¹ = 1 :=
          zmod_inv_eq_of_mul_eq_one (hp_prime i) (one_mul 1)
        rw [hci, h1inv, mem_insert, mem_singleton] at hmem
        rcases hmem with h | h <;> exact h
    · intro hdT
      exact mem_filter.mpr ⟨(mem_filter.mp hdT).1, hT_good d hdT⟩
  rw [hfilt_eq]
  let res : ℕ → ∀ i : Fin r, ZMod (p i) := fun d i ↦ (d : ZMod (p i))
  have himg_eq : T.image res = PiSet := by
    ext g
    simp only [mem_image]
    constructor
    · rintro ⟨d, hdT, rfl⟩
      have hdm := mem_filter.mp hdT
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : (i : ℕ) < k
      · simp only [hi, ↓reduceDIte, mem_insert, mem_singleton]
        exact hdm.2.1 i hi
      · have hle : k ≤ (i : ℕ) := by omega
        simp only [hi, ↓reduceDIte, mem_singleton]
        exact hdm.2.2 i hle
    · intro hg
      refine ⟨(E.symm g).val, (hlift_mem_T g hg).1, ?_⟩
      ext i
      exact (hlift_mem_T g hg).2 i
  have hinj_T : Set.InjOn res T := by
    intro d₁ hd₁ d₂ hd₂ heq
    have h1 := mem_Icc.mp (mem_filter.mp hd₁).1
    have h2 := mem_Icc.mp (mem_filter.mp hd₂).1
    have hE_eq : E (d₁ : ZMod b) = E (d₂ : ZMod b) := by
      ext i
      rw [hE_cast d₁ i, hE_cast d₂ i]
      exact congr_fun heq i
    have hz_eq : (d₁ : ZMod b) = (d₂ : ZMod b) := E.injective hE_eq
    have hlt1 : d₁ < b := by omega
    have hlt2 : d₂ < b := by omega
    rw [← ZMod.val_natCast_of_lt hlt1, ← ZMod.val_natCast_of_lt hlt2, hz_eq]
  rw [← Finset.card_image_of_injOn hinj_T, himg_eq, Fintype.card_piFinset]
  have hprod_2 :
      (∏ i : Fin r,
          (if hi : (i : ℕ) < k then ({u i hi, v i hi} : Finset (ZMod (p i))) else {1}).card) =
        ∏ i : Fin r, if (i : ℕ) < k then 2 else 1 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < k
    · simp [hi, Finset.card_pair (hu_ne_v i hi)]
    · simp [hi]
  rw [hprod_2, ← Finset.prod_filter, Finset.prod_const]
  have hfilt_card : (Finset.univ.filter fun i : Fin r ↦ (i : ℕ) < k).card = k := by
    conv_rhs => rw [← Finset.card_range k]
    refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_
    · intro i hi
      exact mem_range.mpr (mem_filter.mp hi).2
    · intro i₁ _ i₂ _ heq
      exact Fin.ext heq
    · intro j hj
      have hjk : j < k := mem_range.mp hj
      exact ⟨⟨j, hjk.trans_le hkr⟩, mem_filter.mpr ⟨mem_univ _, hjk⟩, rfl⟩
  rw [hfilt_card]

/-- Non-vanishing of the common Dedekind-sum value $(t^2 + 2) / b - 3$ in the prime-product family.
-/
theorem theorem3_value_ne_zero {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) (p : Fin r → ℕ)
    (hp_prime : ∀ i : Fin r, (p i).Prime)
    (hp_mod5 : ∀ i : Fin r, (i : ℕ) < k →
      ((p i : ℤ) ≡ 1 [ZMOD 5] ∨ (p i : ℤ) ≡ -1 [ZMOD 5])) :
    let b := ∏ i : Fin r, p i
    let t := ∏ i : Fin r, if k ≤ (i : ℕ) then p i else 1
    ((t : ℝ) ^ 2 + 2) / (b : ℝ) - 3 ≠ 0 := by
  dsimp only
  set b₀ : ℕ := ∏ j : Fin r, if (j : ℕ) < k then p j else 1
  set t : ℕ := ∏ j : Fin r, if k ≤ (j : ℕ) then p j else 1
  set b : ℕ := ∏ i : Fin r, p i
  have hb_eq : b₀ * t = b := by
    simp only [b₀, t, b, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < k
    · have hle : ¬ k ≤ (i : ℕ) := by omega
      simp [hi, hle]
    · have hle : k ≤ (i : ℕ) := by omega
      simp [hi, hle]
  have hb₀_pos : 0 < b₀ := Finset.prod_pos fun i _ ↦ by
    split_ifs
    · exact (hp_prime i).pos
    · exact zero_lt_one
  have ht_pos : 0 < t := Finset.prod_pos fun i _ ↦ by
    split_ifs
    · exact (hp_prime i).pos
    · exact zero_lt_one
  have hb_pos : 0 < b := hb_eq ▸ mul_pos hb₀_pos ht_pos
  have hr_pos : 0 < r := Nat.le_trans hk1 hkr
  let i₀ : Fin r := ⟨0, hr_pos⟩
  have hb₀_ge11 : 11 ≤ b₀ := by
    have h11 : 11 ≤ p i₀ := eleven_le_of_prime_mod5 (hp_prime i₀) (hp_mod5 i₀ hk1)
    refine h11.trans (Nat.le_of_dvd hb₀_pos ?_)
    have hi0 : (i₀ : ℕ) < k := hk1
    simpa [b₀, i₀, hi0] using Finset.dvd_prod_of_mem
      (fun j : Fin r ↦ if (j : ℕ) < k then p j else 1) (Finset.mem_univ i₀)
  intro h0
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  have hdiv : ((t : ℝ) ^ 2 + 2) / (b : ℝ) = 3 := sub_eq_zero.mp h0
  have hmulR : (t : ℝ) ^ 2 + 2 = 3 * (b : ℝ) := (div_eq_iff hbR).mp hdiv
  have hmulN : t ^ 2 + 2 = 3 * b := by exact_mod_cast hmulR
  rw [← hb_eq] at hmulN
  have ht_dvd_2 : t ∣ 2 := by
    have hle : t ≤ 3 * b₀ := by nlinarith
    have h2 : t * (3 * b₀ - t) = 2 := by
      rw [Nat.mul_sub_left_distrib]
      have hmul' : t * t + 2 = t * (3 * b₀) := by linarith
      omega
    exact ⟨3 * b₀ - t, h2.symm⟩
  have ht_le : t ≤ 2 := Nat.le_of_dvd (by decide) ht_dvd_2
  interval_cases t
  · have : b₀ = 1 := by omega
    omega
  · have : b₀ = 1 := by omega
    omega

/-- When all $r \ge 1$ distinct primes satisfy $p_i \equiv \pm 1 \pmod 5$, exactly $2^r$ coprime
residues $c \in \{1, \dots, b - 1\}$ satisfy $S(c, b) = 3 / b - 3$. -/
theorem corollary1 {r : ℕ} (hr : 1 ≤ r) (p : Fin r → ℕ)
    (hp_prime : ∀ i : Fin r, (p i).Prime) (hp_inj : Function.Injective p)
    (hp_mod5 : ∀ i : Fin r, (p i : ℤ) ≡ 1 [ZMOD 5] ∨ (p i : ℤ) ≡ -1 [ZMOD 5]) :
    let b := ∏ i : Fin r, p i
    ((Finset.Icc 1 (b - 1)).filter fun c : ℕ ↦
        Nat.Coprime c b ∧
          normalizedDedekindSum (c : ℤ) b = 3 / (b : ℝ) - 3).card = 2 ^ r := by
  have h := theorem3 hr le_rfl p hp_prime hp_inj (fun i _ ↦ hp_mod5 i)
    (fun i hi ↦ absurd hi (Nat.not_le_of_lt i.isLt))
  have ht1 : (∏ i : Fin r, if r ≤ (i : ℕ) then p i else 1) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [Nat.not_le_of_lt i.isLt]
  have h12 : ((1 : ℝ) ^ 2 + 2) = 3 := by norm_num
  dsimp only at h ⊢
  rwa [ht1, Nat.cast_one, h12] at h

/-- Under the hypotheses of `theorem3`, there exists a coprime residue
$c \in \{1, \dots, b - 1\}$ with equal-value count $N(c, b) = 2^k$, exhibiting $2^k$
($1 \le k \le r$) as a possible value of $N(c, b)$. -/
theorem theorem3_equalValueCount {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) (p : Fin r → ℕ)
    (hp_prime : ∀ i : Fin r, (p i).Prime) (hp_inj : Function.Injective p)
    (hp_mod5 : ∀ i : Fin r, (i : ℕ) < k →
      ((p i : ℤ) ≡ 1 [ZMOD 5] ∨ (p i : ℤ) ≡ -1 [ZMOD 5]))
    (hp_modb0 : ∀ i : Fin r, k ≤ (i : ℕ) →
      (p i : ℤ) ≡ 1 [ZMOD ((∏ j : Fin r, if (j : ℕ) < k then p j else 1 : ℕ) : ℤ)]) :
    let b := ∏ i : Fin r, p i
    ∃ c ∈ Finset.Icc 1 (b - 1), Nat.Coprime c b ∧ equalValueCount (c : ℤ) b = 2 ^ k := by
  dsimp only
  set b : ℕ := ∏ i : Fin r, p i
  set t : ℕ := ∏ i : Fin r, if k ≤ (i : ℕ) then p i else 1
  set S : Finset ℕ := (Finset.Icc 1 (b - 1)).filter fun c : ℕ ↦
    Nat.Coprime c b ∧
      normalizedDedekindSum (c : ℤ) b = ((t : ℝ) ^ 2 + 2) / (b : ℝ) - 3
  have hcard : S.card = 2 ^ k := by
    simpa [S, b, t] using theorem3 hk1 hkr p hp_prime hp_inj hp_mod5 hp_modb0
  have hpos : 0 < S.card := by
    rw [hcard]
    exact Nat.two_pow_pos k
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  have hcm := mem_filter.mp hc
  refine ⟨c, hcm.1, hcm.2.1, ?_⟩
  rw [equalValueCount_def]
  have hfilt : (Finset.Icc 1 (b - 1)).filter (fun d : ℕ ↦
      Nat.Coprime d b ∧ normalizedDedekindSum (d : ℤ) b = normalizedDedekindSum (c : ℤ) b) =
      S := by
    refine Finset.filter_congr fun d _ ↦ ?_
    rw [hcm.2.2]
  rw [hfilt, hcard]

/-- Non-vacuity witness instantiating `theorem3` at $k = 1$, $r = 2$, and $p = [11, 23]$
($b = 253$, $t = 23$, count $2^1 = 2$). -/
theorem theorem3_253_witness :
    let p : Fin 2 → ℕ := ![11, 23]
    (∀ i : Fin 2, (p i).Prime) ∧ Function.Injective p ∧
      ((p 0 : ℤ) ≡ 1 [ZMOD 5] ∨ (p 0 : ℤ) ≡ -1 [ZMOD 5]) ∧
      ((p 1 : ℤ) ≡ 1 [ZMOD (p 0 : ℤ)]) ∧
      ((Finset.Icc 1 252).filter fun c : ℕ ↦
        Nat.Coprime c 253 ∧
          normalizedDedekindSum (c : ℤ) 253 = ((23 : ℝ) ^ 2 + 2) / 253 - 3).card = 2 := by
  let p : Fin 2 → ℕ := ![11, 23]
  have hp_prime : ∀ i : Fin 2, (p i).Prime := by
    intro i; fin_cases i <;> decide
  have hp_inj : Function.Injective p := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [p]
  have hp_mod5 : ∀ i : Fin 2, (i : ℕ) < 1 →
      ((p i : ℤ) ≡ 1 [ZMOD 5] ∨ (p i : ℤ) ≡ -1 [ZMOD 5]) := by
    intro i hi
    fin_cases i
    · left; decide
    · exact absurd hi (by decide)
  have hp_modb0 : ∀ i : Fin 2, 1 ≤ (i : ℕ) →
      (p i : ℤ) ≡ 1 [ZMOD ((∏ j : Fin 2, if (j : ℕ) < 1 then p j else 1 : ℕ) : ℤ)] := by
    intro i hi
    fin_cases i
    · exact absurd hi (by decide)
    · decide
  have hthm := theorem3 (r := 2) (k := 1) (by decide) (by decide) p hp_prime hp_inj
    hp_mod5 hp_modb0
  have hb_eq : (∏ i : Fin 2, p i) = 253 := by decide
  have ht_eq : (∏ i : Fin 2, if 1 ≤ (i : ℕ) then p i else 1) = 23 := by decide
  dsimp only at hthm
  rw [hb_eq, ht_eq] at hthm
  exact ⟨hp_prime, hp_inj, Or.inl (by decide), by decide, hthm⟩

/-- Non-vacuity witness instantiating `corollary1` at $r = 3$ and $p = [11, 19, 29]$
($b = 6061$, count $2^3 = 8$). -/
theorem corollary1_r3_11_19_29_witness :
    let p : Fin 3 → ℕ := ![11, 19, 29]
    (∀ i : Fin 3, (p i).Prime) ∧ Function.Injective p ∧
      (∀ i : Fin 3, (p i : ℤ) ≡ 1 [ZMOD 5] ∨ (p i : ℤ) ≡ -1 [ZMOD 5]) ∧
      ((Finset.Icc 1 6060).filter fun c : ℕ ↦
        Nat.Coprime c 6061 ∧
          normalizedDedekindSum (c : ℤ) 6061 = 3 / (6061 : ℝ) - 3).card = 8 := by
  let p : Fin 3 → ℕ := ![11, 19, 29]
  have hp_prime : ∀ i : Fin 3, (p i).Prime := by
    intro i; fin_cases i <;> decide
  have hp_inj : Function.Injective p := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [p]
  have hp_mod5 : ∀ i : Fin 3, (p i : ℤ) ≡ 1 [ZMOD 5] ∨ (p i : ℤ) ≡ -1 [ZMOD 5] := by
    intro i
    fin_cases i
    · left; decide
    · right; decide
    · right; decide
  have hcor := corollary1 (r := 3) (by decide) p hp_prime hp_inj hp_mod5
  have hb_eq : (∏ i : Fin 3, p i) = 6061 := by decide
  dsimp only at hcor
  rw [hb_eq] at hcor
  exact ⟨hp_prime, hp_inj, hp_mod5, hcor⟩

end Theorem3AndCorollaries

end Papers.arxiv_2102_06374

