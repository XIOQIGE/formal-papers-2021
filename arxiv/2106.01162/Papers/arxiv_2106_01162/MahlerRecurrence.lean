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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2106_01162.Defs
public import Papers.arxiv_2106_01162.NortonBasis

import Mathlib.NumberTheory.Divisors
import Papers.arxiv_2106_01162.HeckeModular
import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import TauCeti.RingTheory.HahnSeries.Map
import TauCeti.RingTheory.LaurentSeries.Ramified

/-!
# Mahler's Recurrence Relations, Koike's Congruence, and Borcherds' $p = 2$ Identities

This module formalizes §3.5 of John McKay and Yang-Hui He,
*Kashiwa Lectures on "New Approaches to the Monster"* (`arXiv:2106.01162v1`), under standard Lean
axioms:

1. **Inductive replication formula and $(1/n)$-periodicity**: `twistedHecke_inductive_formula`,
   `twistedHecke_inductive_printed_counterexample`, and `replicate_mul_periodic`.
2. **Prime Hecke and twisted Hecke decomposition into $U_p$ and $V_p$**:
   `twistedHeckeLaurent_prime`, `heckeLaurent_prime`, and `replicateCoeff_prime_eq`.
3. **Koike's congruence and prime integrality**: `faberPoly_map_zmod_prime` and
   `replicateCoeff_prime_int`.
4. **Borcherds' $p = 2$ identities**: `negSign`, `replicateCoeff_two_one`, `borcherds_p2_e1`,
   `borcherds_p2_e2_sub`, `borcherds_p2_e2_iff`, `borcherds_p2_e2`, `mahler_p2_e2_of_eq`,
   `replicateCoeff_two_two_of_isModularFiction`, and `borcherds_p2_e2_printed_counterexample`.
5. **Repaired Mahler–Borcherds recurrences, discrepancies, and replication roots**:
   `mahler_borcherds_4k`, `mahler_borcherds_4k_add_2`, `mahler_borcherds_4k_add_1`,
   `mahler_borcherds_4k_add_3`, `mahler_printed_4k_ne`, `mahler_printed_4k_add_2_ne`,
   `mahler_printed_4k_add_1_ne`, `mahler_printed_4k_add_3_ne`,
   `mahler_printed_4k_counterexample`, `mahler_printed_4k_add_2_counterexample`,
   `mahler_printed_4k_add_1_counterexample`, `mahler_printed_4k_add_3_counterexample`,
   `replication_root_of_order`, `exists_replication_root_of_finite`, and
   `exists_replication_root_of_finite_witness`.
-/

public section

open UpperHalfPlane
open scoped LaurentSeries Polynomial PowerSeries

namespace Papers.arxiv_2106_01162

/-! ### Inductive Replication Formula and $(1/n)$-Periodicity -/

/-- Inductive twisted Hecke replication formula: if $(\widehat{T}_n f)(z) = \frac{1}{n} P$ for
$n \ge 1$, then $f^{(n)}(n z)$ equals $P$ minus the sum over proper divisors $a \mid n$ ($a < n$)
and $0 \le b < n / a$ of $f^{(a)}((a z + b) / (n / a))$. -/
theorem twistedHecke_inductive_formula {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℍ → ℂ) (z : ℍ) (P : ℂ)
    (hT : twistedHecke n f z = (1 / (n : ℂ)) * P) :
    f n ⟨(n : ℂ) * (z : ℂ), UpperHalfPlane.im_natCast_mul_pos (by omega) z⟩ =
      P - ∑ a ∈ n.divisors.erase n, ∑ b ∈ Finset.range (n / a),
        if h : 0 < a ∧ 0 < n / a then
          f a ⟨((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((n / a : ℕ) : ℂ), by
            simpa [mul_comm] using UpperHalfPlane.im_add_natCast_div_pos
              ⟨(a : ℂ) * (z : ℂ), UpperHalfPlane.im_natCast_mul_pos h.1 z⟩ b h.2⟩
        else 0 := by
  rw [twistedHecke_apply] at hT
  have hsum := mul_left_cancel₀ (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))) hT
  rw [← Finset.add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩)] at hsum
  have hhead :
      (∑ b ∈ Finset.range (n / n),
        if h : 0 < n ∧ 0 < n / n then
          f n ⟨((n : ℂ) * (z : ℂ) + (b : ℂ)) / ((n / n : ℕ) : ℂ), by
            simpa [mul_comm] using UpperHalfPlane.im_add_natCast_div_pos
              ⟨(n : ℂ) * (z : ℂ), UpperHalfPlane.im_natCast_mul_pos h.1 z⟩ b h.2⟩
        else 0) =
      f n ⟨(n : ℂ) * (z : ℂ), UpperHalfPlane.im_natCast_mul_pos (by omega) z⟩ := by
    simp only [Nat.div_self (by omega : 0 < n), Finset.range_one, Finset.sum_singleton]
    split_ifs with h
    · exact congrArg (f n) (UpperHalfPlane.ext (by simp))
    · exact (h ⟨by omega, zero_lt_one⟩).elim
  rw [hhead] at hsum; exact eq_sub_iff_add_eq.mpr hsum

/-- Concrete counterexample to the printed inductive replication display with an extraneous
$\frac{1}{n}$ factor on the right-hand side: for the normalized modular invariant $j_0 = j - 744$
(with $f^{(a)} = j_0$) at $n = 2$ and $z = i/2 \in \mathbb{H}$, one has $2z = i$ and
$j_0(2z) = 1728 - 744 = 984$, whereas the printed right-hand side
$\frac{1}{2} F_2(j_0(z)) - \frac{1}{2}(j_0(z/2) + j_0((z+1)/2))$ equals $492 \ne 984$. -/
theorem twistedHecke_inductive_printed_counterexample :
    let z : ℍ := ⟨(1 / 2 : ℂ) * Complex.I, by simp⟩
    let P : ℂ := Polynomial.aeval (ModularForm.jNormalized z) (jNormalizedFaberPoly 2)
    let S : ℂ := ∑ a ∈ (2 : ℕ).divisors.erase 2, ∑ b ∈ Finset.range (2 / a),
      if h : 0 < a ∧ 0 < 2 / a then
        ModularForm.jNormalized ⟨((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((2 / a : ℕ) : ℂ), by
          simpa [mul_comm] using UpperHalfPlane.im_add_natCast_div_pos
            ⟨(a : ℂ) * (z : ℂ), UpperHalfPlane.im_natCast_mul_pos h.1 z⟩ b h.2⟩
      else 0
    ModularForm.jNormalized
        ⟨(2 : ℂ) * (z : ℂ), UpperHalfPlane.im_natCast_mul_pos Nat.zero_lt_two z⟩ ≠
      (1 / (2 : ℂ)) * P - (1 / (2 : ℂ)) * S := by
  intro z P S
  have hT : twistedHecke 2 (fun _ ↦ ModularForm.jNormalized) z = (1 / (2 : ℂ)) * P := by
    rw [← heckeZero_eq_twistedHecke 2 ModularForm.jNormalized z,
      heckeZero_jNormalized_eq_faber 2 z]
    dsimp only [P]
    ring
  have hind := twistedHecke_inductive_formula (by omega : 1 ≤ 2)
    (fun _ ↦ ModularForm.jNormalized) z P hT
  have h2z : (⟨(2 : ℂ) * (z : ℂ), UpperHalfPlane.im_natCast_mul_pos Nat.zero_lt_two z⟩ : ℍ) =
      UpperHalfPlane.I := by
    ext; simp [z]
  have hval : ModularForm.jNormalized
      ⟨(2 : ℂ) * (z : ℂ), UpperHalfPlane.im_natCast_mul_pos Nat.zero_lt_two z⟩ = (984 : ℂ) := by
    rw [h2z, ModularForm.jNormalized_def, TauCeti.ModularForm.j_I]; norm_num
  have hS : P - S = (984 : ℂ) := by
    have h1 := hind.symm.trans hval
    simpa only [S] using h1
  intro hbad
  rw [hval] at hbad
  have h2 : (1 / (2 : ℂ)) * P - (1 / (2 : ℂ)) * S = (1 / (2 : ℂ)) * (P - S) := by ring
  rw [h2, hS] at hbad
  norm_num at hbad

/-- Periodicity of $z \mapsto g(n z)$ under $z \mapsto z + 1/n$: if $g : \mathbb{H} \to \mathbb{C}$
is $1$-periodic, then $z \mapsto g(n z)$ is $(1/n)$-periodic for every $n \ge 1$. -/
theorem replicate_mul_periodic {g : ℍ → ℂ} (hg : ∀ z : ℍ, g ((1 : ℝ) +ᵥ z) = g z)
    {n : ℕ} (hn : 1 ≤ n) (z : ℍ) :
    g ⟨(n : ℂ) * (((1 / (n : ℝ)) +ᵥ z : ℍ) : ℂ),
        UpperHalfPlane.im_natCast_mul_pos (by omega) ((1 / (n : ℝ)) +ᵥ z)⟩ =
      g ⟨(n : ℂ) * (z : ℂ), UpperHalfPlane.im_natCast_mul_pos (by omega) z⟩ := by
  have harg :
      (⟨(n : ℂ) * (((1 / (n : ℝ)) +ᵥ z : ℍ) : ℂ),
          UpperHalfPlane.im_natCast_mul_pos (by omega) ((1 / (n : ℝ)) +ᵥ z)⟩ : ℍ) =
        (1 : ℝ) +ᵥ ⟨(n : ℂ) * (z : ℂ), UpperHalfPlane.im_natCast_mul_pos (by omega) z⟩ := by
    ext
    simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hnC]
  rw [harg, hg]

/-! ### Prime Hecke and Twisted Hecke Decomposition into $U_p$ and $V_p$ -/

section PrimeHecke

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma atkinULaurent_one {S : Type*} [CommRing S] (f : S⸨X⸩) :
    atkinULaurent 1 f = f := by ext k; simp

private lemma adamsVLaurent_one {S : Type*} [CommRing S] (f : S⸨X⸩) :
    adamsVLaurent 1 f = f := by ext k; simp

/-- Koike's decomposition of the twisted Hecke operator at a prime $p$:
$\widehat{T}_p(f) = \frac{1}{p} V_p(f^{(p)}) + U_p(f^{(1)})$. -/
theorem twistedHeckeLaurent_prime {p : ℕ} (hp : p.Prime) (f : ℕ → R⸨X⸩) :
    twistedHeckeLaurent p f =
      (algebraMap ℚ R (p : ℚ)⁻¹) • adamsVLaurent p (f p) + atkinULaurent p (f 1) := by
  rw [twistedHeckeLaurent_def, hp.divisors, Finset.sum_pair hp.one_lt.ne, Nat.div_one,
    Nat.div_self hp.pos, adamsVLaurent_one, atkinULaurent_one, Nat.cast_one, one_smul, smul_add,
    smul_smul, ← map_natCast (algebraMap ℚ R) p, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero), map_one, one_smul, add_comm]

/-- Decomposition of the classical weight-zero formal Hecke operator at a prime $p$:
$T_p(f) = \frac{1}{p} V_p(f) + U_p(f)$. -/
theorem heckeLaurent_prime {p : ℕ} (hp : p.Prime) (f : R⸨X⸩) :
    heckeLaurent p f =
      (algebraMap ℚ R (p : ℚ)⁻¹) • adamsVLaurent p f + atkinULaurent p f := by
  rw [heckeLaurent_def, twistedHeckeLaurent_prime hp]

/-- Prime replicate coefficient formula: for prime $p$ and $n \ge 1$,
$h_n^{(p)} = p\,h_{pn, p} - p\,c_{p^2 n}$. -/
theorem replicateCoeff_prime_eq (c : ℕ → R) {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    ModularForm.replicateCoeff c p n =
      (p : R) * ModularForm.nortonGrunsky c (p * n) p - (p : R) * c (p ^ 2 * n) := by
  rw [ModularForm.replicateCoeff_prime c hp hn,
    ModularForm.nortonGrunsky_symm c hp.pos (by nlinarith [hp.pos])]

end PrimeHecke

/-! ### Koike's Congruence $f \equiv f^{(p)} \pmod{p}$ and Prime Integrality -/

private lemma adamsVLaurent_eq_expand {S : Type*} [CommRing S] (d : ℕ+) (f : S⸨X⸩) :
    adamsVLaurent (d : ℕ) f = LaurentSeries.expand S d f := by
  ext k; rw [coeff_adamsVLaurent d.pos]
  by_cases hdvd : ((d : ℕ) : ℤ) ∣ k
  · rcases hdvd with ⟨j, rfl⟩
    simp only [dvd_mul_right, ↓reduceIte,
      Int.mul_ediv_cancel_left j (Int.natCast_ne_zero.mpr d.ne_zero)]
    exact (LaurentSeries.coeff_expand_mul d f j).symm
  · simp only [hdvd, ↓reduceIte]
    exact (LaurentSeries.coeff_expand_of_not_dvd d f hdvd).symm

private lemma adamsVLaurent_zero {S : Type*} [CommRing S] {d : ℕ} (hd : 0 < d) :
    adamsVLaurent d (0 : S⸨X⸩) = 0 := by
  let dp : ℕ+ := ⟨d, hd⟩
  change adamsVLaurent (dp : ℕ) (0 : S⸨X⸩) = 0
  rw [adamsVLaurent_eq_expand dp, map_zero]

private lemma adamsVLaurent_add {S : Type*} [CommRing S] {d : ℕ} (hd : 0 < d) (f g : S⸨X⸩) :
    adamsVLaurent d (f + g) = adamsVLaurent d f + adamsVLaurent d g := by
  let dp : ℕ+ := ⟨d, hd⟩
  change adamsVLaurent (dp : ℕ) (f + g) = adamsVLaurent (dp : ℕ) f + adamsVLaurent (dp : ℕ) g
  rw [adamsVLaurent_eq_expand dp, adamsVLaurent_eq_expand dp, adamsVLaurent_eq_expand dp, map_add]

private lemma adamsVLaurent_sub {S : Type*} [CommRing S] {d : ℕ} (hd : 0 < d) (f g : S⸨X⸩) :
    adamsVLaurent d (f - g) = adamsVLaurent d f - adamsVLaurent d g := by
  let dp : ℕ+ := ⟨d, hd⟩
  change adamsVLaurent (dp : ℕ) (f - g) = adamsVLaurent (dp : ℕ) f - adamsVLaurent (dp : ℕ) g
  rw [adamsVLaurent_eq_expand dp, adamsVLaurent_eq_expand dp, adamsVLaurent_eq_expand dp, map_sub]

private lemma adamsVLaurent_mul {S : Type*} [CommRing S] {d : ℕ} (hd : 0 < d) (f g : S⸨X⸩) :
    adamsVLaurent d (f * g) = adamsVLaurent d f * adamsVLaurent d g := by
  let dp : ℕ+ := ⟨d, hd⟩
  change adamsVLaurent (dp : ℕ) (f * g) = adamsVLaurent (dp : ℕ) f * adamsVLaurent (dp : ℕ) g
  rw [adamsVLaurent_eq_expand dp, adamsVLaurent_eq_expand dp, adamsVLaurent_eq_expand dp, map_mul]

private lemma adamsVLaurent_pow {S : Type*} [CommRing S] {d : ℕ} (hd : 0 < d) (f : S⸨X⸩) (n : ℕ) :
    adamsVLaurent d (f ^ n) = adamsVLaurent d f ^ n := by
  let dp : ℕ+ := ⟨d, hd⟩
  change adamsVLaurent (dp : ℕ) (f ^ n) = adamsVLaurent (dp : ℕ) f ^ n
  rw [adamsVLaurent_eq_expand dp, adamsVLaurent_eq_expand dp, map_pow]

private lemma adamsVLaurent_ofNat {S : Type*} [CommRing S] {d : ℕ} (hd : 0 < d) (n : ℕ)
    [n.AtLeastTwo] :
    adamsVLaurent d (OfNat.ofNat n : S⸨X⸩) = OfNat.ofNat n := by
  let dp : ℕ+ := ⟨d, hd⟩
  change adamsVLaurent (dp : ℕ) (OfNat.ofNat n : S⸨X⸩) = OfNat.ofNat n
  rw [adamsVLaurent_eq_expand dp, map_ofNat]

private lemma adamsVLaurent_single {S : Type*} [CommRing S] {d : ℕ} (hd : 0 < d) (k : ℤ) (r : S) :
    adamsVLaurent d (HahnSeries.single k r) = HahnSeries.single ((d : ℤ) * k) r := by
  let dp : ℕ+ := ⟨d, hd⟩
  change adamsVLaurent (dp : ℕ) (HahnSeries.single k r) = HahnSeries.single ((dp : ℤ) * k) r
  rw [adamsVLaurent_eq_expand dp, LaurentSeries.expand_single]

private lemma adamsVLaurent_C {S : Type*} [CommRing S] {d : ℕ} (hd : 0 < d) (r : S) :
    adamsVLaurent d (HahnSeries.C r) = HahnSeries.C r := by
  rw [HahnSeries.C_apply, adamsVLaurent_single hd, mul_zero]

private lemma adamsVLaurent_comp {S : Type*} [CommRing S] {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (f : S⸨X⸩) :
    adamsVLaurent d (adamsVLaurent e f) = adamsVLaurent (d * e) f := by
  let dp : ℕ+ := ⟨d, hd⟩
  let ep : ℕ+ := ⟨e, he⟩
  change adamsVLaurent (dp : ℕ) (adamsVLaurent (ep : ℕ) f) = adamsVLaurent ((dp * ep : ℕ+) : ℕ) f
  rw [adamsVLaurent_eq_expand ep, adamsVLaurent_eq_expand dp, LaurentSeries.expand_expand,
    ← adamsVLaurent_eq_expand (dp * ep)]

private lemma adamsVLaurent_injective {S : Type*} [CommRing S] {d : ℕ} (hd : 0 < d) :
    Function.Injective (adamsVLaurent (R := S) d) := by
  intro f g hfg
  let dp : ℕ+ := ⟨d, hd⟩
  change adamsVLaurent (dp : ℕ) f = adamsVLaurent (dp : ℕ) g at hfg
  rw [adamsVLaurent_eq_expand dp, adamsVLaurent_eq_expand dp] at hfg
  exact LaurentSeries.expand_injective dp hfg

private lemma simplePoleLaurent_pow_prime_zmod (p : ℕ) [Fact p.Prime] (c : ℕ → ZMod p) :
    (LaurentSeries.simplePoleLaurent c) ^ p =
      adamsVLaurent p (LaurentSeries.simplePoleLaurent c) := by
  have hp : p.Prime := Fact.out
  let pp : ℕ+ := ⟨p, hp.pos⟩
  change _ = adamsVLaurent (pp : ℕ) _
  rw [adamsVLaurent_eq_expand pp,
    FiniteField.LaurentSeries.expand_card pp (ZMod.card p).symm, ZMod.card]

private lemma map_grunskyCoeff_local {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (c : ℕ → A) (m n : ℕ) :
    φ (Polynomial.grunskyCoeff c m n) = Polynomial.grunskyCoeff (φ ∘ c) m n := by
  rw [Polynomial.grunskyCoeff_def, Polynomial.grunskyCoeff_def]
  have hmap : HahnSeries.mapRingHom φ (LaurentSeries.simplePoleLaurent c) =
      LaurentSeries.simplePoleLaurent (φ ∘ c) := by
    ext k; simp only [HahnSeries.coeff_mapRingHom]
    rcases lt_trichotomy k (-1) with hlt | rfl | hgt
    · simp [LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one _ hlt]
    · simp
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) := ⟨k.toNat, by omega⟩; simp
  have hC : (HahnSeries.mapRingHom φ).comp (HahnSeries.C : A →+* A⸨X⸩) =
      (HahnSeries.C : B →+* B⸨X⸩).comp φ := by
    ext a (k : ℤ)
    simp only [RingHom.comp_apply, HahnSeries.coeff_mapRingHom, HahnSeries.C_apply,
      HahnSeries.coeff_single]
    split_ifs <;> simp
  have hev := congrArg (fun s : B⸨X⸩ ↦ s.coeff (n : ℤ))
    (Polynomial.hom_eval₂ (Polynomial.faberPoly c m) (HahnSeries.C : A →+* A⸨X⸩)
      (HahnSeries.mapRingHom φ) (LaurentSeries.simplePoleLaurent c))
  rw [hmap, hC, ← Polynomial.eval₂_map, Polynomial.map_faberPoly] at hev
  simpa [HahnSeries.coeff_mapRingHom] using hev

/-- Over $\mathbb{Z}/p\mathbb{Z}$ for prime $p$, the $p$-th Faber polynomial of any normalized
integral sequence ($c_0 = 0$) reduces modulo $p$ to $X^p$. -/
theorem faberPoly_map_zmod_prime (p : ℕ) [Fact p.Prime] {c : ℕ → ℤ} (hc0 : c 0 = 0) :
    (Polynomial.faberPoly c p).map (Int.castRingHom (ZMod p)) = Polynomial.X ^ p := by
  have hp : p.Prime := Fact.out
  set cMod : ℕ → ZMod p := (Int.castRingHom (ZMod p)) ∘ c
  have hcMod0 : cMod 0 = 0 := by simp [cMod, hc0]
  rw [Polynomial.map_faberPoly]; change Polynomial.faberPoly cMod p = Polynomial.X ^ p
  obtain ⟨g, hg⟩ := (Polynomial.basisFaberPoly cMod).repr.symm.surjective (Polynomial.X ^ p)
  have hsum : ∑ m ∈ g.support, g m • Polynomial.faberPoly cMod m = Polynomial.X ^ p := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hg
  let ev : (ZMod p)[X] →+* (ZMod p)⸨X⸩ :=
    Polynomial.eval₂RingHom HahnSeries.C (LaurentSeries.simplePoleLaurent cMod)
  have heval : ∀ n : ℤ, n ≤ 0 →
      (ev (Polynomial.X ^ p)).coeff n = if n = -(p : ℤ) then 1 else 0 := by
    intro n hn
    change ((Polynomial.X ^ p : (ZMod p)[X]).eval₂ HahnSeries.C
      (LaurentSeries.simplePoleLaurent cMod)).coeff n = _
    rw [Polynomial.eval₂_X_pow, simplePoleLaurent_pow_prime_zmod, coeff_adamsVLaurent hp.pos]
    by_cases hdvd : (p : ℤ) ∣ n
    · rcases hdvd with ⟨j, rfl⟩
      simp only [dvd_mul_right, ↓reduceIte,
        Int.mul_ediv_cancel_left j (Int.natCast_ne_zero.mpr hp.ne_zero)]
      rcases lt_or_eq_of_le (show j ≤ 0 by nlinarith [hp.pos]) with hj_lt | rfl
      · rcases eq_or_lt_of_le (Int.le_sub_one_of_lt hj_lt) with rfl | hj_lt2
        · simp [LaurentSeries.coeff_simplePoleLaurent_neg_one]
        · simp [LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one _ hj_lt2,
            show (p : ℤ) * j ≠ -(p : ℤ) by nlinarith [hp.pos]]
      · simp [LaurentSeries.coeff_simplePoleLaurent_zero, hcMod0, hp.ne_zero]
    · simp [hdvd, show n ≠ -(p : ℤ) from fun h ↦ hdvd ⟨-1, by omega⟩]
  have hg_coeff : ∀ m : ℕ, g m = if p = m then 1 else 0 := by
    intro m
    have h1 := congrArg (fun P : (ZMod p)[X] ↦ (ev P).coeff (-(m : ℤ))) hsum
    rw [heval (-(m : ℤ)) (by omega), map_sum, HahnSeries.coeff_sum] at h1
    have hterm : ∀ j ∈ g.support,
        (ev (g j • Polynomial.faberPoly cMod j)).coeff (-(m : ℤ)) = if j = m then g j else 0 := by
      intro j _
      change ((g j • Polynomial.faberPoly cMod j).eval₂ HahnSeries.C
        (LaurentSeries.simplePoleLaurent cMod)).coeff (-(m : ℤ)) = _
      rw [Polynomial.eval₂_smul, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        Polynomial.coeff_eval₂_faberPoly_simplePoleLaurent_of_nonpos cMod j (by omega)]
      by_cases hjm : j = m
      · subst hjm; simp
      · simp [hjm, show -(m : ℤ) ≠ -(j : ℤ) by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' g.support m g] at h1
    by_cases hm : m ∈ g.support
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hm).elim] at h1
      by_cases hmp : p = m
      · subst hmp; simpa using h1
      · simpa [hmp, show -(m : ℤ) ≠ -(p : ℤ) by omega] using h1
    · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim] at h1
      rw [Finsupp.notMem_support_iff.mp hm]
      by_cases hmp : p = m
      · subst hmp; simp at h1
      · simp [hmp]
  have hsupp : g.support = {p} := by
    ext m; rw [Finsupp.mem_support_iff, hg_coeff m, Finset.mem_singleton]
    by_cases h : p = m
    · subst h; simp
    · simp [h, Ne.symm h]
  simpa [hsupp, hg_coeff p] using hsum

/-- Koike's congruence and prime integrality: for any prime $p$ and any integral replicable
sequence $c : \mathbb{N} \to \mathbb{Z}$, for every $k \ge 1$ the $p$-th replicate coefficient
$h_k^{(p)}$ is an integer congruent to $c_k$ modulo $p$. -/
theorem replicateCoeff_prime_int {p : ℕ} (hp : p.Prime) {c : ℕ → ℤ}
    (hrep : ModularForm.IsReplicable ((Int.cast : ℤ → ℚ) ∘ c)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ m : ℤ,
      ModularForm.replicateCoeff ((Int.cast : ℤ → ℚ) ∘ c) p k = (m : ℚ) ∧
        (m : ZMod p) = (c k : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hc0 : c 0 = 0 := Int.cast_eq_zero.mp ((ModularForm.isReplicable_def _).mp hrep).1
  refine ⟨Polynomial.grunskyCoeff c p (p * k) - (p : ℤ) * c (p ^ 2 * k), ?_, ?_⟩
  · rw [replicateCoeff_prime_eq _ hp hk,
      ModularForm.natCast_mul_nortonGrunsky _ (p * k) hp.ne_zero]
    have h2 := map_grunskyCoeff_local (Int.castRingHom ℚ) c p (p * k)
    simp only [Int.coe_castRingHom] at h2; rw [← h2]; simp
  · let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
    have hmod :
        Int.cast (R := ZMod p) (Polynomial.grunskyCoeff c p (p * k)) = (c k : ZMod p) := by
      have h1 := map_grunskyCoeff_local φ c p (p * k)
      rw [Polynomial.grunskyCoeff_def (φ ∘ c),
        show Polynomial.faberPoly (φ ∘ c) p = Polynomial.X ^ p by
          rw [← Polynomial.map_faberPoly φ c p]; exact faberPoly_map_zmod_prime p hc0,
        Polynomial.eval₂_X_pow, simplePoleLaurent_pow_prime_zmod,
        coeff_adamsVLaurent hp.pos, Nat.cast_mul] at h1
      simp only [dvd_mul_right, ↓reduceIte,
        Int.mul_ediv_cancel_left (k : ℤ) (Int.natCast_ne_zero.mpr hp.ne_zero),
        LaurentSeries.coeff_simplePoleLaurent_natCast, Function.comp_apply] at h1
      simpa [φ] using h1
    push_cast; rw [hmod, CharP.cast_eq_zero (ZMod p) p, zero_mul, sub_zero]

/-! ### Borcherds' $p = 2$ Functional Identities -/

section BorcherdsP2

variable {R : Type*} [CommRing R]

private def intSign (k : ℤ) : R := if Even k then 1 else -1

private lemma intSign_natCast (n : ℕ) : (intSign (n : ℤ) : R) = (-1 : R) ^ n := by
  simp only [intSign, Int.even_natCast]
  rcases Nat.even_or_odd n with he | ho
  · rw [ite_eq_left_iff.mpr fun h ↦ (h he).elim, he.neg_one_pow]
  · rw [ite_eq_right_iff.mpr fun h ↦ (Nat.not_even_iff_odd.mpr ho h).elim, ho.neg_one_pow]

private lemma intSign_add (a b : ℤ) : (intSign (a + b) : R) = intSign a * intSign b := by
  simp only [intSign, Int.even_add]
  by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb]

private noncomputable def negSignFun (f : R⸨X⸩) : R⸨X⸩ where
  coeff k := intSign k * f.coeff k
  isPWO_support' := f.isPWO_support.mono fun _ hk ↦ right_ne_zero_of_mul hk

/-- The formal sign-flip ring automorphism $q^n \mapsto (-1)^n q^n$ on Laurent series
$R\text{⸨}X\text{⸩}$, modeling the half-period translation $z \mapsto z + 1$ at
$t = q^{1/2} = e^{\pi i z}$. -/
noncomputable def negSign : R⸨X⸩ →+* R⸨X⸩ where
  toFun := negSignFun
  map_zero' := by ext k; simp [negSignFun]
  map_one' := by
    ext k; simp only [negSignFun, HahnSeries.coeff_one]
    split_ifs with hk
    · subst hk; simp [intSign]
    · simp
  map_add' f g := by ext k; simp [negSignFun, mul_add]
  map_mul' f g := by
    ext k; change intSign k * (f * g).coeff k = (negSignFun f * negSignFun g).coeff k
    have hsf : (negSignFun f).support ⊆ f.support := fun _ hk ↦ right_ne_zero_of_mul hk
    have hsg : (negSignFun g).support ⊆ g.support := fun _ hk ↦ right_ne_zero_of_mul hk
    have hsub : Finset.antidiagonal f.isPWO_support (negSignFun g).isPWO_support k ⊆
        Finset.antidiagonal f.isPWO_support g.isPWO_support k := fun ij hij ↦ by
      rw [Finset.mem_antidiagonal] at hij ⊢; exact ⟨hij.1, hsg hij.2.1, hij.2.2⟩
    rw [HahnSeries.coeff_mul_left' f.isPWO_support hsf,
      Finset.sum_subset hsub (fun ij hij hnot ↦ by
        rw [Finset.mem_antidiagonal] at hij hnot
        have h2 : (negSignFun g).coeff ij.2 = 0 := by
          by_contra h2; exact hnot ⟨hij.1, h2, hij.2.2⟩
        rw [h2, mul_zero]),
      HahnSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij; rw [← hij.2.2, intSign_add]; dsimp [negSignFun]; ring

/-- Explicit coefficient formula for `negSign` at integer exponents. -/
@[simp]
theorem coeff_negSign (f : R⸨X⸩) (k : ℤ) :
    (negSign f).coeff k = (if Even k then (1 : R) else -1) * f.coeff k := by
  rw [negSign]; rfl

/-- Explicit coefficient formula for `negSign` at natural-number exponents:
`(negSign f).coeff n = (-1)^n * f.coeff n`. -/
theorem coeff_negSign_natCast (f : R⸨X⸩) (n : ℕ) :
    (negSign f).coeff (n : ℤ) = (-1 : R) ^ n * f.coeff (n : ℤ) := by
  rw [coeff_negSign, ← intSign, intSign_natCast]

private lemma coeff_ofPowerSeries_neg (p : PowerSeries R) {k : ℤ} (hk : k < 0) :
    (p : R⸨X⸩).coeff k = 0 := by rw [PowerSeries.coeff_coe]; simp [hk]

private lemma add_negSign_eq_two_mul_adamsV_two_atkinU_two (f : R⸨X⸩) :
    f + negSign f = 2 * adamsVLaurent 2 (atkinULaurent 2 f) := by
  ext k
  simp only [HahnSeries.coeff_add, coeff_negSign,
    show (2 : R⸨X⸩) = HahnSeries.single 0 (2 : R) from rfl,
    HahnSeries.coeff_single_zero_mul, coeff_adamsVLaurent (by omega : 0 < 2), Nat.cast_ofNat]
  by_cases hk : Even k
  · have hdvd : (2 : ℤ) ∣ k := even_iff_two_dvd.mp hk
    rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim, ite_eq_left_iff.mpr fun h ↦ (h hdvd).elim,
      coeff_atkinULaurent (by omega : 0 < 2), Nat.cast_ofNat, Int.mul_ediv_cancel' hdvd]; ring
  · have hndvd : ¬ ((2 : ℤ) ∣ k) := fun h ↦ hk (even_iff_two_dvd.mpr h)
    rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim, ite_eq_right_iff.mpr fun h ↦ (hndvd h).elim]
    ring

private lemma sum_Icc_two_mul_sub_one_symm {g : ℕ → R} {k : ℕ} (hk : 1 ≤ k)
    (hsym : ∀ j ∈ Finset.Icc 1 (2 * k - 1), g (2 * k - j) = g j) :
    ∑ j ∈ Finset.Icc 1 (2 * k - 1), g j =
      2 * (∑ j ∈ Finset.Icc 1 (k - 1), g j) + g k := by
  have h1 : Finset.Icc 1 (2 * k - 1) =
      Finset.Icc 1 (k - 1) ∪ ({k} ∪ Finset.Icc (k + 1) (2 * k - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
  rw [h1, Finset.sum_union (Finset.disjoint_left.mpr fun j hj h2 ↦ by simp at hj h2; omega),
    Finset.sum_union (by simp only [Finset.disjoint_singleton_left, Finset.mem_Icc]; omega),
    Finset.sum_singleton]
  have hflip : ∑ j ∈ Finset.Icc (k + 1) (2 * k - 1), g j = ∑ j ∈ Finset.Icc 1 (k - 1), g j :=
    Finset.sum_nbij (fun j ↦ 2 * k - j) (fun j hj ↦ by simp at hj ⊢; omega)
      (fun a ha b hb hab ↦ by simp at ha hb; dsimp only at hab; omega)
      (fun j hj ↦ ⟨2 * k - j, by simp at hj ⊢; omega, by simp at hj; dsimp only; omega⟩)
      (fun j hj ↦ (hsym j (Finset.mem_Icc.mpr ⟨by simp at hj; omega,
        (Finset.mem_Icc.mp hj).2⟩)).symm)
  rw [hflip]; ring

private lemma sum_Icc_two_mul_symm {g : ℕ → R} (k : ℕ)
    (hsym : ∀ j ∈ Finset.Icc 1 (2 * k), g (2 * k + 1 - j) = g j) :
    ∑ j ∈ Finset.Icc 1 (2 * k), g j = 2 * ∑ j ∈ Finset.Icc 1 k, g j := by
  have h1 : Finset.Icc 1 (2 * k) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (2 * k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [h1, Finset.sum_union (Finset.disjoint_left.mpr fun j hj h2 ↦ by simp at hj h2; omega)]
  have hflip : ∑ j ∈ Finset.Icc (k + 1) (2 * k), g j = ∑ j ∈ Finset.Icc 1 k, g j :=
    Finset.sum_nbij (fun j ↦ 2 * k + 1 - j) (fun j hj ↦ by simp at hj ⊢; omega)
      (fun a ha b hb hab ↦ by simp at ha hb; dsimp only at hab; omega)
      (fun j hj ↦ ⟨2 * k + 1 - j, by simp at hj ⊢; omega, by simp at hj; dsimp only; omega⟩)
      (fun j hj ↦ (hsym j (Finset.mem_Icc.mpr ⟨by simp at hj; omega,
        (Finset.mem_Icc.mp hj).2⟩)).symm)
  rw [hflip]; ring

private lemma coeff_powerSeries_mul_of_zero {u v : ℕ → R} (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    ((PowerSeries.mk u : R⸨X⸩) * (PowerSeries.mk v : R⸨X⸩)).coeff (n : ℤ) =
      ∑ j ∈ Finset.Icc 1 (n - 1), u j * v (n - j) := by
  have hcoe : (PowerSeries.mk u : R⸨X⸩) * (PowerSeries.mk v : R⸨X⸩) =
      ((PowerSeries.mk u * PowerSeries.mk v : PowerSeries R) : R⸨X⸩) := by simp
  rw [hcoe, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ u i * v j) n]
  have hsub : Finset.Icc 1 (n - 1) ⊆ Finset.range (n + 1) := fun j hj ↦ by
    simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
  rw [← Finset.sum_subset hsub]
  intro j hj hnot; simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hj hnot
  by_cases hj0 : j = 0
  · subst hj0; simp [hu0]
  · have hjn : j = n := by omega
    subst hjn; simp [hv0]

private lemma coeff_simplePoleLaurent_sq {a : ℕ → R} (ha0 : a 0 = 0) {n : ℕ} (hn : 1 ≤ n) :
    (LaurentSeries.simplePoleLaurent a ^ 2).coeff (n : ℤ) =
      2 * a (n + 1) + ∑ j ∈ Finset.Icc 1 (n - 1), a j * a (n - j) := by
  rw [sq, LaurentSeries.simplePoleLaurent_def a]
  set P : R⸨X⸩ := (PowerSeries.mk a : R⸨X⸩)
  have hexp : (HahnSeries.single (-1 : ℤ) (1 : R) + P) *
      (HahnSeries.single (-1 : ℤ) (1 : R) + P) =
        HahnSeries.single (-2 : ℤ) (1 : R) + 2 * (HahnSeries.single (-1 : ℤ) (1 : R) * P) +
          P * P := by
    have hs : HahnSeries.single (-1 : ℤ) (1 : R) * HahnSeries.single (-1 : ℤ) (1 : R) =
        HahnSeries.single (-2 : ℤ) (1 : R) := by rw [HahnSeries.single_mul_single]; norm_num
    linear_combination hs
  rw [hexp, HahnSeries.coeff_add, HahnSeries.coeff_add,
    HahnSeries.coeff_single_of_ne (by omega : (n : ℤ) ≠ -2), zero_add,
    show (2 : R⸨X⸩) = HahnSeries.single 0 (2 : R) from rfl,
    HahnSeries.coeff_single_zero_mul, HahnSeries.coeff_single_mul, one_mul,
    show (n : ℤ) - (-1 : ℤ) = ((n + 1 : ℕ) : ℤ) by omega,
    LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk,
    coeff_powerSeries_mul_of_zero ha0 ha0 hn]

private lemma coeff_simplePoleLaurent_mul_negSign {a : ℕ → R} (ha0 : a 0 = 0) {m : ℕ}
    (hm : 1 ≤ m) :
    (LaurentSeries.simplePoleLaurent a * negSign (LaurentSeries.simplePoleLaurent a)).coeff
        ((2 * m : ℕ) : ℤ) =
      -2 * a (2 * m + 1) + 2 * (∑ j ∈ Finset.Icc 1 (m - 1), (-1 : R) ^ j * a j * a (2 * m - j)) +
        (-1 : R) ^ m * a m ^ 2 := by
  set P : R⸨X⸩ := (PowerSeries.mk a : R⸨X⸩)
  set Q : R⸨X⸩ := (PowerSeries.mk (fun j ↦ (-1 : R) ^ j * a j) : R⸨X⸩)
  have hneg : negSign (LaurentSeries.simplePoleLaurent a) =
      HahnSeries.single (-1 : ℤ) (-1 : R) + Q := by
    ext k; rw [coeff_negSign, HahnSeries.coeff_add]
    rcases lt_trichotomy k (-1) with hlt | rfl | hgt
    · rw [LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one a hlt, mul_zero,
        HahnSeries.coeff_single_of_ne (by omega), zero_add, coeff_ofPowerSeries_neg _ (by omega)]
    · rw [LaurentSeries.coeff_simplePoleLaurent_neg_one, HahnSeries.coeff_single_same,
        coeff_ofPowerSeries_neg _ (by omega), add_zero]; simp [show ¬ Even (-1 : ℤ) by decide]
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) := ⟨k.toNat, by omega⟩
      rw [HahnSeries.coeff_single_of_ne (by omega), zero_add,
        LaurentSeries.coeff_simplePoleLaurent_natCast, ← intSign, intSign_natCast,
        LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]
  rw [hneg, LaurentSeries.simplePoleLaurent_def a]
  have hexp : (HahnSeries.single (-1 : ℤ) (1 : R) + P) *
      (HahnSeries.single (-1 : ℤ) (-1 : R) + Q) =
        HahnSeries.single (-2 : ℤ) (-1 : R) + HahnSeries.single (-1 : ℤ) (1 : R) * Q +
          HahnSeries.single (-1 : ℤ) (-1 : R) * P + P * Q := by
    have hs : HahnSeries.single (-1 : ℤ) (1 : R) * HahnSeries.single (-1 : ℤ) (-1 : R) =
        HahnSeries.single (-2 : ℤ) (-1 : R) := by rw [HahnSeries.single_mul_single]; norm_num
    linear_combination hs
  rw [hexp, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_add,
    HahnSeries.coeff_single_of_ne (by omega : ((2 * m : ℕ) : ℤ) ≠ -2), zero_add,
    HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    show ((2 * m : ℕ) : ℤ) - (-1 : ℤ) = ((2 * m + 1 : ℕ) : ℤ) by omega,
    LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    coeff_powerSeries_mul_of_zero ha0 (by simp [ha0]) (by omega)]
  have hpow_sub : ∀ j ∈ Finset.Icc 1 (2 * m - 1), (-1 : R) ^ (2 * m - j) = (-1 : R) ^ j := by
    intro j hj
    have h1 : (-1 : R) ^ (2 * m - j) * (-1 : R) ^ j = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (by rw [Finset.mem_Icc] at hj; omega), pow_mul]; norm_num
    have h2 : (-1 : R) ^ j * (-1 : R) ^ j = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (-1 : R) ^ j * h1 - (-1 : R) ^ (2 * m - j) * h2
  have hsum_eq : (∑ j ∈ Finset.Icc 1 (2 * m - 1),
      a j * ((-1 : R) ^ (2 * m - j) * a (2 * m - j))) =
        ∑ j ∈ Finset.Icc 1 (2 * m - 1), (-1 : R) ^ j * a j * a (2 * m - j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hpow_sub j hj]; ring
  rw [hsum_eq, sum_Icc_two_mul_sub_one_symm hm (fun j hj ↦ by
    rw [hpow_sub j hj, Nat.sub_sub_self (by rw [Finset.mem_Icc] at hj; omega)]; ring),
    show 2 * m - m = m by omega,
    show (-1 : R) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
  ring

private lemma coeff_add_negSign_mul_adamsV_four {a b : ℕ → R} (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    {m : ℕ} (hm : 1 ≤ m) :
    ((LaurentSeries.simplePoleLaurent a + negSign (LaurentSeries.simplePoleLaurent a)) *
        adamsVLaurent 4 (LaurentSeries.simplePoleLaurent b)).coeff ((2 * m : ℕ) : ℤ) =
      2 * a (2 * m + 4) +
        2 * ∑ j ∈ Finset.Icc 1 (m / 2), b j * a (2 * m - 4 * j) := by
  have hfact :
      (LaurentSeries.simplePoleLaurent a + negSign (LaurentSeries.simplePoleLaurent a)) *
          adamsVLaurent 4 (LaurentSeries.simplePoleLaurent b) =
        2 * adamsVLaurent 2 (atkinULaurent 2 (LaurentSeries.simplePoleLaurent a) *
          adamsVLaurent 2 (LaurentSeries.simplePoleLaurent b)) := by
    rw [add_negSign_eq_two_mul_adamsV_two_atkinU_two, mul_assoc,
      adamsVLaurent_mul (by omega : 0 < 2),
      adamsVLaurent_comp (by omega : 0 < 2) (by omega : 0 < 2)]
  have h2dvd : ((2 : ℕ) : ℤ) ∣ ((2 * m : ℕ) : ℤ) := ⟨(m : ℤ), by push_cast; ring⟩
  rw [hfact, show (2 : R⸨X⸩) = HahnSeries.single 0 (2 : R) from rfl,
    HahnSeries.coeff_single_zero_mul, coeff_adamsVLaurent (by omega : 0 < 2),
    ite_eq_left_iff.mpr fun h ↦ (h h2dvd).elim,
    show ((2 * m : ℕ) : ℤ) / ((2 : ℕ) : ℤ) = (m : ℤ) by omega, ← mul_add]
  congr 1
  set U2 : R⸨X⸩ := (PowerSeries.mk (fun k ↦ a (2 * k)) : R⸨X⸩)
  set Cpos : R⸨X⸩ := (PowerSeries.mk (fun k ↦ if 2 ∣ k then b (k / 2) else 0) : R⸨X⸩)
  have hU2 : atkinULaurent 2 (LaurentSeries.simplePoleLaurent a) = U2 := by
    ext k; rw [coeff_atkinULaurent (by omega : 0 < 2)]
    by_cases hneg : k < 0
    · rw [LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one a (by omega),
        coeff_ofPowerSeries_neg _ hneg]
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) := ⟨k.toNat, by omega⟩
      rw [show ((2 : ℕ) : ℤ) * (j : ℤ) = ((2 * j : ℕ) : ℤ) by push_cast; ring,
        LaurentSeries.coeff_simplePoleLaurent_natCast, LaurentSeries.coeff_coe_powerSeries,
        PowerSeries.coeff_mk]
  have hV2 : adamsVLaurent 2 (LaurentSeries.simplePoleLaurent b) =
      HahnSeries.single (-2 : ℤ) (1 : R) + Cpos := by
    rw [LaurentSeries.simplePoleLaurent_def b, adamsVLaurent_add (by omega : 0 < 2),
      adamsVLaurent_single (by omega : 0 < 2), show ((2 : ℕ) : ℤ) * (-1 : ℤ) = -2 by decide]
    congr 1; ext k; rw [coeff_adamsVLaurent (by omega : 0 < 2)]
    by_cases hneg : k < 0
    · rw [coeff_ofPowerSeries_neg _ hneg]
      split_ifs with hdvd
      · exact coeff_ofPowerSeries_neg _ (by rcases hdvd with ⟨q, rfl⟩; omega)
      · rfl
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) := ⟨k.toNat, by omega⟩
      rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]
      have hdvd_iff : ((2 : ℕ) : ℤ) ∣ (j : ℤ) ↔ 2 ∣ j := Int.natCast_dvd_natCast
      by_cases hd : 2 ∣ j
      · rw [ite_eq_left_iff.mpr fun h ↦ (h (hdvd_iff.mpr hd)).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hd).elim,
          show (j : ℤ) / ((2 : ℕ) : ℤ) = ((j / 2 : ℕ) : ℤ) by omega,
          LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hd (hdvd_iff.mp h)).elim,
          ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
  rw [hU2, hV2, mul_add, HahnSeries.coeff_add, mul_comm U2 (HahnSeries.single (-2 : ℤ) (1 : R)),
    HahnSeries.coeff_single_mul, one_mul, show (m : ℤ) - (-2 : ℤ) = ((m + 2 : ℕ) : ℤ) by omega,
    LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk,
    show 2 * (m + 2) = 2 * m + 4 by omega,
    coeff_powerSeries_mul_of_zero (by simp [ha0]) (by simp [hb0]) hm]
  congr 1
  have hflip :
      (∑ j ∈ Finset.Icc 1 (m - 1),
          a (2 * j) * (if 2 ∣ (m - j) then b ((m - j) / 2) else 0)) =
        ∑ r ∈ (Finset.Icc 1 m).filter (2 ∣ ·), b (r / 2) * a (2 * (m - r)) := by
    rw [Finset.sum_filter]
    trans ∑ r ∈ Finset.Icc 1 (m - 1), if 2 ∣ r then b (r / 2) * a (2 * (m - r)) else 0
    · refine Finset.sum_nbij (fun j ↦ m - j) (fun j hj ↦ by simp at hj ⊢; omega)
        (fun x hx y hy hxy ↦ by simp at hx hy; dsimp only at hxy; omega)
        (fun r hr ↦ ⟨m - r, by simp at hr ⊢; omega, by simp at hr; dsimp only; omega⟩)
        (fun j hj ↦ by simp at hj; rw [Nat.sub_sub_self (by omega)]; split_ifs <;> ring)
    · refine Finset.sum_subset (fun r hr ↦ by simp at hr ⊢; omega) fun r hr hnot ↦ ?_
      simp only [Finset.mem_Icc, not_and, not_le] at hr hnot
      have hrm : r = m := by omega
      subst hrm; simp [ha0]
  rw [hflip]; symm
  refine Finset.sum_nbij (fun j ↦ 2 * j)
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      exact ⟨⟨by omega, by omega⟩, ⟨j, rfl⟩⟩)
    (fun x hx y hy hxy ↦ by simp at hx hy; dsimp only at hxy; omega)
    (fun r hr ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr
      rcases hr.2 with ⟨j, rfl⟩; exact ⟨j, by simp; omega, rfl⟩)
    (fun j _ ↦ by
      rw [Nat.mul_div_right j (by omega), show 2 * (m - 2 * j) = 2 * m - 4 * j by omega])

private lemma faberPoly_two_of_zero {c : ℕ → R} (hc0 : c 0 = 0) :
    Polynomial.faberPoly c 2 = Polynomial.X ^ 2 - Polynomial.C (2 * c 1) := by
  have h := Polynomial.faberPoly_succ_succ c 0
  rw [show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, Polynomial.faberPoly_one, hc0] at h
  simp only [Polynomial.C_0, sub_zero, Nat.reduceAdd, Nat.cast_ofNat, map_mul,
    Polynomial.C_ofNat] at h ⊢
  rw [h]; ring

private lemma faberPoly_three_of_zero {c : ℕ → R} (hc0 : c 0 = 0) :
    Polynomial.faberPoly c 3 =
      Polynomial.X ^ 3 - Polynomial.C (3 * c 1) * Polynomial.X - Polynomial.C (3 * c 2) := by
  have h := Polynomial.faberPoly_succ_succ c 1
  rw [show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, show 1 + 1 - 1 = 1 by rfl,
    Polynomial.faberPoly_one, faberPoly_two_of_zero hc0, hc0] at h
  simp only [Polynomial.C_0, sub_zero, Nat.reduceAdd, Nat.cast_ofNat, map_mul,
    Polynomial.C_ofNat] at h ⊢
  rw [h]; ring

private lemma faberPoly_four_of_zero {c : ℕ → R} (hc0 : c 0 = 0) :
    Polynomial.faberPoly c 4 =
      Polynomial.X ^ 4 - Polynomial.C (4 * c 1) * Polynomial.X ^ 2 -
        Polynomial.C (4 * c 2) * Polynomial.X + Polynomial.C (2 * c 1 ^ 2 - 4 * c 3) := by
  have h := Polynomial.faberPoly_succ_succ c 2
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    show 2 + 1 - 1 = 2 by rfl, show 2 + 1 - 2 = 1 by rfl,
    faberPoly_three_of_zero hc0, faberPoly_two_of_zero hc0, Polynomial.faberPoly_one, hc0] at h
  simp only [Polynomial.C_0, sub_zero, Nat.reduceAdd, Nat.cast_ofNat, map_sub, map_mul, map_pow,
    Polynomial.C_ofNat] at h ⊢
  rw [h]; ring

section AlgebraQ

variable [Algebra ℚ R]

private lemma two_mul_half : (2 : R) * algebraMap ℚ R (1 / 2) = 1 := by
  rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num

private lemma cancel_nat_inv_smul {n : ℕ} (hn : n ≠ 0) {x y : R⸨X⸩}
    (h : (algebraMap ℚ R (n : ℚ)⁻¹) • x = (algebraMap ℚ R (n : ℚ)⁻¹) • y) : x = y := by
  have hmul := congrArg ((n : R) • ·) h
  have hinv : (n : R) * algebraMap ℚ R (n : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ R) n, ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), map_one]
  simpa only [smul_smul, hinv, one_smul] using hmul

/-- Explicit formula $a_1^{(2)} = a_1^2 + 2 a_3 - 2 a_4$ for the first coefficient of the $2$-nd
replicate of any normalized sequence ($a_0 = 0$). -/
theorem replicateCoeff_two_one {a : ℕ → R} (ha0 : a 0 = 0) :
    ModularForm.replicateCoeff a 2 1 = a 1 ^ 2 + 2 * a 3 - 2 * a 4 := by
  rw [ModularForm.replicateCoeff_prime a Nat.prime_two le_rfl,
    ModularForm.natCast_mul_nortonGrunsky a 2 (by omega),
    Polynomial.grunskyCoeff_def, faberPoly_two_of_zero ha0,
    Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
    HahnSeries.coeff_sub, HahnSeries.C_apply,
    HahnSeries.coeff_single_of_ne (by omega : ((2 : ℕ) : ℤ) ≠ 0), sub_zero,
    coeff_simplePoleLaurent_sq ha0 (by omega), show Finset.Icc 1 (2 - 1) = {1} by decide,
    Finset.sum_singleton]
  norm_num; ring

private lemma two_twistedHecke_two_eq {a : ℕ → R} (hrep : ModularForm.IsReplicable a) :
    adamsVLaurent 2 (LaurentSeries.simplePoleLaurent (ModularForm.replicateCoeff a 2)) +
        2 * atkinULaurent 2 (LaurentSeries.simplePoleLaurent a) =
      LaurentSeries.simplePoleLaurent a ^ 2 - HahnSeries.C (2 * a 1) := by
  have ha0 : a 0 = 0 := ((ModularForm.isReplicable_def a).mp hrep).1
  have hT2 := twistedHeckeLaurent_replicateCoeff_eq_faber hrep (n := 2) (by omega)
  rw [twistedHeckeLaurent_def, show (2 : ℕ).divisors = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Nat.div_one, Nat.div_self (by omega),
    adamsVLaurent_one, atkinULaurent_one, Nat.cast_one, one_smul,
    ModularForm.replicateCoeff_one a ha0, faberPoly_two_of_zero ha0,
    Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hT2
  have h := cancel_nat_inv_smul (by omega : (2 : ℕ) ≠ 0) hT2
  have hsmul2 : ∀ x : R⸨X⸩, ((2 : ℕ) : R) • x = 2 * x := fun x ↦ by
    ext k; simp [HahnSeries.coeff_smul, show (2 : R⸨X⸩) = HahnSeries.single 0 (2 : R) from rfl]
  rw [hsmul2, add_comm] at h; exact h

/-- **Borcherds' degree-$1$ $p = 2$ identity**: for any replicable sequence $a : \mathbb{N} \to R$
over a commutative $\mathbb{Q}$-algebra $R$, with $f = \mathfrak{f}_a$ and
$f^{(2)} = \mathfrak{f}_{a^{(2)}}$, in the variable $t = q^{1/2}$ one has
$$f(t) + f(-t) + f^{(2)}(t^4) = f(t^2)^2 - 2 a_1.$$ -/
theorem borcherds_p2_e1 {a : ℕ → R} (hrep : ModularForm.IsReplicable a) :
    LaurentSeries.simplePoleLaurent a +
        negSign (LaurentSeries.simplePoleLaurent a) +
        adamsVLaurent 4 (LaurentSeries.simplePoleLaurent (ModularForm.replicateCoeff a 2)) =
      adamsVLaurent 2 (LaurentSeries.simplePoleLaurent a) ^ 2 - HahnSeries.C (2 * a 1) := by
  have hV2 := congrArg (adamsVLaurent 2) (two_twistedHecke_two_eq hrep)
  rw [adamsVLaurent_add (by omega : 0 < 2),
    adamsVLaurent_comp (by omega : 0 < 2) (by omega : 0 < 2),
    adamsVLaurent_mul (by omega : 0 < 2), adamsVLaurent_ofNat (by omega : 0 < 2),
    adamsVLaurent_sub (by omega : 0 < 2), adamsVLaurent_pow (by omega : 0 < 2),
    adamsVLaurent_C (by omega : 0 < 2),
    ← add_negSign_eq_two_mul_adamsV_two_atkinU_two] at hV2
  linear_combination hV2

/-- Exact $p = 2$ degree-$2$ operator identity: for any sequence $a : \mathbb{N} \to R$ over a
commutative $\mathbb{Q}$-algebra $R$ such that both $a$ and $a^{(2)}$ are replicable, twice the
defect of Borcherds' degree-$2$ relation equals $V_8(f^{(4)} - (f^{(2)})^{(2)})$. -/
theorem borcherds_p2_e2_sub {a : ℕ → R} (hrep : ModularForm.IsReplicable a)
    (hrep2 : ModularForm.IsReplicable (ModularForm.replicateCoeff a 2)) :
    let f := LaurentSeries.simplePoleLaurent a
    let f2 := LaurentSeries.simplePoleLaurent (ModularForm.replicateCoeff a 2)
    let f4 := LaurentSeries.simplePoleLaurent (ModularForm.replicateCoeff a 4)
    let f22 := LaurentSeries.simplePoleLaurent
      (ModularForm.replicateCoeff (ModularForm.replicateCoeff a 2) 2)
    2 * (f * adamsVLaurent 4 f2 + negSign f * adamsVLaurent 4 f2 + f * negSign f -
        (HahnSeries.C (2 * a 2) * adamsVLaurent 2 f - adamsVLaurent 2 f2 +
          HahnSeries.C (2 * (a 4 - a 1)))) =
      adamsVLaurent 8 (f4 - f22) := by
  intro f f2 f4 f22
  have ha0 : a 0 = 0 := ((ModularForm.isReplicable_def a).mp hrep).1
  set a2 := ModularForm.replicateCoeff a 2
  set A : R⸨X⸩ := f; set B : R⸨X⸩ := negSign f
  set C : R⸨X⸩ := adamsVLaurent 4 f2; set F : R⸨X⸩ := adamsVLaurent 2 f
  have hC2 : (HahnSeries.C (2 : R) : R⸨X⸩) = 2 := rfl
  have hC4 : (HahnSeries.C (4 : R) : R⸨X⸩) = 4 := rfl
  have hsmul : ∀ (c : R) (x : R⸨X⸩), c • x = HahnSeries.C c * x := fun c x ↦ by
    ext k; simp [HahnSeries.coeff_smul, HahnSeries.C_apply]
  have he1 : A + B + C = F ^ 2 - HahnSeries.C (2 * a 1) := borcherds_p2_e1 hrep
  have hU2_sq :
      atkinULaurent 2 (f ^ 2) = f2 + 2 * atkinULaurent 4 f + HahnSeries.C (2 * a 1) := by
    ext k
    have hc := congrArg (fun s : R⸨X⸩ ↦ s.coeff (((2 : ℕ) : ℤ) * k)) (two_twistedHecke_two_eq hrep)
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub,
      show (2 : R⸨X⸩) = HahnSeries.single 0 (2 : R) from rfl, HahnSeries.coeff_single_zero_mul,
      coeff_adamsVLaurent (by omega : 0 < 2), dvd_mul_right, ↓reduceIte,
      Int.mul_ediv_cancel_left k (by decide : ((2 : ℕ) : ℤ) ≠ 0),
      coeff_atkinULaurent (by omega : 0 < 2), coeff_atkinULaurent (by omega : 0 < 4),
      HahnSeries.C_apply, HahnSeries.coeff_single, mul_eq_zero,
      show ((2 : ℕ) : ℤ) ≠ 0 by decide, false_or,
      show ((2 : ℕ) : ℤ) * (((2 : ℕ) : ℤ) * k) = ((4 : ℕ) : ℤ) * k by ring] at hc ⊢
    by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte] at hc ⊢ <;> linear_combination -hc
  have hAB_sq : A ^ 2 + B ^ 2 =
      2 * adamsVLaurent 2 f2 + 4 * adamsVLaurent 2 (atkinULaurent 4 f) +
        HahnSeries.C (4 * a 1) := by
    have hbis : A ^ 2 + B ^ 2 = 2 * adamsVLaurent 2 (atkinULaurent 2 (f ^ 2)) := by
      have h := add_negSign_eq_two_mul_adamsV_two_atkinU_two (f ^ 2)
      rw [map_pow] at h; exact h
    rw [hbis, hU2_sq, adamsVLaurent_add (by omega : 0 < 2), adamsVLaurent_add (by omega : 0 < 2),
      adamsVLaurent_mul (by omega : 0 < 2), adamsVLaurent_ofNat (by omega : 0 < 2),
      adamsVLaurent_C (by omega : 0 < 2)]
    have h4a : (2 : R⸨X⸩) * HahnSeries.C (2 * a 1) = HahnSeries.C (4 * a 1) := by
      rw [← hC2, ← map_mul]; congr 1; ring
    linear_combination h4a
  have hC_sq : C ^ 2 =
      adamsVLaurent 8 f22 + 2 * adamsVLaurent 4 (atkinULaurent 2 f2) +
        HahnSeries.C (2 * a2 1) := by
    have h1 := congrArg (adamsVLaurent 4) (two_twistedHecke_two_eq hrep2)
    rw [adamsVLaurent_add (by omega : 0 < 4),
      adamsVLaurent_comp (by omega : 0 < 4) (by omega : 0 < 2),
      adamsVLaurent_mul (by omega : 0 < 4), adamsVLaurent_ofNat (by omega : 0 < 4),
      adamsVLaurent_sub (by omega : 0 < 4), adamsVLaurent_pow (by omega : 0 < 4),
      adamsVLaurent_C (by omega : 0 < 4)] at h1
    linear_combination -h1
  have hT4 := twistedHeckeLaurent_replicateCoeff_eq_faber hrep (n := 4) (by omega)
  rw [twistedHeckeLaurent_def, show (4 : ℕ).divisors = {1, 2, 4} by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 4), ModularForm.replicateCoeff_one a ha0,
    faberPoly_four_of_zero ha0] at hT4
  simp only [Nat.div_one, show 4 / 2 = 2 by rfl, show 4 / 4 = 1 by rfl,
    adamsVLaurent_one, atkinULaurent_one, Nat.cast_one, one_smul] at hT4
  rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_C] at hT4
  have heq4 := cancel_nat_inv_smul (by omega : (4 : ℕ) ≠ 0) hT4
  simp only [Nat.cast_ofNat, hsmul, hC2, hC4, ← add_assoc] at heq4
  have hV2_T4 : 4 * adamsVLaurent 2 (atkinULaurent 4 f) +
      2 * adamsVLaurent 4 (atkinULaurent 2 f2) + adamsVLaurent 8 f4 =
    F ^ 4 - HahnSeries.C (4 * a 1) * F ^ 2 - HahnSeries.C (4 * a 2) * F +
      HahnSeries.C (2 * a 1 ^ 2 - 4 * a 3) := by
    have h1 := congrArg (adamsVLaurent 2) heq4
    rw [adamsVLaurent_add (by omega : 0 < 2), adamsVLaurent_add (by omega : 0 < 2),
      adamsVLaurent_mul (by omega : 0 < 2), adamsVLaurent_ofNat (by omega : 0 < 2),
      adamsVLaurent_mul (by omega : 0 < 2), adamsVLaurent_ofNat (by omega : 0 < 2),
      adamsVLaurent_comp (by omega : 0 < 2) (by omega : 0 < 2),
      adamsVLaurent_comp (by omega : 0 < 2) (by omega : 0 < 4),
      adamsVLaurent_add (by omega : 0 < 2), adamsVLaurent_sub (by omega : 0 < 2),
      adamsVLaurent_sub (by omega : 0 < 2), adamsVLaurent_pow (by omega : 0 < 2),
      adamsVLaurent_mul (by omega : 0 < 2), adamsVLaurent_C (by omega : 0 < 2),
      adamsVLaurent_pow (by omega : 0 < 2), adamsVLaurent_mul (by omega : 0 < 2),
      adamsVLaurent_C (by omega : 0 < 2), adamsVLaurent_C (by omega : 0 < 2)] at h1
    exact h1
  have hC_const :
      (HahnSeries.C (2 * a 1) : R⸨X⸩) ^ 2 - HahnSeries.C (4 * a 1) - HahnSeries.C (2 * a2 1) -
          HahnSeries.C (2 * a 1 ^ 2 - 4 * a 3) = 2 * HahnSeries.C (2 * (a 4 - a 1)) := by
    rw [← map_pow, ← map_sub, ← map_sub, ← map_sub, ← hC2, ← map_mul]
    dsimp only [a2]; rw [replicateCoeff_two_one ha0]; congr 1; ring
  have hC_F2 : (2 : R⸨X⸩) * HahnSeries.C (2 * a 1) = HahnSeries.C (4 * a 1) := by
    rw [← hC2, ← map_mul]; congr 1; ring
  have hC_F1 : (2 : R⸨X⸩) * HahnSeries.C (2 * a 2) = HahnSeries.C (4 * a 2) := by
    rw [← hC2, ← map_mul]; congr 1; ring
  rw [adamsVLaurent_sub (by omega : 0 < 8)]
  linear_combination (A + B + C + F ^ 2 - HahnSeries.C (2 * a 1)) * he1
    - hAB_sq - hC_sq - hV2_T4 + hC_const - F ^ 2 * hC_F2 - F * hC_F1

/-- Equivalence characterization: for any sequence $a : \mathbb{N} \to R$ over a commutative
$\mathbb{Q}$-algebra $R$ with both $a$ and $a^{(2)}$ replicable, Borcherds' degree-$2$ $p = 2$
identity holds if and only if $(a^{(2)})^{(2)} = a^{(4)}$. -/
theorem borcherds_p2_e2_iff {a : ℕ → R} (hrep : ModularForm.IsReplicable a)
    (hrep2 : ModularForm.IsReplicable (ModularForm.replicateCoeff a 2)) :
    (let f := LaurentSeries.simplePoleLaurent a
     let f2 := LaurentSeries.simplePoleLaurent (ModularForm.replicateCoeff a 2)
     f * adamsVLaurent 4 f2 + negSign f * adamsVLaurent 4 f2 + f * negSign f =
       HahnSeries.C (2 * a 2) * adamsVLaurent 2 f - adamsVLaurent 2 f2 +
         HahnSeries.C (2 * (a 4 - a 1))) ↔
      ModularForm.replicateCoeff (ModularForm.replicateCoeff a 2) 2 =
        ModularForm.replicateCoeff a 4 := by
  have hsub := borcherds_p2_e2_sub hrep hrep2
  dsimp only at hsub ⊢
  constructor
  · intro heq
    rw [heq, sub_self, mul_zero] at hsub
    have hf := sub_eq_zero.mp (adamsVLaurent_injective (by omega : 0 < 8)
      (hsub.symm.trans (adamsVLaurent_zero (by omega : 0 < 8)).symm))
    funext k
    simpa [LaurentSeries.coeff_simplePoleLaurent_natCast] using
      (congrArg (fun s : R⸨X⸩ ↦ s.coeff (k : ℤ)) hf).symm
  · intro hcomp
    rw [hcomp, sub_self, adamsVLaurent_zero (by omega : 0 < 8)] at hsub
    have hmul := congrArg (HahnSeries.C (algebraMap ℚ R (1 / 2)) * ·) hsub
    rw [mul_zero, ← mul_assoc, show (2 : R⸨X⸩) = HahnSeries.C (2 : R) from rfl,
      ← map_mul, mul_comm _ (2 : R), two_mul_half, map_one, one_mul] at hmul
    exact sub_eq_zero.mp hmul

/-- **Borcherds' repaired degree-$2$ $p = 2$ identity** (with linear term $-f^{(2)}$): for any
sequence $a : \mathbb{N} \to R$ over a commutative $\mathbb{Q}$-algebra $R$ with $a$ and $a^{(2)}$
replicable and $(a^{(2)})^{(2)} = a^{(4)}$, in $t = q^{1/2}$ one has
$$f(t)\,f^{(2)}(t^4) + f(-t)\,f^{(2)}(t^4) + f(t)\,f(-t) =
  2 a_2\,f(t^2) - f^{(2)}(t^2) + 2 (a_4 - a_1).$$ -/
theorem borcherds_p2_e2 {a : ℕ → R} (hrep : ModularForm.IsReplicable a)
    (hrep2 : ModularForm.IsReplicable (ModularForm.replicateCoeff a 2))
    (hcomp : ModularForm.replicateCoeff (ModularForm.replicateCoeff a 2) 2 =
      ModularForm.replicateCoeff a 4) :
    let f := LaurentSeries.simplePoleLaurent a
    let f2 := LaurentSeries.simplePoleLaurent (ModularForm.replicateCoeff a 2)
    f * adamsVLaurent 4 f2 + negSign f * adamsVLaurent 4 f2 + f * negSign f =
      HahnSeries.C (2 * a 2) * adamsVLaurent 2 f - adamsVLaurent 2 f2 +
        HahnSeries.C (2 * (a 4 - a 1)) :=
  (borcherds_p2_e2_iff hrep hrep2).mpr hcomp

/-- **Mahler's degree-$2$ $p = 2$ identity**: when $a^{(2)} = a$ and $a^{(4)} = a$ (as for
odd-level Hauptmoduln such as $j_0 = j - 744$), Borcherds' identity specializes to Mahler's
identity with linear term $-f(t^2)$. -/
theorem mahler_p2_e2_of_eq {a : ℕ → R} (hrep : ModularForm.IsReplicable a)
    (ha2 : ModularForm.replicateCoeff a 2 = a) (ha4 : ModularForm.replicateCoeff a 4 = a) :
    let f := LaurentSeries.simplePoleLaurent a
    f * adamsVLaurent 4 f + negSign f * adamsVLaurent 4 f + f * negSign f =
      HahnSeries.C (2 * a 2) * adamsVLaurent 2 f - adamsVLaurent 2 f +
        HahnSeries.C (2 * (a 4 - a 1)) := by
  have hrep2 : ModularForm.IsReplicable (ModularForm.replicateCoeff a 2) := by
    rw [ha2]; exact hrep
  have hcomp : ModularForm.replicateCoeff (ModularForm.replicateCoeff a 2) 2 =
      ModularForm.replicateCoeff a 4 := by rw [ha2, ha2, ha4]
  simpa only [ha2] using borcherds_p2_e2 hrep hrep2 hcomp

/-- Every modular fiction satisfies the $p = 2$ replicate composition law
$(c^{(2)})^{(2)} = c^{(4)}$. -/
theorem replicateCoeff_two_two_of_isModularFiction {c : ℕ → R}
    (hc : ModularForm.IsModularFiction c) :
    ModularForm.replicateCoeff (ModularForm.replicateCoeff c 2) 2 =
      ModularForm.replicateCoeff c 4 := by
  have hc2 : ModularForm.IsModularFiction (ModularForm.replicateCoeff c 2) :=
    (ModularForm.isModularFiction_def _).mpr fun k hk ↦ by
      rw [ModularForm.replicateCoeff_of_isModularFiction hc (by omega),
        ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
  funext i
  rw [ModularForm.replicateCoeff_of_isModularFiction hc2 (by omega),
    ModularForm.replicateCoeff_of_isModularFiction hc (by omega),
    ModularForm.replicateCoeff_of_isModularFiction hc (by omega)]
  split_ifs <;> simp_all; ring

/-- Concrete counterexample to the printed degree-$2$ Borcherds identity (which prints $-f$
instead of $-f^{(2)}$): on the completely replicable integral unit modular fiction
$f(q) = q^{-1} - q$ (with $f^{(2)}(q) = q^{-1} + q$), the $t^2$-coefficient of the left-hand side
is $-1$, whereas the printed right-hand side has $t^2$-coefficient $+1$. -/
theorem borcherds_p2_e2_printed_counterexample :
    let c : ℕ → ℚ := fun k ↦ if k = 1 then -1 else 0
    let f := LaurentSeries.simplePoleLaurent c
    let f2 := LaurentSeries.simplePoleLaurent (ModularForm.replicateCoeff c 2)
    ModularForm.IsCompletelyReplicable c ∧
      ModularForm.replicateCoeff (ModularForm.replicateCoeff c 2) 2 =
        ModularForm.replicateCoeff c 4 ∧
      f * adamsVLaurent 4 f2 + negSign f * adamsVLaurent 4 f2 + f * negSign f ≠
        HahnSeries.C (2 * c 2) * adamsVLaurent 2 f - adamsVLaurent 2 f +
          HahnSeries.C (2 * (c 4 - c 1)) := by
  intro c f f2
  have hfic : ModularForm.IsModularFiction c :=
    (ModularForm.isModularFiction_def c).mpr fun k hk ↦ by simp [c, hk]
  have hcomp_rep := ModularForm.isCompletelyReplicable_of_isModularFiction hfic
  have hrep := ModularForm.isReplicable_of_isModularFiction hfic
  have hrep2 := (ModularForm.isCompletelyReplicable_def c).mp hcomp_rep (by omega : 1 ≤ 2)
  have hcomp := replicateCoeff_two_two_of_isModularFiction hfic
  refine ⟨hcomp_rep, hcomp, fun hbad ↦ ?_⟩
  have htrue := borcherds_p2_e2 hrep hrep2 hcomp
  dsimp only at htrue
  have hc := congrArg (fun s : ℚ⸨X⸩ ↦ s.coeff (2 : ℤ)) (htrue.symm.trans hbad)
  rw [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_sub,
    coeff_adamsVLaurent (by omega : 0 < 2), coeff_adamsVLaurent (by omega : 0 < 2),
    Nat.cast_ofNat, ite_eq_left_iff.mpr fun h ↦ (h (dvd_refl _)).elim,
    ite_eq_left_iff.mpr fun h ↦ (h (dvd_refl _)).elim,
    show (2 : ℤ) / (2 : ℤ) = ((1 : ℕ) : ℤ) by decide,
    LaurentSeries.coeff_simplePoleLaurent_natCast, LaurentSeries.coeff_simplePoleLaurent_natCast,
    ModularForm.replicateCoeff_of_isModularFiction hfic (by omega : 1 ≤ 2)] at hc
  norm_num [c] at hc

/-! ### All Four Repaired Mahler–Borcherds Recurrences -/

/-- **Mahler–Borcherds $4k$ recurrence** (repaired by restoring the missing leading $+ a_{2k+1}$
term): for any replicable sequence $a : \mathbb{N} \to R$ and $k \ge 1$,
$$a_{4k} = a_{2k+1} + \sum_{j=1}^{k-1} a_j a_{2k-j} + \tfrac{1}{2}(a_k^2 - a_k^{(2)}).$$ -/
theorem mahler_borcherds_4k {a : ℕ → R} (hrep : ModularForm.IsReplicable a) {k : ℕ} (hk : 1 ≤ k) :
    let a2 := ModularForm.replicateCoeff a 2
    a (4 * k) =
      a (2 * k + 1) + ∑ j ∈ Finset.Icc 1 (k - 1), a j * a (2 * k - j) +
        algebraMap ℚ R (1 / 2) * (a k ^ 2 - a2 k) := by
  intro a2
  have ha0 : a 0 = 0 := ((ModularForm.isReplicable_def a).mp hrep).1
  have hc := congrArg (fun s : R⸨X⸩ ↦ s.coeff ((4 * k : ℕ) : ℤ)) (borcherds_p2_e1 hrep)
  rw [← adamsVLaurent_pow (by omega : 0 < 2)] at hc
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub, coeff_negSign,
    show Even ((4 * k : ℕ) : ℤ) from ⟨(2 * k : ℤ), by push_cast; ring⟩, ↓reduceIte, one_mul,
    LaurentSeries.coeff_simplePoleLaurent_natCast, coeff_adamsVLaurent (by omega : 0 < 4),
    show ((4 : ℕ) : ℤ) ∣ ((4 * k : ℕ) : ℤ) from ⟨(k : ℤ), by push_cast; ring⟩,
    coeff_adamsVLaurent (by omega : 0 < 2),
    show ((2 : ℕ) : ℤ) ∣ ((4 * k : ℕ) : ℤ) from ⟨((2 * k : ℕ) : ℤ), by push_cast; ring⟩,
    HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega : ((4 * k : ℕ) : ℤ) ≠ 0),
    sub_zero] at hc
  rw [show ((4 * k : ℕ) : ℤ) / ((4 : ℕ) : ℤ) = (k : ℤ) by omega,
    show ((4 * k : ℕ) : ℤ) / ((2 : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) by omega,
    LaurentSeries.coeff_simplePoleLaurent_natCast, coeff_simplePoleLaurent_sq ha0 (by omega),
    sum_Icc_two_mul_sub_one_symm hk (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; rw [Nat.sub_sub_self (by omega), mul_comm]),
    show 2 * k - k = k by omega] at hc
  have hmul := congrArg (algebraMap ℚ R (1 / 2) * ·) hc
  linear_combination
    hmul - (a (4 * k) - a (2 * k + 1) - ∑ j ∈ Finset.Icc 1 (k - 1), a j * a (2 * k - j)) *
      two_mul_half (R := R)

/-- **Mahler–Borcherds $4k+2$ recurrence** (repaired with upper summation bound $k$ instead of
$k - 1$): for any replicable sequence $a : \mathbb{N} \to R$ and $k \in \mathbb{N}$,
$$a_{4k+2} = a_{2k+2} + \sum_{j=1}^{k} a_j a_{2k+1-j}.$$ -/
theorem mahler_borcherds_4k_add_2 {a : ℕ → R} (hrep : ModularForm.IsReplicable a) (k : ℕ) :
    a (4 * k + 2) = a (2 * k + 2) + ∑ j ∈ Finset.Icc 1 k, a j * a (2 * k + 1 - j) := by
  have ha0 : a 0 = 0 := ((ModularForm.isReplicable_def a).mp hrep).1
  have hc := congrArg (fun s : R⸨X⸩ ↦ s.coeff ((4 * k + 2 : ℕ) : ℤ)) (borcherds_p2_e1 hrep)
  rw [← adamsVLaurent_pow (by omega : 0 < 2)] at hc
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub, coeff_negSign,
    show Even ((4 * k + 2 : ℕ) : ℤ) from ⟨(2 * k + 1 : ℤ), by push_cast; ring⟩, ↓reduceIte,
    one_mul, LaurentSeries.coeff_simplePoleLaurent_natCast,
    coeff_adamsVLaurent (by omega : 0 < 4),
    show ¬ (((4 : ℕ) : ℤ) ∣ ((4 * k + 2 : ℕ) : ℤ)) by omega, add_zero,
    coeff_adamsVLaurent (by omega : 0 < 2),
    show ((2 : ℕ) : ℤ) ∣ ((4 * k + 2 : ℕ) : ℤ) from ⟨((2 * k + 1 : ℕ) : ℤ), by push_cast; ring⟩,
    HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega : ((4 * k + 2 : ℕ) : ℤ) ≠ 0),
    sub_zero] at hc
  rw [show ((4 * k + 2 : ℕ) : ℤ) / ((2 : ℕ) : ℤ) = ((2 * k + 1 : ℕ) : ℤ) by omega,
    coeff_simplePoleLaurent_sq ha0 (by omega), show 2 * k + 1 - 1 = 2 * k by omega,
    show 2 * k + 1 + 1 = 2 * k + 2 by omega,
    sum_Icc_two_mul_symm k (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; rw [Nat.sub_sub_self (by omega), mul_comm])] at hc
  have hmul := congrArg (algebraMap ℚ R (1 / 2) * ·) hc
  linear_combination
    hmul - (a (4 * k + 2) - a (2 * k + 2) - ∑ j ∈ Finset.Icc 1 k, a j * a (2 * k + 1 - j)) *
      two_mul_half (R := R)

private lemma coeff_borcherds_p2_e2_even {a : ℕ → R} (hrep : ModularForm.IsReplicable a)
    (hrep2 : ModularForm.IsReplicable (ModularForm.replicateCoeff a 2)) {m : ℕ} (hm : 1 ≤ m)
    (hzero : ¬ 4 ∣ m ∨ ModularForm.replicateCoeff (ModularForm.replicateCoeff a 2) 2 =
      ModularForm.replicateCoeff a 4) :
    let a2 := ModularForm.replicateCoeff a 2
    a (2 * m + 1) =
      a (2 * m + 4) +
        algebraMap ℚ R (1 / 2) * ((-1 : R) ^ m * a m ^ 2 + a2 m) - a 2 * a m +
        ∑ j ∈ Finset.Icc 1 (m / 2), a2 j * a (2 * m - 4 * j) +
        ∑ j ∈ Finset.Icc 1 (m - 1), (-1 : R) ^ j * a j * a (2 * m - j) := by
  intro a2
  have ha0 : a 0 = 0 := ((ModularForm.isReplicable_def a).mp hrep).1
  have hsub := borcherds_p2_e2_sub hrep hrep2
  dsimp only at hsub; rw [← add_mul] at hsub
  have hc := congrArg (fun s : R⸨X⸩ ↦ s.coeff ((2 * m : ℕ) : ℤ)) hsub
  have hrhs : (adamsVLaurent 8 (LaurentSeries.simplePoleLaurent (ModularForm.replicateCoeff a 4) -
      LaurentSeries.simplePoleLaurent (ModularForm.replicateCoeff a2 2))).coeff
        ((2 * m : ℕ) : ℤ) = 0 := by
    rcases hzero with hndvd | hcomp
    · rw [coeff_adamsVLaurent (by omega : 0 < 8),
        ite_eq_right_iff.mpr fun h ↦ (hndvd (by omega)).elim]
    · rw [hcomp, sub_self, coeff_adamsVLaurent (by omega : 0 < 8)]; simp
  rw [hrhs, show (2 : R⸨X⸩) = HahnSeries.single 0 (2 : R) from rfl,
    HahnSeries.coeff_single_zero_mul, HahnSeries.coeff_sub, HahnSeries.coeff_add,
    coeff_add_negSign_mul_adamsV_four ha0 (ModularForm.replicateCoeff_zero a 2) hm,
    coeff_simplePoleLaurent_mul_negSign ha0 hm, HahnSeries.coeff_add, HahnSeries.coeff_sub,
    HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
    HahnSeries.coeff_single_of_ne (by omega), add_zero,
    coeff_adamsVLaurent (by omega : 0 < 2), coeff_adamsVLaurent (by omega : 0 < 2)] at hc
  have h2dvd : ((2 : ℕ) : ℤ) ∣ ((2 * m : ℕ) : ℤ) := ⟨(m : ℤ), by push_cast; ring⟩
  rw [ite_eq_left_iff.mpr fun h ↦ (h h2dvd).elim, ite_eq_left_iff.mpr fun h ↦ (h h2dvd).elim,
    show ((2 * m : ℕ) : ℤ) / ((2 : ℕ) : ℤ) = (m : ℤ) by omega,
    LaurentSeries.coeff_simplePoleLaurent_natCast,
    LaurentSeries.coeff_simplePoleLaurent_natCast] at hc
  have hquarter : (4 : R) * algebraMap ℚ R (1 / 4) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 4, ← map_mul]; norm_num
  have h2q : (2 : R) * algebraMap ℚ R (1 / 4) = algebraMap ℚ R (1 / 2) := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have hmul := congrArg (algebraMap ℚ R (1 / 4) * ·) hc
  rw [mul_zero] at hmul
  linear_combination -hmul
    - (a (2 * m + 1) - a (2 * m + 4) - ∑ j ∈ Finset.Icc 1 (m / 2), a2 j * a (2 * m - 4 * j)
       - ∑ j ∈ Finset.Icc 1 (m - 1), (-1 : R) ^ j * a j * a (2 * m - j) + a 2 * a m) * hquarter
    + ((-1 : R) ^ m * a m ^ 2 + a2 m) * h2q

/-- **Mahler–Borcherds $4k+1$ recurrence** (repaired by restoring the $+$ after $a_{2k+3}$ and
correcting $-a_{2k}^{(2)}$ to $+a_{2k}^{(2)}$): for any sequence $a : \mathbb{N} \to R$ with $a$
and $a^{(2)}$ replicable and $(a^{(2)})^{(2)} = a^{(4)}$, and any $k \ge 1$,
$$a_{4k+1} = a_{2k+3} + \sum_{j=1}^{k} a_j a_{2k+2-j} + \tfrac{1}{2}(a_{k+1}^2 - a_{k+1}^{(2)})
  + \tfrac{1}{2}(a_{2k}^2 + a_{2k}^{(2)}) - a_2 a_{2k}
  + \sum_{j=1}^{k} a_j^{(2)} a_{4k-4j} + \sum_{j=1}^{2k-1} (-1)^j a_j a_{4k-j}.$$ -/
theorem mahler_borcherds_4k_add_1 {a : ℕ → R} (hrep : ModularForm.IsReplicable a)
    (hrep2 : ModularForm.IsReplicable (ModularForm.replicateCoeff a 2))
    (hcomp : ModularForm.replicateCoeff (ModularForm.replicateCoeff a 2) 2 =
      ModularForm.replicateCoeff a 4)
    {k : ℕ} (hk : 1 ≤ k) :
    let a2 := ModularForm.replicateCoeff a 2
    a (4 * k + 1) =
      a (2 * k + 3) + ∑ j ∈ Finset.Icc 1 k, a j * a (2 * k + 2 - j) +
        algebraMap ℚ R (1 / 2) * (a (k + 1) ^ 2 - a2 (k + 1)) +
        algebraMap ℚ R (1 / 2) * (a (2 * k) ^ 2 + a2 (2 * k)) -
        a 2 * a (2 * k) +
        ∑ j ∈ Finset.Icc 1 k, a2 j * a (4 * k - 4 * j) +
        ∑ j ∈ Finset.Icc 1 (2 * k - 1), (-1 : R) ^ j * a j * a (4 * k - j) := by
  intro a2
  have hev := coeff_borcherds_p2_e2_even hrep hrep2 (m := 2 * k) (by omega) (Or.inr hcomp)
  have h4k1 := mahler_borcherds_4k hrep (k := k + 1) (by omega)
  dsimp only at hev h4k1
  rw [show 2 * (2 * k) + 1 = 4 * k + 1 by omega, show 2 * (2 * k) + 4 = 4 * (k + 1) by omega,
    show 2 * k / 2 = k by omega, show 2 * (2 * k) = 4 * k by omega,
    show (-1 : R) ^ (2 * k) = 1 by rw [pow_mul]; norm_num, one_mul] at hev
  rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, show k + 1 - 1 = k by omega,
    show 2 * (k + 1) = 2 * k + 2 by omega] at h4k1
  linear_combination hev + h4k1

/-- **Mahler–Borcherds $4k+3$ recurrence** (repaired by restoring the $+$ after $a_{2k+4}$,
correcting the sign of the half-square term to $-$, and restoring the replicate superscript on
$a_{2k+1}^{(2)}$): for any sequence $a : \mathbb{N} \to R$ with both $a$ and $a^{(2)}$ replicable
(without needing $(a^{(2)})^{(2)} = a^{(4)}$, since $8 \nmid 4k+2$) and any $k \in \mathbb{N}$,
$$a_{4k+3} = a_{2k+4} + \sum_{j=1}^{k+1} a_j a_{2k+3-j}
  - \tfrac{1}{2}(a_{2k+1}^2 - a_{2k+1}^{(2)}) - a_2 a_{2k+1}
  + \sum_{j=1}^{k} a_j^{(2)} a_{4k+2-4j} + \sum_{j=1}^{2k} (-1)^j a_j a_{4k+2-j}.$$ -/
theorem mahler_borcherds_4k_add_3 {a : ℕ → R} (hrep : ModularForm.IsReplicable a)
    (hrep2 : ModularForm.IsReplicable (ModularForm.replicateCoeff a 2)) (k : ℕ) :
    let a2 := ModularForm.replicateCoeff a 2
    a (4 * k + 3) =
      a (2 * k + 4) + ∑ j ∈ Finset.Icc 1 (k + 1), a j * a (2 * k + 3 - j) -
        algebraMap ℚ R (1 / 2) * (a (2 * k + 1) ^ 2 - a2 (2 * k + 1)) -
        a 2 * a (2 * k + 1) +
        ∑ j ∈ Finset.Icc 1 k, a2 j * a (4 * k + 2 - 4 * j) +
        ∑ j ∈ Finset.Icc 1 (2 * k), (-1 : R) ^ j * a j * a (4 * k + 2 - j) := by
  intro a2
  have hev := coeff_borcherds_p2_e2_even hrep hrep2 (m := 2 * k + 1) (by omega)
    (Or.inl (by omega))
  have h4k2 := mahler_borcherds_4k_add_2 hrep (k + 1)
  dsimp only at hev
  rw [show 2 * (2 * k + 1) + 1 = 4 * k + 3 by omega,
    show 2 * (2 * k + 1) + 4 = 4 * (k + 1) + 2 by omega,
    show (2 * k + 1) / 2 = k by omega, show 2 * (2 * k + 1) = 4 * k + 2 by omega,
    show 2 * k + 1 - 1 = 2 * k by omega,
    show (-1 : R) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num] at hev
  rw [show 2 * (k + 1) + 2 = 2 * k + 4 by omega,
    show 2 * (k + 1) + 1 = 2 * k + 3 by omega] at h4k2
  linear_combination hev + h4k2

/-! ### Printed-Recurrence Discrepancies and Concrete Counterexamples -/

/-- Discrepancy for the printed $a_{4k}$ recurrence: omitting the leading $+ a_{2k+1}$ term causes
the printed formula to disagree with $a_{4k}$ whenever $a_{2k+1} \ne 0$. -/
theorem mahler_printed_4k_ne {a : ℕ → R} (hrep : ModularForm.IsReplicable a) {k : ℕ} (hk : 1 ≤ k)
    (hne : a (2 * k + 1) ≠ 0) :
    let a2 := ModularForm.replicateCoeff a 2
    a (4 * k) ≠
      ∑ j ∈ Finset.Icc 1 (k - 1), a j * a (2 * k - j) +
        algebraMap ℚ R (1 / 2) * (a k ^ 2 - a2 k) := by
  intro a2 hbad
  have htrue := mahler_borcherds_4k hrep hk; dsimp only at htrue
  exact hne (by linear_combination hbad - htrue)

/-- Discrepancy for the printed $a_{4k+2}$ recurrence: truncating the summation upper bound at
$k - 1$ instead of $k$ omits $a_k a_{k+1}$, causing disagreement whenever $a_k a_{k+1} \ne 0$. -/
theorem mahler_printed_4k_add_2_ne {a : ℕ → R} (hrep : ModularForm.IsReplicable a) {k : ℕ}
    (hk : 1 ≤ k) (hne : a k * a (k + 1) ≠ 0) :
    a (4 * k + 2) ≠ a (2 * k + 2) + ∑ j ∈ Finset.Icc 1 (k - 1), a j * a (2 * k + 1 - j) := by
  intro hbad
  have htrue := mahler_borcherds_4k_add_2 hrep k
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    show 2 * k + 1 - k = k + 1 by omega] at htrue
  exact hne (by linear_combination hbad - htrue)

/-- Discrepancy for the printed $a_{4k+1}$ recurrence (even after inserting the missing $+$ after
$a_{2k+3}$): the printed sign $-\frac{1}{2} a_{2k}^{(2)}$ (instead of $+\frac{1}{2} a_{2k}^{(2)}$)
causes disagreement by $a_{2k}^{(2)}$ whenever $a_{2k}^{(2)} \ne 0$. -/
theorem mahler_printed_4k_add_1_ne {a : ℕ → R} (hrep : ModularForm.IsReplicable a)
    (hrep2 : ModularForm.IsReplicable (ModularForm.replicateCoeff a 2))
    (hcomp : ModularForm.replicateCoeff (ModularForm.replicateCoeff a 2) 2 =
      ModularForm.replicateCoeff a 4)
    {k : ℕ} (hk : 1 ≤ k) (hne : ModularForm.replicateCoeff a 2 (2 * k) ≠ 0) :
    let a2 := ModularForm.replicateCoeff a 2
    a (4 * k + 1) ≠
      a (2 * k + 3) + ∑ j ∈ Finset.Icc 1 k, a j * a (2 * k + 2 - j) +
        algebraMap ℚ R (1 / 2) * (a (k + 1) ^ 2 - a2 (k + 1)) +
        algebraMap ℚ R (1 / 2) * (a (2 * k) ^ 2 - a2 (2 * k)) -
        a 2 * a (2 * k) +
        ∑ j ∈ Finset.Icc 1 k, a2 j * a (4 * k - 4 * j) +
        ∑ j ∈ Finset.Icc 1 (2 * k - 1), (-1 : R) ^ j * a j * a (4 * k - j) := by
  intro a2 hbad
  have htrue := mahler_borcherds_4k_add_1 hrep hrep2 hcomp hk; dsimp only at htrue
  exact hne (by linear_combination hbad - htrue - a2 (2 * k) * two_mul_half (R := R))

/-- Discrepancy for the printed $a_{4k+3}$ recurrence (even after inserting the missing $+$ after
$a_{2k+4}$): the printed term $+\frac{1}{2}(a_{2k+1}^2 - a_{2k+1})$ (instead of
$-\frac{1}{2}(a_{2k+1}^2 - a_{2k+1}^{(2)})$) disagrees with $a_{4k+3}$ whenever
$a_{2k+1}^2 - \frac{1}{2}(a_{2k+1} + a_{2k+1}^{(2)}) \ne 0$. -/
theorem mahler_printed_4k_add_3_ne {a : ℕ → R} (hrep : ModularForm.IsReplicable a)
    (hrep2 : ModularForm.IsReplicable (ModularForm.replicateCoeff a 2)) (k : ℕ)
    (hne : a (2 * k + 1) ^ 2 -
      algebraMap ℚ R (1 / 2) * (a (2 * k + 1) + ModularForm.replicateCoeff a 2 (2 * k + 1)) ≠ 0) :
    let a2 := ModularForm.replicateCoeff a 2
    a (4 * k + 3) ≠
      a (2 * k + 4) + ∑ j ∈ Finset.Icc 1 (k + 1), a j * a (2 * k + 3 - j) +
        algebraMap ℚ R (1 / 2) * (a (2 * k + 1) ^ 2 - a (2 * k + 1)) -
        a 2 * a (2 * k + 1) +
        ∑ j ∈ Finset.Icc 1 k, a2 j * a (4 * k + 2 - 4 * j) +
        ∑ j ∈ Finset.Icc 1 (2 * k), (-1 : R) ^ j * a j * a (4 * k + 2 - j) := by
  intro a2 hbad
  have htrue := mahler_borcherds_4k_add_3 hrep hrep2 k; dsimp only at htrue
  exact hne (by linear_combination htrue - hbad - a (2 * k + 1) ^ 2 * two_mul_half (R := R))

/-- Concrete modular-fiction counterexample to the printed $a_{4k+3}$ recurrence at $k = 0$: on
the completely replicable integral unit modular fiction $f(q) = q^{-1} - q$ ($a_1 = -1$,
$a_1^{(2)} = 1$, $a_k = 0$ for $k \ne 1$), the printed formula gives $1 \ne 0 = a_3$. -/
theorem mahler_printed_4k_add_3_counterexample :
    let a : ℕ → ℚ := fun k ↦ if k = 1 then -1 else 0
    let a2 := ModularForm.replicateCoeff a 2
    ModularForm.IsCompletelyReplicable a ∧
      a 3 ≠ a 4 + ∑ j ∈ Finset.Icc 1 1, a j * a (3 - j) +
        (1 / 2 : ℚ) * (a 1 ^ 2 - a 1) - a 2 * a 1 +
        ∑ j ∈ Finset.Icc 1 0, a2 j * a (2 - 4 * j) +
        ∑ j ∈ Finset.Icc 1 0, (-1 : ℚ) ^ j * a j * a (2 - j) := by
  intro a a2
  have hfic : ModularForm.IsModularFiction a :=
    (ModularForm.isModularFiction_def a).mpr fun k hk ↦ by simp [a, hk]
  have hcomp_rep := ModularForm.isCompletelyReplicable_of_isModularFiction hfic
  have hrep := ModularForm.isReplicable_of_isModularFiction hfic
  have hrep2 := (ModularForm.isCompletelyReplicable_def a).mp hcomp_rep (by omega : 1 ≤ 2)
  refine ⟨hcomp_rep, ?_⟩
  have hne : a 1 ^ 2 - algebraMap ℚ ℚ (1 / 2) * (a 1 + a2 1) ≠ 0 := by
    simp only [a2, ModularForm.replicateCoeff_of_isModularFiction hfic (by omega : 1 ≤ 2),
      ↓reduceIte, Algebra.algebraMap_self, RingHom.id_apply]
    norm_num [a]
  simpa using mahler_printed_4k_add_3_ne hrep hrep2 0 hne

/-- Concrete counterexample to the printed $a_{4k}$ recurrence at $k = 1$: on the completely
replicable normalized modular invariant $j_0 = j - 744$ ($a_3 = 864299970 \ne 0$), omitting the
leading $+ a_{2k+1}$ term causes the printed right-hand side to disagree with $a_4$. -/
theorem mahler_printed_4k_counterexample :
    let a : ℕ → ℚ := (Int.cast : ℤ → ℚ) ∘ ModularForm.jNormalizedCoeff
    let a2 := ModularForm.replicateCoeff a 2
    ModularForm.IsCompletelyReplicable a ∧
      a 4 ≠ ∑ j ∈ Finset.Icc 1 0, a j * a (2 - j) + (1 / 2 : ℚ) * (a 1 ^ 2 - a2 1) := by
  intro a a2
  refine ⟨isCompletelyReplicable_jNormalizedCoeff, ?_⟩
  have hne : a 3 ≠ 0 := by
    simp [a, ModularForm.jNormalizedCoeff_succ, jLaurentIntCoeff_three]
  exact mahler_printed_4k_ne isReplicable_jNormalizedCoeff (k := 1) (by omega) hne

/-- Concrete counterexample to the printed $a_{4k+2}$ recurrence at $k = 1$: on the completely
replicable normalized modular invariant $j_0 = j - 744$ ($a_1 a_2 = 196884 \cdot 21493760 \ne 0$),
truncating the sum at $k - 1 = 0$ causes the printed right-hand side to disagree with $a_6$. -/
theorem mahler_printed_4k_add_2_counterexample :
    let a : ℕ → ℚ := (Int.cast : ℤ → ℚ) ∘ ModularForm.jNormalizedCoeff
    ModularForm.IsCompletelyReplicable a ∧
      a 6 ≠ a 4 + ∑ j ∈ Finset.Icc 1 0, a j * a (3 - j) := by
  intro a
  refine ⟨isCompletelyReplicable_jNormalizedCoeff, ?_⟩
  have hne : a 1 * a 2 ≠ 0 := by
    simp [a, ModularForm.jNormalizedCoeff_succ, ModularForm.jLaurentIntCoeff_one,
      jLaurentIntCoeff_two]
  exact mahler_printed_4k_add_2_ne isReplicable_jNormalizedCoeff (k := 1) (by omega) hne

/-- Concrete counterexample to the printed $a_{4k+1}$ recurrence at $k = 1$ (even after inserting
the missing $+$ after $a_{2k+3}$): on $j_0 = j - 744$ ($a^{(2)} = a$, $a_2 = 21493760 \ne 0$),
the printed sign $-\frac{1}{2} a_{2k}^{(2)}$ causes disagreement with $a_5$. -/
theorem mahler_printed_4k_add_1_counterexample :
    let a : ℕ → ℚ := (Int.cast : ℤ → ℚ) ∘ ModularForm.jNormalizedCoeff
    let a2 := ModularForm.replicateCoeff a 2
    ModularForm.IsCompletelyReplicable a ∧
      a 5 ≠ a 5 + ∑ j ∈ Finset.Icc 1 1, a j * a (4 - j) +
        (1 / 2 : ℚ) * (a 2 ^ 2 - a2 2) + (1 / 2 : ℚ) * (a 2 ^ 2 - a2 2) -
        a 2 * a 2 + ∑ j ∈ Finset.Icc 1 1, a2 j * a (4 - 4 * j) +
        ∑ j ∈ Finset.Icc 1 1, (-1 : ℚ) ^ j * a j * a (4 - j) := by
  intro a a2
  have hrep := isReplicable_jNormalizedCoeff
  have ha2 : ModularForm.replicateCoeff a 2 = a :=
    replicateCoeff_jNormalizedCoeff (k := 2) (by omega)
  have ha4 : ModularForm.replicateCoeff a 4 = a :=
    replicateCoeff_jNormalizedCoeff (k := 4) (by omega)
  have hrep2 : ModularForm.IsReplicable a2 := by simpa [a2, ha2] using hrep
  have hcomp : ModularForm.replicateCoeff a2 2 = ModularForm.replicateCoeff a 4 := by
    simp [a2, ha2, ha4]
  have hne : a2 2 ≠ 0 := by
    simp [a2, ha2, a, ModularForm.jNormalizedCoeff_succ, jLaurentIntCoeff_two]
  refine ⟨isCompletelyReplicable_jNormalizedCoeff, ?_⟩
  exact mahler_printed_4k_add_1_ne hrep hrep2 hcomp (k := 1) (by omega) hne

end AlgebraQ

end BorcherdsP2

/-! ### Replication Roots of Finite-Order Group Elements -/

section ReplicationRoots

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Replication root identity: if $f : G \to (\mathbb{N} \to R)$ intertwines the replicate
coefficient operator `ModularForm.replicateCoeff` with positive group powers
($f(g)^{(k)} = f(g^k)$ for all $k \ge 1$) and $g^k = 1$ with $k \ge 1$, then
$f(g)^{(k)} = f(1)$. -/
theorem replication_root_of_order {G : Type*} [Monoid G] (f : G → ℕ → R)
    (hpow : ∀ (g : G) (k : ℕ), 1 ≤ k → ModularForm.replicateCoeff (f g) k = f (g ^ k))
    {g : G} {k : ℕ} (hk : 1 ≤ k) (hgk : g ^ k = 1) :
    ModularForm.replicateCoeff (f g) k = f 1 := by
  rw [hpow g k hk, hgk]

/-- Every element of a finite group is a finite-order replication root of the identity element:
for any $f : G \to (\mathbb{N} \to R)$ intertwining `ModularForm.replicateCoeff` with positive
group powers, every $g \in G$ admits $k \ge 1$ such that $f(g)^{(k)} = f(1)$. -/
theorem exists_replication_root_of_finite {G : Type*} [Group G] [Finite G] (f : G → ℕ → R)
    (hpow : ∀ (g : G) (k : ℕ), 1 ≤ k → ModularForm.replicateCoeff (f g) k = f (g ^ k)) (g : G) :
    ∃ k : ℕ, 1 ≤ k ∧ ModularForm.replicateCoeff (f g) k = f 1 :=
  ⟨orderOf g, orderOf_pos g,
    replication_root_of_order f hpow (orderOf_pos g) (pow_orderOf_eq_one g)⟩

end ReplicationRoots

/-- Intended-domain joint-satisfiability witness for `exists_replication_root_of_finite` on the
nontrivial finite group $\mathbb{Z}^\times \cong C_2$: assigning the completely replicable unit
modular fictions $q^{-1} + g\,q$ ($g \in \{1, -1\} = \mathbb{Z}^\times$) intertwines
`ModularForm.replicateCoeff` with all positive group powers. -/
theorem exists_replication_root_of_finite_witness :
    let f : ℤˣ → ℕ → ℚ := fun g k ↦ if k = 1 then ((g : ℤ) : ℚ) else 0
    (∀ g, ModularForm.IsCompletelyReplicable (f g)) ∧
      (∀ (g : ℤˣ) (k : ℕ), 1 ≤ k →
        ModularForm.replicateCoeff (f g) k = f (g ^ k)) ∧
      f (-1 : ℤˣ) ≠ f 1 := by
  intro f
  have hfic : ∀ g, ModularForm.IsModularFiction (f g) := fun g ↦
    (ModularForm.isModularFiction_def _).mpr fun k hk ↦ by simp [f, hk]
  refine ⟨fun g ↦ ModularForm.isCompletelyReplicable_of_isModularFiction (hfic g), ?_, ?_⟩
  · intro g k hk
    funext i
    rw [ModularForm.replicateCoeff_of_isModularFiction (hfic g) hk]
    by_cases hi : i = 1
    · subst hi; simp [f, Units.val_pow_eq_pow_val]
    · simp [f, hi]
  · intro heq
    have h1 := congrFun heq 1
    norm_num [f] at h1

end Papers.arxiv_2106_01162
