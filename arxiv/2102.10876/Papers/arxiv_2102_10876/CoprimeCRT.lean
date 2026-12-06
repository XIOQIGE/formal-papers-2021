module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behnam Khosravi, Cheryl E. Praeger, "Normal
   edge-transitive Cayley graphs and Frattini-like subgroups", arXiv:2102.10876 (v1),
   https://arxiv.org/abs/2102.10876, DOI: https://doi.org/10.1016/j.jalgebra.2021.03.035.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Prime-Power Factorization and CRT Orbit Types for Dihedral Klein Four-Group Parameters

Modular parameter predicates, coordinate symmetries, prime-power factorization analysis, and
Chinese Remainder Theorem unit constructors underlying the unit-scaling theorem for four-valent
normal edge-transitive Cayley graphs of dihedral groups $D_{2n}$ from Behnam Khosravi and
Cheryl E. Praeger, *Normal edge-transitive Cayley graphs and Frattini-like subgroups*
(`arXiv:2102.10876v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_10876.IsKleinFourModTriple`: modular parameter predicate arising from a
  regular Klein four-group action on $\{b, ba^{i_0}, ba^{j_0}, ba^{k_0}\} \subseteq D_{2n}$,
  together with `isKleinFourModTriple_def`, `isKleinFourModTriple_iff`, and
  `instDecidableIsKleinFourModTriple`.
* `Papers.arxiv_2102_10876.klein_swap12`, `Papers.arxiv_2102_10876.klein_swap23`: coordinate
  symmetries of `IsKleinFourModTriple`.
* `Papers.arxiv_2102_10876.klein_two_factorization`: dichotomy decomposing $n$ into either
  $g_1 g_2 g_3 = n$ (Type A) or $2 g_1 g_2 g_3 = n$ with an even factor (Type B).
* `Papers.arxiv_2102_10876.klein_typeA_unit`, `Papers.arxiv_2102_10876.klein_typeB_unit`:
  Chinese Remainder Theorem unit constructors realizing prescribed componentwise residues.

## Source correspondence

* `main.tex`, Example 4.5 (``, lines 700–712),
  Remark 4.6 (``, lines 714–719), and Theorem 1.4 Case (iii)
  (``, lines 801–821).

## Formalization Notes

Supplies the Chinese Remainder Theorem structure used to resolve the intermediate
$\gcd(i, j, n) = 1$ vs. $\gcd(i, j) = 1$ step in the proof of Theorem 1.4 Case (iii)
(`main.tex`, lines 802–803; see
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2102_10876

/-- Modular parameter conditions on $(n, i_0, j_0, k_0, \ell, m)$ arising when a Klein four-group
of automorphisms $\langle \tau_\ell \varphi^{i_0}, \tau_m \varphi^{j_0} \rangle$ acts regularly on
four distinct non-central involutions $\{b, ba^{i_0}, ba^{j_0}, ba^{k_0}\}$ generating $D_{2n}$
with each exponent sharing a nontrivial common factor with $n$. -/
def IsKleinFourModTriple (n i₀ j₀ k₀ ℓ m : ℕ) : Prop :=
  5 ≤ n ∧
    (1 < i₀ ∧ i₀ < n ∧ 1 < j₀ ∧ j₀ < n ∧ 1 < k₀ ∧ k₀ < n) ∧
    (i₀ ≠ j₀ ∧ i₀ ≠ k₀ ∧ j₀ ≠ k₀) ∧
    (1 < Nat.gcd i₀ n ∧ 1 < Nat.gcd j₀ n ∧ 1 < Nat.gcd k₀ n) ∧
    Nat.gcd (Nat.gcd i₀ j₀) n = 1 ∧
    ((ℓ * ℓ) % n = 1 ∧ (m * m) % n = 1) ∧
    (ℓ % n ≠ 1 ∧ m % n ≠ 1 ∧ (ℓ * m) % n ≠ 1) ∧
    (k₀ % n = (j₀ * ℓ + i₀) % n ∧ k₀ % n = (i₀ * m + j₀) % n) ∧
    ((i₀ * (ℓ + 1)) % n = 0 ∧ (j₀ * (m + 1)) % n = 0)

/-- Explicit unfolding of `IsKleinFourModTriple`. -/
theorem isKleinFourModTriple_def (n i₀ j₀ k₀ ℓ m : ℕ) :
    IsKleinFourModTriple n i₀ j₀ k₀ ℓ m =
      (5 ≤ n ∧
        (1 < i₀ ∧ i₀ < n ∧ 1 < j₀ ∧ j₀ < n ∧ 1 < k₀ ∧ k₀ < n) ∧
        (i₀ ≠ j₀ ∧ i₀ ≠ k₀ ∧ j₀ ≠ k₀) ∧
        (1 < Nat.gcd i₀ n ∧ 1 < Nat.gcd j₀ n ∧ 1 < Nat.gcd k₀ n) ∧
        Nat.gcd (Nat.gcd i₀ j₀) n = 1 ∧
        ((ℓ * ℓ) % n = 1 ∧ (m * m) % n = 1) ∧
        (ℓ % n ≠ 1 ∧ m % n ≠ 1 ∧ (ℓ * m) % n ≠ 1) ∧
        (k₀ % n = (j₀ * ℓ + i₀) % n ∧ k₀ % n = (i₀ * m + j₀) % n) ∧
        ((i₀ * (ℓ + 1)) % n = 0 ∧ (j₀ * (m + 1)) % n = 0)) := by
  rfl

/-- Logical characterization of `IsKleinFourModTriple`. -/
@[simp, grind =]
theorem isKleinFourModTriple_iff (n i₀ j₀ k₀ ℓ m : ℕ) :
    IsKleinFourModTriple n i₀ j₀ k₀ ℓ m ↔
      5 ≤ n ∧
        (1 < i₀ ∧ i₀ < n ∧ 1 < j₀ ∧ j₀ < n ∧ 1 < k₀ ∧ k₀ < n) ∧
        (i₀ ≠ j₀ ∧ i₀ ≠ k₀ ∧ j₀ ≠ k₀) ∧
        (1 < Nat.gcd i₀ n ∧ 1 < Nat.gcd j₀ n ∧ 1 < Nat.gcd k₀ n) ∧
        Nat.gcd (Nat.gcd i₀ j₀) n = 1 ∧
        ((ℓ * ℓ) % n = 1 ∧ (m * m) % n = 1) ∧
        (ℓ % n ≠ 1 ∧ m % n ≠ 1 ∧ (ℓ * m) % n ≠ 1) ∧
        (k₀ % n = (j₀ * ℓ + i₀) % n ∧ k₀ % n = (i₀ * m + j₀) % n) ∧
        ((i₀ * (ℓ + 1)) % n = 0 ∧ (j₀ * (m + 1)) % n = 0) := by
  rfl

/-- Decidability of `IsKleinFourModTriple` via its finite arithmetic conjunction. -/
instance instDecidableIsKleinFourModTriple (n i₀ j₀ k₀ ℓ m : ℕ) :
    Decidable (IsKleinFourModTriple n i₀ j₀ k₀ ℓ m) :=
  decidable_of_iff _ (isKleinFourModTriple_iff n i₀ j₀ k₀ ℓ m).symm

/-! ### Section 1: Unit Scaling Preservation and Coordinate Symmetries -/

private theorem gcd_scale_mod {n x u : ℕ} (hu : Nat.Coprime u n) :
    Nat.gcd ((x * u) % n) n = Nat.gcd x n := by
  rw [← Nat.gcd_rec n (x * u), hu.gcd_mul_right_cancel_right x, Nat.gcd_comm]

private theorem one_lt_scale_mod {n x u : ℕ} (hx_gt1 : 1 < x) (hx_lt : x < n)
    (hg : 1 < Nat.gcd x n) (hu : Nat.Coprime u n) : 1 < (x * u) % n := by
  have hgn : 1 < Nat.gcd ((x * u) % n) n := by rwa [gcd_scale_mod hu]
  have hne0 : (x * u) % n ≠ 0 := fun h0 =>
    absurd (Nat.le_of_dvd (by omega) (hu.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0)))
      (by omega)
  have hne1 : (x * u) % n ≠ 1 := fun h1 => by rw [h1, Nat.gcd_one_left] at hgn; omega
  omega

/-- Scaling `(i₀, j₀, k₀)` modulo `n` by a unit `u` coprime to `n` preserves all bounds, nontrivial
common divisors with `n`, and linear involution and annihilation congruences of
`IsKleinFourModTriple`. -/
theorem scale_preserves_congruences {n i₀ j₀ k₀ ℓ m u : ℕ}
    (h : IsKleinFourModTriple n i₀ j₀ k₀ ℓ m) (hu : Nat.Coprime u n) :
    let i := (i₀ * u) % n; let j := (j₀ * u) % n; let k := (k₀ * u) % n
    (1 < i ∧ i < n ∧ 1 < j ∧ j < n ∧ 1 < k ∧ k < n) ∧
      (1 < Nat.gcd i n ∧ 1 < Nat.gcd j n ∧ 1 < Nat.gcd k n) ∧
      (k % n = (j * ℓ + i) % n ∧ k % n = (i * m + j) % n ∧
        (i * (ℓ + 1)) % n = 0 ∧ (j * (m + 1)) % n = 0) := by
  rcases h with ⟨hn, ⟨hi1, hin, hj1, hjn, hk1_lt, hkn⟩, _, ⟨hgi, hgj, hgk⟩, _, _, _, ⟨hk1, hk2⟩,
    ⟨hi0, hj0⟩⟩
  dsimp only
  have hbds : 1 < (i₀ * u) % n ∧ (i₀ * u) % n < n ∧ 1 < (j₀ * u) % n ∧ (j₀ * u) % n < n ∧
      1 < (k₀ * u) % n ∧ (k₀ * u) % n < n :=
    ⟨one_lt_scale_mod hi1 hin hgi hu, Nat.mod_lt _ (by omega),
      one_lt_scale_mod hj1 hjn hgj hu, Nat.mod_lt _ (by omega),
      one_lt_scale_mod hk1_lt hkn hgk hu, Nat.mod_lt _ (by omega)⟩
  have hgcds : 1 < Nat.gcd ((i₀ * u) % n) n ∧ 1 < Nat.gcd ((j₀ * u) % n) n ∧
      1 < Nat.gcd ((k₀ * u) % n) n := by
    rw [gcd_scale_mod hu, gcd_scale_mod hu, gcd_scale_mod hu]
    exact ⟨hgi, hgj, hgk⟩
  have hi : (i₀ * u) % n ≡ i₀ * u [MOD n] := Nat.mod_modEq _ _
  have hj : (j₀ * u) % n ≡ j₀ * u [MOD n] := Nat.mod_modEq _ _
  have hk : (k₀ * u) % n ≡ k₀ * u [MOD n] := Nat.mod_modEq _ _
  have hi0m : i₀ * (ℓ + 1) ≡ 0 [MOD n] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hi0)
  have hj0m : j₀ * (m + 1) ≡ 0 [MOD n] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hj0)
  refine ⟨hbds, hgcds, ?_, ?_, ?_, ?_⟩
  · exact hk.trans ((Nat.ModEq.mul_right u hk1).trans (by
      rw [add_mul, mul_right_comm j₀ ℓ u]; exact (hj.mul_right ℓ).symm.add hi.symm))
  · exact hk.trans ((Nat.ModEq.mul_right u hk2).trans (by
      rw [add_mul, mul_right_comm i₀ m u]; exact (hi.mul_right m).symm.add hj.symm))
  · have h1 : (i₀ * u) % n * (ℓ + 1) ≡ i₀ * (ℓ + 1) * u [MOD n] := by
      simpa [mul_right_comm i₀ u (ℓ + 1)] using hi.mul_right (ℓ + 1)
    simpa [Nat.ModEq, Nat.zero_mod] using h1.trans (hi0m.mul_right u)
  · have h1 : (j₀ * u) % n * (m + 1) ≡ j₀ * (m + 1) * u [MOD n] := by
      simpa [mul_right_comm j₀ u (m + 1)] using hj.mul_right (m + 1)
    simpa [Nat.ModEq, Nat.zero_mod] using h1.trans (hj0m.mul_right u)

/-- Swapping the first two coordinates `(i₀, j₀)` and `(ℓ, m)` preserves `IsKleinFourModTriple`. -/
theorem klein_swap12 {n i₀ j₀ k₀ ℓ m : ℕ}
    (h : IsKleinFourModTriple n i₀ j₀ k₀ ℓ m) :
    IsKleinFourModTriple n j₀ i₀ k₀ m ℓ := by
  rcases h with ⟨hn, hb, hne, hg, hgcd, hsq, ⟨hℓ1, hm1, hℓm1⟩, hk, hann⟩
  exact ⟨hn, by omega, ⟨hne.1.symm, hne.2.2, hne.2.1⟩, ⟨hg.2.1, hg.1, hg.2.2⟩,
    by rwa [Nat.gcd_comm j₀ i₀], ⟨hsq.2, hsq.1⟩,
    ⟨hm1, hℓ1, by rwa [mul_comm]⟩, ⟨hk.2, hk.1⟩, ⟨hann.2, hann.1⟩⟩

private theorem klein_gcd_first_third {n i₀ j₀ k₀ ℓ m : ℕ}
    (h : IsKleinFourModTriple n i₀ j₀ k₀ ℓ m) :
    Nat.Coprime (Nat.gcd i₀ n) (Nat.gcd k₀ n) := by
  rcases h with ⟨hn, _, _, _, hgcd12, ⟨hℓ2, _⟩, _, ⟨hk1, _⟩, _⟩
  refine Nat.coprime_of_dvd fun p hp hp1 hp3 => ?_
  have hpi : p ∣ i₀ := hp1.trans (Nat.gcd_dvd_left _ _)
  have hpn : p ∣ n := hp1.trans (Nat.gcd_dvd_right _ _)
  have hpk : p ∣ k₀ := hp3.trans (Nat.gcd_dvd_left _ _)
  have hmodp : k₀ % p = (j₀ * ℓ + i₀) % p := Nat.ModEq.of_dvd hpn hk1
  rw [Nat.mod_eq_zero_of_dvd hpk, Nat.add_mod, Nat.mod_eq_zero_of_dvd hpi, add_zero,
    Nat.mod_mod] at hmodp
  have hp_not_ℓ : ¬ p ∣ ℓ := fun hpℓ => by
    have hm : ℓ * ℓ ≡ 1 [MOD n] := hℓ2.trans (Nat.mod_eq_of_lt (by omega : 1 < n)).symm
    have h1 : (ℓ * ℓ) % p = 1 % p := hm.of_dvd hpn
    rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hpℓ ℓ), Nat.mod_eq_of_lt hp.one_lt] at h1
    omega
  have hpj : p ∣ j₀ :=
    (hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hmodp.symm)).resolve_right hp_not_ℓ
  have hp12 : p ∣ Nat.gcd (Nat.gcd i₀ j₀) n := Nat.dvd_gcd (Nat.dvd_gcd hpi hpj) hpn
  rw [hgcd12] at hp12; exact hp.not_dvd_one hp12

/-- For any `IsKleinFourModTriple`, the three greatest common divisors `gcd(i₀, n)`, `gcd(j₀, n)`,
and `gcd(k₀, n)` are pairwise coprime. -/
theorem klein_gcd_pairwise {n i₀ j₀ k₀ ℓ m : ℕ}
    (h : IsKleinFourModTriple n i₀ j₀ k₀ ℓ m) :
    Nat.Coprime (Nat.gcd i₀ n) (Nat.gcd j₀ n) ∧
      Nat.Coprime (Nat.gcd i₀ n) (Nat.gcd k₀ n) ∧
      Nat.Coprime (Nat.gcd j₀ n) (Nat.gcd k₀ n) := by
  have hc12 : Nat.Coprime (Nat.gcd i₀ n) (Nat.gcd j₀ n) := by
    unfold Nat.Coprime
    rw [Nat.gcd_assoc, Nat.gcd_comm n, Nat.gcd_assoc, Nat.gcd_self, ← Nat.gcd_assoc]
    exact h.2.2.2.2.1
  exact ⟨hc12, klein_gcd_first_third h, klein_gcd_first_third (klein_swap12 h)⟩

/-- Swapping the second and third coordinates `(j₀, k₀)` while replacing `m` with `(ℓ * m) % n`
preserves `IsKleinFourModTriple`. -/
theorem klein_swap23 {n i₀ j₀ k₀ ℓ m : ℕ}
    (h : IsKleinFourModTriple n i₀ j₀ k₀ ℓ m) :
    IsKleinFourModTriple n i₀ k₀ j₀ ℓ ((ℓ * m) % n) := by
  have hcop := klein_gcd_pairwise h
  rcases h with ⟨hn, hb, hne, hg, _, ⟨hℓ2, hm2⟩, ⟨hℓ1, hm1, hℓm1⟩, ⟨hk1, hk2⟩, ⟨hi0, hj0⟩⟩
  have h1n : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have hd_ℓ2 : (n : ℤ) ∣ (ℓ : ℤ) * ℓ - 1 :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (h1n.trans hℓ2.symm))
  have hd_m2 : (n : ℤ) ∣ (m : ℤ) * m - 1 :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (h1n.trans hm2.symm))
  have hd_k1 : (n : ℤ) ∣ (j₀ : ℤ) * ℓ + i₀ - k₀ :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hk1)
  have hd_k2 : (n : ℤ) ∣ (i₀ : ℤ) * m + j₀ - k₀ :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hk2)
  have hd_i0 : (n : ℤ) ∣ (i₀ : ℤ) * (ℓ + 1) := by
    simpa using Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero hi0)
  have hd_j0 : (n : ℤ) ∣ (j₀ : ℤ) * (m + 1) := by
    simpa using Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero hj0)
  have hmod_of_dvd : ∀ a b : ℕ, (n : ℤ) ∣ (b : ℤ) - (a : ℤ) → a % n = b % n := fun a b hd =>
    Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd)
  set m' := (ℓ * m) % n
  have hd_m' : (n : ℤ) ∣ (ℓ : ℤ) * m - m' := by
    have := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (Nat.mod_modEq (ℓ * m) n))
    convert this using 1; push_cast; rfl
  refine ⟨hn, by omega, ⟨hne.2.1, hne.1, hne.2.2.symm⟩, ⟨hg.1, hg.2.2, hg.2.1⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · calc Nat.gcd (Nat.gcd i₀ k₀) n = Nat.gcd i₀ (Nat.gcd k₀ n) := Nat.gcd_assoc _ _ _
      _ = Nat.gcd i₀ (Nat.gcd n (Nat.gcd k₀ n)) := by
          rw [Nat.gcd_comm n, Nat.gcd_assoc, Nat.gcd_self]
      _ = Nat.gcd (Nat.gcd i₀ n) (Nat.gcd k₀ n) := (Nat.gcd_assoc _ _ _).symm
      _ = 1 := hcop.2.1
  · refine ⟨hℓ2, h1n ▸ hmod_of_dvd (m' * m') 1 ?_⟩
    rcases hd_ℓ2 with ⟨q1, hq1⟩; rcases hd_m2 with ⟨q2, hq2⟩; rcases hd_m' with ⟨q3, hq3⟩
    exact ⟨((ℓ : ℤ) * m + m') * q3 - (m : ℤ) * m * q1 - q2, by
      push_cast; linear_combination ((ℓ : ℤ) * m + m') * hq3 - (m : ℤ) * m * hq1 - hq2⟩
  · refine ⟨hℓ1, by simpa [m', Nat.mod_mod] using hℓm1, ?_⟩
    have heq : (ℓ * m') % n = m % n := hmod_of_dvd (ℓ * m') m (by
      rcases hd_ℓ2 with ⟨q1, hq1⟩; rcases hd_m' with ⟨q3, hq3⟩
      exact ⟨(ℓ : ℤ) * q3 - (m : ℤ) * q1, by
        push_cast; linear_combination (ℓ : ℤ) * hq3 - (m : ℤ) * hq1⟩)
    rwa [heq]
  · refine ⟨hmod_of_dvd j₀ (k₀ * ℓ + i₀) ?_, hmod_of_dvd j₀ (i₀ * m' + k₀) ?_⟩
    · rcases hd_k1 with ⟨q1, hq1⟩; rcases hd_ℓ2 with ⟨q2, hq2⟩; rcases hd_i0 with ⟨q3, hq3⟩
      exact ⟨-(ℓ : ℤ) * q1 + (j₀ : ℤ) * q2 + q3, by
        push_cast; linear_combination -(ℓ : ℤ) * hq1 + (j₀ : ℤ) * hq2 + hq3⟩
    · rcases hd_k2 with ⟨q1, hq1⟩; rcases hd_i0 with ⟨q2, hq2⟩; rcases hd_m' with ⟨q3, hq3⟩
      exact ⟨-q1 + (m : ℤ) * q2 - (i₀ : ℤ) * q3, by
        push_cast; linear_combination -hq1 + (m : ℤ) * hq2 - (i₀ : ℤ) * hq3⟩
  · refine ⟨hi0, ?_⟩
    simpa [Nat.zero_mod] using hmod_of_dvd (k₀ * (m' + 1)) 0 (by
      rcases hd_k1 with ⟨q1, hq1⟩; rcases hd_k2 with ⟨q2, hq2⟩
      rcases hd_m2 with ⟨q3, hq3⟩; rcases hd_i0 with ⟨q4, hq4⟩
      rcases hd_j0 with ⟨q5, hq5⟩; rcases hd_m' with ⟨q6, hq6⟩
      exact ⟨q1 + (ℓ : ℤ) * m * q2 + (i₀ : ℤ) * q3 - (m : ℤ) * m * q4 -
        (ℓ : ℤ) * q5 + (k₀ : ℤ) * q6, by
        push_cast
        linear_combination hq1 + (ℓ : ℤ) * m * hq2 + (i₀ : ℤ) * hq3 -
          (m : ℤ) * m * hq4 - (ℓ : ℤ) * hq5 + (k₀ : ℤ) * hq6⟩)

/-! ### Section 2: Prime-Power Factorization and Canonical CRT Orbit Types -/

private theorem pos_of_sq_mod_one {n x : ℕ} (hx : (x * x) % n = 1) : 1 ≤ x :=
  Nat.pos_of_ne_zero fun h0 => by simp [h0] at hx

private theorem odd_of_sq_mod_one {n x : ℕ} (hn : 1 < n) (h2 : 2 ∣ n) (hx : (x * x) % n = 1) :
    x % 2 = 1 := by
  have hm : (x * x) % 2 = 1 % 2 := Nat.ModEq.of_dvd h2 (hx.trans (Nat.mod_eq_of_lt hn).symm)
  rw [Nat.mul_mod] at hm
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
  · rw [h0] at hm; norm_num at hm
  · exact h1

private theorem dvd_prod_mod_sub_one {d ℓ m n : ℕ} (hd : d ∣ n) (hℓ : d ∣ ℓ + 1)
    (hm : d ∣ m + 1) (h1 : 1 ≤ (ℓ * m) % n) : d ∣ (ℓ * m) % n - 1 := by
  have hd_int : (d : ℤ) ∣ (ℓ : ℤ) * m - 1 := by
    have hA : (d : ℤ) ∣ (ℓ : ℤ) + 1 := by exact_mod_cast hℓ
    have hB : (d : ℤ) ∣ (m : ℤ) + 1 := by exact_mod_cast hm
    rw [show (ℓ : ℤ) * m - 1 = ((ℓ : ℤ) + 1) * m - ((m : ℤ) + 1) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left hA m) hB
  have hd_mod : (d : ℤ) ∣ (ℓ : ℤ) * m - ((ℓ * m) % n : ℕ) := by
    have := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (Nat.mod_modEq (ℓ * m) n))
    exact (Int.ofNat_dvd.mpr hd).trans (by convert this using 1; push_cast; rfl)
  exact Int.ofNat_dvd.mp (by simpa [Int.ofNat_sub h1] using dvd_sub hd_int hd_mod)

private theorem odd_prime_pow_sq_eq_one {p e x : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (he : 1 ≤ e)
    (hx : (x * x) % (p ^ e) = 1) : p ^ e ∣ x - 1 ∨ p ^ e ∣ x + 1 := by
  have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
  have hx_ge1 : 1 ≤ x := pos_of_sq_mod_one hx
  have hdvd_prod : p ^ e ∣ (x - 1) * (x + 1) := by
    have hprod : (x - 1) * (x + 1) + 1 = x * x := by zify [hx_ge1]; ring
    have hm : (x - 1) * (x + 1) + 1 ≡ 0 + 1 [MOD p ^ e] := by
      rw [Nat.ModEq, hprod, hx, zero_add, Nat.mod_eq_of_lt hpe_gt1]
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 hm)
  by_cases hp1 : p ∣ x - 1
  · left
    have hp_not2 : ¬ p ∣ x + 1 := fun hp2 => by
      have hd2 : p ∣ 2 := (show x + 1 - (x - 1) = 2 by omega) ▸ Nat.dvd_sub hp2 hp1
      rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with rfl | rfl
      · exact hp.ne_one rfl
      · exact hodd rfl
    exact (((hp.coprime_iff_not_dvd).mpr hp_not2).pow_left e).dvd_of_dvd_mul_right hdvd_prod
  · right
    exact (((hp.coprime_iff_not_dvd).mpr hp1).pow_left e).dvd_of_dvd_mul_left hdvd_prod

private theorem klein_odd_prime_factorization {n i₀ j₀ k₀ ℓ m p : ℕ}
    (h : IsKleinFourModTriple n i₀ j₀ k₀ ℓ m) (hp : p.Prime) (hodd : p ≠ 2) :
    (Nat.gcd i₀ n * Nat.gcd j₀ n * Nat.gcd k₀ n).factorization p = n.factorization p ∧
      (p ∣ Nat.gcd k₀ n → p ^ (n.factorization p) ∣ ℓ + 1) := by
  have h23 := klein_swap23 h; have hcop := klein_gcd_pairwise h
  rcases h with ⟨hn, _, _, ⟨hg1, hg2, hg3⟩, _, ⟨hℓ2, hm2⟩, _, _, ⟨hi0, hj0⟩⟩
  set g₁ := Nat.gcd i₀ n; set g₂ := Nat.gcd j₀ n; set g₃ := Nat.gcd k₀ n
  set e := n.factorization p
  have hn0 : n ≠ 0 := by omega
  have hg123_ne0 : g₁ * g₂ * g₃ ≠ 0 := by positivity
  have hdvd_n : g₁ * g₂ * g₃ ∣ n :=
    (hcop.2.1.mul_left hcop.2.2).mul_dvd_of_dvd_of_dvd
      (hcop.1.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
      (Nat.gcd_dvd_right _ _)
  have hle : (g₁ * g₂ * g₃).factorization p ≤ e :=
    (Nat.factorization_le_iff_dvd hg123_ne0 hn0).mpr hdvd_n p
  rcases eq_or_ne e 0 with he0 | he_pos
  · refine ⟨by omega, fun hpk => ?_⟩
    have := (hp.dvd_iff_one_le_factorization hn0).mp (hpk.trans (Nat.gcd_dvd_right _ _))
    omega
  have he1 : 1 ≤ e := Nat.pos_of_ne_zero he_pos
  have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
  have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
  have hℓ_pe : (ℓ * ℓ) % (p ^ e) = 1 := by
    have hm := Nat.ModEq.of_dvd hpe_dvd (hℓ2.trans (Nat.mod_eq_of_lt (by omega : 1 < n)).symm)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hpe_gt1] at hm
  have hm_pe : (m * m) % (p ^ e) = 1 := by
    have hm := Nat.ModEq.of_dvd hpe_dvd (hm2.trans (Nat.mod_eq_of_lt (by omega : 1 < n)).symm)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hpe_gt1] at hm
  have hcop2 : Nat.Coprime (p ^ e) 2 := by
    refine ((hp.coprime_iff_not_dvd).mpr fun hp2 => ?_).pow_left e
    rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with rfl | rfl
    · exact hp.ne_one rfl
    · exact hodd rfl
  have hdvd_of_ann : ∀ x r : ℕ, 1 ≤ r → p ^ e ∣ r - 1 → (x * (r + 1)) % n = 0 → p ^ e ∣ x := by
    intro x r hr1 hr_m1 hx_ann
    have h1 : p ^ e ∣ x * (r + 1) := hpe_dvd.trans (Nat.dvd_of_mod_eq_zero hx_ann)
    rw [show x * (r + 1) = x * (r - 1) + x * 2 by zify [hr1]; ring] at h1
    exact hcop2.dvd_of_dvd_mul_right ((Nat.dvd_add_right (dvd_mul_of_dvd_right hr_m1 x)).mp h1)
  rcases odd_prime_pow_sq_eq_one hp hodd he1 hℓ_pe with hℓ_minus | hℓ_plus
  · have hpe_g1 : p ^ e ∣ g₁ :=
      Nat.dvd_gcd (hdvd_of_ann i₀ ℓ (pos_of_sq_mod_one hℓ2) hℓ_minus hi0) hpe_dvd
    have hge := (hp.pow_dvd_iff_le_factorization hg123_ne0).mp
      (hpe_g1.trans (dvd_mul_of_dvd_left (dvd_mul_right g₁ g₂) g₃))
    refine ⟨by omega, fun hpk => ?_⟩
    have hp13 : p ∣ Nat.gcd g₁ g₃ := Nat.dvd_gcd ((dvd_pow_self p he_pos).trans hpe_g1) hpk
    rw [hcop.2.1] at hp13; exact absurd hp13 hp.not_dvd_one
  · rcases odd_prime_pow_sq_eq_one hp hodd he1 hm_pe with hm_minus | hm_plus
    · have hpe_g2 : p ^ e ∣ g₂ :=
        Nat.dvd_gcd (hdvd_of_ann j₀ m (pos_of_sq_mod_one hm2) hm_minus hj0) hpe_dvd
      have hge := (hp.pow_dvd_iff_le_factorization hg123_ne0).mp
        (hpe_g2.trans (dvd_mul_of_dvd_left (dvd_mul_left g₂ g₁) g₃))
      exact ⟨by omega, fun _ => hℓ_plus⟩
    · have hm'_ge1 : 1 ≤ (ℓ * m) % n := pos_of_sq_mod_one h23.2.2.2.2.2.1.2
      have hm'_m1 := dvd_prod_mod_sub_one hpe_dvd hℓ_plus hm_plus hm'_ge1
      have hpe_g3 : p ^ e ∣ g₃ :=
        Nat.dvd_gcd (hdvd_of_ann k₀ ((ℓ * m) % n) hm'_ge1 hm'_m1 h23.2.2.2.2.2.2.2.2.2) hpe_dvd
      have hge := (hp.pow_dvd_iff_le_factorization hg123_ne0).mp
        (hpe_g3.trans (dvd_mul_left g₃ (g₁ * g₂)))
      exact ⟨by omega, fun _ => hℓ_plus⟩

private theorem two_pow_sub_one_dvd_of_ann {a x r : ℕ} (ha : 2 ≤ a) (hr1 : 1 ≤ r)
    (hrm : 2 ^ a ∣ r - 1) (hx : 2 ^ a ∣ x * (r + 1)) : 2 ^ (a - 1) ∣ x := by
  rcases hrm with ⟨q, hq⟩
  have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
    conv_lhs => rw [show a = 1 + (a - 1) by omega, pow_add, pow_one]
  have hrp : r + 1 = 2 * (2 ^ (a - 1) * q + 1) := by
    calc r + 1 = (r - 1) + 2 := by omega
      _ = 2 * 2 ^ (a - 1) * q + 2 := by rw [hq, hpow]
      _ = 2 * (2 ^ (a - 1) * q + 1) := by ring
  have hcop : Nat.Coprime (2 ^ (a - 1)) (2 ^ (a - 1) * q + 1) := by
    refine ((Nat.prime_two.coprime_iff_not_dvd).mpr fun hd => ?_).pow_left _
    have hd1 : 2 ∣ 1 :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) q)).mp hd
    omega
  rw [hpow, hrp, show x * (2 * (2 ^ (a - 1) * q + 1)) = 2 * (x * (2 ^ (a - 1) * q + 1)) by ring]
    at hx
  exact hcop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hx)

private theorem klein_two_pow_involution {n i₀ j₀ k₀ ℓ m : ℕ}
    (h : IsKleinFourModTriple n i₀ j₀ k₀ ℓ m) (ha : 2 ≤ n.factorization 2) :
    2 ^ (n.factorization 2) ∣ ℓ - 1 ∨ 2 ^ (n.factorization 2) ∣ ℓ + 1 := by
  rcases h with ⟨hn, _, _, _, hgcd12, ⟨hℓ2, hm2⟩, _, ⟨hk1, hk2⟩, ⟨hi0, _⟩⟩
  set a := n.factorization 2
  have h2a_dvd : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
  have h2a_gt1 : 1 < 2 ^ a := one_lt_pow₀ (by decide) (by omega)
  have h4_dvd : 4 ∣ n := (pow_dvd_pow 2 ha).trans h2a_dvd
  have h2_dvd : 2 ∣ n := (by decide : 2 ∣ 4).trans h4_dvd
  have hℓ_2a : (ℓ * ℓ) % (2 ^ a) = 1 := by
    have hm := Nat.ModEq.of_dvd h2a_dvd (hℓ2.trans (Nat.mod_eq_of_lt (by omega : 1 < n)).symm)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt h2a_gt1] at hm
  have hℓ_odd : ℓ % 2 = 1 := odd_of_sq_mod_one (by omega) h2_dvd hℓ2
  have hm_odd : m % 2 = 1 := odd_of_sq_mod_one (by omega) h2_dvd hm2
  have hℓ_ge1 : 1 ≤ ℓ := pos_of_sq_mod_one hℓ2
  have hm_ge1 : 1 ≤ m := pos_of_sq_mod_one hm2
  have hdvd_prod : 2 ^ a ∣ (ℓ - 1) * (ℓ + 1) := by
    have hprod : (ℓ - 1) * (ℓ + 1) + 1 = ℓ * ℓ := by zify [hℓ_ge1]; ring
    have hm : (ℓ - 1) * (ℓ + 1) + 1 ≡ 0 + 1 [MOD 2 ^ a] := by
      rw [Nat.ModEq, hprod, hℓ_2a, zero_add, Nat.mod_eq_of_lt h2a_gt1]
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 hm)
  set u := (ℓ - 1) / 2; set v := (ℓ + 1) / 2
  have hu : ℓ - 1 = 2 * u := by omega
  have hv : ℓ + 1 = 2 * v := by omega
  have hdvd_uv : 2 ^ (a - 2) ∣ u * v := by
    have h1 : 2 ^ a = 4 * 2 ^ (a - 2) := by
      conv_lhs => rw [show a = 2 + (a - 2) by omega, pow_add]; norm_num
    rw [h1, hu, hv, show (2 * u) * (2 * v) = 4 * (u * v) by ring] at hdvd_prod
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp hdvd_prod
  have haltern : 2 ^ (a - 1) ∣ ℓ - 1 ∨ 2 ^ (a - 1) ∣ ℓ + 1 := by
    have hpow : 2 ^ (a - 1) = 2 * 2 ^ (a - 2) := by
      conv_lhs => rw [show a - 1 = 1 + (a - 2) by omega, pow_add, pow_one]
    rcases eq_or_ne (a - 2) 0 with ha0 | _
    · left; rw [hpow, ha0, pow_zero, mul_one, hu]; exact dvd_mul_right 2 u
    · by_cases h2u : 2 ∣ u
      · left
        have h2v : ¬ 2 ∣ v := by omega
        have hud := (((Nat.prime_two.coprime_iff_not_dvd).mpr h2v).pow_left _).dvd_of_dvd_mul_right
          hdvd_uv
        rw [hu, hpow]; exact Nat.mul_dvd_mul_left 2 hud
      · right
        have hvd := (((Nat.prime_two.coprime_iff_not_dvd).mpr h2u).pow_left _).dvd_of_dvd_mul_left
          hdvd_uv
        rw [hv, hpow]; exact Nat.mul_dvd_mul_left 2 hvd
  have hdiff_2a : ((2 ^ a : ℕ) : ℤ) ∣ (j₀ : ℤ) * ((ℓ : ℤ) - 1) - (i₀ : ℤ) * ((m : ℤ) - 1) := by
    have heq_2a : (i₀ * m + j₀) % (2 ^ a) = (j₀ * ℓ + i₀) % (2 ^ a) :=
      Nat.ModEq.of_dvd h2a_dvd (hk2.symm.trans hk1)
    have hsub : ((2 ^ a : ℕ) : ℤ) ∣ ((j₀ * ℓ + i₀ : ℕ) : ℤ) - ((i₀ * m + j₀ : ℕ) : ℤ) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr heq_2a)
    convert hsub using 1; push_cast; ring
  have h_not_both_even : ¬ (2 ∣ i₀ ∧ 2 ∣ j₀) := fun ⟨h2i, h2j⟩ => by
    have hd : 2 ∣ Nat.gcd (Nat.gcd i₀ j₀) n := Nat.dvd_gcd (Nat.dvd_gcd h2i h2j) h2_dvd
    rw [hgcd12] at hd; omega
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hnot_m, hnot_p⟩
  have ha3 : 3 ≤ a := by
    by_contra ha_lt3
    have ha_eq2 : a = 2 := by omega
    rw [ha_eq2] at haltern hnot_m hnot_p; norm_num at haltern hnot_m hnot_p
    rcases haltern with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact hnot_m ⟨t, by omega⟩
    · exact hnot_p ⟨t + 1, by omega⟩
    · exact hnot_p ⟨t, by omega⟩
    · exact hnot_m ⟨t, by omega⟩
  have hi_ann_2a : 2 ^ a ∣ i₀ * (ℓ + 1) := h2a_dvd.trans (Nat.dvd_of_mod_eq_zero hi0)
  have hpow_a : 2 ^ a = 2 ^ (a - 1) * 2 := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_add, pow_one]
  rcases haltern with ⟨s, hs⟩ | ⟨t, ht⟩
  · have hs_odd : ¬ 2 ∣ s := fun ⟨r, hr⟩ => hnot_m ⟨r, by rw [hs, hr, hpow_a]; ring⟩
    have h2a1_i : 2 ^ (a - 1) ∣ i₀ := by
      have hpow2 : 2 ^ (a - 1) = 2 * 2 ^ (a - 2) := by
        conv_lhs => rw [show a - 1 = 1 + (a - 2) by omega, pow_add, pow_one]
      have hℓp : ℓ + 1 = 2 * (2 ^ (a - 2) * s + 1) := by
        calc ℓ + 1 = (ℓ - 1) + 2 := by omega
          _ = 2 * 2 ^ (a - 2) * s + 2 := by rw [hs, hpow2]
          _ = 2 * (2 ^ (a - 2) * s + 1) := by ring
      have hc : Nat.Coprime (2 ^ (a - 1)) (2 ^ (a - 2) * s + 1) := by
        refine ((Nat.prime_two.coprime_iff_not_dvd).mpr fun hd => ?_).pow_left _
        have hd1 : 2 ∣ 1 :=
          (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) s)).mp hd
        omega
      rw [hpow_a, mul_comm (2 ^ (a - 1)) 2, hℓp,
        show i₀ * (2 * (2 ^ (a - 2) * s + 1)) = 2 * (i₀ * (2 ^ (a - 2) * s + 1)) by ring]
        at hi_ann_2a
      exact hc.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hi_ann_2a)
    have h2_not_j : ¬ 2 ∣ j₀ := fun hj =>
      h_not_both_even ⟨(dvd_pow_self 2 (by omega)).trans h2a1_i, hj⟩
    have hrhs_dvd : ((2 ^ a : ℕ) : ℤ) ∣ (i₀ : ℤ) * ((m : ℤ) - 1) := by
      rcases h2a1_i with ⟨q, rfl⟩; rcases (show 2 ∣ m - 1 by omega) with ⟨r, hr⟩
      refine ⟨(q : ℤ) * r, ?_⟩
      have hmz : (m : ℤ) - 1 = 2 * r := by omega
      rw [hpow_a, hmz]; push_cast; ring
    have hlhs_nat : 2 ^ a ∣ j₀ * (ℓ - 1) :=
      Int.ofNat_dvd.mp (by simpa [Int.ofNat_sub hℓ_ge1] using dvd_add hdiff_2a hrhs_dvd)
    rw [hs, hpow_a, show j₀ * (2 ^ (a - 1) * s) = 2 ^ (a - 1) * (j₀ * s) by ring] at hlhs_nat
    have h2_js : 2 ∣ j₀ * s :=
      (Nat.mul_dvd_mul_iff_left (pos_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))).mp hlhs_nat
    exact (Nat.prime_two.dvd_mul.mp h2_js).elim h2_not_j hs_odd
  · have ht_odd : ¬ 2 ∣ t := fun ⟨r, hr⟩ => hnot_p ⟨r, by rw [ht, hr, hpow_a]; ring⟩
    have h2_i : 2 ∣ i₀ := by
      rw [hpow_a, ht, show i₀ * (2 ^ (a - 1) * t) = 2 ^ (a - 1) * (i₀ * t) by ring] at hi_ann_2a
      have hd :=
        (Nat.mul_dvd_mul_iff_left (pos_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))).mp hi_ann_2a
      exact (Nat.prime_two.dvd_mul.mp hd).resolve_right ht_odd
    have h2_not_j : ¬ 2 ∣ j₀ := fun hj => h_not_both_even ⟨h2_i, hj⟩
    have hdiff_4 : (4 : ℤ) ∣ (j₀ : ℤ) * ((ℓ : ℤ) - 1) - (i₀ : ℤ) * ((m : ℤ) - 1) :=
      (Int.ofNat_dvd.mpr (pow_dvd_pow 2 (by omega : 2 ≤ a))).trans hdiff_2a
    have hrhs_4 : (4 : ℤ) ∣ (i₀ : ℤ) * ((m : ℤ) - 1) := by
      rcases h2_i with ⟨q, rfl⟩; rcases (show 2 ∣ m - 1 by omega) with ⟨r, hr⟩
      refine ⟨(q : ℤ) * r, ?_⟩
      have hmz : (m : ℤ) - 1 = 2 * r := by omega
      rw [hmz]; push_cast; ring
    have hlhs_nat : 4 ∣ j₀ * (ℓ - 1) :=
      Int.ofNat_dvd.mp (by simpa [Int.ofNat_sub hℓ_ge1] using dvd_add hdiff_4 hrhs_4)
    rcases (pow_dvd_pow 2 (by omega : 2 ≤ a - 1)).trans ⟨t, ht⟩ with ⟨w, hw⟩
    have hmod4 : (j₀ * (ℓ - 1)) % 4 = 0 := Nat.mod_eq_zero_of_dvd hlhs_nat
    rw [Nat.mul_mod, show (ℓ - 1) % 4 = 2 by omega] at hmod4
    have hj_mod2 : j₀ % 2 = 1 := by omega
    omega

private theorem klein_g3_dvd_of_two_pow {n i₀ j₀ k₀ ℓ m : ℕ}
    (h : IsKleinFourModTriple n i₀ j₀ k₀ ℓ m)
    (h2g3 : 2 ^ ((Nat.gcd k₀ n).factorization 2) ∣ ℓ + 1) : Nat.gcd k₀ n ∣ ℓ + 1 := by
  have hg3_ne0 : Nat.gcd k₀ n ≠ 0 := by have := h.2.2.2.1.2.2; omega
  have hℓ1_ne0 : ℓ + 1 ≠ 0 := by omega
  have hn0 : n ≠ 0 := by have := h.1; omega
  rw [← Nat.factorization_le_iff_dvd hg3_ne0 hℓ1_ne0, Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · rcases eq_or_ne p 2 with rfl | hodd
    · exact (Nat.prime_two.pow_dvd_iff_le_factorization hℓ1_ne0).mp h2g3
    · by_cases hpg3 : p ∣ Nat.gcd k₀ n
      · exact le_trans ((Nat.factorization_le_iff_dvd hg3_ne0 hn0).mpr (Nat.gcd_dvd_right _ _) p)
          ((hp.pow_dvd_iff_le_factorization hℓ1_ne0).mp
            ((klein_odd_prime_factorization h hp hodd).2 hpg3))
      · simp [Nat.factorization_eq_zero_of_not_dvd hpg3]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Factorization dichotomy for `IsKleinFourModTriple`: letting `g₁ = gcd(i₀, n)`,
`g₂ = gcd(j₀, n)`, and `g₃ = gcd(k₀, n)`, either `g₁ * g₂ * g₃ = n` with `g₃ ∣ ℓ + 1`, or
`2 * (g₁ * g₂ * g₃) = n` with at least one `gᵢ` even. -/
theorem klein_two_factorization {n i₀ j₀ k₀ ℓ m : ℕ}
    (h : IsKleinFourModTriple n i₀ j₀ k₀ ℓ m) :
    let g₁ := Nat.gcd i₀ n; let g₂ := Nat.gcd j₀ n; let g₃ := Nat.gcd k₀ n
    (g₁ * g₂ * g₃ = n ∧ g₃ ∣ ℓ + 1) ∨
      (2 * (g₁ * g₂ * g₃) = n ∧ (2 ∣ g₁ ∨ 2 ∣ g₂ ∨ 2 ∣ g₃)) := by
  have h12 := klein_swap12 h; have h23 := klein_swap23 h; have hcop := klein_gcd_pairwise h
  set g₁ := Nat.gcd i₀ n; set g₂ := Nat.gcd j₀ n; set g₃ := Nat.gcd k₀ n
  set a := n.factorization 2
  have hn : 5 ≤ n := h.1
  have hn0 : n ≠ 0 := by omega
  have hg3_ne0 : g₃ ≠ 0 := by have := h.2.2.2.1.2.2; omega
  have hg123_ne0 : g₁ * g₂ * g₃ ≠ 0 := by rcases h.2.2.2.1 with ⟨_, _, _⟩; positivity
  have hdvd_n : g₁ * g₂ * g₃ ∣ n :=
    (hcop.2.1.mul_left hcop.2.2).mul_dvd_of_dvd_of_dvd
      (hcop.1.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
      (Nat.gcd_dvd_right _ _)
  have hf_le : (g₁ * g₂ * g₃).factorization 2 ≤ a :=
    (Nat.factorization_le_iff_dvd hg123_ne0 hn0).mpr hdvd_n 2
  have heq_of_f2 : (g₁ * g₂ * g₃).factorization 2 = a → g₁ * g₂ * g₃ = n := fun hf2 =>
    Nat.eq_of_factorization_eq hg123_ne0 hn0 fun p => by
      by_cases hp : p.Prime
      · rcases eq_or_ne p 2 with rfl | hodd
        · exact hf2
        · exact (klein_odd_prime_factorization h hp hodd).1
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rcases Nat.lt_trichotomy a 1 with ha0 | ha1 | ha2
  · left
    have hg3_f2 : g₃.factorization 2 = 0 := by
      have := (Nat.factorization_le_iff_dvd hg3_ne0 hn0).mpr (Nat.gcd_dvd_right _ _) 2; omega
    exact ⟨heq_of_f2 (by omega),
      klein_g3_dvd_of_two_pow h (by rw [hg3_f2, pow_zero]; exact one_dvd _)⟩
  · left
    have h2n : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega)
    have hℓ_odd : ℓ % 2 = 1 := odd_of_sq_mod_one (by omega) h2n h.2.2.2.2.2.1.1
    have h2_some : 2 ∣ g₁ * g₂ * g₃ := by
      by_cases h2i : 2 ∣ i₀
      · exact (Nat.dvd_gcd h2i h2n).trans (dvd_mul_of_dvd_left (dvd_mul_right g₁ g₂) g₃)
      · by_cases h2j : 2 ∣ j₀
        · exact (Nat.dvd_gcd h2j h2n).trans (dvd_mul_of_dvd_left (dvd_mul_left g₂ g₁) g₃)
        · have hk_mod2 : k₀ % 2 = (j₀ * ℓ + i₀) % 2 :=
            Nat.ModEq.of_dvd h2n h.2.2.2.2.2.2.2.1.1
          rw [Nat.add_mod, Nat.mul_mod, hℓ_odd] at hk_mod2
          have h2k : 2 ∣ k₀ := by omega
          exact (Nat.dvd_gcd h2k h2n).trans (dvd_mul_left g₃ (g₁ * g₂))
    have hf_ge1 := (Nat.prime_two.dvd_iff_one_le_factorization hg123_ne0).mp h2_some
    have hg3_f2 : g₃.factorization 2 ≤ 1 := by
      have := (Nat.factorization_le_iff_dvd hg3_ne0 hn0).mpr (Nat.gcd_dvd_right _ _) 2; omega
    have h2g3 : 2 ^ (g₃.factorization 2) ∣ ℓ + 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hg3_f2 with h0 | h1
      · rw [h0, pow_zero]; exact one_dvd _
      · rw [h1, pow_one]; omega
    exact ⟨heq_of_f2 (by omega), klein_g3_dvd_of_two_pow h h2g3⟩
  · have ha_ge2 : 2 ≤ a := by omega
    have h2a_dvd : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
    have h4_dvd : 4 ∣ n := (pow_dvd_pow 2 ha_ge2).trans h2a_dvd
    have hfinish : (2 ^ (a - 1) ∣ g₁ * g₂ * g₃) → (2 ^ (g₃.factorization 2) ∣ ℓ + 1) →
        (g₁ * g₂ * g₃ = n ∧ g₃ ∣ ℓ + 1) ∨
          (2 * (g₁ * g₂ * g₃) = n ∧ (2 ∣ g₁ ∨ 2 ∣ g₂ ∨ 2 ∣ g₃)) := by
      intro hd2a1 hg3_2
      have hf_ge := (Nat.prime_two.pow_dvd_iff_le_factorization hg123_ne0).mp hd2a1
      rcases (show (g₁ * g₂ * g₃).factorization 2 = a ∨
          (g₁ * g₂ * g₃).factorization 2 = a - 1 by omega) with hfa | hfa1
      · exact Or.inl ⟨heq_of_f2 hfa, klein_g3_dvd_of_two_pow h hg3_2⟩
      · right
        have h2_prod : 2 ∣ g₁ * g₂ * g₃ := (dvd_pow_self 2 (by omega)).trans hd2a1
        have h2_or : 2 ∣ g₁ ∨ 2 ∣ g₂ ∨ 2 ∣ g₃ := by
          rcases Nat.prime_two.dvd_mul.mp h2_prod with h12d | h3d
          · exact (Nat.prime_two.dvd_mul.mp h12d).elim Or.inl (Or.inr ∘ Or.inl)
          · exact Or.inr (Or.inr h3d)
        refine ⟨Nat.eq_of_factorization_eq (by positivity) hn0 fun p => ?_, h2_or⟩
        by_cases hp : p.Prime
        · rcases eq_or_ne p 2 with rfl | hodd
          · rw [Nat.factorization_mul (by decide) hg123_ne0, Finsupp.add_apply,
              Nat.prime_two.factorization_self, hfa1]; omega
          · rw [Nat.factorization_mul (by decide) hg123_ne0, Finsupp.add_apply,
              (klein_odd_prime_factorization h hp hodd).1]
            have hnot2 : ¬ p ∣ 2 := fun hd => by
              rcases (Nat.dvd_prime Nat.prime_two).mp hd with rfl | rfl
              · exact hp.ne_one rfl
              · exact hodd rfl
            simp [Nat.factorization_eq_zero_of_not_dvd hnot2]
        · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    have hℓ_ge1 : 1 ≤ ℓ := pos_of_sq_mod_one h.2.2.2.2.2.1.1
    have hm_ge1 : 1 ≤ m := pos_of_sq_mod_one h.2.2.2.2.2.1.2
    rcases klein_two_pow_involution h ha_ge2 with hℓ_m1 | hℓ_p1
    · rcases klein_two_pow_involution h12 ha_ge2 with hm_m1 | hm_p1
      · exfalso
        have h2a1_i := two_pow_sub_one_dvd_of_ann ha_ge2 hℓ_ge1 hℓ_m1
          (h2a_dvd.trans (Nat.dvd_of_mod_eq_zero h.2.2.2.2.2.2.2.2.1))
        have h2a1_j := two_pow_sub_one_dvd_of_ann ha_ge2 hm_ge1 hm_m1
          (h2a_dvd.trans (Nat.dvd_of_mod_eq_zero h.2.2.2.2.2.2.2.2.2))
        have hd : 2 ∣ Nat.gcd (Nat.gcd i₀ j₀) n :=
          Nat.dvd_gcd (Nat.dvd_gcd ((dvd_pow_self 2 (by omega)).trans h2a1_i)
            ((dvd_pow_self 2 (by omega)).trans h2a1_j)) ((by decide : 2 ∣ 4).trans h4_dvd)
        rw [h.2.2.2.2.1] at hd; omega
      · have h2a1_i := two_pow_sub_one_dvd_of_ann ha_ge2 hℓ_ge1 hℓ_m1
          (h2a_dvd.trans (Nat.dvd_of_mod_eq_zero h.2.2.2.2.2.2.2.2.1))
        have h2a1_g1 : 2 ^ (a - 1) ∣ g₁ :=
          Nat.dvd_gcd h2a1_i ((pow_dvd_pow 2 (by omega)).trans h2a_dvd)
        have h2_not_g3 : ¬ 2 ∣ g₃ := fun h2g3 => by
          have hd : 2 ∣ Nat.gcd g₁ g₃ :=
            Nat.dvd_gcd ((dvd_pow_self 2 (by omega)).trans h2a1_g1) h2g3
          rw [hcop.2.1] at hd; omega
        exact hfinish (h2a1_g1.trans (dvd_mul_of_dvd_left (dvd_mul_right g₁ g₂) g₃))
          (by rw [Nat.factorization_eq_zero_of_not_dvd h2_not_g3, pow_zero]; exact one_dvd _)
    · have hg3_2_dvd : 2 ^ (g₃.factorization 2) ∣ ℓ + 1 :=
        (pow_dvd_pow 2 ((Nat.factorization_le_iff_dvd hg3_ne0 hn0).mpr
          (Nat.gcd_dvd_right _ _) 2)).trans hℓ_p1
      rcases klein_two_pow_involution h12 ha_ge2 with hm_m1 | hm_p1
      · have h2a1_j := two_pow_sub_one_dvd_of_ann ha_ge2 hm_ge1 hm_m1
          (h2a_dvd.trans (Nat.dvd_of_mod_eq_zero h.2.2.2.2.2.2.2.2.2))
        have h2a1_g2 : 2 ^ (a - 1) ∣ g₂ :=
          Nat.dvd_gcd h2a1_j ((pow_dvd_pow 2 (by omega)).trans h2a_dvd)
        exact hfinish (h2a1_g2.trans (dvd_mul_of_dvd_left (dvd_mul_left g₂ g₁) g₃)) hg3_2_dvd
      · have hm'_ge1 : 1 ≤ (ℓ * m) % n := pos_of_sq_mod_one h23.2.2.2.2.2.1.2
        have hm'_m1 := dvd_prod_mod_sub_one h2a_dvd hℓ_p1 hm_p1 hm'_ge1
        have h2a1_k := two_pow_sub_one_dvd_of_ann ha_ge2 hm'_ge1 hm'_m1
          (h2a_dvd.trans (Nat.dvd_of_mod_eq_zero h23.2.2.2.2.2.2.2.2.2))
        have h2a1_g3 : 2 ^ (a - 1) ∣ g₃ :=
          Nat.dvd_gcd h2a1_k ((pow_dvd_pow 2 (by omega)).trans h2a_dvd)
        exact hfinish (h2a1_g3.trans (dvd_mul_left g₃ (g₁ * g₂))) hg3_2_dvd

/-- Existence of a natural-number modular inverse `inv` of `a` modulo `m > 0` when
`Nat.Coprime a m`. -/
theorem exists_mul_modEq_one {a m : ℕ} (hm : 0 < m) (h : Nat.Coprime a m) :
    ∃ inv : ℕ, a * inv ≡ 1 [MOD m] ∧ Nat.Coprime inv m := by
  set x : ℤ := (Nat.gcdA a m % (m : ℤ) + m) % m
  have hx_nonneg : 0 ≤ x := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
  set inv := x.toNat
  have hinv_z : (inv : ℤ) = x := Int.toNat_of_nonneg hx_nonneg
  have hbez := Nat.gcd_eq_gcd_ab a m
  rw [h.gcd_eq_one, Nat.cast_one] at hbez
  have hmodz : ((a * inv : ℕ) : ℤ) ≡ (1 : ℕ) [ZMOD (m : ℤ)] := by
    have hx_mod : x ≡ Nat.gcdA a m [ZMOD (m : ℤ)] := by
      dsimp [x]; rw [Int.add_emod_right, Int.emod_emod]; exact Int.mod_modEq _ _
    have hmul : (a : ℤ) * inv ≡ (a : ℤ) * Nat.gcdA a m [ZMOD (m : ℤ)] := by
      rw [hinv_z]; exact hx_mod.mul_left a
    have h1 : (a : ℤ) * Nat.gcdA a m ≡ 1 [ZMOD (m : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨Nat.gcdB a m, by linarith⟩
    simpa [Nat.cast_mul] using hmul.trans h1
  have hmodn : a * inv ≡ 1 [MOD m] := Int.natCast_modEq_iff.mp hmodz
  refine ⟨inv, hmodn, Nat.coprime_of_dvd fun p hp hpinv hpm => ?_⟩
  have hmodp : (a * inv) % p = 1 % p := Nat.ModEq.of_dvd hpm hmodn
  rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hpinv a)] at hmodp
  exact hp.not_dvd_one (Nat.dvd_of_mod_eq_zero hmodp.symm)

/-- Combining congruences modulo coprime moduli `a` and `b` into a congruence modulo `a * b`. -/
theorem modEq_mul_of_coprime {a b x y : ℕ} (hab : Nat.Coprime a b)
    (ha : x ≡ y [MOD a]) (hb : x ≡ y [MOD b]) : x ≡ y [MOD a * b] := by
  have hza : (a : ℤ) ∣ (y : ℤ) - x := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr ha)
  have hzb : (b : ℤ) ∣ (y : ℤ) - x := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hb)
  have hnat : a * b ∣ ((y : ℤ) - x).natAbs :=
    hab.mul_dvd_of_dvd_of_dvd (Int.ofNat_dvd_left.mp hza) (Int.ofNat_dvd_left.mp hzb)
  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr
    (by simpa [Nat.cast_mul] using Int.ofNat_dvd_left.mpr hnat))

/-- Combining congruences modulo three pairwise coprime moduli `d₁`, `d₂`, `d₃` into a congruence
modulo `d₁ * d₂ * d₃`. -/
theorem modEq_three_factors {d₁ d₂ d₃ x y : ℕ}
    (hc12 : Nat.Coprime d₁ d₂) (hc13 : Nat.Coprime d₁ d₃) (hc23 : Nat.Coprime d₂ d₃)
    (h1 : x ≡ y [MOD d₁]) (h2 : x ≡ y [MOD d₂]) (h3 : x ≡ y [MOD d₃]) :
    x ≡ y [MOD d₁ * d₂ * d₃] :=
  modEq_mul_of_coprime (hc13.mul_left hc23) (modEq_mul_of_coprime hc12 h1 h2) h3

private theorem klein_crt_unit {n i₀ j₀ k₀ d₁ g₂ g₃ h₀ a b c : ℕ}
    (hd1 : 1 < d₁) (hg2 : 1 < g₂) (hg3 : 1 < g₃) (hn_eq : d₁ * g₂ * g₃ = n)
    (hc12 : Nat.Coprime d₁ g₂) (hc13 : Nat.Coprime d₁ g₃) (hc23 : Nat.Coprime g₂ g₃)
    (hi_d1 : i₀ ≡ h₀ [MOD d₁]) (hk_d1 : k₀ ≡ j₀ + h₀ [MOD d₁]) (hcj1 : Nat.Coprime j₀ d₁)
    (hh0_inv : ∀ u, Nat.Coprime u d₁ → h₀ * u ≡ h₀ [MOD d₁])
    (hh0_g2 : g₂ ∣ h₀) (hj_g2 : g₂ ∣ j₀) (hk_g2 : k₀ ≡ i₀ [MOD g₂]) (hci2 : Nat.Coprime i₀ g₂)
    (hh0_g3 : g₃ ∣ h₀) (hk_g3 : g₃ ∣ k₀) (hj_g3 : j₀ ≡ i₀ [MOD g₃]) (hci3 : Nat.Coprime i₀ g₃)
    (ha_dvd : g₂ * g₃ ∣ a) (ha_cop : Nat.Coprime a d₁)
    (hb_dvd : d₁ * g₃ ∣ b) (hb_cop : Nat.Coprime b g₂)
    (hc_dvd : d₁ * g₂ ∣ c) (hc_cop : Nat.Coprime c g₃) :
    ∃ u : ℕ, 1 ≤ u ∧ u < n ∧ Nat.Coprime u n ∧
      (i₀ * u) % n = (h₀ + b + c) % n ∧
      (j₀ * u) % n = (a + c) % n ∧
      (k₀ * u) % n = (a + h₀ + b) % n := by
  obtain ⟨inv1, hinv1, hcinv1⟩ := exists_mul_modEq_one (by omega) hcj1
  obtain ⟨inv2, hinv2, hcinv2⟩ := exists_mul_modEq_one (by omega) hci2
  obtain ⟨inv3, hinv3, hcinv3⟩ := exists_mul_modEq_one (by omega) hci3
  obtain ⟨u23, hu23_2, hu23_3⟩ := Nat.chineseRemainder hc23 (inv2 * b) (inv3 * c)
  obtain ⟨u0, hu0_1, hu0_23⟩ := Nat.chineseRemainder (hc12.mul_right hc13) (inv1 * a) u23
  set u := u0 % n
  have hd1_n : d₁ ∣ n := hn_eq ▸ dvd_mul_of_dvd_left (dvd_mul_right d₁ g₂) g₃
  have hg2_n : g₂ ∣ n := hn_eq ▸ dvd_mul_of_dvd_left (dvd_mul_left g₂ d₁) g₃
  have hg3_n : g₃ ∣ n := hn_eq ▸ dvd_mul_left g₃ (d₁ * g₂)
  have hu1 : u ≡ inv1 * a [MOD d₁] := (Nat.mod_modEq u0 n).of_dvd hd1_n |>.trans hu0_1
  have hu2 : u ≡ inv2 * b [MOD g₂] :=
    (Nat.mod_modEq u0 n).of_dvd hg2_n |>.trans (hu0_23.of_dvd (dvd_mul_right g₂ g₃)) |>.trans
      hu23_2
  have hu3 : u ≡ inv3 * c [MOD g₃] :=
    (Nat.mod_modEq u0 n).of_dvd hg3_n |>.trans (hu0_23.of_dvd (dvd_mul_left g₃ g₂)) |>.trans
      hu23_3
  have hcu1 : Nat.Coprime u d₁ := by
    unfold Nat.Coprime; rw [hu1.gcd_eq]; exact hcinv1.mul_left ha_cop
  have hcu2 : Nat.Coprime u g₂ := by
    unfold Nat.Coprime; rw [hu2.gcd_eq]; exact hcinv2.mul_left hb_cop
  have hcu3 : Nat.Coprime u g₃ := by
    unfold Nat.Coprime; rw [hu3.gcd_eq]; exact hcinv3.mul_left hc_cop
  have hu_cop : Nat.Coprime u n := hn_eq ▸ (hcu1.mul_right hcu2).mul_right hcu3
  have hn_gt1 : 1 < n := by
    calc 1 < d₁ := hd1
      _ ≤ d₁ * (g₂ * g₃) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
      _ = n := by rw [← mul_assoc, hn_eq]
  have hu_ge1 : 1 ≤ u := Nat.pos_of_ne_zero fun h0 => by
    have := hu_cop.gcd_eq_one; rw [h0, Nat.gcd_zero_left] at this; omega
  have hju1 : j₀ * u ≡ a [MOD d₁] := by
    simpa [mul_assoc] using (hu1.mul_left j₀).trans (by simpa [mul_assoc] using hinv1.mul_right a)
  have hiu2 : i₀ * u ≡ b [MOD g₂] := by
    simpa [mul_assoc] using (hu2.mul_left i₀).trans (by simpa [mul_assoc] using hinv2.mul_right b)
  have hiu3 : i₀ * u ≡ c [MOD g₃] := by
    simpa [mul_assoc] using (hu3.mul_left i₀).trans (by simpa [mul_assoc] using hinv3.mul_right c)
  have ha2 : a ≡ 0 [MOD g₂] := Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_right g₂ g₃).trans ha_dvd)
  have ha3 : a ≡ 0 [MOD g₃] := Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_left g₃ g₂).trans ha_dvd)
  have hb1 : b ≡ 0 [MOD d₁] := Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_right d₁ g₃).trans hb_dvd)
  have hb3 : b ≡ 0 [MOD g₃] := Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_left g₃ d₁).trans hb_dvd)
  have hc1 : c ≡ 0 [MOD d₁] := Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_right d₁ g₂).trans hc_dvd)
  have hc2 : c ≡ 0 [MOD g₂] := Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_left g₂ d₁).trans hc_dvd)
  have hh2 : h₀ ≡ 0 [MOD g₂] := Nat.modEq_zero_iff_dvd.mpr hh0_g2
  have hh3 : h₀ ≡ 0 [MOD g₃] := Nat.modEq_zero_iff_dvd.mpr hh0_g3
  refine ⟨u, hu_ge1, Nat.mod_lt _ (by omega), hu_cop, ?_, ?_, ?_⟩
  · rw [← hn_eq]
    refine modEq_three_factors hc12 hc13 hc23 ?_ ?_ ?_
    · exact ((hi_d1.mul_right u).trans (hh0_inv u hcu1)).trans
        (by simpa using (((Nat.ModEq.refl h₀).add hb1).add hc1).symm)
    · exact hiu2.trans (by simpa using ((hh2.add (Nat.ModEq.refl b)).add hc2).symm)
    · exact hiu3.trans (by simpa using ((hh3.add hb3).add (Nat.ModEq.refl c)).symm)
  · rw [← hn_eq]
    refine modEq_three_factors hc12 hc13 hc23 ?_ ?_ ?_
    · exact hju1.trans (by simpa using ((Nat.ModEq.refl a).add hc1).symm)
    · exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hj_g2 u)).trans
        (by simpa using (ha2.add hc2).symm)
    · exact ((hj_g3.mul_right u).trans hiu3).trans
        (by simpa using (ha3.add (Nat.ModEq.refl c)).symm)
  · rw [← hn_eq]
    refine modEq_three_factors hc12 hc13 hc23 ?_ ?_ ?_
    · have hku1 : k₀ * u ≡ a + h₀ [MOD d₁] := by
        have hstep := hk_d1.mul_right u; rw [add_mul] at hstep
        exact hstep.trans (hju1.add (hh0_inv u hcu1))
      exact hku1.trans (by simpa using ((Nat.ModEq.refl (a + h₀)).add hb1).symm)
    · exact ((hk_g2.mul_right u).trans hiu2).trans
        (by simpa using ((ha2.add hh2).add (Nat.ModEq.refl b)).symm)
    · exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hk_g3 u)).trans
        (by simpa using ((ha3.add hh3).add hb3).symm)

private theorem klein_mod_relations {n i₀ j₀ k₀ ℓ m : ℕ}
    (h : IsKleinFourModTriple n i₀ j₀ k₀ ℓ m) (hg3_ℓ : Nat.gcd k₀ n ∣ ℓ + 1) :
    let g₁ := Nat.gcd i₀ n; let g₂ := Nat.gcd j₀ n; let g₃ := Nat.gcd k₀ n
    k₀ ≡ j₀ [MOD g₁] ∧ k₀ ≡ i₀ [MOD g₂] ∧ j₀ ≡ i₀ [MOD g₃] ∧
      Nat.Coprime j₀ g₁ ∧ Nat.Coprime i₀ g₂ ∧ Nat.Coprime i₀ g₃ := by
  have hcop := klein_gcd_pairwise h
  rcases h with ⟨_, _, _, _, hgcd12, _, _, ⟨hk1, hk2⟩, _⟩
  set g₁ := Nat.gcd i₀ n; set g₂ := Nat.gcd j₀ n; set g₃ := Nat.gcd k₀ n
  have hkj1 : k₀ ≡ j₀ [MOD g₁] := by
    have hm1 : k₀ % g₁ = (i₀ * m + j₀) % g₁ := Nat.ModEq.of_dvd (Nat.gcd_dvd_right i₀ n) hk2
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left i₀ n) m),
      zero_add, Nat.mod_mod] at hm1
    exact hm1
  have hki2 : k₀ ≡ i₀ [MOD g₂] := by
    have hm1 : k₀ % g₂ = (j₀ * ℓ + i₀) % g₂ := Nat.ModEq.of_dvd (Nat.gcd_dvd_right j₀ n) hk1
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left j₀ n) ℓ),
      zero_add, Nat.mod_mod] at hm1
    exact hm1
  have hji3 : j₀ ≡ i₀ [MOD g₃] := by
    have hm1 : k₀ % g₃ = (j₀ * ℓ + i₀) % g₃ := Nat.ModEq.of_dvd (Nat.gcd_dvd_right k₀ n) hk1
    rw [Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left k₀ n)] at hm1
    have hd1 : (g₃ : ℤ) ∣ (j₀ : ℤ) * ℓ + i₀ :=
      by exact_mod_cast Nat.dvd_of_mod_eq_zero hm1.symm
    have hd2 : (g₃ : ℤ) ∣ (j₀ : ℤ) * ((ℓ : ℤ) + 1) :=
      by exact_mod_cast dvd_mul_of_dvd_right hg3_ℓ j₀
    have hd_sub : (g₃ : ℤ) ∣ (i₀ : ℤ) - j₀ := by
      rcases hd1 with ⟨q1, hq1⟩; rcases hd2 with ⟨q2, hq2⟩
      exact ⟨q1 - q2, by linear_combination hq1 - hq2⟩
    exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd_sub)
  have hcj1 : Nat.Coprime j₀ g₁ := by
    unfold Nat.Coprime; rw [← Nat.gcd_assoc, Nat.gcd_comm j₀ i₀]; exact hgcd12
  have hci2 : Nat.Coprime i₀ g₂ := by unfold Nat.Coprime; rw [← Nat.gcd_assoc]; exact hgcd12
  have hci3 : Nat.Coprime i₀ g₃ := Nat.coprime_of_dvd fun p hp hpi hpg3 => by
    have hp13 : p ∣ Nat.gcd g₁ g₃ :=
      Nat.dvd_gcd (Nat.dvd_gcd hpi (hpg3.trans (Nat.gcd_dvd_right _ _))) hpg3
    rw [hcop.2.1] at hp13; exact hp.not_dvd_one hp13
  exact ⟨hkj1, hki2, hji3, hcj1, hci2, hci3⟩

/-- Type A Chinese Remainder Theorem unit constructor: when `g₁ * g₂ * g₃ = n` and `g₃ ∣ ℓ + 1`,
any components `(a, b, c)` divisible by the complementary factor pairs and coprime to the
respective factors `g₁, g₂, g₃` are realized modulo `n` as `((b + c) % n, (a + c) % n, (a + b) % n)`
by scaling `(i₀, j₀, k₀)` with a unit `1 ≤ u < n` coprime to `n`. -/
theorem klein_typeA_unit {n i₀ j₀ k₀ ℓ m a b c : ℕ}
    (h : IsKleinFourModTriple n i₀ j₀ k₀ ℓ m)
    (hn_eq : Nat.gcd i₀ n * Nat.gcd j₀ n * Nat.gcd k₀ n = n)
    (hg3_ℓ : Nat.gcd k₀ n ∣ ℓ + 1)
    (ha_dvd : Nat.gcd j₀ n * Nat.gcd k₀ n ∣ a) (ha_cop : Nat.Coprime a (Nat.gcd i₀ n))
    (hb_dvd : Nat.gcd i₀ n * Nat.gcd k₀ n ∣ b) (hb_cop : Nat.Coprime b (Nat.gcd j₀ n))
    (hc_dvd : Nat.gcd i₀ n * Nat.gcd j₀ n ∣ c) (hc_cop : Nat.Coprime c (Nat.gcd k₀ n)) :
    ∃ u : ℕ, 1 ≤ u ∧ u < n ∧ Nat.Coprime u n ∧
      (i₀ * u) % n = (b + c) % n ∧ (j₀ * u) % n = (a + c) % n ∧ (k₀ * u) % n = (a + b) % n := by
  have hcop := klein_gcd_pairwise h
  obtain ⟨hkj1, hki2, hji3, hcj1, hci2, hci3⟩ := klein_mod_relations h hg3_ℓ
  rcases h.2.2.2.1 with ⟨hg1, hg2, hg3⟩
  simpa using klein_crt_unit (h₀ := 0) hg1 hg2 hg3 hn_eq hcop.1 hcop.2.1 hcop.2.2
    (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left _ _)) (by simpa using hkj1) hcj1
    (fun _ _ => by simp [Nat.ModEq]) (dvd_zero _) (Nat.gcd_dvd_left _ _) hki2 hci2
    (dvd_zero _) (Nat.gcd_dvd_left _ _) hji3 hci3
    ha_dvd ha_cop hb_dvd hb_cop hc_dvd hc_cop

/-- Type B Chinese Remainder Theorem unit constructor: when `2 * (g₁ * g₂ * g₃) = n` and
`2 ∣ g₁`, any components `(a, b, c)` divisible by the complementary factor pairs of
`(2 * g₁, g₂, g₃)` and coprime to `(2 * g₁, g₂, g₃)` respectively are realized modulo `n` as
`((n / 2 + b + c) % n, (a + c) % n, (a + n / 2 + b) % n)` by scaling `(i₀, j₀, k₀)` with a unit
`1 ≤ u < n` coprime to `n`. -/
theorem klein_typeB_unit {n i₀ j₀ k₀ ℓ m a b c : ℕ}
    (h : IsKleinFourModTriple n i₀ j₀ k₀ ℓ m)
    (hn_eq : 2 * (Nat.gcd i₀ n * Nat.gcd j₀ n * Nat.gcd k₀ n) = n)
    (h2_g1 : 2 ∣ Nat.gcd i₀ n)
    (ha_dvd : Nat.gcd j₀ n * Nat.gcd k₀ n ∣ a) (ha_cop : Nat.Coprime a (2 * Nat.gcd i₀ n))
    (hb_dvd : 2 * Nat.gcd i₀ n * Nat.gcd k₀ n ∣ b) (hb_cop : Nat.Coprime b (Nat.gcd j₀ n))
    (hc_dvd : 2 * Nat.gcd i₀ n * Nat.gcd j₀ n ∣ c) (hc_cop : Nat.Coprime c (Nat.gcd k₀ n)) :
    ∃ u : ℕ, 1 ≤ u ∧ u < n ∧ Nat.Coprime u n ∧
      (i₀ * u) % n = (n / 2 + b + c) % n ∧
      (j₀ * u) % n = (a + c) % n ∧
      (k₀ * u) % n = (a + n / 2 + b) % n := by
  have hcop := klein_gcd_pairwise h
  set g₁ := Nat.gcd i₀ n; set g₂ := Nat.gcd j₀ n; set g₃ := Nat.gcd k₀ n
  set G₁ := 2 * g₁
  have hn_G : G₁ * g₂ * g₃ = n := by rw [← hn_eq]; dsimp [G₁]; ring
  have hg2_odd : ¬ 2 ∣ g₂ := fun h2 => by
    have hd : 2 ∣ Nat.gcd g₁ g₂ := Nat.dvd_gcd h2_g1 h2; rw [hcop.1] at hd; omega
  have hg3_odd : ¬ 2 ∣ g₃ := fun h2 => by
    have hd : 2 ∣ Nat.gcd g₁ g₃ := Nat.dvd_gcd h2_g1 h2; rw [hcop.2.1] at hd; omega
  have hc_G12 : Nat.Coprime G₁ g₂ :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hg2_odd).mul_left hcop.1
  have hc_G13 : Nat.Coprime G₁ g₃ :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hg3_odd).mul_left hcop.2.1
  have hg3_ℓ : g₃ ∣ ℓ + 1 := klein_g3_dvd_of_two_pow h
    (by rw [Nat.factorization_eq_zero_of_not_dvd hg3_odd, pow_zero]; exact one_dvd _)
  obtain ⟨_, hki2, hji3, hcj1, hci2, hci3⟩ := klein_mod_relations h hg3_ℓ
  rcases h with ⟨hn, _, _, ⟨hg1, hg2, hg3⟩, hgcd12, ⟨_, hm2⟩, _, ⟨_, hk2⟩, _⟩
  have h2_dvd_n : 2 ∣ n := ⟨g₁ * g₂ * g₃, hn_eq.symm⟩
  have hh_eq : n / 2 = g₁ * g₂ * g₃ := by omega
  have hg1_odd_mul : ∀ x : ℕ, x % 2 = 1 → g₁ * x ≡ g₁ [MOD G₁] := fun x hx => by
    rcases (show ∃ t, x = 2 * t + 1 from ⟨x / 2, by omega⟩) with ⟨t, rfl⟩
    rw [show g₁ * (2 * t + 1) = G₁ * t + g₁ by dsimp [G₁]; ring, Nat.ModEq,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp [G₁]; omega : g₁ < G₁)]
  have hh_G1 : n / 2 ≡ g₁ [MOD G₁] := by
    rw [hh_eq, mul_assoc]
    exact hg1_odd_mul (g₂ * g₃) (by
      rw [Nat.mul_mod, show g₂ % 2 = 1 by omega, show g₃ % 2 = 1 by omega])
  have hG1_n : G₁ ∣ n := hn_G ▸ dvd_mul_of_dvd_left (dvd_mul_right G₁ g₂) g₃
  have hi_G1 : i₀ ≡ g₁ [MOD G₁] := by
    have hgcd : Nat.gcd i₀ G₁ = g₁ := by
      calc Nat.gcd i₀ G₁ = Nat.gcd i₀ (Nat.gcd n G₁) := by rw [Nat.gcd_eq_right hG1_n]
        _ = Nat.gcd g₁ G₁ := (Nat.gcd_assoc _ _ _).symm
        _ = g₁ := Nat.gcd_eq_left (dvd_mul_left g₁ 2)
    rcases (Nat.dvd_mod_iff (show g₁ ∣ G₁ from ⟨2, mul_comm _ _⟩)).mpr
        (Nat.gcd_dvd_left i₀ n) with ⟨q, hq⟩
    have hq1 : q = 1 := by
      rcases eq_or_ne q 0 with rfl | hq0
      · rw [mul_zero] at hq
        have hG1_eq : G₁ = g₁ := (Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero hq)).symm.trans hgcd
        dsimp [G₁] at hG1_eq; omega
      · have hlt : g₁ * q < g₁ * 2 := by
          calc g₁ * q = i₀ % G₁ := hq.symm
            _ < G₁ := Nat.mod_lt i₀ (by dsimp [G₁]; omega)
            _ = g₁ * 2 := mul_comm 2 g₁
        have hle : q < 2 := (Nat.mul_lt_mul_left (by omega : 0 < g₁)).mp hlt
        omega
    rw [Nat.ModEq, hq, hq1, mul_one, Nat.mod_eq_of_lt (by dsimp [G₁]; omega : g₁ < G₁)]
  have hm_odd : m % 2 = 1 := odd_of_sq_mod_one (by omega) h2_dvd_n hm2
  have hk_G1 : k₀ ≡ j₀ + n / 2 [MOD G₁] := by
    have hm1 : k₀ ≡ i₀ * m + j₀ [MOD G₁] := Nat.ModEq.of_dvd hG1_n hk2
    have hm2' : i₀ * m + j₀ ≡ g₁ + j₀ [MOD G₁] :=
      ((hi_G1.mul_right m).trans (hg1_odd_mul m hm_odd)).add_right j₀
    exact hm1.trans hm2' |>.trans (by rw [add_comm]; exact hh_G1.symm.add_left j₀)
  have hcj_G1 : Nat.Coprime j₀ G₁ := by
    have h2_not_j : ¬ 2 ∣ j₀ := fun h2j => by
      have hd : 2 ∣ Nat.gcd (Nat.gcd i₀ j₀) n :=
        Nat.dvd_gcd (Nat.dvd_gcd (h2_g1.trans (Nat.gcd_dvd_left _ _)) h2j) h2_dvd_n
      rw [hgcd12] at hd; omega
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2_not_j).symm.mul_right hcj1
  have hh0_inv : ∀ u, Nat.Coprime u G₁ → n / 2 * u ≡ n / 2 [MOD G₁] := fun u hcu => by
    have hu_odd : u % 2 = 1 := by
      by_contra hev
      have hd : 2 ∣ Nat.gcd u G₁ := Nat.dvd_gcd (by omega) (dvd_mul_right 2 g₁)
      rw [hcu.gcd_eq_one] at hd; omega
    exact (hh_G1.mul_right u).trans ((hg1_odd_mul u hu_odd).trans hh_G1.symm)
  have hG1_gt1 : 1 < G₁ := by dsimp [G₁]; omega
  exact klein_crt_unit (h₀ := n / 2) hG1_gt1 hg2 hg3 hn_G hc_G12 hc_G13 hcop.2.2
    (hi_G1.trans hh_G1.symm) hk_G1 hcj_G1 hh0_inv
    (hh_eq ▸ dvd_mul_of_dvd_left (dvd_mul_left g₂ g₁) g₃) (Nat.gcd_dvd_left _ _) hki2 hci2
    (hh_eq ▸ dvd_mul_left g₃ (g₁ * g₂)) (Nat.gcd_dvd_left _ _) hji3 hci3
    ha_dvd ha_cop hb_dvd hb_cop hc_dvd hc_cop

end Papers.arxiv_2102_10876
