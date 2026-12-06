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

public import Papers.arxiv_2102_10876.CoprimeCRT
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Papers.arxiv_2102_10876.CoprimeSieve

/-!
# Unit Scaling to Pairwise Coprime Parameters for Dihedral Four-Valent Cayley Graphs

This module establishes the number-theoretic unit-scaling theorem underlying the classification
of four-valent normal edge-transitive Cayley graphs of dihedral groups $D_{2n}$ in Case (iii) of
Theorem 1.4 (``, `main.tex`, lines 801–821), from
Behnam Khosravi and Cheryl E. Praeger, *Normal edge-transitive Cayley graphs and Frattini-like
subgroups* (`arXiv:2102.10876v1`), formalized under standard Lean axioms.

When $A_0 = \mathrm{Aut}(D_{2n}; C) \cong \mathbb{Z}_2 \times \mathbb{Z}_2$ acts regularly on a
four-element inverse-closed generating set $C = \{b, ba^{i_0}, ba^{j_0}, ba^{k_0}\}$ with
$\gcd(i_0, n), \gcd(j_0, n), \gcd(k_0, n) > 1$, the generating condition
$D_{2n} = \langle b, a^{i_0}, a^{j_0} \rangle$ yields $\gcd(i_0, j_0, n) = 1$, which need not
make $(i_0, j_0, k_0)$ pairwise coprime in $\mathbb{N}$ prior to automorphism conjugacy (as shown
at $n = 42$ with $(i_0, j_0, k_0) = (15, 35, 8)$, where $\gcd(15, 35) = 5$). Applying a dihedral
automorphism $\tau_u$ with $\gcd(u, n) = 1$ scales $(i_0, j_0, k_0)$ modulo $n$ to
$((i_0 u) \bmod n, (j_0 u) \bmod n, (k_0 u) \bmod n)$ while preserving all congruences of
Example 4.5 (``). Combining the Chinese Remainder Theorem reduction of
`CoprimeCRT` with the small-factor search and interval prime sieve of `CoprimeSieve`, we prove
under standard Lean axioms that such a unit $u$ always exists making the scaled triple pairwise
coprime in $\mathbb{N}$.

## Main declarations

* `Papers.arxiv_2102_10876.exists_coprime_unit_scaling_of_isKleinFourModTriple` and
  `Papers.arxiv_2102_10876.exists_coprime_unit_scaling`: existence of a unit $1 \le u < n$ with
  $\gcd(u, n) = 1$ scaling $(i_0, j_0, k_0)$ modulo $n$ to a pairwise coprime triple satisfying
  all conditions of Example 4.5.
* `Papers.arxiv_2102_10876.kleinFourModTriple_forty_two_not_coprime` and
  `Papers.arxiv_2102_10876.kleinFourModTriple_forty_two_scaled`: concrete $n = 42$ witness
  $(15, 35, 8)$ with $\gcd(15, 35) = 5$ and its unit-scaled pairwise coprime image $(33, 7, 40)$
  at $u = 5$.

## Source correspondence

* `main.tex`, Example 4.5 (``, lines 700–712),
  Remark 4.6 (``, lines 714–719), and Theorem 1.4 Case (iii)
  (``, lines 801–821).

## Formalization Notes

Addresses the intermediate $\gcd(i, j, n) = 1$ vs. $\gcd(i, j) = 1$ step in the proof of
Theorem 1.4 Case (iii) (`main.tex`, lines 802–803; see
`README.md#formalization-notes`): `kleinFourModTriple_forty_two_not_coprime` records the
$n = 42$ counterexample to the intermediate step, and `exists_coprime_unit_scaling` provides the
unit-scaling repair.
-/

@[expose] public section

namespace Papers.arxiv_2102_10876

/-! ### Section 1: Large-Factor Regime ($L \ge 59$) -/

private theorem exists_z_coprime_pair {L M L₀ base₁ base₂ : ℕ}
    (hL : 59 ≤ L) (hM_pos : 0 < M) (hM_ub : M ≤ (L - 1) * (L - 2)) (hcML : Nat.Coprime M L)
    (hL₀_dvd : L₀ ∣ L) (hL₀_rad : ∀ p, p.Prime → p ∣ L → p ∣ L₀)
    (hb1_pos : 0 < base₁) (hb1_lt : base₁ < M * L)
    (hb2_pos : 0 < base₂) (hb2_lt : base₂ < M * L) (hb_ne : base₁ ≠ base₂)
    (hL₀_b1 : L₀ ∣ base₁) (hL₀_b2 : L₀ ∣ base₂)
    (hdiff_cop : Nat.Coprime (max base₁ base₂ - min base₁ base₂) M) :
    ∃ z' : ℕ, z' < L ∧ Nat.Coprime z' L ∧
      Nat.Coprime ((base₁ + z' * M) % (M * L)) L₀ ∧
      Nat.Coprime ((base₂ + z' * M) % (M * L)) L₀ ∧
      Nat.Coprime ((base₁ + z' * M) % (M * L)) ((base₂ + z' * M) % (M * L)) := by
  classical
  set n := M * L
  set A := min base₁ base₂
  set B := max base₁ base₂
  have hAB : 0 < A ∧ A < B ∧ B < n := by
    dsimp [A, B, n]
    rcases lt_or_gt_of_ne hb_ne with h | h
    · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]; exact ⟨hb1_pos, h, hb2_lt⟩
    · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]; exact ⟨hb2_pos, h, hb1_lt⟩
  have hL₀_A : L₀ ∣ A := by
    dsimp [A]; rcases min_choice base₁ base₂ with h | h <;> rw [h] <;> assumption
  have hL₀_B : L₀ ∣ B := by
    dsimp [B]; rcases max_choice base₁ base₂ with h | h <;> rw [h] <;> assumption
  have hL₀_n : L₀ ∣ n := hL₀_dvd.trans (dvd_mul_left L M)
  set b₁ := (n - B - 1) / M
  set b₂ := (n - A - 1) / M
  have hb12_le : b₁ ≤ b₂ := Nat.div_le_div_right (by omega)
  have hb2_lt_L : b₂ < L :=
    (Nat.div_lt_iff_lt_mul hM_pos).mpr (by rw [mul_comm L M]; dsimp [n]; omega)
  set W_in := b₂ - b₁
  set W_out := L - W_in
  -- Polynomial bound: (L + 2) * M < L ^ 3 for L ≥ 59
  have hpoly_L3 : (L + 2) * M < L ^ 3 := by
    set d := L - 59
    have hL_eq : L = 59 + d := by omega
    have h1 : L - 1 = 58 + d := by omega
    have h2 : L - 2 = 57 + d := by omega
    calc (L + 2) * M ≤ (L + 2) * ((L - 1) * (L - 2)) := Nat.mul_le_mul_left _ hM_ub
      _ = (61 + d) * ((58 + d) * (57 + d)) := by rw [h1, h2, hL_eq]; ring
      _ < (59 + d) ^ 3 := by
          have hid : (59 + d) ^ 3 =
              (61 + d) * ((58 + d) * (57 + d)) + (3713 + 122 * d + d ^ 2) := by ring
          rw [hid]; omega
      _ = L ^ 3 := by rw [hL_eq]
  -- Choose inner vs outer interval
  have hinter : ∃ (z₀ : ℤ) (W K : ℕ),
      (L + 1) / 2 ≤ W ∧ 0 < K ∧ L₀ ∣ K ∧ Nat.Coprime K M ∧ 2 * K < L ^ 3 ∧
      ∀ z : ℤ, z₀ ≤ z → z < z₀ + W →
        let z' := (z % (L : ℤ)).toNat
        z' < L ∧ (((A + z' * M) % n : ℕ) : ℤ) = A + z * M ∧
          Nat.gcd ((A + z' * M) % n) ((B + z' * M) % n) ∣ K := by
    by_cases hwin : L ≤ 2 * W_in
    · refine ⟨((b₁ + 1 : ℕ) : ℤ), W_in, n - (B - A), by omega, by omega,
        Nat.dvd_sub hL₀_n (Nat.dvd_sub hL₀_B hL₀_A), ?_, ?_, fun z hz_lo hz_hi => ?_⟩
      · refine Nat.coprime_of_dvd fun p hp hpK hpM => ?_
        have hpn : p ∣ n := hpM.trans (dvd_mul_right M L)
        have hpBA : p ∣ B - A := by
          have hsum : (n - (B - A)) + (B - A) = n := Nat.sub_add_cancel (by omega)
          exact (Nat.dvd_add_right hpK).mp (hsum.symm ▸ hpn)
        have hp1 : p ∣ Nat.gcd (B - A) M := Nat.dvd_gcd hpBA hpM
        rw [hdiff_cop.gcd_eq_one] at hp1; exact hp.not_dvd_one hp1
      · have hBA_gt : (W_in - 1) * M < B - A := by
          have h1 : n - B - 1 < (b₁ + 1) * M := by
            have hd : b₁ * M + (n - B - 1) % M = n - B - 1 := by
              simpa [b₁, mul_comm] using Nat.div_add_mod (n - B - 1) M
            have hr := Nat.mod_lt (n - B - 1) hM_pos
            linarith
          have h2 : b₂ * M ≤ n - A - 1 := by
            simpa [b₂, mul_comm] using Nat.mul_div_le (n - A - 1) M
          have h3 : (W_in - 1) * M + (b₁ + 1) * M = b₂ * M := by
            rw [← add_mul, show (W_in - 1) + (b₁ + 1) = b₂ by dsimp [W_in]; omega]
          omega
        have hK_le : n - (B - A) ≤ (L + 1 - W_in) * M := by
          have hW_le : W_in ≤ L := le_of_lt (lt_of_le_of_lt (Nat.sub_le b₂ b₁) hb2_lt_L)
          have hW_ge : 1 ≤ W_in := by omega
          have hsum : (L + 1 - W_in) * M + (W_in - 1) * M = n := by
            rw [← add_mul, Nat.sub_add_sub_cancel (by omega) hW_ge, Nat.add_sub_cancel,
              mul_comm L M]
          omega
        have h2K : 2 * (n - (B - A)) ≤ (L + 2) * M := by
          have hcoeff : 2 * (L + 1 - W_in) ≤ L + 2 := by omega
          calc 2 * (n - (B - A)) ≤ 2 * ((L + 1 - W_in) * M) := Nat.mul_le_mul_left 2 hK_le
            _ = (2 * (L + 1 - W_in)) * M := (mul_assoc _ _ _).symm
            _ ≤ (L + 2) * M := Nat.mul_le_mul_right M hcoeff
        exact lt_of_le_of_lt h2K hpoly_L3
      · dsimp only
        have hz_nonneg : 0 ≤ z := le_trans (Nat.cast_nonneg _) hz_lo
        have hz_lt_L : z < L := by
          have htop : ((b₁ + 1 : ℕ) : ℤ) + W_in = (b₂ : ℤ) + 1 := by
            dsimp [W_in]; omega
          omega
        have hmod_z : z % (L : ℤ) = z := Int.emod_eq_of_lt hz_nonneg hz_lt_L
        set z' := (z % (L : ℤ)).toNat
        have hz'_z : (z' : ℤ) = z := by dsimp [z']; rw [hmod_z]; exact Int.toNat_of_nonneg hz_nonneg
        have hz'_bounds : b₁ + 1 ≤ z' ∧ z' ≤ b₂ := by
          have htop : ((b₁ + 1 : ℕ) : ℤ) + W_in = (b₂ : ℤ) + 1 := by dsimp [W_in]; omega
          omega
        have hAz_lt : A + z' * M < n := by
          have : z' * M ≤ n - A - 1 :=
            le_trans (Nat.mul_le_mul_right M hz'_bounds.2)
              (by simpa [mul_comm] using Nat.mul_div_le (n - A - 1) M)
          omega
        have hBz_ge : n ≤ B + z' * M := by
          have : n - B - 1 < z' * M := by
            have hlt : b₁ * M + (n - B - 1) % M = n - B - 1 := by
              simpa [mul_comm] using Nat.div_add_mod (n - B - 1) M
            have hrem := Nat.mod_lt (n - B - 1) hM_pos
            have hmul : (b₁ + 1) * M ≤ z' * M := Nat.mul_le_mul_right M hz'_bounds.1
            linarith
          omega
        have hBz_lt2n : B + z' * M < 2 * n := by
          have : z' * M < L * M := Nat.mul_lt_mul_of_pos_right (by omega) hM_pos
          dsimp [n] at *; linarith
        have huA : (A + z' * M) % n = A + z' * M := Nat.mod_eq_of_lt hAz_lt
        have huB : (B + z' * M) % n = B + z' * M - n := by
          rw [Nat.mod_eq_sub_mod hBz_ge, Nat.mod_eq_of_lt (by omega)]
        refine ⟨by omega, by rw [huA]; push_cast; rw [hz'_z], ?_⟩
        rw [huA, huB]
        have hdiff : (A + z' * M) - (B + z' * M - n) = n - (B - A) := by omega
        rw [← hdiff]
        exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    · push Not at hwin
      refine ⟨(b₂ + 1 : ℤ) - L, W_out, B - A, by dsimp [W_out]; omega, by omega,
        Nat.dvd_sub hL₀_B hL₀_A, hdiff_cop, ?_, fun z hz_lo hz_hi => ?_⟩
      · have hBA_lt : B - A < (W_in + 1) * M := by
          have h1 : n - A - 1 < (b₂ + 1) * M := by
            have hd : b₂ * M + (n - A - 1) % M = n - A - 1 := by
              simpa [b₂, mul_comm] using Nat.div_add_mod (n - A - 1) M
            have hr := Nat.mod_lt (n - A - 1) hM_pos
            linarith
          have h2 : b₁ * M ≤ n - B - 1 := by
            simpa [b₁, mul_comm] using Nat.mul_div_le (n - B - 1) M
          have h3 : (W_in + 1) * M + b₁ * M = (b₂ + 1) * M := by
            rw [← add_mul, show (W_in + 1) + b₁ = b₂ + 1 by dsimp [W_in]; omega]
          omega
        have h2K : 2 * (B - A) ≤ (L + 2) * M := by
          have hcoeff : 2 * (W_in + 1) ≤ L + 2 := by omega
          calc 2 * (B - A) ≤ 2 * ((W_in + 1) * M) := Nat.mul_le_mul_left 2 (le_of_lt hBA_lt)
            _ = (2 * (W_in + 1)) * M := (mul_assoc _ _ _).symm
            _ ≤ (L + 2) * M := Nat.mul_le_mul_right M hcoeff
        exact lt_of_le_of_lt h2K hpoly_L3
      · dsimp only
        have hz_hi' : z ≤ b₁ := by dsimp [W_out, W_in] at hz_hi; omega
        set z' := (z % (L : ℤ)).toNat
        have hL_zpos : (0 : ℤ) < L := by omega
        have hz'_lt : z' < L := by
          have h1 := Int.emod_nonneg z hL_zpos.ne'
          have h2 := Int.emod_lt_of_pos z hL_zpos
          have hcast : (z' : ℤ) = z % (L : ℤ) := Int.toNat_of_nonneg h1
          omega
        by_cases hz0 : 0 ≤ z
        · have hmod_z : z % (L : ℤ) = z := Int.emod_eq_of_lt hz0 (by omega)
          have hz'_z : (z' : ℤ) = z := by dsimp [z']; rw [hmod_z]; exact Int.toNat_of_nonneg hz0
          have hz'_le_b1 : z' ≤ b₁ := by omega
          have hBz_lt : B + z' * M < n := by
            have : z' * M ≤ n - B - 1 :=
              le_trans (Nat.mul_le_mul_right M hz'_le_b1)
                (by simpa [mul_comm] using Nat.mul_div_le (n - B - 1) M)
            omega
          have huA : (A + z' * M) % n = A + z' * M := Nat.mod_eq_of_lt (by omega)
          have huB : (B + z' * M) % n = B + z' * M := Nat.mod_eq_of_lt hBz_lt
          refine ⟨hz'_lt, by rw [huA]; push_cast; rw [hz'_z], ?_⟩
          rw [huA, huB, show B - A = (B + z' * M) - (A + z' * M) by omega]
          exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        · push Not at hz0
          have hb2_nn : (0 : ℤ) ≤ (b₂ : ℕ) := Nat.cast_nonneg _
          have hzL_nn : 0 ≤ z + L := by linarith
          have hzL_lt : z + L < L := by linarith
          have hmod_z : z % (L : ℤ) = z + L := by
            have h1 : (z + L) % (L : ℤ) = z % (L : ℤ) := Int.add_emod_right z L
            rw [← h1, Int.emod_eq_of_lt hzL_nn hzL_lt]
          have hz'_z : (z' : ℤ) = z + L := by
            dsimp [z']; rw [hmod_z]; exact Int.toNat_of_nonneg hzL_nn
          have hz'_ge : b₂ + 1 ≤ z' := by
            have : ((b₂ + 1 : ℕ) : ℤ) ≤ (z' : ℤ) := by push_cast; linarith
            exact_mod_cast this
          have hAz_ge : n ≤ A + z' * M := by
            have : n - A - 1 < z' * M := by
              have hlt : b₂ * M + (n - A - 1) % M = n - A - 1 := by
                simpa [mul_comm] using Nat.div_add_mod (n - A - 1) M
              have hrem := Nat.mod_lt (n - A - 1) hM_pos
              have hmul : (b₂ + 1) * M ≤ z' * M := Nat.mul_le_mul_right M hz'_ge
              linarith
            omega
          have hBz_lt2n : B + z' * M < 2 * n := by
            have : z' * M < L * M := Nat.mul_lt_mul_of_pos_right hz'_lt hM_pos
            dsimp [n] at *; linarith
          have huA : (A + z' * M) % n = A + z' * M - n := by
            rw [Nat.mod_eq_sub_mod hAz_ge, Nat.mod_eq_of_lt (by omega)]
          have huB : (B + z' * M) % n = B + z' * M - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          refine ⟨hz'_lt, ?_, ?_⟩
          · rw [huA, Nat.cast_sub hAz_ge]; push_cast; rw [hz'_z]; dsimp [n]; ring
          · rw [huA, huB, show B - A = (B + z' * M - n) - (A + z' * M - n) by omega]
            exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  rcases hinter with ⟨z₀, W, K, hW, hK_pos, hL₀_K, hKM_cop, h2K, hz_spec⟩
  set P := K.primeFactors
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hprod_P_le : (∏ p ∈ P, p) ≤ K := Nat.le_of_dvd hK_pos (Nat.prod_primeFactors_dvd K)
  have h2prod_P : 2 * ∏ p ∈ P, p < L ^ 3 := lt_of_le_of_lt (Nat.mul_le_mul_left 2 hprod_P_le) h2K
  -- Define the single forbidden residue r p for each p ∈ P
  let invMOf : ℕ → ℕ := fun p =>
    if h : 0 < p ∧ Nat.Coprime M p then (exists_mul_modEq_one h.1 h.2).choose else 0
  let r : ℕ → ℤ := fun p =>
    if p ∣ L then 0 else -((A : ℤ) * (invMOf p : ℤ))
  obtain ⟨z, hz_lo, hz_hi, hz_avoid⟩ :=
    exists_int_in_interval_avoiding_residues z₀ P r hL hW hP_prime h2prod_P
  set z' := (z % (L : ℤ)).toNat
  obtain ⟨hz'_lt, huA_eq, hgcd_dvd_K⟩ := hz_spec z hz_lo hz_hi
  have hz'_mod_L : (z' : ℤ) ≡ z [ZMOD (L : ℤ)] := by
    dsimp [z']
    rw [Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))]
    exact Int.mod_modEq z L
  have hz'_cop_L : Nat.Coprime z' L := Nat.coprime_of_dvd fun p hp hpz' hpL => by
    have hpL₀ : p ∣ L₀ := hL₀_rad p hp hpL
    have hpK : p ∣ K := hpL₀.trans hL₀_K
    have hpP : p ∈ P := Nat.mem_primeFactors.mpr ⟨hp, hpK, hK_pos.ne'⟩
    have hrp : r p = 0 := by
      dsimp only [r]; exact ite_eq_left_iff.mpr fun h => absurd hpL h
    have hpz_mod : (z' : ℤ) ≡ z [ZMOD (p : ℤ)] := hz'_mod_L.of_dvd (Int.ofNat_dvd.mpr hpL)
    have hp_dvd_z : (p : ℤ) ∣ z - r p := by
      rw [hrp, sub_zero]
      have h1 : (p : ℤ) ∣ (z' : ℤ) := Int.ofNat_dvd.mpr hpz'
      have h2 : (p : ℤ) ∣ z - (z' : ℤ) := Int.modEq_iff_dvd.mp hpz_mod
      simpa using dvd_add h1 h2
    exact hz_avoid p hpP hp_dvd_z
  have hcop_base_L₀ : ∀ base : ℕ, L₀ ∣ base → Nat.Coprime ((base + z' * M) % n) L₀ := by
    intro base hL₀_b
    refine Nat.coprime_of_dvd fun p hp hp_u hp_L₀ => ?_
    have hp_L : p ∣ L := hp_L₀.trans hL₀_dvd
    have hp_n : p ∣ n := hp_L₀.trans hL₀_n
    have hp_b : p ∣ base := hp_L₀.trans hL₀_b
    have hm : (base + z' * M) % p = 0 := by
      have h1 : ((base + z' * M) % n) % p = (base + z' * M) % p := Nat.mod_mod_of_dvd _ hp_n
      rw [← h1, Nat.mod_eq_zero_of_dvd hp_u]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hp_b, zero_add, Nat.mod_mod] at hm
    rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hm) with hpz' | hpM
    · have hp1 : p ∣ Nat.gcd z' L := Nat.dvd_gcd hpz' hp_L
      rw [hz'_cop_L.gcd_eq_one] at hp1; exact hp.not_dvd_one hp1
    · have hp1 : p ∣ Nat.gcd M L := Nat.dvd_gcd hpM hp_L
      rw [hcML.gcd_eq_one] at hp1; exact hp.not_dvd_one hp1
  have hcop_AB : Nat.Coprime ((A + z' * M) % n) ((B + z' * M) % n) := by
    refine Nat.coprime_of_dvd fun p hp hpA hpB => ?_
    have hp_gcd : p ∣ Nat.gcd ((A + z' * M) % n) ((B + z' * M) % n) := Nat.dvd_gcd hpA hpB
    have hpK : p ∣ K := hp_gcd.trans hgcd_dvd_K
    have hpP : p ∈ P := Nat.mem_primeFactors.mpr ⟨hp, hpK, hK_pos.ne'⟩
    by_cases hpL : p ∣ L
    · have hpL₀ : p ∣ L₀ := hL₀_rad p hp hpL
      have hp1 : p ∣ Nat.gcd ((A + z' * M) % n) L₀ := Nat.dvd_gcd hpA hpL₀
      rw [(hcop_base_L₀ A hL₀_A).gcd_eq_one] at hp1; exact hp.not_dvd_one hp1
    · have hpM : Nat.Coprime M p := by
        refine (hp.coprime_iff_not_dvd.mpr fun hd => ?_).symm
        have hp1 : p ∣ Nat.gcd K M := Nat.dvd_gcd hpK hd
        rw [hKM_cop.gcd_eq_one] at hp1; exact hp.not_dvd_one hp1
      have hcond : 0 < p ∧ Nat.Coprime M p := ⟨hp.pos, hpM⟩
      have hinv_eq : invMOf p = (exists_mul_modEq_one hcond.1 hcond.2).choose := by
        dsimp only [invMOf]; split_ifs; rfl
      have hinvM : M * invMOf p ≡ 1 [MOD p] := by
        rw [hinv_eq]
        exact (exists_mul_modEq_one hcond.1 hcond.2).choose_spec.1
      have hrp : r p = -((A : ℤ) * (invMOf p : ℤ)) := by
        dsimp only [r]; exact ite_eq_right_iff.mpr fun h => absurd h hpL
      have hp_uA : (p : ℤ) ∣ (A : ℤ) + z * M := by rw [← huA_eq]; exact Int.ofNat_dvd.mpr hpA
      have hm1 : z * M ≡ -(A : ℤ) [ZMOD (p : ℤ)] :=
        Int.modEq_iff_dvd.mpr (by convert hp_uA.neg_right using 1; ring)
      have hm2 : z * ((M * invMOf p : ℕ) : ℤ) ≡ -((A : ℤ) * invMOf p) [ZMOD (p : ℤ)] := by
        simpa [Nat.cast_mul, mul_assoc] using hm1.mul_right (invMOf p : ℤ)
      have hm_inv : ((M * invMOf p : ℕ) : ℤ) ≡ (1 : ℕ) [ZMOD (p : ℤ)] :=
        Int.natCast_modEq_iff.mpr hinvM
      have hm3 : z ≡ r p [ZMOD (p : ℤ)] := by
        rw [hrp]; simpa using (hm_inv.symm.mul_left z).trans hm2
      exact hz_avoid p hpP (Int.modEq_iff_dvd.mp hm3.symm)
  refine ⟨z', hz'_lt, hz'_cop_L, hcop_base_L₀ base₁ hL₀_b1, hcop_base_L₀ base₂ hL₀_b2, ?_⟩
  dsimp [A, B] at hcop_AB
  rcases lt_or_gt_of_ne hb_ne with h | h
  · rwa [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)] at hcop_AB
  · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)] at hcop_AB
    exact hcop_AB.symm

private theorem typeA_large {g₁ g₂ g₃ : ℕ} (hg1 : 2 ≤ g₁) (hg12 : g₁ < g₂) (hg23 : g₂ < g₃)
    (hg3_ge : 59 ≤ g₃) (hc12 : Nat.Coprime g₁ g₂) (hc13 : Nat.Coprime g₁ g₃)
    (hc23 : Nat.Coprime g₂ g₃) :
    let n := g₁ * g₂ * g₃
    ∃ a b c : ℕ,
      (g₂ * g₃ ∣ a ∧ Nat.Coprime a g₁) ∧ (g₁ * g₃ ∣ b ∧ Nat.Coprime b g₂) ∧
      (g₁ * g₂ ∣ c ∧ Nat.Coprime c g₃) ∧
      Nat.Coprime ((b + c) % n) ((a + c) % n) ∧
      Nat.Coprime ((b + c) % n) ((a + b) % n) ∧
      Nat.Coprime ((a + c) % n) ((a + b) % n) := by
  set n := g₁ * g₂ * g₃; set L := g₃; set M := g₁ * g₂
  obtain ⟨inv1, hinv1, hcinv1⟩ := exists_mul_modEq_one (by omega) (hc12.symm.mul_left hc13.symm)
  obtain ⟨inv2, hinv2, hcinv2⟩ := exists_mul_modEq_one (by omega) (hc12.mul_left hc23.symm)
  set u₁ := (inv1 * L) % g₁; set u₂ := (inv2 * L) % g₂
  have hcu1 : Nat.Coprime u₁ g₁ := by
    have hm : u₁ ≡ inv1 * L [MOD g₁] := Nat.mod_modEq _ _
    unfold Nat.Coprime; rw [hm.gcd_eq]; exact hcinv1.mul_left hc13.symm
  have hcu2 : Nat.Coprime u₂ g₂ := by
    have hm : u₂ ≡ inv2 * L [MOD g₂] := Nat.mod_modEq _ _
    unfold Nat.Coprime; rw [hm.gcd_eq]; exact hcinv2.mul_left hc23.symm
  have hu1_pos : 0 < u₁ := Nat.pos_of_ne_zero fun h0 => by
    have := hcu1.gcd_eq_one; rw [h0, Nat.gcd_zero_left] at this; omega
  have hu2_pos : 0 < u₂ := Nat.pos_of_ne_zero fun h0 => by
    have := hcu2.gcd_eq_one; rw [h0, Nat.gcd_zero_left] at this; omega
  set a := u₁ * (g₂ * L); set b := u₂ * (g₁ * L)
  have hg2L_pos : 0 < g₂ * L := Nat.mul_pos (by omega) (by omega)
  have hg1L_pos : 0 < g₁ * L := Nat.mul_pos (by omega) (by omega)
  have ha_lt : a < M * L := by
    calc a < g₁ * (g₂ * L) := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by omega)) hg2L_pos
      _ = M * L := by ring
  have hb_lt : b < M * L := by
    calc b < g₂ * (g₁ * L) := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by omega)) hg1L_pos
      _ = M * L := by ring
  have ha_mod1 : a ≡ L [MOD g₁] := by
    calc a = u₁ * (g₂ * L) := rfl
      _ ≡ (inv1 * L) * (g₂ * L) [MOD g₁] := (Nat.mod_modEq _ _).mul_right _
      _ = ((g₂ * L) * inv1) * L := by ring
      _ ≡ 1 * L [MOD g₁] := hinv1.mul_right L
      _ = L := one_mul L
  have hb_mod2 : b ≡ L [MOD g₂] := by
    calc b = u₂ * (g₁ * L) := rfl
      _ ≡ (inv2 * L) * (g₁ * L) [MOD g₂] := (Nat.mod_modEq _ _).mul_right _
      _ = ((g₁ * L) * inv2) * L := by ring
      _ ≡ 1 * L [MOD g₂] := hinv2.mul_right L
      _ = L := one_mul L
  have hab_n : (a + b) % n = L := by
    have hm : a + b ≡ L [MOD g₁ * g₂ * L] := modEq_three_factors hc12 hc13 hc23
      (by simpa using ha_mod1.add (Nat.modEq_zero_iff_dvd.mpr ⟨u₂ * L, by ring⟩))
      (by simpa using (Nat.modEq_zero_iff_dvd.mpr ⟨u₁ * L, by ring⟩).add hb_mod2)
      (Nat.modEq_zero_iff_dvd.mpr ⟨u₁ * g₂ + u₂ * g₁, by ring⟩ |>.trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_refl L)).symm)
    have hM_gt1 : 1 < M := by
      calc 1 < 2 * 2 := by decide
        _ ≤ g₁ * g₂ := Nat.mul_le_mul hg1 (by omega)
    have hL_lt_n : L < n := by
      calc L = 1 * L := (one_mul L).symm
        _ < M * L := Nat.mul_lt_mul_of_pos_right hM_gt1 (by omega)
    exact Eq.trans hm (Nat.mod_eq_of_lt hL_lt_n)
  have hab_ne : b ≠ a := fun heq => by
    have hd1 : g₁ * L ∣ a := heq ▸ dvd_mul_left (g₁ * L) u₂
    have hg1_u1 : g₁ ∣ u₁ * g₂ := by
      have : g₁ * L ∣ (u₁ * g₂) * L := by simpa [a, mul_assoc] using hd1
      exact (Nat.mul_dvd_mul_iff_right (by omega : 0 < L)).mp this
    have hg1_u : g₁ ∣ u₁ := hc12.dvd_of_dvd_mul_right hg1_u1
    exact absurd (Nat.le_of_dvd hu1_pos hg1_u) (not_le_of_gt (Nat.mod_lt _ (by omega)))
  have hdiff_cop : Nat.Coprime (max b a - min b a) M := by
    have hcop_d : ∀ d : ℕ, d ∣ max b a - min b a → (d ∣ g₁ → d ∣ 1) ∧ (d ∣ g₂ → d ∣ 1) := by
      intro d hd
      have hd_int : (d : ℤ) ∣ (a : ℤ) - b := by
        rcases le_total b a with hle | hle
        · rw [max_eq_right hle, min_eq_left hle] at hd
          simpa [Int.ofNat_sub hle] using Int.ofNat_dvd.mpr hd
        · rw [max_eq_left hle, min_eq_right hle] at hd
          have hsub : (d : ℤ) ∣ (b : ℤ) - a := by
            simpa [Int.ofNat_sub hle] using Int.ofNat_dvd.mpr hd
          exact (show -((b : ℤ) - a) = (a : ℤ) - b by ring) ▸ hsub.neg_right
      refine ⟨fun hdg1 => ?_, fun hdg2 => ?_⟩
      · have hdb : (d : ℤ) ∣ b := Int.ofNat_dvd.mpr (hdg1.trans ⟨u₂ * L, by ring⟩)
        have hda : d ∣ a := Int.ofNat_dvd.mp (by simpa using dvd_add hd_int hdb)
        have h1 : d ∣ Nat.gcd a g₁ := Nat.dvd_gcd hda hdg1
        rwa [(hcu1.mul_left (hc12.symm.mul_left hc13.symm)).gcd_eq_one] at h1
      · have hda : (d : ℤ) ∣ a := Int.ofNat_dvd.mpr (hdg2.trans ⟨u₁ * L, by ring⟩)
        have hdb : d ∣ b := Int.ofNat_dvd.mp (by simpa using dvd_sub hda hd_int)
        have h1 : d ∣ Nat.gcd b g₂ := Nat.dvd_gcd hdb hdg2
        rwa [(hcu2.mul_left (hc12.mul_left hc23.symm)).gcd_eq_one] at h1
    refine Nat.coprime_of_dvd fun p hp hp_diff hpM => ?_
    rcases hp.dvd_mul.mp hpM with hpg1 | hpg2
    · exact hp.not_dvd_one ((hcop_d p hp_diff).1 hpg1)
    · exact hp.not_dvd_one ((hcop_d p hp_diff).2 hpg2)
  have hM_ub : M ≤ (L - 1) * (L - 2) := by
    rw [mul_comm (L - 1) (L - 2)]
    exact Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨z', _, hz'_cop, hcop_bL, hcop_aL, hcop_ba⟩ :=
    exists_z_coprime_pair hg3_ge (Nat.mul_pos (by omega) (by omega))
      hM_ub (hc13.mul_left hc23) (dvd_refl L)
      (fun _ _ h => h) (Nat.mul_pos hu2_pos hg1L_pos) hb_lt
      (Nat.mul_pos hu1_pos hg2L_pos) ha_lt hab_ne
      ⟨u₂ * g₁, by ring⟩ ⟨u₁ * g₂, by ring⟩ hdiff_cop
  refine ⟨a, b, z' * M, ⟨dvd_mul_left _ _, hcu1.mul_left (hc12.symm.mul_left hc13.symm)⟩,
    ⟨dvd_mul_left _ _, hcu2.mul_left (hc12.mul_left hc23.symm)⟩,
    ⟨dvd_mul_left _ _, hz'_cop.mul_left (hc13.mul_left hc23)⟩, ?_⟩
  rw [hab_n]
  exact ⟨hcop_ba, hcop_bL, hcop_aL⟩

private theorem typeB_large {G₁ Fa Fb : ℕ} (h4 : 4 ∣ G₁) (hG1_pos : 4 ≤ G₁)
    (hFa_ge : 3 ≤ Fa) (hFa_odd : Fa % 2 = 1) (hFab : Fa < Fb) (hFb_odd : Fb % 2 = 1)
    (hmax_ge : 59 ≤ max G₁ Fb)
    (hc1a : Nat.Coprime G₁ Fa) (hc1b : Nat.Coprime G₁ Fb) (hcab : Nat.Coprime Fa Fb) :
    let n := G₁ * Fa * Fb
    ∃ a b c : ℕ,
      (Fa * Fb ∣ a ∧ Nat.Coprime a G₁) ∧ (G₁ * Fb ∣ b ∧ Nat.Coprime b Fa) ∧
      (G₁ * Fa ∣ c ∧ Nat.Coprime c Fb) ∧
      Nat.Coprime ((n / 2 + b + c) % n) ((a + c) % n) ∧
      Nat.Coprime ((n / 2 + b + c) % n) ((a + n / 2 + b) % n) ∧
      Nat.Coprime ((a + c) % n) ((a + n / 2 + b) % n) := by
  set n := G₁ * Fa * Fb
  have hG1_rad : ∀ p, p.Prime → p ∣ G₁ → p ∣ G₁ / 2 := fun p hp hpG1 => by
    rcases h4 with ⟨q, hq⟩
    have h1 : G₁ / 2 = 2 * q := by omega
    have h2 : G₁ = 2 * (2 * q) := by omega
    rw [h1]; rw [h2] at hpG1
    rcases hp.dvd_mul.mp hpG1 with hp2 | hp2q
    · exact hp2.trans (dvd_mul_right 2 q)
    · exact hp2q
  have hh_eq : n / 2 = (G₁ / 2) * Fa * Fb := by
    rcases h4 with ⟨q, hq⟩
    have h1 : G₁ / 2 = 2 * q := by omega
    have h2 : n = 2 * ((2 * q) * Fa * Fb) := by dsimp [n]; rw [hq]; ring
    rw [h1, h2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hh_mod_G1 : n / 2 ≡ G₁ / 2 [MOD G₁] := by
    rw [hh_eq, mul_assoc]
    have hab_odd : (Fa * Fb) % 2 = 1 := by rw [Nat.mul_mod, hFa_odd, hFb_odd]
    rcases (show ∃ t, Fa * Fb = 2 * t + 1 from ⟨(Fa * Fb) / 2, by omega⟩) with ⟨t, ht⟩
    rcases h4 with ⟨q, hq⟩
    have h1 : G₁ / 2 = 2 * q := by omega
    rw [ht, h1, show (2 * q) * (2 * t + 1) = G₁ * t + 2 * q by rw [hq]; ring, Nat.ModEq,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 * q < G₁)]
  by_cases hG1_lt_Fb : G₁ < Fb
  · -- Subcase B1: L = Fb ≥ 59 (odd), fix (a + n/2 + b) % n = Fb, vary c = z' * (G₁ * Fa)
    have hFb_ge : 59 ≤ Fb := by rw [max_eq_right (le_of_lt hG1_lt_Fb)] at hmax_ge; exact hmax_ge
    set L := Fb; set M := G₁ * Fa
    have hcop_LG1 : Nat.Coprime (L + G₁ / 2) G₁ := Nat.coprime_of_dvd fun p hp hp_sum hpG1 => by
      have hp_half : p ∣ G₁ / 2 := hG1_rad p hp hpG1
      have hpL : p ∣ L := (Nat.dvd_add_left hp_half).mp hp_sum
      have hp1 : p ∣ Nat.gcd G₁ L := Nat.dvd_gcd hpG1 hpL
      rw [hc1b.gcd_eq_one] at hp1; exact hp.not_dvd_one hp1
    obtain ⟨inv1, hinv1, hcinv1⟩ := exists_mul_modEq_one (by omega) (hc1a.symm.mul_left hc1b.symm)
    obtain ⟨inva, hinva, hcinva⟩ := exists_mul_modEq_one (by omega) (hc1a.mul_left hcab.symm)
    set u₁ := (inv1 * (L + G₁ / 2)) % G₁; set ua := (inva * L) % Fa
    have hcu1 : Nat.Coprime u₁ G₁ := by
      have hm : u₁ ≡ inv1 * (L + G₁ / 2) [MOD G₁] := Nat.mod_modEq _ _
      unfold Nat.Coprime; rw [hm.gcd_eq]; exact hcinv1.mul_left hcop_LG1
    have hcua : Nat.Coprime ua Fa := by
      have hm : ua ≡ inva * L [MOD Fa] := Nat.mod_modEq _ _
      unfold Nat.Coprime; rw [hm.gcd_eq]; exact hcinva.mul_left hcab.symm
    have hu1_pos : 0 < u₁ := Nat.pos_of_ne_zero fun h0 => by
      have := hcu1.gcd_eq_one; rw [h0, Nat.gcd_zero_left] at this; omega
    have hua_pos : 0 < ua := Nat.pos_of_ne_zero fun h0 => by
      have := hcua.gcd_eq_one; rw [h0, Nat.gcd_zero_left] at this; omega
    set a := u₁ * (Fa * L); set b := ua * (G₁ * L)
    have ha_mod1 : a ≡ L + G₁ / 2 [MOD G₁] := by
      calc a = u₁ * (Fa * L) := rfl
        _ ≡ (inv1 * (L + G₁ / 2)) * (Fa * L) [MOD G₁] := (Nat.mod_modEq _ _).mul_right _
        _ = ((Fa * L) * inv1) * (L + G₁ / 2) := by ring
        _ ≡ 1 * (L + G₁ / 2) [MOD G₁] := hinv1.mul_right _
        _ = L + G₁ / 2 := one_mul _
    have hb_moda : b ≡ L [MOD Fa] := by
      calc b = ua * (G₁ * L) := rfl
        _ ≡ (inva * L) * (G₁ * L) [MOD Fa] := (Nat.mod_modEq _ _).mul_right _
        _ = ((G₁ * L) * inva) * L := by ring
        _ ≡ 1 * L [MOD Fa] := hinva.mul_right L
        _ = L := one_mul L
    have h2_half : G₁ / 2 + G₁ / 2 = G₁ := by rcases h4 with ⟨q, rfl⟩; omega
    have hahb_n : (a + n / 2 + b) % n = L := by
      have hm1 : a + n / 2 + b ≡ L [MOD G₁] := by
        have hb0 : b ≡ 0 [MOD G₁] := Nat.modEq_zero_iff_dvd.mpr ⟨ua * L, by ring⟩
        calc a + n / 2 + b ≡ (L + G₁ / 2) + G₁ / 2 + 0 [MOD G₁] :=
              (ha_mod1.add hh_mod_G1).add hb0
          _ = L + G₁ := by rw [add_zero, add_assoc, h2_half]
          _ ≡ L [MOD G₁] := by rw [Nat.ModEq, Nat.add_mod_right]
      have hm2 : a + n / 2 + b ≡ L [MOD Fa] := by
        have ha0 : a ≡ 0 [MOD Fa] := Nat.modEq_zero_iff_dvd.mpr ⟨u₁ * L, by ring⟩
        have hh0 : n / 2 ≡ 0 [MOD Fa] :=
          Nat.modEq_zero_iff_dvd.mpr ⟨(G₁ / 2) * L, by rw [hh_eq]; ring⟩
        simpa using (ha0.add hh0).add hb_moda
      have hm3 : a + n / 2 + b ≡ L [MOD L] :=
        (Nat.modEq_zero_iff_dvd.mpr ⟨u₁ * Fa + (G₁ / 2) * Fa + ua * G₁, by
          rw [hh_eq]; ring⟩).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl L)).symm
      have hm := modEq_three_factors hc1a hc1b hcab hm1 hm2 hm3
      have hM_gt1 : 1 < M := by
        calc 1 < 4 * 3 := by decide
          _ ≤ G₁ * Fa := Nat.mul_le_mul hG1_pos hFa_ge
      have hL_lt_n : L < n := by
        calc L = 1 * L := (one_mul L).symm
          _ < M * L := Nat.mul_lt_mul_of_pos_right hM_gt1 (by omega)
      exact Eq.trans hm (Nat.mod_eq_of_lt hL_lt_n)
    set base₁ := (n / 2 + b) % n
    have hb1_mod1 : base₁ ≡ G₁ / 2 [MOD G₁] := by
      have hG1_n : G₁ ∣ n := dvd_mul_of_dvd_left (dvd_mul_right G₁ Fa) Fb
      exact (Nat.mod_modEq _ n).of_dvd hG1_n |>.trans
        (by simpa using hh_mod_G1.add (Nat.modEq_zero_iff_dvd.mpr ⟨ua * L, by ring⟩))
    have hb1_moda : base₁ ≡ L [MOD Fa] := by
      have hFa_n : Fa ∣ n := dvd_mul_of_dvd_left (dvd_mul_left Fa G₁) Fb
      exact (Nat.mod_modEq _ n).of_dvd hFa_n |>.trans
        (by
          simpa using
            (Nat.modEq_zero_iff_dvd.mpr ⟨(G₁ / 2) * L, by rw [hh_eq]; ring⟩).add hb_moda)
    have hb1_pos : 0 < base₁ := Nat.pos_of_ne_zero fun h0 => by
      have hm := hb1_mod1
      rw [h0, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : G₁ / 2 < G₁)] at hm
      rcases h4 with ⟨q, hq⟩; omega
    have hFaL_pos : 0 < Fa * L := Nat.mul_pos (by omega) (by omega)
    have hn_pos : 0 < n := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have ha_lt : a < M * L := by
      calc a < G₁ * (Fa * L) := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by omega)) hFaL_pos
        _ = M * L := by ring
    have hb1_L : L ∣ base₁ :=
      (Nat.dvd_mod_iff (dvd_mul_left L M)).mpr
        ⟨(G₁ / 2) * Fa + ua * G₁, by rw [hh_eq]; ring⟩
    have hdiff_mod1 : (a : ℤ) - base₁ ≡ L [ZMOD (G₁ : ℤ)] := by
      have hz1 := Int.natCast_modEq_iff.mpr ha_mod1
      have hz2 := Int.natCast_modEq_iff.mpr hb1_mod1
      simpa [Nat.cast_add] using hz1.sub hz2
    have hdiff_moda : (base₁ : ℤ) - a ≡ L [ZMOD (Fa : ℤ)] := by
      have hz1 := Int.natCast_modEq_iff.mpr hb1_moda
      have hz2 : (a : ℤ) ≡ 0 [ZMOD (Fa : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr ⟨(u₁ * L : ℕ), by dsimp [a]; ring⟩
      simpa using hz1.sub hz2
    have hba_ne : base₁ ≠ a := fun heq => by
      have hm := hdiff_mod1; rw [heq, sub_self] at hm
      have hd : G₁ ∣ L := Int.ofNat_dvd.mp (Int.modEq_iff_dvd.mp hm)
      have hp1 : G₁ ∣ Nat.gcd G₁ L := Nat.dvd_gcd (dvd_refl G₁) hd
      rw [hc1b.gcd_eq_one] at hp1
      have := Nat.le_of_dvd (by decide) hp1; omega
    have hdiff_cop : Nat.Coprime (max base₁ a - min base₁ a) M := by
      refine Nat.coprime_of_dvd fun p hp hp_d hpM => ?_
      have hd_abs : (p : ℤ) ∣ (a : ℤ) - base₁ := by
        rcases le_total base₁ a with hle | hle
        · rw [max_eq_right hle, min_eq_left hle] at hp_d
          simpa [Int.ofNat_sub hle] using Int.ofNat_dvd.mpr hp_d
        · rw [max_eq_left hle, min_eq_right hle] at hp_d
          have hsub : (p : ℤ) ∣ (base₁ : ℤ) - a := by
            simpa [Int.ofNat_sub hle] using Int.ofNat_dvd.mpr hp_d
          exact (show -((base₁ : ℤ) - a) = (a : ℤ) - base₁ by ring) ▸ hsub.neg_right
      rcases hp.dvd_mul.mp hpM with hpG1 | hpFa
      · have hm_p : (a : ℤ) - base₁ ≡ L [ZMOD (p : ℤ)] :=
          hdiff_mod1.of_dvd (Int.ofNat_dvd.mpr hpG1)
        have hpL : p ∣ L :=
          Int.ofNat_dvd.mp (by simpa using dvd_add hd_abs (Int.modEq_iff_dvd.mp hm_p))
        have hp1 : p ∣ Nat.gcd G₁ L := Nat.dvd_gcd hpG1 hpL
        rw [hc1b.gcd_eq_one] at hp1; exact hp.not_dvd_one hp1
      · have hm_p : (base₁ : ℤ) - a ≡ L [ZMOD (p : ℤ)] :=
          hdiff_moda.of_dvd (Int.ofNat_dvd.mpr hpFa)
        have hpL : p ∣ L := Int.ofNat_dvd.mp (by
          convert dvd_add hd_abs.neg_right (Int.modEq_iff_dvd.mp hm_p) using 1; ring)
        have hp1 : p ∣ Nat.gcd Fa L := Nat.dvd_gcd hpFa hpL
        rw [hcab.gcd_eq_one] at hp1; exact hp.not_dvd_one hp1
    have hM_ub : M ≤ (L - 1) * (L - 2) := Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨z', _, hz'_cop, hcop_1L, hcop_2L, hcop_12⟩ :=
      exists_z_coprime_pair hFb_ge (Nat.mul_pos (by omega) (by omega)) hM_ub
        (hc1b.mul_left hcab) (dvd_refl L) (fun _ _ h => h)
        hb1_pos (Nat.mod_lt _ hn_pos)
        (Nat.mul_pos hu1_pos hFaL_pos) ha_lt hba_ne
        hb1_L ⟨u₁ * Fa, by ring⟩ hdiff_cop
    refine ⟨a, b, z' * M, ⟨dvd_mul_left _ _, hcu1.mul_left (hc1a.symm.mul_left hc1b.symm)⟩,
      ⟨dvd_mul_left _ _, hcua.mul_left (hc1a.mul_left hcab.symm)⟩,
      ⟨dvd_mul_left _ _, hz'_cop.mul_left (hc1b.mul_left hcab)⟩, ?_⟩
    have hrew1 : (n / 2 + b + z' * M) % n = (base₁ + z' * M) % (M * L) := by
      dsimp [base₁, n, M, L]; rw [Nat.mod_add_mod]
    rw [hahb_n, hrew1]
    exact ⟨hcop_12, hcop_1L, hcop_2L⟩
  · -- Subcase B2: L = G₁ ≥ 60 (4 ∣ G₁), fix (n/2 + b + c) % n = G₁ / 2, vary a = z' * (Fa * Fb)
    push Not at hG1_lt_Fb
    have hG1_ge : 59 ≤ G₁ := by rw [max_eq_left hG1_lt_Fb] at hmax_ge; exact hmax_ge
    set L := G₁; set L₀ := G₁ / 2; set M := Fa * Fb
    have hL₀_dvd : L₀ ∣ L := by rcases h4 with ⟨q, rfl⟩; exact ⟨2, by dsimp [L₀]; omega⟩
    have hc_L₀_Fa : Nat.Coprime L₀ Fa := Nat.Coprime.coprime_dvd_left hL₀_dvd hc1a
    have hc_L₀_Fb : Nat.Coprime L₀ Fb := Nat.Coprime.coprime_dvd_left hL₀_dvd hc1b
    obtain ⟨inva, hinva, hcinva⟩ := exists_mul_modEq_one (by omega) (hc1a.mul_left hcab.symm)
    obtain ⟨invb, hinvb, hcinvb⟩ := exists_mul_modEq_one (by omega) (hc1b.mul_left hcab)
    set ua := (inva * L₀) % Fa; set ub := (invb * L₀) % Fb
    have hcua : Nat.Coprime ua Fa := by
      have hm : ua ≡ inva * L₀ [MOD Fa] := Nat.mod_modEq _ _
      unfold Nat.Coprime; rw [hm.gcd_eq]; exact hcinva.mul_left hc_L₀_Fa
    have hcub : Nat.Coprime ub Fb := by
      have hm : ub ≡ invb * L₀ [MOD Fb] := Nat.mod_modEq _ _
      unfold Nat.Coprime; rw [hm.gcd_eq]; exact hcinvb.mul_left hc_L₀_Fb
    have hua_pos : 0 < ua := Nat.pos_of_ne_zero fun h0 => by
      have := hcua.gcd_eq_one; rw [h0, Nat.gcd_zero_left] at this; omega
    have hub_pos : 0 < ub := Nat.pos_of_ne_zero fun h0 => by
      have := hcub.gcd_eq_one; rw [h0, Nat.gcd_zero_left] at this; omega
    set b := ua * (L * Fb); set c := ub * (L * Fa)
    have hb_moda : b ≡ L₀ [MOD Fa] := by
      calc b = ua * (L * Fb) := rfl
        _ ≡ (inva * L₀) * (L * Fb) [MOD Fa] := (Nat.mod_modEq _ _).mul_right _
        _ = ((L * Fb) * inva) * L₀ := by ring
        _ ≡ 1 * L₀ [MOD Fa] := hinva.mul_right L₀
        _ = L₀ := one_mul L₀
    have hc_modb : c ≡ L₀ [MOD Fb] := by
      calc c = ub * (L * Fa) := rfl
        _ ≡ (invb * L₀) * (L * Fa) [MOD Fb] := (Nat.mod_modEq _ _).mul_right _
        _ = ((L * Fa) * invb) * L₀ := by ring
        _ ≡ 1 * L₀ [MOD Fb] := hinvb.mul_right L₀
        _ = L₀ := one_mul L₀
    have hM_pos : 0 < M := Nat.mul_pos (by omega) (by omega)
    have hLFa_pos : 0 < L * Fa := Nat.mul_pos (by omega) (by omega)
    have hn_pos : 0 < n := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hhbc_n : (n / 2 + b + c) % n = L₀ := by
      have hm1 : n / 2 + b + c ≡ L₀ [MOD L] := by
        simpa using (hh_mod_G1.add (Nat.modEq_zero_iff_dvd.mpr ⟨ua * Fb, by ring⟩)).add
          (Nat.modEq_zero_iff_dvd.mpr ⟨ub * Fa, by ring⟩)
      have hm2 : n / 2 + b + c ≡ L₀ [MOD Fa] := by
        simpa using ((Nat.modEq_zero_iff_dvd.mpr ⟨L₀ * Fb, by rw [hh_eq]; ring⟩).add hb_moda).add
          (Nat.modEq_zero_iff_dvd.mpr ⟨ub * L, by ring⟩)
      have hm3 : n / 2 + b + c ≡ L₀ [MOD Fb] := by
        simpa using ((Nat.modEq_zero_iff_dvd.mpr ⟨L₀ * Fa, by rw [hh_eq]; ring⟩).add
          (Nat.modEq_zero_iff_dvd.mpr ⟨ua * L, by ring⟩)).add hc_modb
      have hm := modEq_three_factors hc1a hc1b hcab hm1 hm2 hm3
      have hL₀_lt_n : L₀ < n := by
        calc L₀ < L := by rcases h4 with ⟨q, rfl⟩; dsimp [L₀, L]; omega
          _ ≤ L * M := Nat.le_mul_of_pos_right _ hM_pos
          _ = n := by dsimp [n, L, M]; ring
      exact Eq.trans hm (Nat.mod_eq_of_lt hL₀_lt_n)
    set base₂ := (n / 2 + b) % n
    have hb2_modL : base₂ ≡ L₀ [MOD L] := by
      have hL_n : L ∣ n := dvd_mul_of_dvd_left (dvd_mul_right L Fa) Fb
      exact (Nat.mod_modEq _ n).of_dvd hL_n |>.trans
        (by simpa using hh_mod_G1.add (Nat.modEq_zero_iff_dvd.mpr ⟨ua * Fb, by ring⟩))
    have hb2_moda : base₂ ≡ L₀ [MOD Fa] := by
      have hFa_n : Fa ∣ n := dvd_mul_of_dvd_left (dvd_mul_left Fa L) Fb
      exact (Nat.mod_modEq _ n).of_dvd hFa_n |>.trans
        (by simpa using (Nat.modEq_zero_iff_dvd.mpr ⟨L₀ * Fb, by rw [hh_eq]; ring⟩).add hb_moda)
    have hb2_modb : base₂ ≡ 0 [MOD Fb] :=
      Nat.modEq_zero_iff_dvd.mpr
        ((Nat.dvd_mod_iff (dvd_mul_left Fb (L * Fa))).mpr
          ⟨L₀ * Fa + ua * L, by rw [hh_eq]; ring⟩)
    have hb2_pos : 0 < base₂ := Nat.pos_of_ne_zero fun h0 => by
      have hm := hb2_modL
      rw [h0, Nat.ModEq, Nat.zero_mod,
        Nat.mod_eq_of_lt (by rcases h4 with ⟨q, hq⟩; dsimp [L₀, L]; omega : L₀ < L)] at hm
      rcases h4 with ⟨q, hq⟩; dsimp [L₀] at hm; omega
    have hc_lt : c < M * L := by
      calc c < Fb * (L * Fa) := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by omega)) hLFa_pos
        _ = M * L := by ring
    have hc_ne_b2 : c ≠ base₂ := fun heq => by
      have hm : base₂ ≡ 0 [MOD L] := heq ▸ Nat.modEq_zero_iff_dvd.mpr ⟨ub * Fa, by ring⟩
      have hm' := hb2_modL.symm.trans hm
      rw [Nat.ModEq, Nat.zero_mod,
        Nat.mod_eq_of_lt (by rcases h4 with ⟨q, hq⟩; dsimp [L₀, L]; omega : L₀ < L)] at hm'
      omega
    have hL₀_c : L₀ ∣ c := hL₀_dvd.trans ⟨ub * Fa, by ring⟩
    have hL₀_b2 : L₀ ∣ base₂ :=
      (Nat.dvd_mod_iff (hL₀_dvd.trans (dvd_mul_of_dvd_left (dvd_mul_right L Fa) Fb))).mpr
        (dvd_add ⟨Fa * Fb, by rw [hh_eq]; ring⟩ (hL₀_dvd.trans ⟨ua * Fb, by ring⟩))
    have hdiff_cop : Nat.Coprime (max c base₂ - min c base₂) M := by
      refine Nat.coprime_of_dvd fun p hp hp_d hpM => ?_
      have hd_abs : (p : ℤ) ∣ (base₂ : ℤ) - c := by
        rcases le_total c base₂ with hle | hle
        · rw [max_eq_right hle, min_eq_left hle] at hp_d
          simpa [Int.ofNat_sub hle] using Int.ofNat_dvd.mpr hp_d
        · rw [max_eq_left hle, min_eq_right hle] at hp_d
          have hsub : (p : ℤ) ∣ (c : ℤ) - base₂ := by
            simpa [Int.ofNat_sub hle] using Int.ofNat_dvd.mpr hp_d
          exact (show -((c : ℤ) - base₂) = (base₂ : ℤ) - c by ring) ▸ hsub.neg_right
      rcases hp.dvd_mul.mp hpM with hpFa | hpFb
      · have hp_c : (p : ℤ) ∣ c := Int.ofNat_dvd.mpr (hpFa.trans ⟨ub * L, by ring⟩)
        have hp_b2 : p ∣ base₂ := Int.ofNat_dvd.mp (by simpa using dvd_add hd_abs hp_c)
        have hm := hb2_moda.of_dvd hpFa
        rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hp_b2] at hm
        have hpL₀ : p ∣ L₀ := Nat.dvd_of_mod_eq_zero hm.symm
        have hp1 : p ∣ Nat.gcd L₀ Fa := Nat.dvd_gcd hpL₀ hpFa
        rw [hc_L₀_Fa.gcd_eq_one] at hp1; exact hp.not_dvd_one hp1
      · have hp_b2 : (p : ℤ) ∣ base₂ :=
          Int.ofNat_dvd.mpr (Nat.modEq_zero_iff_dvd.mp (hb2_modb.of_dvd hpFb))
        have hp_c : p ∣ c := Int.ofNat_dvd.mp (by simpa using dvd_sub hp_b2 hd_abs)
        have hm := hc_modb.of_dvd hpFb
        rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hp_c] at hm
        have hpL₀ : p ∣ L₀ := Nat.dvd_of_mod_eq_zero hm.symm
        have hp1 : p ∣ Nat.gcd L₀ Fb := Nat.dvd_gcd hpL₀ hpFb
        rw [hc_L₀_Fb.gcd_eq_one] at hp1; exact hp.not_dvd_one hp1
    have hn_ML : n = M * L := by dsimp [n, M, L]; ring
    have hM_ub : M ≤ (L - 1) * (L - 2) := by
      rcases h4 with ⟨q, hq⟩
      rw [mul_comm (L - 1) (L - 2)]
      exact Nat.mul_le_mul (by dsimp [L]; omega) (by dsimp [L]; omega)
    obtain ⟨z', _, hz'_cop, hcop_cL₀, hcop_b2L₀, hcop_cb2⟩ :=
      exists_z_coprime_pair hG1_ge hM_pos hM_ub
        (hc1a.symm.mul_left hc1b.symm) hL₀_dvd hG1_rad
        (Nat.mul_pos hub_pos hLFa_pos) hc_lt
        hb2_pos (hn_ML ▸ Nat.mod_lt _ hn_pos) hc_ne_b2
        hL₀_c hL₀_b2 hdiff_cop
    refine ⟨z' * M, b, c, ⟨dvd_mul_left _ _, hz'_cop.mul_left (hc1a.symm.mul_left hc1b.symm)⟩,
      ⟨dvd_mul_left _ _, hcua.mul_left (hc1a.mul_left hcab.symm)⟩,
      ⟨dvd_mul_left _ _, hcub.mul_left (hc1b.mul_left hcab)⟩, ?_⟩
    have hrew1 : (z' * M + c) % n = (c + z' * M) % (M * L) := by rw [add_comm, hn_ML]
    have hrew2 : (z' * M + n / 2 + b) % n = (base₂ + z' * M) % (M * L) := by
      dsimp [base₂]
      rw [show z' * M + n / 2 + b = (n / 2 + b) + z' * M by ring, ← hn_ML, Nat.mod_add_mod]
    rw [hhbc_n, hrew1, hrew2]
    exact ⟨hcop_cL₀.symm, hcop_b2L₀.symm, hcop_cb2⟩

/-! ### Section 2: Main Unit-Scaling Theorems and Concrete $n = 42$ Witness -/

private def HasCoprimeUnitScaling (n i₀ j₀ k₀ : ℕ) : Prop :=
  ∃ u : ℕ, 1 ≤ u ∧ u < n ∧ Nat.Coprime u n ∧
    Nat.Coprime ((i₀ * u) % n) ((j₀ * u) % n) ∧
    Nat.Coprime ((i₀ * u) % n) ((k₀ * u) % n) ∧
    Nat.Coprime ((j₀ * u) % n) ((k₀ * u) % n)

private theorem hasCoprimeUnitScaling_swap12 {n i₀ j₀ k₀ : ℕ}
    (h : HasCoprimeUnitScaling n j₀ i₀ k₀) : HasCoprimeUnitScaling n i₀ j₀ k₀ := by
  rcases h with ⟨u, hu1, hu2, huc, hc12, hc13, hc23⟩
  exact ⟨u, hu1, hu2, huc, hc12.symm, hc23, hc13⟩

private theorem hasCoprimeUnitScaling_swap23 {n i₀ j₀ k₀ : ℕ}
    (h : HasCoprimeUnitScaling n i₀ k₀ j₀) : HasCoprimeUnitScaling n i₀ j₀ k₀ := by
  rcases h with ⟨u, hu1, hu2, huc, hc12, hc13, hc23⟩
  exact ⟨u, hu1, hu2, huc, hc13, hc12, hc23.symm⟩

private theorem exists_coprime_unit_typeA_sorted {n i₀ j₀ k₀ ℓ m : ℕ}
    (h : IsKleinFourModTriple n i₀ j₀ k₀ ℓ m)
    (hn_eq : Nat.gcd i₀ n * Nat.gcd j₀ n * Nat.gcd k₀ n = n)
    (hg12 : Nat.gcd i₀ n < Nat.gcd j₀ n) (hg23 : Nat.gcd j₀ n < Nat.gcd k₀ n) :
    HasCoprimeUnitScaling n i₀ j₀ k₀ := by
  have hcop := klein_gcd_pairwise h
  have hg3_ℓ : Nat.gcd k₀ n ∣ ℓ + 1 := by
    rcases klein_two_factorization h with ⟨_, hd⟩ | ⟨h2n, _⟩
    · exact hd
    · exfalso; rw [hn_eq] at h2n; have := h.1; omega
  have hg1_ge2 : 2 ≤ Nat.gcd i₀ n := by have := h.2.2.2.1.1; omega
  obtain ⟨a, b, c, ha, hb, hc, hxy, hxz, hyz⟩ :=
    if hlt : Nat.gcd k₀ n < 59 then
      typeA_small hg1_ge2 hg12 hg23 hlt hcop.1 hcop.2.1 hcop.2.2
    else
      typeA_large hg1_ge2 hg12 hg23 (by omega) hcop.1 hcop.2.1 hcop.2.2
  rw [hn_eq] at hxy hxz hyz
  obtain ⟨u, hu1, hu2, huc, hi, hj, hk⟩ :=
    klein_typeA_unit h hn_eq hg3_ℓ ha.1 ha.2 hb.1 hb.2 hc.1 hc.2
  exact ⟨u, hu1, hu2, huc, by rwa [hi, hj], by rwa [hi, hk], by rwa [hj, hk]⟩

private theorem exists_coprime_unit_typeA {n i₀ j₀ k₀ ℓ m : ℕ}
    (h : IsKleinFourModTriple n i₀ j₀ k₀ ℓ m)
    (hn_eq : Nat.gcd i₀ n * Nat.gcd j₀ n * Nat.gcd k₀ n = n) :
    HasCoprimeUnitScaling n i₀ j₀ k₀ := by
  have hmax3 : ∀ {n i₀ j₀ k₀ ℓ m : ℕ}, IsKleinFourModTriple n i₀ j₀ k₀ ℓ m →
      Nat.gcd i₀ n * Nat.gcd j₀ n * Nat.gcd k₀ n = n →
      Nat.gcd i₀ n ≤ Nat.gcd k₀ n → Nat.gcd j₀ n ≤ Nat.gcd k₀ n →
      HasCoprimeUnitScaling n i₀ j₀ k₀ := by
    intro n i₀ j₀ k₀ ℓ m h hn_eq h13 h23
    have hcop := klein_gcd_pairwise h
    have hne : ∀ {x y : ℕ}, 1 < x → Nat.Coprime x y → x ≠ y := fun hx hc heq => by
      subst heq; rw [Nat.Coprime, Nat.gcd_self] at hc; omega
    rcases h.2.2.2.1 with ⟨hg1, hg2, hg3⟩
    have h13_lt : Nat.gcd i₀ n < Nat.gcd k₀ n := lt_of_le_of_ne h13 (hne hg1 hcop.2.1)
    have h23_lt : Nat.gcd j₀ n < Nat.gcd k₀ n := lt_of_le_of_ne h23 (hne hg2 hcop.2.2)
    rcases lt_or_gt_of_ne (hne hg1 hcop.1) with h12 | h21
    · exact exists_coprime_unit_typeA_sorted h hn_eq h12 h23_lt
    · exact hasCoprimeUnitScaling_swap12
        (exists_coprime_unit_typeA_sorted (klein_swap12 h) (by linear_combination hn_eq) h21 h13_lt)
  set g₁ := Nat.gcd i₀ n; set g₂ := Nat.gcd j₀ n; set g₃ := Nat.gcd k₀ n
  by_cases h3 : g₁ ≤ g₃ ∧ g₂ ≤ g₃
  · exact hmax3 h hn_eq h3.1 h3.2
  · by_cases h2 : g₁ ≤ g₂ ∧ g₃ ≤ g₂
    · exact hasCoprimeUnitScaling_swap23
        (hmax3 (klein_swap23 h) (by linear_combination hn_eq) h2.1 h2.2)
    · have h1 : g₂ ≤ g₁ ∧ g₃ ≤ g₁ := by omega
      exact hasCoprimeUnitScaling_swap12 (hasCoprimeUnitScaling_swap23
        (hmax3 (klein_swap23 (klein_swap12 h)) (by linear_combination hn_eq) h1.1 h1.2))

private theorem exists_coprime_unit_typeB_sorted {n i₀ j₀ k₀ ℓ m : ℕ}
    (h : IsKleinFourModTriple n i₀ j₀ k₀ ℓ m)
    (hn_eq : 2 * (Nat.gcd i₀ n * Nat.gcd j₀ n * Nat.gcd k₀ n) = n)
    (h2_g1 : 2 ∣ Nat.gcd i₀ n) (hg23 : Nat.gcd j₀ n < Nat.gcd k₀ n) :
    HasCoprimeUnitScaling n i₀ j₀ k₀ := by
  have hcop := klein_gcd_pairwise h
  set g₁ := Nat.gcd i₀ n; set g₂ := Nat.gcd j₀ n; set g₃ := Nat.gcd k₀ n
  set G₁ := 2 * g₁
  have hn_G : G₁ * g₂ * g₃ = n := by dsimp [G₁]; linear_combination hn_eq
  have h4_G1 : 4 ∣ G₁ := by rcases h2_g1 with ⟨q, hq⟩; exact ⟨q, by dsimp [G₁]; rw [hq]; ring⟩
  have hG1_ge4 : 4 ≤ G₁ := by
    rcases h4_G1 with ⟨q, hq⟩; have := h.2.2.2.1.1; dsimp [G₁] at *; omega
  have hg2_odd : g₂ % 2 = 1 := by
    by_contra hev
    have hd : 2 ∣ Nat.gcd g₁ g₂ := Nat.dvd_gcd h2_g1 (by omega)
    rw [hcop.1] at hd; omega
  have hg3_odd : g₃ % 2 = 1 := by
    by_contra hev
    have hd : 2 ∣ Nat.gcd g₁ g₃ := Nat.dvd_gcd h2_g1 (by omega)
    rw [hcop.2.1] at hd; omega
  have hg2_ge3 : 3 ≤ g₂ := by have := h.2.2.2.1.2.1; omega
  have hc_G12 : Nat.Coprime G₁ g₂ :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).mul_left hcop.1
  have hc_G13 : Nat.Coprime G₁ g₃ :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).mul_left hcop.2.1
  obtain ⟨a, b, c, ha, hb, hc, hxy, hxz, hyz⟩ :=
    if hlt : max G₁ g₃ < 59 then
      typeB_small h4_G1 hG1_ge4 (lt_of_le_of_lt (le_max_left _ _) hlt) hg2_ge3 hg2_odd hg23
        hg3_odd (lt_of_le_of_lt (le_max_right _ _) hlt) hc_G12 hc_G13 hcop.2.2
    else
      typeB_large h4_G1 hG1_ge4 hg2_ge3 hg2_odd hg23 hg3_odd (by omega) hc_G12 hc_G13 hcop.2.2
  rw [hn_G] at hxy hxz hyz
  obtain ⟨u, hu1, hu2, huc, hi, hj, hk⟩ :=
    klein_typeB_unit h hn_eq h2_g1 ha.1 ha.2 hb.1 hb.2 hc.1 hc.2
  exact ⟨u, hu1, hu2, huc, by rwa [hi, hj], by rwa [hi, hk], by rwa [hj, hk]⟩

private theorem exists_coprime_unit_typeB {n i₀ j₀ k₀ ℓ m : ℕ}
    (h : IsKleinFourModTriple n i₀ j₀ k₀ ℓ m)
    (hn_eq : 2 * (Nat.gcd i₀ n * Nat.gcd j₀ n * Nat.gcd k₀ n) = n)
    (h2_or : 2 ∣ Nat.gcd i₀ n ∨ 2 ∣ Nat.gcd j₀ n ∨ 2 ∣ Nat.gcd k₀ n) :
    HasCoprimeUnitScaling n i₀ j₀ k₀ := by
  have hfirst : ∀ {n i₀ j₀ k₀ ℓ m : ℕ}, IsKleinFourModTriple n i₀ j₀ k₀ ℓ m →
      2 * (Nat.gcd i₀ n * Nat.gcd j₀ n * Nat.gcd k₀ n) = n → 2 ∣ Nat.gcd i₀ n →
      HasCoprimeUnitScaling n i₀ j₀ k₀ := by
    intro n i₀ j₀ k₀ ℓ m h hn_eq h2_1
    have hcop := klein_gcd_pairwise h
    have hne : Nat.gcd j₀ n ≠ Nat.gcd k₀ n := fun heq => by
      have hc := hcop.2.2; rw [heq, Nat.Coprime, Nat.gcd_self] at hc
      have := h.2.2.2.1.2.2; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact exists_coprime_unit_typeB_sorted h hn_eq h2_1 hlt
    · exact hasCoprimeUnitScaling_swap23
        (exists_coprime_unit_typeB_sorted (klein_swap23 h) (by linear_combination hn_eq) h2_1 hgt)
  rcases h2_or with h2_1 | h2_2 | h2_3
  · exact hfirst h hn_eq h2_1
  · exact hasCoprimeUnitScaling_swap12
      (hfirst (klein_swap12 h) (by linear_combination hn_eq) h2_2)
  · exact hasCoprimeUnitScaling_swap23 (hasCoprimeUnitScaling_swap12
      (hfirst (klein_swap12 (klein_swap23 h)) (by linear_combination hn_eq) h2_3))

/-- Every modular Klein four-group triple `(n, i₀, j₀, k₀, ℓ, m)` admits a unit `1 ≤ u < n`
coprime to `n` whose scaled residues `((i₀ * u) % n, (j₀ * u) % n, (k₀ * u) % n)` are pairwise
coprime in `ℕ` while preserving all bounds, nontrivial common divisors with `n`, and involution
congruences. -/
theorem exists_coprime_unit_scaling_of_isKleinFourModTriple {n i₀ j₀ k₀ ℓ m : ℕ}
    (h : IsKleinFourModTriple n i₀ j₀ k₀ ℓ m) :
    ∃ u : ℕ, 1 ≤ u ∧ u < n ∧ Nat.Coprime u n ∧
      let i := (i₀ * u) % n
      let j := (j₀ * u) % n
      let k := (k₀ * u) % n
      (1 < i ∧ i < n ∧ 1 < j ∧ j < n ∧ 1 < k ∧ k < n) ∧
      (Nat.Coprime i j ∧ Nat.Coprime i k ∧ Nat.Coprime j k) ∧
      (1 < Nat.gcd i n ∧ 1 < Nat.gcd j n ∧ 1 < Nat.gcd k n) ∧
      (k % n = (j * ℓ + i) % n ∧ k % n = (i * m + j) % n ∧
        (i * (ℓ + 1)) % n = 0 ∧ (j * (m + 1)) % n = 0) := by
  have hus : HasCoprimeUnitScaling n i₀ j₀ k₀ := by
    rcases klein_two_factorization h with ⟨hn_eq, _⟩ | ⟨hn_eq, h2_or⟩
    · exact exists_coprime_unit_typeA h hn_eq
    · exact exists_coprime_unit_typeB h hn_eq h2_or
  rcases hus with ⟨u, hu1, hu2, huc, hcij, hcik, hcjk⟩
  obtain ⟨hbds, hgcds, hcong⟩ := scale_preserves_congruences h huc
  exact ⟨u, hu1, hu2, huc, hbds, ⟨hcij, hcik, hcjk⟩, hgcds, hcong⟩

/-- Explicit-binder form of `exists_coprime_unit_scaling_of_isKleinFourModTriple`: given
`5 ≤ n` and distinct exponents `1 < i₀, j₀, k₀ < n` sharing nontrivial factors with `n` with
`gcd(gcd(i₀, j₀), n) = 1` and satisfying the regular Klein four-group congruences for involutions
`ℓ, m`, there exists a unit `1 ≤ u < n` coprime to `n` scaling `(i₀, j₀, k₀)` modulo `n` to a
pairwise coprime triple in `ℕ` satisfying the same bounds, divisor conditions, and congruences. -/
theorem exists_coprime_unit_scaling {n i₀ j₀ k₀ ℓ m : ℕ}
    (hn : 5 ≤ n)
    (hi_gt : 1 < i₀) (hi_lt : i₀ < n)
    (hj_gt : 1 < j₀) (hj_lt : j₀ < n)
    (hk_gt : 1 < k₀) (hk_lt : k₀ < n)
    (hij : i₀ ≠ j₀) (hik : i₀ ≠ k₀) (hjk : j₀ ≠ k₀)
    (hgi : 1 < Nat.gcd i₀ n) (hgj : 1 < Nat.gcd j₀ n) (hgk : 1 < Nat.gcd k₀ n)
    (hgcd : Nat.gcd (Nat.gcd i₀ j₀) n = 1)
    (hℓ_sq : (ℓ * ℓ) % n = 1) (hm_sq : (m * m) % n = 1)
    (hℓ_ne : ℓ % n ≠ 1) (hm_ne : m % n ≠ 1) (hℓm_ne : (ℓ * m) % n ≠ 1)
    (hk_ℓ : k₀ % n = (j₀ * ℓ + i₀) % n) (hk_m : k₀ % n = (i₀ * m + j₀) % n)
    (hi_ann : (i₀ * (ℓ + 1)) % n = 0) (hj_ann : (j₀ * (m + 1)) % n = 0) :
    ∃ u : ℕ, 1 ≤ u ∧ u < n ∧ Nat.Coprime u n ∧
      let i := (i₀ * u) % n
      let j := (j₀ * u) % n
      let k := (k₀ * u) % n
      (1 < i ∧ i < n ∧ 1 < j ∧ j < n ∧ 1 < k ∧ k < n) ∧
      (Nat.Coprime i j ∧ Nat.Coprime i k ∧ Nat.Coprime j k) ∧
      (1 < Nat.gcd i n ∧ 1 < Nat.gcd j n ∧ 1 < Nat.gcd k n) ∧
      (k % n = (j * ℓ + i) % n ∧ k % n = (i * m + j) % n ∧
        (i * (ℓ + 1)) % n = 0 ∧ (j * (m + 1)) % n = 0) :=
  exists_coprime_unit_scaling_of_isKleinFourModTriple
    ⟨hn, ⟨hi_gt, hi_lt, hj_gt, hj_lt, hk_gt, hk_lt⟩, ⟨hij, hik, hjk⟩, ⟨hgi, hgj, hgk⟩, hgcd,
      ⟨hℓ_sq, hm_sq⟩, ⟨hℓ_ne, hm_ne, hℓm_ne⟩, ⟨hk_ℓ, hk_m⟩, ⟨hi_ann, hj_ann⟩⟩

/-- Concrete $n = 42$ witness `(i₀, j₀, k₀, ℓ, m) = (15, 35, 8, 13, 29)` satisfying all hypotheses
of `IsKleinFourModTriple` with `gcd(15, 35) = 5`, demonstrating that `gcd(gcd(i₀, j₀), n) = 1`
alone does not force `Nat.Coprime i₀ j₀` prior to scaling by a unit modulo `n`. -/
theorem kleinFourModTriple_forty_two_not_coprime :
    IsKleinFourModTriple 42 15 35 8 13 29 ∧ Nat.gcd 15 35 = 5 ∧ ¬ Nat.Coprime 15 35 := by
  decide

/-- Scaling the $n = 42$ witness `(15, 35, 8)` by the unit `u = 5` (`gcd(5, 42) = 1`) produces
`(33, 7, 40)`, which is pairwise coprime in `ℕ` and satisfies all modular Klein four-group
conditions with the same involutions `(ℓ, m) = (13, 29)`. -/
theorem kleinFourModTriple_forty_two_scaled :
    1 ≤ 5 ∧ 5 < 42 ∧ Nat.Coprime 5 42 ∧
      ((15 * 5) % 42, (35 * 5) % 42, (8 * 5) % 42) = (33, 7, 40) ∧
      Nat.Coprime 33 7 ∧ Nat.Coprime 33 40 ∧ Nat.Coprime 7 40 ∧
      IsKleinFourModTriple 42 33 7 40 13 29 := by
  decide

end Papers.arxiv_2102_10876
