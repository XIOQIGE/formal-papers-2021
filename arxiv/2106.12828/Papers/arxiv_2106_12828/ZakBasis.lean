module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Lampel, Alex Alvarado, Frans M. J.
   Willems, "Orthogonal Time Frequency Space Modulation: A Discrete Zak Transform Approach",
   arXiv:2106.12828 (v1), https://arxiv.org/abs/2106.12828, DOI:
   https://doi.org/10.3390/e24121704. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12828.ZakRelations

/-!
# Orthonormal Discrete Zak Expansion Basis

Formalization of Example 2 (`ex:IDZT`) from Section 2.2 of `arXiv:2106.12828v1`: the orthonormal
Zak basis `{v_{n₀,k₀}}` (repaired with `KL`-periodization and `-lL` shift sign matching the
paper's `fig:impuls_train` and `eq:IDZT_seq1`), its DZT delta property, orthonormality under
`seqInner`, and basis expansion of `KL`-periodic sequences.

## Main declarations

* `zakBasis`, `zakBasis_def`, `zakBasis_periodic`, `zakBasis_eval_shift`: orthonormal Zak basis
  sequences `v_{n₀,k₀}` and their evaluation on the lattice.
* `dzt_zakBasis`, `seqInner_zakBasis`, `eq_sum_dzt_mul_zakBasis`: DZT delta property,
  orthonormality, and Zak-basis expansion.

## Source correspondence

* `DZT.tex`: `ex:IDZT` (`eq:exIDZT1`, `eq:IDZT_seq1`, `eq:exIDZT2`, `fig:impuls_train`).

## Formalization Notes

* `DZT.tex:154,157,165` swap `L = 4` and `K = 6`; `DZT.tex:172` omits `KL`-periodization and
  flips the shift sign (`+ l L` for `- l L`).
-/

public section

open scoped BigOperators ComplexConjugate Real

namespace Papers.arxiv_2106_12828

private lemma eq_of_dvd_sub' {M : ℤ} (hM : 0 < M) {a b : ℤ} (ha0 : 0 ≤ a) (haM : a < M)
    (hb0 : 0 ≤ b) (hbM : b < M) (hd : M ∣ a - b) : a = b := by
  obtain ⟨q, hq⟩ := hd
  by_contra hne
  have hq0 : q ≠ 0 := by
    intro h0; subst h0; simp only [mul_zero] at hq; exact hne (sub_eq_zero.mp hq)
  rcases Int.lt_or_lt_of_ne hq0 with hneg | hpos
  · have hq1 : q ≤ -1 := by omega
    nlinarith
  · have hq1 : 1 ≤ q := by omega
    nlinarith

section ZakBasisSection

/-- Orthonormal Zak expansion basis sequence `v_{n₀, k₀}[n']` (`DZT.tex:172`, `ex:IDZT`,
repaired with `KL`-periodic delta and shift `-lL` matching `eq:IDZT_seq1` / `fig:impuls_train`). -/
noncomputable def zakBasis (L K : ℕ) (n₀ k₀ n' : ℤ) : ℂ :=
  (Real.sqrt K : ℂ)⁻¹ * ∑ l ∈ Finset.range K,
    periodicDelta (K * L) (n' - n₀ - (l : ℤ) * (L : ℤ)) *
      Complex.exp (2 * Real.pi * Complex.I * (k₀ : ℂ) * (l : ℂ) / (K : ℂ))

theorem zakBasis_def (L K : ℕ) (n₀ k₀ n' : ℤ) :
    zakBasis L K n₀ k₀ n' = (Real.sqrt K : ℂ)⁻¹ * ∑ l ∈ Finset.range K,
      periodicDelta (K * L) (n' - n₀ - (l : ℤ) * (L : ℤ)) *
        Complex.exp (2 * Real.pi * Complex.I * (k₀ : ℂ) * (l : ℂ) / (K : ℂ)) := by rfl

theorem zakBasis_periodic (L K : ℕ) (n₀ k₀ : ℤ) :
    Function.Periodic (zakBasis L K n₀ k₀) (K * L : ℤ) := by
  intro n'
  simp only [zakBasis_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  have harg : n' + (K * L : ℤ) - n₀ - (l : ℤ) * (L : ℤ) =
      (n' - n₀ - (l : ℤ) * (L : ℤ)) + ((K * L : ℕ) : ℤ) := by
    push_cast; ring
  have hdvd : ((K * L : ℕ) : ℤ) ∣ (n' + (K * L : ℤ) - n₀ - (l : ℤ) * (L : ℤ)) ↔
      ((K * L : ℕ) : ℤ) ∣ (n' - n₀ - (l : ℤ) * (L : ℤ)) := by
    rw [harg]
    exact dvd_add_left (dvd_refl _)
  simp only [periodicDelta_apply, hdvd]

/-- Evaluation of `zakBasis` at `n₀ + l₀ * L` when `0 ≤ l₀ < K`. -/
theorem zakBasis_eval_shift {L K : ℕ} [NeZero L] [NeZero K] {n₀ : ℤ} {l₀ : ℕ}
    (hl₀ : l₀ < K) (k₀ : ℤ) :
    zakBasis L K n₀ k₀ (n₀ + (l₀ : ℤ) * (L : ℤ)) =
      (Real.sqrt K : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * (k₀ : ℂ) * (l₀ : ℂ) / (K : ℂ)) := by
  rw [zakBasis_def]
  congr 1
  have hKpos : (0 : ℤ) < K := Int.natCast_pos.mpr (NeZero.pos K)
  have hLpos : (0 : ℤ) < L := Int.natCast_pos.mpr (NeZero.pos L)
  have hterm : ∀ l ∈ Finset.range K,
      periodicDelta (K * L) (n₀ + (l₀ : ℤ) * (L : ℤ) - n₀ - (l : ℤ) * (L : ℤ)) *
        Complex.exp (2 * Real.pi * Complex.I * (k₀ : ℂ) * (l : ℂ) / (K : ℂ)) =
        if l = l₀ then Complex.exp (2 * Real.pi * Complex.I * (k₀ : ℂ) * (l₀ : ℂ) / (K : ℂ))
        else 0 := by
    intro l hl
    have hl_lt : l < K := Finset.mem_range.mp hl
    rw [show n₀ + (l₀ : ℤ) * (L : ℤ) - n₀ - (l : ℤ) * (L : ℤ) =
        ((l₀ : ℤ) - (l : ℤ)) * (L : ℤ) by ring, periodicDelta_apply]
    have hdvd_iff : ((K * L : ℕ) : ℤ) ∣ ((l₀ : ℤ) - (l : ℤ)) * (L : ℤ) ↔ l = l₀ := by
      rw [Nat.cast_mul, mul_dvd_mul_iff_right hLpos.ne']
      constructor
      · intro hd
        have heqZ := eq_of_dvd_sub' hKpos (Int.natCast_nonneg l₀) (Int.ofNat_lt.mpr hl₀)
          (Int.natCast_nonneg l) (Int.ofNat_lt.mpr hl_lt) hd
        exact_mod_cast heqZ.symm
      · intro heq; subst heq; simp
    by_cases h2 : l = l₀
    · subst h2
      have hd : ((K * L : ℕ) : ℤ) ∣ ((l : ℤ) - (l : ℤ)) * (L : ℤ) := by simp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
    · have hnd : ¬ ((K * L : ℕ) : ℤ) ∣ ((l₀ : ℤ) - (l : ℤ)) * (L : ℤ) :=
        mt hdvd_iff.mp h2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnd), zero_mul,
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hl₀]

/-- The DZT of `zakBasis L K n₀ k₀` on the fundamental rectangle is `δ[n - n₀] δ[k - k₀]`
(`DZT.tex:149, 160, 171`, `ex:IDZT`). -/
theorem dzt_zakBasis {L K : ℕ} [NeZero L] [NeZero K]
    {n₀ n : ℤ} (hn₀ : 0 ≤ n₀) (hn₀L : n₀ < L) (hn : 0 ≤ n) (hnL : n < L)
    {k₀ k : ℤ} (hk₀ : 0 ≤ k₀) (hk₀K : k₀ < K) (hk : 0 ≤ k) (hkK : k < K) :
    dzt L K (zakBasis L K n₀ k₀) n k =
      if n = n₀ ∧ k = k₀ then 1 else 0 := by
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hKpos : (0 : ℤ) < K := Int.natCast_pos.mpr (NeZero.pos K)
  have hLpos : (0 : ℤ) < L := Int.natCast_pos.mpr (NeZero.pos L)
  have hsq : (Real.sqrt K : ℂ)⁻¹ * (Real.sqrt K : ℂ)⁻¹ = (K : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg K),
      Complex.ofReal_natCast]
  rw [dzt_apply]
  by_cases hn_eq : n = n₀
  · subst hn_eq
    have hterm : ∀ l ∈ Finset.range K,
        zakBasis L K n k₀ (n + (l : ℤ) * (L : ℤ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ))) =
          (Real.sqrt K : ℂ)⁻¹ *
            Complex.exp (-(2 * Real.pi * Complex.I * ((k - k₀ : ℤ) : ℂ) * (l : ℂ) /
              (K : ℂ))) := by
      intro l hl
      rw [zakBasis_eval_shift (Finset.mem_range.mp hl) k₀, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc, hsq,
      sum_exp_neg_two_pi_I_mul_div K (k - k₀), periodicDelta_apply]
    have hdvd_iff : (K : ℤ) ∣ (k - k₀) ↔ k = k₀ := by
      constructor
      · intro hd; exact eq_of_dvd_sub' hKpos hk hkK hk₀ hk₀K hd
      · intro heq; subst heq; simp
    by_cases hk_eq : k = k₀
    · simp [hk_eq, inv_mul_cancel₀ hK]
    · simp [hk_eq, hdvd_iff.not.mpr hk_eq]
  · have hzero : ∀ l ∈ Finset.range K, zakBasis L K n₀ k₀ (n + (l : ℤ) * (L : ℤ)) = 0 := by
      intro l _
      rw [zakBasis_def]
      have hsum0 : ∑ l' ∈ Finset.range K,
          periodicDelta (K * L) (n + (l : ℤ) * (L : ℤ) - n₀ - (l' : ℤ) * (L : ℤ)) *
            Complex.exp (2 * Real.pi * Complex.I * (k₀ : ℂ) * (l' : ℂ) / (K : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun l' _ ↦ ?_
        have hndvd : ¬ ((K * L : ℕ) : ℤ) ∣ (n + (l : ℤ) * (L : ℤ) - n₀ - (l' : ℤ) * (L : ℤ)) := by
          intro hd
          have hL_dvd : (L : ℤ) ∣ (n - n₀) := by
            have hd' : (L : ℤ) ∣ (n + (l : ℤ) * (L : ℤ) - n₀ - (l' : ℤ) * (L : ℤ)) :=
              dvd_trans ⟨K, by push_cast; ring⟩ hd
            rw [show n - n₀ =
                (n + (l : ℤ) * (L : ℤ) - n₀ - (l' : ℤ) * (L : ℤ)) -
                  ((l : ℤ) - (l' : ℤ)) * (L : ℤ) by ring]
            exact dvd_sub hd' (dvd_mul_left _ _)
          exact hn_eq (eq_of_dvd_sub' hLpos hn hnL hn₀ hn₀L hL_dvd)
        simp only [periodicDelta_apply, hndvd, ↓reduceIte, zero_mul]
      rw [hsum0, mul_zero]
    have hsum_zero : ∑ l ∈ Finset.range K,
        zakBasis L K n₀ k₀ (n + (l : ℤ) * (L : ℤ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (K : ℂ))) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by rw [hzero l hl, zero_mul]
    rw [hsum_zero, mul_zero]
    simp [hn_eq]

/-- Orthonormality of the Zak basis `{v_{n,k} : 0 ≤ n < L, 0 ≤ k < K}` (`DZT.tex:174`). -/
theorem seqInner_zakBasis {L K : ℕ} [NeZero L] [NeZero K]
    {n₁ n₂ : ℤ} (hn₁ : 0 ≤ n₁) (hn₁L : n₁ < L) (hn₂ : 0 ≤ n₂) (hn₂L : n₂ < L)
    {k₁ k₂ : ℤ} (hk₁ : 0 ≤ k₁) (hk₁K : k₁ < K) (hk₂ : 0 ≤ k₂) (hk₂K : k₂ < K) :
    seqInner (K * L) (zakBasis L K n₁ k₁) (zakBasis L K n₂ k₂) =
      if n₁ = n₂ ∧ k₁ = k₂ then 1 else 0 := by
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hKpos : (0 : ℤ) < K := Int.natCast_pos.mpr (NeZero.pos K)
  have hLpos : (0 : ℤ) < L := Int.natCast_pos.mpr (NeZero.pos L)
  have hsq : (Real.sqrt K : ℂ)⁻¹ * star ((Real.sqrt K : ℂ)⁻¹) = (K : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg K), Complex.ofReal_natCast]
  have hpart :
      seqInner (K * L) (zakBasis L K n₁ k₁) (zakBasis L K n₂ k₂) =
      ∑ l ∈ Finset.range K, ∑ m ∈ Finset.range L,
        zakBasis L K n₁ k₁ ((m : ℤ) + (l : ℤ) * (L : ℤ)) *
          star (zakBasis L K n₂ k₂ ((m : ℤ) + (l : ℤ) * (L : ℤ))) := by
    rw [seqInner_apply, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ (p / L, p % L)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_range] at hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt p (NeZero.pos L)⟩
    · intro p₁ _ p₂ _ heq
      have h1 : p₁ / L = p₂ / L := congrArg Prod.fst heq
      have h2 : p₁ % L = p₂ % L := congrArg Prod.snd heq
      rw [← Nat.div_add_mod p₁ L, ← Nat.div_add_mod p₂ L, h1, h2]
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      refine ⟨p.1 * L + p.2, Finset.mem_range.mpr ?_, ?_⟩
      · have hle : p.1 + 1 ≤ K := hp.1
        nlinarith [hp.2]
      · simp [Nat.add_div_of_dvd_right (dvd_mul_left L p.1),
          Nat.mul_div_cancel _ (NeZero.pos L), Nat.mod_eq_of_lt hp.2,
          Nat.div_eq_of_lt hp.2]
    · intro p _
      have hdm : ((p % L : ℕ) : ℤ) + ((p / L : ℕ) : ℤ) * (L : ℤ) = (p : ℤ) := by
        exact_mod_cast (by linarith [Nat.div_add_mod p L] : p % L + (p / L) * L = p)
      rw [hdm]
  rw [hpart]
  have hz_eval : ∀ (n₀ k₀ : ℤ), 0 ≤ n₀ → n₀ < L → ∀ l ∈ Finset.range K, ∀ m ∈ Finset.range L,
      zakBasis L K n₀ k₀ ((m : ℤ) + (l : ℤ) * (L : ℤ)) =
        if (m : ℤ) = n₀ then
          (Real.sqrt K : ℂ)⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * (k₀ : ℂ) * (l : ℂ) / (K : ℂ))
        else 0 := by
    intro n₀ k₀ hn₀ hn₀L l hl m hm
    have hmL : m < L := Finset.mem_range.mp hm
    by_cases hmeq : (m : ℤ) = n₀
    · simp only [hmeq, ↓reduceIte]
      exact zakBasis_eval_shift (Finset.mem_range.mp hl) k₀
    · simp only [hmeq, ↓reduceIte, zakBasis_def]
      have hsum0 : ∑ l' ∈ Finset.range K,
          periodicDelta (K * L) ((m : ℤ) + (l : ℤ) * (L : ℤ) - n₀ - (l' : ℤ) * (L : ℤ)) *
            Complex.exp (2 * Real.pi * Complex.I * (k₀ : ℂ) * (l' : ℂ) / (K : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun l' _ ↦ ?_
        have hndvd : ¬ ((K * L : ℕ) : ℤ) ∣
            ((m : ℤ) + (l : ℤ) * (L : ℤ) - n₀ - (l' : ℤ) * (L : ℤ)) := by
          intro hd
          have hL_dvd : (L : ℤ) ∣ ((m : ℤ) - n₀) := by
            have hd' : (L : ℤ) ∣ ((m : ℤ) + (l : ℤ) * (L : ℤ) - n₀ - (l' : ℤ) * (L : ℤ)) :=
              dvd_trans ⟨K, by push_cast; ring⟩ hd
            rw [show (m : ℤ) - n₀ = ((m : ℤ) + (l : ℤ) * (L : ℤ) - n₀ - (l' : ℤ) * (L : ℤ)) -
                ((l : ℤ) - (l' : ℤ)) * (L : ℤ) by ring]
            exact dvd_sub hd' (dvd_mul_left _ _)
          exact hmeq (eq_of_dvd_sub' hLpos (Int.natCast_nonneg m) (Int.ofNat_lt.mpr hmL)
            hn₀ hn₀L hL_dvd)
        simp only [periodicDelta_apply, hndvd, ↓reduceIte, zero_mul]
      rw [hsum0, mul_zero]
  by_cases hn_eq : n₁ = n₂
  · subst hn_eq
    have hn₁_nat : n₁.toNat ∈ Finset.range L := by rw [Finset.mem_range]; omega
    have hinner : ∀ l ∈ Finset.range K,
        ∑ m ∈ Finset.range L,
          zakBasis L K n₁ k₁ ((m : ℤ) + (l : ℤ) * (L : ℤ)) *
            star (zakBasis L K n₁ k₂ ((m : ℤ) + (l : ℤ) * (L : ℤ))) =
          (K : ℂ)⁻¹ *
            Complex.exp (-(2 * Real.pi * Complex.I * ((k₂ - k₁ : ℤ) : ℂ) * (l : ℂ) /
              (K : ℂ))) := by
      intro l hl
      have hterm : ∀ m ∈ Finset.range L,
          zakBasis L K n₁ k₁ ((m : ℤ) + (l : ℤ) * (L : ℤ)) *
            star (zakBasis L K n₁ k₂ ((m : ℤ) + (l : ℤ) * (L : ℤ))) =
            if m = n₁.toNat then (K : ℂ)⁻¹ *
              Complex.exp (-(2 * Real.pi * Complex.I * ((k₂ - k₁ : ℤ) : ℂ) * (l : ℂ) /
                (K : ℂ)))
            else 0 := by
        intro m hm
        rw [hz_eval n₁ k₁ hn₁ hn₁L l hl m hm, hz_eval n₁ k₂ hn₁ hn₁L l hl m hm]
        by_cases hm_eq : m = n₁.toNat
        · have hmZ : (m : ℤ) = n₁ := by omega
          simp only [hmZ, ↓reduceIte]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm_eq h)]
          have hsq' : (Real.sqrt K : ℂ)⁻¹ * (starRingEnd ℂ) (Real.sqrt K : ℂ)⁻¹ = (K : ℂ)⁻¹ := by
            rwa [← Complex.star_def]
          rw [star_mul', Complex.star_def, ← Complex.exp_conj,
            show (Real.sqrt K : ℂ)⁻¹ *
                  Complex.exp (2 * Real.pi * Complex.I * (k₁ : ℂ) * (l : ℂ) / (K : ℂ)) *
                  ((starRingEnd ℂ) (Real.sqrt K : ℂ)⁻¹ *
                    Complex.exp ((starRingEnd ℂ) (2 * Real.pi * Complex.I * (k₂ : ℂ) * (l : ℂ) /
                      (K : ℂ)))) =
                ((Real.sqrt K : ℂ)⁻¹ * (starRingEnd ℂ) (Real.sqrt K : ℂ)⁻¹) *
                  (Complex.exp (2 * Real.pi * Complex.I * (k₁ : ℂ) * (l : ℂ) / (K : ℂ)) *
                    Complex.exp ((starRingEnd ℂ) (2 * Real.pi * Complex.I * (k₂ : ℂ) * (l : ℂ) /
                      (K : ℂ)))) by ring,
            hsq', ← Complex.exp_add]
          congr 2
          simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
            map_intCast, map_natCast]
          push_cast; ring
        · have hmZ : (m : ℤ) ≠ n₁ := by omega
          simp [hm_eq, hmZ]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hn₁_nat]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
      sum_exp_neg_two_pi_I_mul_div K (k₂ - k₁), periodicDelta_apply]
    have hdvd_iff : (K : ℤ) ∣ (k₂ - k₁) ↔ k₁ = k₂ := by
      constructor
      · intro hd; exact (eq_of_dvd_sub' hKpos hk₂ hk₂K hk₁ hk₁K hd).symm
      · intro heq; subst heq; simp
    by_cases hk_eq : k₁ = k₂
    · simp [hk_eq, inv_mul_cancel₀ hK]
    · simp [hk_eq, hdvd_iff.not.mpr hk_eq]
  · have hzero : ∀ l ∈ Finset.range K, ∀ m ∈ Finset.range L,
        zakBasis L K n₁ k₁ ((m : ℤ) + (l : ℤ) * (L : ℤ)) *
          star (zakBasis L K n₂ k₂ ((m : ℤ) + (l : ℤ) * (L : ℤ))) = 0 := by
      intro l hl m hm
      rw [hz_eval n₁ k₁ hn₁ hn₁L l hl m hm, hz_eval n₂ k₂ hn₂ hn₂L l hl m hm]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hn_eq
      · simp
      · simp
      · simp
    have hsum0 : ∑ l ∈ Finset.range K, ∑ m ∈ Finset.range L,
        zakBasis L K n₁ k₁ ((m : ℤ) + (l : ℤ) * (L : ℤ)) *
          star (zakBasis L K n₂ k₂ ((m : ℤ) + (l : ℤ) * (L : ℤ))) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun m hm ↦ hzero l hl m hm
    rw [hsum0]
    simp [hn_eq]

/-- Expansion of any `KL`-periodic sequence in the Zak basis `zakBasis` (`DZT.tex:174`). -/
theorem eq_sum_dzt_mul_zakBasis {L K : ℕ} [NeZero L] [NeZero K] {x : ℤ → ℂ}
    (hx : Function.Periodic x (K * L : ℤ)) (n' : ℤ) :
    x n' = ∑ n ∈ Finset.range L, ∑ k ∈ Finset.range K,
      dzt L K x n k * zakBasis L K n k n' := by
  have hLpos : (0 : ℤ) < L := Int.natCast_pos.mpr (NeZero.pos L)
  have hKpos : (0 : ℤ) < K := Int.natCast_pos.mpr (NeZero.pos K)
  set r := n' % (L : ℤ)
  set q := n' / (L : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg n' hLpos.ne'
  have hrL : r < L := Int.emod_lt_of_pos n' hLpos
  have hr_nat : r.toNat ∈ Finset.range L := by rw [Finset.mem_range]; omega
  set l₀ := q % (K : ℤ)
  have hl₀0 : 0 ≤ l₀ := Int.emod_nonneg q hKpos.ne'
  have hl₀K : l₀ < K := Int.emod_lt_of_pos q hKpos
  have hn'_mod : x n' = x (r + l₀ * (L : ℤ)) := by
    have hdivq : l₀ + (q / (K : ℤ)) * (K : ℤ) = q := by linarith [Int.emod_add_mul_ediv q K]
    have hdivn : r + q * (L : ℤ) = n' := by linarith [Int.emod_add_mul_ediv n' L]
    have harg : (r + l₀ * (L : ℤ)) + (q / (K : ℤ)) * (K * L : ℤ) = n' := by
      calc (r + l₀ * (L : ℤ)) + (q / (K : ℤ)) * (K * L : ℤ)
          = r + (l₀ + (q / (K : ℤ)) * (K : ℤ)) * (L : ℤ) := by ring
        _ = r + q * (L : ℤ) := by rw [hdivq]
        _ = n' := hdivn
    have hp := hx.int_mul (q / (K : ℤ)) (r + l₀ * (L : ℤ))
    simp only [Int.cast_id] at hp
    rw [harg] at hp
    exact hp
  have hzak_per : ∀ n ∈ Finset.range L, ∀ k ∈ Finset.range K,
      zakBasis L K n k n' = zakBasis L K n k (r + l₀ * (L : ℤ)) := by
    intro n _ k _
    have hp := (zakBasis_periodic L K n k).int_mul (q / (K : ℤ)) (r + l₀ * (L : ℤ))
    have hdivq : l₀ + (q / (K : ℤ)) * (K : ℤ) = q := by linarith [Int.emod_add_mul_ediv q K]
    have hdivn : r + q * (L : ℤ) = n' := by linarith [Int.emod_add_mul_ediv n' L]
    have harg : (r + l₀ * (L : ℤ)) + (q / (K : ℤ)) * (K * L : ℤ) = n' := by
      calc (r + l₀ * (L : ℤ)) + (q / (K : ℤ)) * (K * L : ℤ)
          = r + (l₀ + (q / (K : ℤ)) * (K : ℤ)) * (L : ℤ) := by ring
        _ = r + q * (L : ℤ) := by rw [hdivq]
        _ = n' := hdivn
    simp only [Int.cast_id] at hp
    rw [harg] at hp
    exact hp
  have hterm : ∀ n ∈ Finset.range L,
      ∑ k ∈ Finset.range K, dzt L K x n k * zakBasis L K n k n' =
        if n = r.toNat then
          (Real.sqrt K : ℂ)⁻¹ * ∑ k ∈ Finset.range K,
            dzt L K x r k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (l₀ : ℂ) / (K : ℂ))
        else 0 := by
    intro n hn
    have hn_lt : n < L := Finset.mem_range.mp hn
    by_cases hneq : n = r.toNat
    · have hnZ : (n : ℤ) = r := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hneq h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have harg_s : r + l₀ * (L : ℤ) = (n : ℤ) + (l₀.toNat : ℤ) * (L : ℤ) := by
        rw [hnZ, Int.toNat_of_nonneg hl₀0]
      rw [hzak_per n hn k hk, harg_s, zakBasis_eval_shift (by omega : l₀.toNat < K) k, hnZ]
      rw [show ((l₀.toNat : ℕ) : ℂ) = (l₀ : ℂ) by exact_mod_cast (Int.toNat_of_nonneg hl₀0)]
      push_cast; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneq)]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [hzak_per n hn k hk, zakBasis_def]
      have hsum0 : ∑ l ∈ Finset.range K,
          periodicDelta (K * L) (r + l₀ * (L : ℤ) - (n : ℤ) - (l : ℤ) * (L : ℤ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) : ℂ) * (l : ℂ) / (K : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hndvd : ¬ ((K * L : ℕ) : ℤ) ∣
            (r + l₀ * (L : ℤ) - (n : ℤ) - (l : ℤ) * (L : ℤ)) := by
          intro hd
          have hL_dvd : (L : ℤ) ∣ (r - (n : ℤ)) := by
            have hd' : (L : ℤ) ∣ (r + l₀ * (L : ℤ) - (n : ℤ) - (l : ℤ) * (L : ℤ)) :=
              dvd_trans ⟨K, by push_cast; ring⟩ hd
            rw [show r - (n : ℤ) = (r + l₀ * (L : ℤ) - (n : ℤ) - (l : ℤ) * (L : ℤ)) -
                (l₀ - (l : ℤ)) * (L : ℤ) by ring]
            exact dvd_sub hd' (dvd_mul_left _ _)
          have heqZ := eq_of_dvd_sub' hLpos hr0 hrL (Int.natCast_nonneg n)
            (Int.ofNat_lt.mpr hn_lt) hL_dvd
          omega
        simp only [periodicDelta_apply, hndvd, ↓reduceIte, zero_mul]
      rw [hsum0, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [hr_nat, ↓reduceIte]
  rw [hn'_mod, show r + l₀ * (L : ℤ) = r + (l₀.toNat : ℤ) * (L : ℤ) by
      rw [Int.toNat_of_nonneg hl₀0]]
  rw [idzt_time_of_lt x r (by omega : l₀.toNat < K)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show ((l₀.toNat : ℕ) : ℂ) = (l₀ : ℂ) by exact_mod_cast (Int.toNat_of_nonneg hl₀0)]

end ZakBasisSection

end Papers.arxiv_2106_12828
