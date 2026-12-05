module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Winterhof, Zibi Xiao, "Binary
   Sequences Derived From Differences of Consecutive Primitive Roots", arXiv:2105.08003,
   https://arxiv.org/abs/2105.08003, DOI: https://doi.org/10.1109/tit.2021.3088143. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExponentialSum.ShiftedCharacterProduct
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2105_08003.Defs
public import Papers.arxiv_2105_08003.PrimitiveRootIndicator
public import Papers.arxiv_2105_08003.TotientAsymptotics

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cobeli--Zaharescu Sign-Pattern Bounds and Subset Primitive-Root Counting

This module establishes the Cobeli--Zaharescu consecutive primitive-root sign-pattern inequality,
its asymptotic small-length simplification for `s = o(log log p)`, and the subset primitive-root
counting formula with its character-sum error estimate.

All proofs in this module hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08003.instFactPrimeNatPrimes`:
  scoped `Fact (p : ℕ).Prime` instance on `Nat.Primes`.
* `Papers.arxiv_2105_08003.abs_signPatternCount_sub_le`:
  Cobeli--Zaharescu bound (Theorem 1) for `signPatternCount p ε` across all primes `p`, lengths
  `s ≥ 1`, and sign patterns `ε : Fin s → {1, -1}`.
* `Papers.arxiv_2105_08003.eventually_abs_signPatternCount_sub_le_rpow`,
  `Papers.arxiv_2105_08003.gapCutoff`, `Papers.arxiv_2105_08003.isLittleO_gapCutoff_log_log`:
  asymptotic `O(p^(1/2 + δ))` error bound for `s ≤ B p` with `B = o(log log p)`, and the
  cutoff `⌊log log p / log log log p⌋`.
* `Papers.arxiv_2105_08003.subsetPrimRootCount`,
  `Papers.arxiv_2105_08003.abs_subsetPrimRootCount_sub_le`:
  subset primitive-root count and character-sum error estimate.

## Source correspondence

* `main.tex` (`arXiv:2105.08003`), §2.1 (``,
  ``, lines 124–142).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_08003

/-- Scoped primality `Fact` instance on `Nat.Primes`. -/
scoped instance instFactPrimeNatPrimes (p : Nat.Primes) : Fact (p : ℕ).Prime :=
  ⟨p.2⟩

/-! ### 1. Cobeli--Zaharescu Theorem 1 -/

private lemma card_divisors_sub_one_ge_two {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    (2 : ℝ) ≤ ((p - 1).divisors.card : ℝ) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hp1_ne : p - 1 ≠ 0 := by omega
  have h1 : 1 ∈ (p - 1).divisors := Nat.one_mem_divisors.mpr hp1_ne
  have h2 : 2 ∈ (p - 1).divisors := by
    rw [Nat.mem_divisors]
    obtain ⟨m, rfl⟩ := hp_odd
    exact ⟨⟨m, by omega⟩, hp1_ne⟩
  have hsub : ({1, 2} : Finset ℕ) ⊆ (p - 1).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> assumption
  have hcard : 2 ≤ (p - 1).divisors.card := by
    calc 2 = ({1, 2} : Finset ℕ).card := by rw [Finset.card_pair (by decide)]
      _ ≤ (p - 1).divisors.card := Finset.card_le_card hsub
  exact_mod_cast hcard

private lemma one_le_log_of_three_le {p : ℕ} (hp3 : 3 ≤ p) : (1 : ℝ) ≤ Real.log (p : ℝ) := by
  have hexp : Real.exp 1 ≤ (p : ℝ) := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    exact h1.le.trans (by exact_mod_cast hp3)
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp

private lemma signPatternCount_eq_zero_of_le {p s : ℕ} [Fact p.Prime] (hps : p ≤ s)
    (ε : Fin s → ℤ) :
    signPatternCount p ε = 0 := by
  rw [signPatternCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j hj
  rw [Finset.mem_Icc] at hj
  have : p - s = 0 := by omega
  omega

private lemma abs_signPatternCount_sub_le_two {s : ℕ} (hs : 1 ≤ s) {ε : Fin s → ℤ} :
    |(signPatternCount 2 ε : ℝ) -
        (2 : ℝ) * (primRootDensity 2) ^ (Finset.univ.filter (fun i : Fin s ↦ ε i = 1)).card *
          (1 - primRootDensity 2) ^
            (s - (Finset.univ.filter (fun i : Fin s ↦ ε i = 1)).card)| ≤
      (2 : ℝ) ^ (s - (Finset.univ.filter (fun i : Fin s ↦ ε i = 1)).card + 1) *
        (s : ℝ) * Real.sqrt 2 * Real.log 2 * (((2 - 1 : ℕ).divisors.card : ℝ)) ^ s := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set z := (Finset.univ.filter (fun i : Fin s ↦ ε i = 1)).card
  have hz_le : z ≤ s := by
    simpa [z, Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin s)) _
  have hη : primRootDensity 2 = 1 / 2 := by
    rw [primRootDensity_def]
    norm_num
  have hdiv : ((2 - 1 : ℕ).divisors.card : ℝ) = 1 := by norm_num
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmain_eq : (2 : ℝ) * (primRootDensity 2) ^ z * (1 - primRootDensity 2) ^ (s - z) =
      (2 : ℝ) * (1 / 2 : ℝ) ^ s := by
    rw [hη, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hz_le]
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (s - z + 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ s - z + 1)
  rcases eq_or_lt_of_le hs with rfl | hs2
  · have hcount_le : signPatternCount 2 ε ≤ 1 := by
      rw [signPatternCount_def]
      calc ((Finset.Icc 1 (2 - 1)).filter _).card ≤ (Finset.Icc 1 (2 - 1)).card :=
            Finset.card_filter_le _ _
        _ = 1 := by simp
    have hcount_ge0 : (0 : ℝ) ≤ (signPatternCount 2 ε : ℝ) := Nat.cast_nonneg _
    have hcount_le1 : (signPatternCount 2 ε : ℝ) ≤ 1 := by exact_mod_cast hcount_le
    have hmain1 : (2 : ℝ) * (primRootDensity 2) ^ z * (1 - primRootDensity 2) ^ (1 - z) = 1 := by
      rw [hη, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, mul_assoc, ← pow_add,
        Nat.add_sub_cancel' hz_le]
      norm_num
    have hlhs : |(signPatternCount 2 ε : ℝ) - 1| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hrhs : 1 ≤ (2 : ℝ) ^ (1 - z + 1) * (1 : ℝ) * Real.sqrt 2 * Real.log 2 * 1 ^ 1 := by
      have h21 : (2 : ℝ) ≤ (2 : ℝ) ^ (1 - z + 1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ 1 - z + 1)
      have hsr : (2 : ℝ) ≤ (2 : ℝ) ^ (1 - z + 1) * Real.sqrt 2 := by nlinarith
      have hlogp : (2 : ℝ) * 0.69 ≤ (2 : ℝ) ^ (1 - z + 1) * Real.sqrt 2 * Real.log 2 := by
        nlinarith
      linarith
    rw [hmain1, hdiv]
    simpa using hlhs.trans hrhs
  · have hzero : signPatternCount 2 ε = 0 := signPatternCount_eq_zero_of_le hs2 ε
    rw [hzero, Nat.cast_zero, zero_sub, abs_neg, hmain_eq, hdiv, one_pow, mul_one,
      abs_of_pos (by positivity)]
    have hhalf : (2 : ℝ) * (1 / 2 : ℝ) ^ s ≤ 1 / 2 := by
      have hpow : (1 / 2 : ℝ) ^ s ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hs2
      linarith
    have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
    have h1 : 4 ≤ (2 : ℝ) ^ (s - z + 1) * (s : ℝ) := by nlinarith
    have h2 : 4 ≤ (2 : ℝ) ^ (s - z + 1) * (s : ℝ) * Real.sqrt 2 := by nlinarith
    have hrhs : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (s - z + 1) * (s : ℝ) * Real.sqrt 2 * Real.log 2 := by
      nlinarith
    exact hhalf.trans hrhs

/-- **Cobeli--Zaharescu Theorem 1** (`main.tex:125-127`, ``): for every prime `p`,
length `s ≥ 1`, and sign pattern `ε : Fin s → {1, -1}` with `z` entries equal to `1`,
`|M(ε) - p η^z (1 - η)^{s-z}| ≤ 2^{s - z + 1} s √p log p (τ(p - 1))^s`. -/
theorem abs_signPatternCount_sub_le {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    {ε : Fin s → ℤ} (hε : ∀ i : Fin s, ε i = 1 ∨ ε i = -1) :
    |(signPatternCount p ε : ℝ) -
        (p : ℝ) * (primRootDensity p) ^ (Finset.univ.filter (fun i : Fin s ↦ ε i = 1)).card *
          (1 - primRootDensity p) ^
            (s - (Finset.univ.filter (fun i : Fin s ↦ ε i = 1)).card)| ≤
      (2 : ℝ) ^ (s - (Finset.univ.filter (fun i : Fin s ↦ ε i = 1)).card + 1) *
        (s : ℝ) * Real.sqrt p * Real.log p * ((p - 1).divisors.card : ℝ) ^ s := by
  set z := (Finset.univ.filter (fun i : Fin s ↦ ε i = 1)).card
  have hz_le : z ≤ s := by
    simpa [z, Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin s)) _
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases eq_or_lt_of_le hp2 with rfl | hp3
  · exact abs_signPatternCount_sub_le_two hs
  · have hτ2 : (2 : ℝ) ≤ ((p - 1).divisors.card : ℝ) := card_divisors_sub_one_ge_two hp3
    have hlog1 : (1 : ℝ) ≤ Real.log (p : ℝ) := one_le_log_of_three_le hp3
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt p :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ p))
    have hη_pos : 0 < primRootDensity p := primRootDensity_pos p
    have hη_lt : primRootDensity p < 1 / 2 := primRootDensity_lt_half hp3
    rcases le_or_gt p s with hps | hsp
    · have hzero : signPatternCount p ε = 0 := signPatternCount_eq_zero_of_le hps ε
      rw [hzero, Nat.cast_zero, zero_sub, abs_neg]
      have hmain_pos :
          0 ≤ (p : ℝ) * (primRootDensity p) ^ z * (1 - primRootDensity p) ^ (s - z) := by
        have h1 : 0 ≤ 1 - primRootDensity p := by linarith
        positivity
      have hmain_le : (p : ℝ) * (primRootDensity p) ^ z * (1 - primRootDensity p) ^ (s - z) ≤
          (p : ℝ) := by
        have hpow1 : (primRootDensity p) ^ z ≤ 1 := pow_le_one₀ hη_pos.le (by linarith)
        have hpow2 : (1 - primRootDensity p) ^ (s - z) ≤ 1 :=
          pow_le_one₀ (by linarith) (by linarith)
        have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        have h1 : (p : ℝ) * (primRootDensity p) ^ z ≤ (p : ℝ) :=
          mul_le_of_le_one_right hp_nonneg hpow1
        have h2 : 0 ≤ (p : ℝ) * (primRootDensity p) ^ z :=
          mul_nonneg hp_nonneg (pow_nonneg hη_pos.le z)
        exact (mul_le_of_le_one_right h2 hpow2).trans h1
      rw [abs_of_nonneg hmain_pos]
      have hpsR : (p : ℝ) ≤ (s : ℝ) := by exact_mod_cast hps
      have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (s - z + 1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ s - z + 1)
      have hτpow : (1 : ℝ) ≤ ((p - 1).divisors.card : ℝ) ^ s :=
        one_le_pow₀ (by linarith)
      have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have hrhs : 2 * (s : ℝ) ≤ (2 : ℝ) ^ (s - z + 1) * (s : ℝ) * Real.sqrt p * Real.log p *
          ((p - 1).divisors.card : ℝ) ^ s := by
        have h1 : 2 * (s : ℝ) ≤ (2 : ℝ) ^ (s - z + 1) * (s : ℝ) := by nlinarith
        have h2 : (2 : ℝ) ^ (s - z + 1) * (s : ℝ) ≤
            (2 : ℝ) ^ (s - z + 1) * (s : ℝ) * Real.sqrt p := by nlinarith
        have h3 : (2 : ℝ) ^ (s - z + 1) * (s : ℝ) * Real.sqrt p ≤
            (2 : ℝ) ^ (s - z + 1) * (s : ℝ) * Real.sqrt p * Real.log p := by nlinarith
        nlinarith
      linarith
    · have hdecomp := signPatternCount_eq_mainTerm_add_sum_erase_one (p := p) hε
      set τ : ℝ := ((p - 1).divisors.card : ℝ)
      set η₁ : ℝ := (Nat.totient (p - 1) : ℝ) / ((p - 1 : ℕ) : ℝ)
      set M₀ : ℝ := ((p - s : ℕ) : ℝ) * η₁ ^ z * (1 - η₁) ^ (s - z)
      set M : ℝ := (p : ℝ) * (primRootDensity p) ^ z * (1 - primRootDensity p) ^ (s - z)
      set R : ℂ := ∑ χ ∈ (Finset.univ : Finset (Fin s → MulChar (ZMod p) ℂ)).erase 1,
        (∏ i : Fin s, primRootSignCoeff p (ε i) (χ i)) *
          ∑ j ∈ Finset.Icc 1 (p - s), ∏ i : Fin s, (χ i) ((j : ZMod p) + (i.1 : ZMod p))
      have hM₀_eq : ((M₀ : ℝ) : ℂ) =
          ((p - s : ℕ) : ℂ) * ((Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ)) ^ z *
            (1 - (Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ)) ^ (s - z) := by
        dsimp [M₀, η₁]
        push_cast
        rfl
      have hsub_eq : (((signPatternCount p ε : ℝ) - M₀ : ℝ) : ℂ) = R := by
        push_cast
        rw [hM₀_eq, hdecomp]
        ring
      have hnorm_sub : |(signPatternCount p ε : ℝ) - M₀| = ‖R‖ := by
        rw [← hsub_eq, Complex.norm_real, Real.norm_eq_abs]
      set A : Finset (ZMod p) := Finset.univ.image (fun i : Fin s ↦ (i.1 : ZMod p))
      have hinj : Function.Injective (fun i : Fin s ↦ (i.1 : ZMod p)) := by
        intro i₁ i₂ h
        have hlt₁ : i₁.1 < p := lt_trans i₁.2 hsp
        have hlt₂ : i₂.1 < p := lt_trans i₂.2 hsp
        have hval := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
        exact Fin.ext hval
      have hA_card : A.card = s := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hchar_bound : ∀ χ ∈ (Finset.univ : Finset (Fin s → MulChar (ZMod p) ℂ)).erase 1,
          ‖∑ j ∈ Finset.Icc 1 (p - s), ∏ i : Fin s, (χ i) ((j : ZMod p) + (i.1 : ZMod p))‖ ≤
            2 * (s : ℝ) * Real.sqrt p * Real.log p := by
        intro χ hχ
        have hχ_ne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
        have hex_i : ∃ i : Fin s, χ i ≠ 1 := by
          by_contra h
          push Not at h
          exact hχ_ne (funext h)
        let ψ : ZMod p → MulChar (ZMod p) ℂ := fun a ↦
          if ha : a ∈ A then χ (Classical.choose (Finset.mem_image.mp ha)) else 1
        have hψ_apply : ∀ i : Fin s, ψ (i.1 : ZMod p) = χ i := by
          intro i
          have hiA : (i.1 : ZMod p) ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ i)
          dsimp [ψ]
          simp only [hiA, ↓reduceDIte]
          have hspec := Classical.choose_spec (Finset.mem_image.mp hiA)
          rw [hinj hspec.2]
        have hψ_ne : ∃ a ∈ A, ψ a ≠ 1 := by
          obtain ⟨i₀, hi₀⟩ := hex_i
          refine ⟨(i₀.1 : ZMod p), Finset.mem_image_of_mem _ (Finset.mem_univ i₀), ?_⟩
          rwa [hψ_apply i₀]
        have hsum_eq :
            (∑ j ∈ Finset.Icc 1 (p - s), ∏ i : Fin s, (χ i) ((j : ZMod p) + (i.1 : ZMod p))) =
              ∑ j ∈ Finset.Icc 1 (p - s), ∏ a ∈ A, (ψ a) ((j : ZMod p) + a) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.prod_image (fun i₁ _ i₂ _ h ↦ hinj h)]
          exact Finset.prod_congr rfl fun i _ ↦ by rw [hψ_apply i]
        rw [hsum_eq]
        exact (ZMod.norm_sum_Icc_prod_mulChar_add_le_two_mul hψ_ne (p - s) (by omega)).trans_eq
          (by rw [hA_card])
      have hR_bound : ‖R‖ ≤
          (τ - 1) ^ z * τ ^ (s - z) * (2 * (s : ℝ) * Real.sqrt p * Real.log p) := by
        calc ‖R‖ ≤ ∑ χ ∈ (Finset.univ : Finset (Fin s → MulChar (ZMod p) ℂ)).erase 1,
              ‖(∏ i : Fin s, primRootSignCoeff p (ε i) (χ i)) *
                ∑ j ∈ Finset.Icc 1 (p - s),
                  ∏ i : Fin s, (χ i) ((j : ZMod p) + (i.1 : ZMod p))‖ := norm_sum_le _ _
          _ ≤ ∑ χ ∈ (Finset.univ : Finset (Fin s → MulChar (ZMod p) ℂ)).erase 1,
                ‖∏ i : Fin s, primRootSignCoeff p (ε i) (χ i)‖ *
                  (2 * (s : ℝ) * Real.sqrt p * Real.log p) := by
              refine Finset.sum_le_sum fun χ hχ ↦ ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hchar_bound χ hχ) (norm_nonneg _)
          _ = (∑ χ ∈ (Finset.univ : Finset (Fin s → MulChar (ZMod p) ℂ)).erase 1,
                ‖∏ i : Fin s, primRootSignCoeff p (ε i) (χ i)‖) *
                (2 * (s : ℝ) * Real.sqrt p * Real.log p) := by rw [← Finset.sum_mul]
          _ ≤ (∑ χ : Fin s → MulChar (ZMod p) ℂ,
                ‖∏ i : Fin s, primRootSignCoeff p (ε i) (χ i)‖) *
                (2 * (s : ℝ) * Real.sqrt p * Real.log p) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                fun _ _ _ ↦ norm_nonneg _
          _ ≤ ((τ - 1) ^ z * τ ^ (s - z)) * (2 * (s : ℝ) * Real.sqrt p * Real.log p) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact sum_norm_prod_primRootSignCoeff_le hp3 hε
      have hM_diff : |M₀ - M| ≤ 2 * (s : ℝ) := abs_natCast_sub_primRootMainTerm_le hp3 hsp hz_le
      have hM_le2 : 2 * (s : ℝ) ≤ 2 * (s : ℝ) * Real.sqrt p * Real.log p := by
        have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        have h1 : 2 * (s : ℝ) ≤ 2 * (s : ℝ) * Real.sqrt p := by nlinarith
        nlinarith
      have htri : |(signPatternCount p ε : ℝ) - M| ≤
          ((τ - 1) ^ z * τ ^ (s - z) + 1) * (2 * (s : ℝ) * Real.sqrt p * Real.log p) := by
        have h1 : |(signPatternCount p ε : ℝ) - M| ≤
            |(signPatternCount p ε : ℝ) - M₀| + |M₀ - M| := by
          rw [show (signPatternCount p ε : ℝ) - M =
              ((signPatternCount p ε : ℝ) - M₀) + (M₀ - M) by ring]
          exact abs_add_le _ _
        rw [hnorm_sub] at h1
        linarith
      refine htri.trans ?_
      have hcoef : (τ - 1) ^ z * τ ^ (s - z) + 1 ≤ (2 : ℝ) ^ (s - z) * τ ^ s := by
        rcases eq_or_lt_of_le hz_le with hzs | hz_lt
        · rw [hzs, Nat.sub_self, pow_zero, mul_one, pow_zero, one_mul]
          have hpow_diff : ∀ k : ℕ, 1 ≤ k → (1 : ℝ) ≤ τ ^ k - (τ - 1) ^ k := by
            intro k hk
            induction k, hk using Nat.le_induction with
            | base => norm_num
            | succ m _ ih =>
              have hm_pos : (0 : ℝ) ≤ (τ - 1) ^ m := pow_nonneg (by linarith) m
              have hdiff_id : τ ^ (m + 1) - (τ - 1) ^ (m + 1) =
                  τ * (τ ^ m - (τ - 1) ^ m) + (τ - 1) ^ m := by ring
              rw [hdiff_id]
              nlinarith
          linarith [hpow_diff s hs]
        · have hτ1_le : τ - 1 ≤ τ := by linarith
          have hprod_le : (τ - 1) ^ z * τ ^ (s - z) ≤ τ ^ s := by
            calc (τ - 1) ^ z * τ ^ (s - z) ≤ τ ^ z * τ ^ (s - z) :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (by linarith) hτ1_le z) (by positivity)
              _ = τ ^ s := by rw [← pow_add, Nat.add_sub_cancel' hz_le]
          have h1_le : (1 : ℝ) ≤ τ ^ s := one_le_pow₀ (by linarith)
          have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (s - z) := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ s - z)
          nlinarith
      calc ((τ - 1) ^ z * τ ^ (s - z) + 1) * (2 * (s : ℝ) * Real.sqrt p * Real.log p)
          ≤ ((2 : ℝ) ^ (s - z) * τ ^ s) * (2 * (s : ℝ) * Real.sqrt p * Real.log p) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (2 : ℝ) ^ (s - z + 1) * (s : ℝ) * Real.sqrt p * Real.log p * τ ^ s := by
            rw [pow_succ]; ring

/-! ### 2. Asymptotic simplification for `s = o(log log p)` and gap cutoff -/

private lemma eventually_primes_ge (N : ℕ) :
    ∀ᶠ p : Nat.Primes in Filter.atTop, N ≤ (p : ℕ) := by
  rw [Filter.eventually_atTop]
  obtain ⟨p₀, hp₀_ge, hp₀_prime⟩ := Nat.exists_infinite_primes N
  exact ⟨⟨p₀, hp₀_prime⟩, fun p hp ↦ hp₀_ge.trans (show p₀ ≤ (p : ℕ) from hp)⟩

private lemma eventually_primes_rpow_bound {α : ℝ} (hα : 0 < α) :
    ∀ᶠ p : Nat.Primes in Filter.atTop, Real.log ((p : ℕ) : ℝ) ≤ ((p : ℕ) : ℝ) ^ α := by
  have hlo := (Asymptotics.isLittleO_iff.mp (isLittleO_log_rpow_atTop hα)) one_pos
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hlo.and (Filter.eventually_gt_atTop (1 : ℝ)))
  filter_upwards [eventually_primes_ge (Nat.ceil M + 2)] with p hp
  have hpM : M ≤ ((p : ℕ) : ℝ) := by
    have h1 : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have h2 : (Nat.ceil M + 2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp
    linarith
  obtain ⟨hbound, hgt1⟩ := hM ((p : ℕ) : ℝ) hpM
  have hlog_pos : 0 ≤ Real.log ((p : ℕ) : ℝ) := (Real.log_pos hgt1).le
  have hrpow_pos : 0 ≤ ((p : ℕ) : ℝ) ^ α := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_pos, abs_of_nonneg hrpow_pos,
    one_mul] at hbound
  exact hbound

private lemma eventually_primes_log_sq_le_rpow {α : ℝ} (hα : 0 < α) :
    ∀ᶠ p : Nat.Primes in Filter.atTop, (Real.log ((p : ℕ) : ℝ)) ^ 2 ≤ ((p : ℕ) : ℝ) ^ α := by
  filter_upwards [eventually_primes_rpow_bound (by positivity : 0 < α / 2)] with p hp
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.2.pos
  calc (Real.log ((p : ℕ) : ℝ)) ^ 2 ≤ (((p : ℕ) : ℝ) ^ (α / 2)) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast p.2.one_lt.le)) hp 2
    _ = ((p : ℕ) : ℝ) ^ α := by
        rw [← Real.rpow_mul_natCast hp_pos.le]
        congr 1
        ring

/-- Asymptotic simplification (`main.tex:132-134`, ``): for any `B : ℕ → ℕ` with
`B p = o(log log p)` along `Nat.Primes` and any `δ > 0`, eventually for all large primes `p` and
all lengths `1 ≤ s ≤ B p`, the error term in Cobeli--Zaharescu Theorem 1 is at most
`p ^ (1 / 2 + δ)`. -/
theorem eventually_abs_signPatternCount_sub_le_rpow {B : ℕ → ℕ}
    (hB : (fun p : Nat.Primes ↦ (B (p : ℕ) : ℝ)) =o[Filter.atTop]
      (fun p : Nat.Primes ↦ Real.log (Real.log ((p : ℕ) : ℝ))))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : Nat.Primes in Filter.atTop,
      ∀ s : ℕ, 1 ≤ s → s ≤ B (p : ℕ) → ∀ ε : Fin s → ℤ, (∀ i : Fin s, ε i = 1 ∨ ε i = -1) →
        |(signPatternCount (p : ℕ) ε : ℝ) -
            ((p : ℕ) : ℝ) * (primRootDensity (p : ℕ)) ^
                (Finset.univ.filter (fun i : Fin s ↦ ε i = 1)).card *
              (1 - primRootDensity (p : ℕ)) ^
                (s - (Finset.univ.filter (fun i : Fin s ↦ ε i = 1)).card)| ≤
          ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
  obtain ⟨C, hC_pos, hτ⟩ := exists_card_divisors_sub_one_rpow_log_log_bound
  have hτ_primes : ∀ᶠ p : Nat.Primes in Filter.atTop,
      (((p : ℕ) - 1).divisors.card : ℝ) ≤
        ((p : ℕ) : ℝ) ^ (C / Real.log (Real.log ((p : ℕ) : ℝ))) := by
    rw [Filter.eventually_atTop] at hτ ⊢
    obtain ⟨N, hN⟩ := hτ
    obtain ⟨p₀, hp₀_ge, hp₀_prime⟩ := Nat.exists_infinite_primes N
    refine ⟨⟨p₀, hp₀_prime⟩, fun p hp ↦ hN (p : ℕ) (hp₀_ge.trans (show p₀ ≤ (p : ℕ) from hp)) p.2⟩
  set c₀ : ℝ := δ / (3 * (C + 2))
  have hc₀_pos : 0 < c₀ := by positivity
  have hB_o1 : ∀ᶠ p : Nat.Primes in Filter.atTop,
      (B (p : ℕ) : ℝ) ≤ c₀ * Real.log (Real.log ((p : ℕ) : ℝ)) := by
    filter_upwards [(Asymptotics.isLittleO_iff.mp hB) hc₀_pos, eventually_primes_ge 16] with
      p hp_o hp16
    have hp16R : (16 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp16
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hlog_gt2 : 2 < Real.log ((p : ℕ) : ℝ) := by
      linarith [Real.log_le_log (by norm_num) hp16R, Real.log_two_gt_d9]
    have hll_pos : 0 < Real.log (Real.log ((p : ℕ) : ℝ)) := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos hll_pos] at hp_o
    exact hp_o
  have hc₀_le1 : ∀ᶠ p : Nat.Primes in Filter.atTop,
      (B (p : ℕ) : ℝ) ≤ Real.log (Real.log ((p : ℕ) : ℝ)) := by
    filter_upwards [(Asymptotics.isLittleO_iff.mp hB) one_pos, eventually_primes_ge 16] with
      p hp_o hp16
    have hp16R : (16 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp16
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hlog_gt2 : 2 < Real.log ((p : ℕ) : ℝ) := by
      linarith [Real.log_le_log (by norm_num) hp16R, Real.log_two_gt_d9]
    have hll_pos : 0 < Real.log (Real.log ((p : ℕ) : ℝ)) := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos hll_pos, one_mul] at hp_o
    exact hp_o
  filter_upwards [hτ_primes, hB_o1, hc₀_le1,
    eventually_primes_log_sq_le_rpow (by positivity : 0 < δ / 3),
    eventually_primes_ge 16] with p hτp hBp hBp1 hlog_sq hp16
  intro s hs1 hsB ε hε
  have hcz := abs_signPatternCount_sub_le (p := (p : ℕ)) hs1 hε
  refine hcz.trans ?_
  set z := (Finset.univ.filter (fun i : Fin s ↦ ε i = 1)).card
  have hz_le : z ≤ s := by
    simpa [z, Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin s)) _
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by positivity
  have hp16R : (16 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp16
  have hlog_gt2 : 2 < Real.log ((p : ℕ) : ℝ) := by
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_le_log (by norm_num) hp16R, Real.log_two_gt_d9]
  have hlog_pos : 0 < Real.log ((p : ℕ) : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log ((p : ℕ) : ℝ)) := Real.log_pos (by linarith)
  have hll_le : Real.log (Real.log ((p : ℕ) : ℝ)) ≤ Real.log ((p : ℕ) : ℝ) :=
    Real.log_le_log hlog_pos (by linarith [Real.log_le_sub_one_of_pos hp_pos])
  have hs_le_B : (s : ℝ) ≤ (B (p : ℕ) : ℝ) := by exact_mod_cast hsB
  have hs_le_ll : (s : ℝ) ≤ c₀ * Real.log (Real.log ((p : ℕ) : ℝ)) := hs_le_B.trans hBp
  have hs_le_log : (s : ℝ) ≤ Real.log ((p : ℕ) : ℝ) := (hs_le_B.trans hBp1).trans hll_le
  have h2pow_le : (2 : ℝ) ^ (s - z + 1) ≤ ((p : ℕ) : ℝ) ^ (δ / 3) := by
    have h1 : (2 : ℝ) ^ (s - z + 1) ≤ (2 : ℝ) ^ (2 * s) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (2 * s) = Real.exp (((2 * s : ℕ) : ℝ) * Real.log 2) := by
      calc (2 : ℝ) ^ (2 * s) = (Real.exp (Real.log 2)) ^ (2 * s) := by
            rw [Real.exp_log two_pos]
        _ = Real.exp (((2 * s : ℕ) : ℝ) * Real.log 2) := (Real.exp_nat_mul _ _).symm
    have h3 : (((2 * s : ℕ) : ℝ) * Real.log 2) ≤ (2 : ℝ) * (s : ℝ) := by
      push_cast
      nlinarith [Real.log_two_lt_d9]
    have hc₀_le : 2 * c₀ ≤ δ / 3 := by
      dsimp [c₀]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h4 : (2 : ℝ) * (s : ℝ) ≤ Real.log ((p : ℕ) : ℝ) * (δ / 3) := by
      calc (2 : ℝ) * (s : ℝ) ≤ 2 * (c₀ * Real.log (Real.log ((p : ℕ) : ℝ))) := by linarith
        _ = (2 * c₀) * Real.log (Real.log ((p : ℕ) : ℝ)) := by ring
        _ ≤ (δ / 3) * Real.log ((p : ℕ) : ℝ) :=
            mul_le_mul hc₀_le hll_le hll_pos.le (by positivity)
        _ = Real.log ((p : ℕ) : ℝ) * (δ / 3) := by ring
    calc (2 : ℝ) ^ (s - z + 1) ≤ Real.exp (((2 * s : ℕ) : ℝ) * Real.log 2) := h1.trans_eq h2
      _ ≤ Real.exp (Real.log ((p : ℕ) : ℝ) * (δ / 3)) := Real.exp_le_exp.mpr (by linarith)
      _ = ((p : ℕ) : ℝ) ^ (δ / 3) := (Real.rpow_def_of_pos hp_pos (δ / 3)).symm
  have hslog_le : (s : ℝ) * Real.log ((p : ℕ) : ℝ) ≤ ((p : ℕ) : ℝ) ^ (δ / 3) := by
    calc (s : ℝ) * Real.log ((p : ℕ) : ℝ) ≤ (Real.log ((p : ℕ) : ℝ)) ^ 2 := by
          nlinarith
      _ ≤ ((p : ℕ) : ℝ) ^ (δ / 3) := hlog_sq
  have hτpow_le : (((p : ℕ) - 1).divisors.card : ℝ) ^ s ≤ ((p : ℕ) : ℝ) ^ (δ / 3) := by
    have hdiv_nonneg : (0 : ℝ) ≤ (((p : ℕ) - 1).divisors.card : ℝ) := Nat.cast_nonneg _
    have h1 : (((p : ℕ) - 1).divisors.card : ℝ) ^ s ≤
        (((p : ℕ) : ℝ) ^ (C / Real.log (Real.log ((p : ℕ) : ℝ)))) ^ s :=
      pow_le_pow_left₀ hdiv_nonneg hτp s
    have h2 : (((p : ℕ) : ℝ) ^ (C / Real.log (Real.log ((p : ℕ) : ℝ)))) ^ s =
        ((p : ℕ) : ℝ) ^ ((s : ℝ) * (C / Real.log (Real.log ((p : ℕ) : ℝ)))) := by
      rw [← Real.rpow_mul_natCast hp_pos.le, mul_comm]
    have hexp_le : (s : ℝ) * (C / Real.log (Real.log ((p : ℕ) : ℝ))) ≤ δ / 3 := by
      have hsc : (s : ℝ) / Real.log (Real.log ((p : ℕ) : ℝ)) ≤ c₀ := by
        rwa [div_le_iff₀ hll_pos]
      have hc₀C : c₀ * C ≤ δ / 3 := by
        dsimp [c₀]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc (s : ℝ) * (C / Real.log (Real.log ((p : ℕ) : ℝ)))
          = ((s : ℝ) / Real.log (Real.log ((p : ℕ) : ℝ))) * C := by ring
        _ ≤ c₀ * C := mul_le_mul_of_nonneg_right hsc hC_pos.le
        _ ≤ δ / 3 := hc₀C
    have hp1_ge : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by linarith
    exact h1.trans (h2.trans_le (Real.rpow_le_rpow_of_exponent_le hp1_ge hexp_le))
  have hsqrt_eq : Real.sqrt ((p : ℕ) : ℝ) = ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.sqrt_eq_rpow _
  calc (2 : ℝ) ^ (s - z + 1) * (s : ℝ) * Real.sqrt ((p : ℕ) : ℝ) * Real.log ((p : ℕ) : ℝ) *
        (((p : ℕ) - 1).divisors.card : ℝ) ^ s
      = Real.sqrt ((p : ℕ) : ℝ) *
          ((2 : ℝ) ^ (s - z + 1) * ((s : ℝ) * Real.log ((p : ℕ) : ℝ)) *
            (((p : ℕ) - 1).divisors.card : ℝ) ^ s) := by ring
    _ ≤ ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          (((p : ℕ) : ℝ) ^ (δ / 3) * ((p : ℕ) : ℝ) ^ (δ / 3) * ((p : ℕ) : ℝ) ^ (δ / 3)) := by
        rw [hsqrt_eq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul ?_ hτpow_le (by positivity) (by positivity)
        exact mul_le_mul h2pow_le hslog_le (by positivity) (by positivity)
    _ = ((p : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
        rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
        congr 1
        ring

/-- Gap cutoff `m(p) = ⌊log log p / log log log p⌋` used in `main.tex:142, 222`. -/
noncomputable def gapCutoff (p : ℕ) : ℕ :=
  ⌊Real.log (Real.log (p : ℝ)) / Real.log (Real.log (Real.log (p : ℝ)))⌋₊

/-- Unfolding equation for `gapCutoff`. -/
theorem gapCutoff_def (p : ℕ) :
    gapCutoff p = ⌊Real.log (Real.log (p : ℝ)) / Real.log (Real.log (Real.log (p : ℝ)))⌋₊ := by
  rfl

/-- `gapCutoff p = o(log log p)` along `Nat.Primes`. -/
theorem isLittleO_gapCutoff_log_log :
    (fun p : Nat.Primes ↦ (gapCutoff (p : ℕ) : ℝ)) =o[Filter.atTop]
      (fun p : Nat.Primes ↦ Real.log (Real.log ((p : ℕ) : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  set K : ℝ := Real.exp (1 / c)
  set M₀ : ℕ := ⌊Real.exp (Real.exp K)⌋₊ + 3
  filter_upwards [eventually_primes_ge (max M₀ 16)] with p hp
  have hpM₀ : M₀ ≤ (p : ℕ) := (le_max_left _ _).trans hp
  have hp16 : 16 ≤ (p : ℕ) := (le_max_right _ _).trans hp
  have hpR_gt : Real.exp (Real.exp K) < ((p : ℕ) : ℝ) := by
    have h1 : Real.exp (Real.exp K) < (⌊Real.exp (Real.exp K)⌋₊ + 1 : ℝ) :=
      Nat.lt_floor_add_one _
    have h2 : (⌊Real.exp (Real.exp K)⌋₊ + 1 : ℝ) ≤ (M₀ : ℝ) := by
      dsimp [M₀]; exact_mod_cast (by omega : ⌊Real.exp (Real.exp K)⌋₊ + 1 ≤ M₀)
    have h3 : (M₀ : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hpM₀
    linarith
  have hlog_gt : Real.exp K < Real.log ((p : ℕ) : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos _) hpR_gt
    rwa [Real.log_exp] at h
  have hll_gt : K < Real.log (Real.log ((p : ℕ) : ℝ)) := by
    have h := Real.log_lt_log (Real.exp_pos _) hlog_gt
    rwa [Real.log_exp] at h
  have hK_ge1 : 1 ≤ K := Real.one_le_exp (by positivity)
  have hll_gt1 : 1 < Real.log (Real.log ((p : ℕ) : ℝ)) := lt_of_le_of_lt hK_ge1 hll_gt
  have hlll_gt : 1 / c < Real.log (Real.log (Real.log ((p : ℕ) : ℝ))) := by
    have h := Real.log_lt_log (Real.exp_pos _) hll_gt
    simpa [K, Real.log_exp] using h
  have hlll_pos : 0 < Real.log (Real.log (Real.log ((p : ℕ) : ℝ))) :=
    lt_trans (by positivity) hlll_gt
  have hfloor : (gapCutoff (p : ℕ) : ℝ) ≤
      Real.log (Real.log ((p : ℕ) : ℝ)) / Real.log (Real.log (Real.log ((p : ℕ) : ℝ))) := by
    rw [gapCutoff_def]
    exact Nat.floor_le (div_nonneg (by linarith) hlll_pos.le)
  have hinv : 1 / Real.log (Real.log (Real.log ((p : ℕ) : ℝ))) ≤ c := by
    rw [div_le_iff₀ hlll_pos]
    have := (div_lt_iff₀ hc).mp hlll_gt
    linarith
  have hquot_le :
      Real.log (Real.log ((p : ℕ) : ℝ)) / Real.log (Real.log (Real.log ((p : ℕ) : ℝ))) ≤
        c * Real.log (Real.log ((p : ℕ) : ℝ)) := by
    calc Real.log (Real.log ((p : ℕ) : ℝ)) / Real.log (Real.log (Real.log ((p : ℕ) : ℝ)))
        = (1 / Real.log (Real.log (Real.log ((p : ℕ) : ℝ)))) *
            Real.log (Real.log ((p : ℕ) : ℝ)) := by ring
      _ ≤ c * Real.log (Real.log ((p : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hinv (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (by linarith)]
  exact hfloor.trans hquot_le

/-! ### 3. Subset primitive-root count and character-sum bound -/

/-- The number of `j ∈ {1, …, p - s}` such that `j + c` is a primitive root modulo `p` for
every `c ∈ C`. -/
noncomputable def subsetPrimRootCount (p s : ℕ) [Fact p.Prime] (C : Finset (Fin s)) : ℕ :=
  ((Finset.Icc 1 (p - s)).filter
    (fun j ↦ ∀ c ∈ C, ((j + c.1 : ℕ) : ZMod p) ∈ primitiveRoots (p - 1) (ZMod p))).card

/-- Unfolding equation for `subsetPrimRootCount`. -/
theorem subsetPrimRootCount_def (p s : ℕ) [Fact p.Prime] (C : Finset (Fin s)) :
    subsetPrimRootCount p s C =
      ((Finset.Icc 1 (p - s)).filter
        (fun j ↦ ∀ c ∈ C, ((j + c.1 : ℕ) : ZMod p) ∈ primitiveRoots (p - 1) (ZMod p))).card := by
  rfl

private lemma shift_natCast_ne_zero_Icc {p s j : ℕ} (hj : j ∈ Finset.Icc 1 (p - s)) (c : Fin s) :
    ((j + c.1 : ℕ) : ZMod p) ≠ 0 := by
  rw [Finset.mem_Icc] at hj
  have hlt : j + c.1 < p := by have := c.2; omega
  have hpos : 0 < j + c.1 := by omega
  intro h0
  have hdvd : p ∣ j + c.1 := (ZMod.natCast_eq_zero_iff (j + c.1) p).mp h0
  have hle : p ≤ j + c.1 := Nat.le_of_dvd hpos hdvd
  omega

/-- Character-sum error estimate for `subsetPrimRootCount p s C`: for every prime `p ≥ 3`,
`1 ≤ s < p`, and `C : Finset (Fin s)`,
`|subsetPrimRootCount p s C - p * η ^ |C|| ≤ 2 * s + 2 * |C| * √p * log p * τ(p - 1) ^ |C|`. -/
theorem abs_subsetPrimRootCount_sub_le {p s : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hs1 : 1 ≤ s)
    (hsp : s < p) (C : Finset (Fin s)) :
    |(subsetPrimRootCount p s C : ℝ) - (p : ℝ) * (primRootDensity p) ^ C.card| ≤
      2 * (s : ℝ) +
        2 * (C.card : ℝ) * Real.sqrt p * Real.log p * ((p - 1).divisors.card : ℝ) ^ C.card := by
  classical
  by_cases hC : C = ∅
  · subst hC
    have hcount : subsetPrimRootCount p s ∅ = p - s := by
      rw [subsetPrimRootCount_def]
      simp [Nat.card_Icc]
    rw [hcount, Finset.card_empty, pow_zero, mul_one, Nat.cast_sub hsp.le]
    have hdiff : ((p : ℝ) - (s : ℝ)) - (p : ℝ) = -(s : ℝ) := by ring
    rw [hdiff, abs_neg, abs_of_nonneg (Nat.cast_nonneg s)]
    simp only [Nat.cast_zero, zero_mul, mul_zero, pow_zero, mul_one, add_zero]
    linarith [show (0 : ℝ) ≤ (s : ℝ) from Nat.cast_nonneg s]
  · have hC_ne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hC
    have hC_card_le : C.card ≤ s := by
      calc C.card ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_le_univ C
        _ = s := Fintype.card_fin s
    have hexpand : (subsetPrimRootCount p s C : ℂ) =
        ∑ χ ∈ C.pi (fun _ ↦ (Finset.univ : Finset (MulChar (ZMod p) ℂ))),
          (∏ c ∈ C.attach, primRootIndCoeff p (χ c.1 c.2)) *
            ∑ j ∈ Finset.Icc 1 (p - s),
              ∏ c ∈ C.attach, (χ c.1 c.2) ((j : ZMod p) + (c.1.1 : ZMod p)) := by
      have hcard : (subsetPrimRootCount p s C : ℂ) =
          ∑ j ∈ Finset.Icc 1 (p - s),
            if ∀ c ∈ C, ((j + c.1 : ℕ) : ZMod p) ∈ primitiveRoots (p - 1) (ZMod p)
            then (1 : ℂ) else 0 := by
        rw [subsetPrimRootCount_def, Finset.sum_boole]
      rw [hcard]
      have hterm : ∀ j ∈ Finset.Icc 1 (p - s),
          (if ∀ c ∈ C, ((j + c.1 : ℕ) : ZMod p) ∈ primitiveRoots (p - 1) (ZMod p)
            then (1 : ℂ) else 0) =
            ∑ χ ∈ C.pi (fun _ ↦ (Finset.univ : Finset (MulChar (ZMod p) ℂ))),
              (∏ c ∈ C.attach, primRootIndCoeff p (χ c.1 c.2)) *
                ∏ c ∈ C.attach, (χ c.1 c.2) ((j : ZMod p) + (c.1.1 : ZMod p)) := by
        intro j hj
        have hprod_ite :
            (if ∀ c ∈ C, ((j + c.1 : ℕ) : ZMod p) ∈ primitiveRoots (p - 1) (ZMod p)
              then (1 : ℂ) else 0) =
              ∏ c ∈ C,
                (if ((j + c.1 : ℕ) : ZMod p) ∈ primitiveRoots (p - 1) (ZMod p)
                  then (1 : ℂ) else 0) := by
          by_cases hall : ∀ c ∈ C, ((j + c.1 : ℕ) : ZMod p) ∈ primitiveRoots (p - 1) (ZMod p)
          · rw [ite_eq_left hall, Finset.prod_eq_one fun c hc ↦ ite_eq_left (hall c hc)]
          · rw [ite_eq_right hall]
            push Not at hall
            rcases hall with ⟨c₀, hc₀, hc₀_not⟩
            exact (Finset.prod_eq_zero hc₀ (ite_eq_right hc₀_not)).symm
        rw [hprod_ite]
        have hfac : ∀ c ∈ C,
            (if ((j + c.1 : ℕ) : ZMod p) ∈ primitiveRoots (p - 1) (ZMod p)
              then (1 : ℂ) else 0) =
              ∑ χ : MulChar (ZMod p) ℂ,
                primRootIndCoeff p χ * χ ((j + c.1 : ℕ) : ZMod p) := fun c _ ↦
          (sum_primRootIndCoeff_mul_apply (shift_natCast_ne_zero_Icc hj c)).symm
        rw [Finset.prod_congr rfl hfac, Finset.prod_sum]
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        rw [Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun c _ ↦ ?_
        rw [Nat.cast_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [← Finset.mul_sum]
    let onePi : ∀ c ∈ C, MulChar (ZMod p) ℂ := fun _ _ ↦ 1
    have honePi_mem : onePi ∈ C.pi (fun _ ↦ (Finset.univ : Finset (MulChar (ZMod p) ℂ))) :=
      Finset.mem_pi.mpr fun _ _ ↦ Finset.mem_univ _
    have hdecomp : (subsetPrimRootCount p s C : ℂ) =
        ((p - s : ℕ) : ℂ) * ((Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ)) ^ C.card +
          ∑ χ ∈ (C.pi (fun _ ↦ (Finset.univ : Finset (MulChar (ZMod p) ℂ)))).erase onePi,
            (∏ c ∈ C.attach, primRootIndCoeff p (χ c.1 c.2)) *
              ∑ j ∈ Finset.Icc 1 (p - s),
                ∏ c ∈ C.attach, (χ c.1 c.2) ((j : ZMod p) + (c.1.1 : ZMod p)) := by
      rw [hexpand, ← Finset.add_sum_erase _ _ honePi_mem]
      congr 1
      have hcoeff1 : ∏ c ∈ C.attach, primRootIndCoeff p (onePi c.1 c.2) =
          ((Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ)) ^ C.card := by
        calc ∏ c ∈ C.attach, primRootIndCoeff p (onePi c.1 c.2)
            = ∏ _c ∈ C.attach, ((Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ)) :=
              Finset.prod_congr rfl fun c _ ↦ primRootIndCoeff_one p
          _ = ((Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ)) ^ C.attach.card := by
              rw [Finset.prod_const]
          _ = ((Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ)) ^ C.card := by
              rw [Finset.card_attach]
      have hsum1 : ∑ j ∈ Finset.Icc 1 (p - s),
          ∏ c ∈ C.attach, (onePi c.1 c.2) ((j : ZMod p) + (c.1.1 : ZMod p)) =
            ((p - s : ℕ) : ℂ) := by
        have hprod1 : ∀ j ∈ Finset.Icc 1 (p - s),
            ∏ c ∈ C.attach, (onePi c.1 c.2) ((j : ZMod p) + (c.1.1 : ZMod p)) = 1 := by
          intro j hj
          refine Finset.prod_eq_one fun c _ ↦ ?_
          change (1 : MulChar (ZMod p) ℂ) ((j : ZMod p) + (c.1.1 : ZMod p)) = 1
          rw [← Nat.cast_add]
          exact MulChar.one_apply (isUnit_iff_ne_zero.mpr (shift_natCast_ne_zero_Icc hj c.1))
        rw [Finset.sum_congr rfl hprod1, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_one]
      rw [hcoeff1, hsum1, mul_comm]
    set η₁ : ℝ := (Nat.totient (p - 1) : ℝ) / ((p - 1 : ℕ) : ℝ)
    set M₀ : ℝ := ((p - s : ℕ) : ℝ) * η₁ ^ C.card
    set M : ℝ := (p : ℝ) * (primRootDensity p) ^ C.card
    set R : ℂ := ∑ χ ∈ (C.pi (fun _ ↦ (Finset.univ : Finset (MulChar (ZMod p) ℂ)))).erase onePi,
      (∏ c ∈ C.attach, primRootIndCoeff p (χ c.1 c.2)) *
        ∑ j ∈ Finset.Icc 1 (p - s),
          ∏ c ∈ C.attach, (χ c.1 c.2) ((j : ZMod p) + (c.1.1 : ZMod p))
    have hM₀_eq : ((M₀ : ℝ) : ℂ) =
        ((p - s : ℕ) : ℂ) * ((Nat.totient (p - 1) : ℂ) / ((p - 1 : ℕ) : ℂ)) ^ C.card := by
      dsimp [M₀, η₁]; push_cast; rfl
    have hsub_eq : (((subsetPrimRootCount p s C : ℝ) - M₀ : ℝ) : ℂ) = R := by
      push_cast; rw [hM₀_eq, hdecomp]; ring
    have hnorm_sub : |(subsetPrimRootCount p s C : ℝ) - M₀| = ‖R‖ := by
      rw [← hsub_eq, Complex.norm_real, Real.norm_eq_abs]
    set A : Finset (ZMod p) := C.image (fun c : Fin s ↦ (c.1 : ZMod p))
    have hinj : Function.Injective (fun c : Fin s ↦ (c.1 : ZMod p)) := by
      intro c₁ c₂ h
      have hlt₁ : c₁.1 < p := lt_trans c₁.2 hsp
      have hlt₂ : c₂.1 < p := lt_trans c₂.2 hsp
      have hval := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
      exact Fin.ext hval
    have hA_card : A.card = C.card := Finset.card_image_of_injective C hinj
    have hchar_bound :
        ∀ χ ∈ (C.pi (fun _ ↦ (Finset.univ : Finset (MulChar (ZMod p) ℂ)))).erase onePi,
        ‖∑ j ∈ Finset.Icc 1 (p - s),
          ∏ c ∈ C.attach, (χ c.1 c.2) ((j : ZMod p) + (c.1.1 : ZMod p))‖ ≤
          2 * (C.card : ℝ) * Real.sqrt p * Real.log p := by
      intro χ hχ
      have hχ_ne : χ ≠ onePi := (Finset.mem_erase.mp hχ).1
      have hex_c : ∃ c : Fin s, ∃ hc : c ∈ C, χ c hc ≠ 1 := by
        by_contra h
        push Not at h
        apply hχ_ne
        funext c hc
        exact h c hc
      let ψ : ZMod p → MulChar (ZMod p) ℂ := fun a ↦
        if ha : a ∈ A then
          let c := Classical.choose (Finset.mem_image.mp ha)
          χ c (Classical.choose_spec (Finset.mem_image.mp ha)).1
        else 1
      have hψ_apply : ∀ c (hc : c ∈ C), ψ (c.1 : ZMod p) = χ c hc := by
        intro c hc
        have ha : (c.1 : ZMod p) ∈ A := Finset.mem_image_of_mem _ hc
        dsimp [ψ]
        simp only [ha, ↓reduceDIte]
        have hspec := Classical.choose_spec (Finset.mem_image.mp ha)
        have hceq : Classical.choose (Finset.mem_image.mp ha) = c := hinj hspec.2
        have hcongr : ∀ {c₁ c₂ : Fin s} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C),
            c₁ = c₂ → χ c₁ hc₁ = χ c₂ hc₂ := fun _ _ h ↦ by subst h; rfl
        exact hcongr hspec.1 hc hceq
      have hψ_ne : ∃ a ∈ A, ψ a ≠ 1 := by
        obtain ⟨c₀, hc₀, hne⟩ := hex_c
        refine ⟨(c₀.1 : ZMod p), Finset.mem_image_of_mem _ hc₀, ?_⟩
        rwa [hψ_apply c₀ hc₀]
      have hsum_eq :
          (∑ j ∈ Finset.Icc 1 (p - s),
            ∏ c ∈ C.attach, (χ c.1 c.2) ((j : ZMod p) + (c.1.1 : ZMod p))) =
            ∑ j ∈ Finset.Icc 1 (p - s), ∏ a ∈ A, (ψ a) ((j : ZMod p) + a) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : ∏ c ∈ C.attach, (χ c.1 c.2) ((j : ZMod p) + (c.1.1 : ZMod p)) =
            ∏ c ∈ C, ψ (c.1 : ZMod p) ((j : ZMod p) + (c.1 : ZMod p)) := by
          rw [← Finset.prod_attach C
            (fun c ↦ ψ (c.1 : ZMod p) ((j : ZMod p) + (c.1 : ZMod p)))]
          exact Finset.prod_congr rfl fun c _ ↦ by rw [hψ_apply c.1 c.2]
        rw [h1]
        symm
        exact Finset.prod_image (fun c₁ _ c₂ _ h ↦ hinj h)
      rw [hsum_eq]
      exact (ZMod.norm_sum_Icc_prod_mulChar_add_le_two_mul hψ_ne (p - s) (by omega)).trans_eq
        (by rw [hA_card])
    have hcoeff_sum_le :
        ∑ χ ∈ (C.pi (fun _ ↦ (Finset.univ : Finset (MulChar (ZMod p) ℂ)))).erase onePi,
          ‖∏ c ∈ C.attach, primRootIndCoeff p (χ c.1 c.2)‖ ≤
          ((p - 1).divisors.card : ℝ) ^ C.card := by
      have hsub :
          ∑ χ ∈ (C.pi (fun _ ↦ (Finset.univ : Finset (MulChar (ZMod p) ℂ)))).erase onePi,
            ‖∏ c ∈ C.attach, primRootIndCoeff p (χ c.1 c.2)‖ ≤
          ∑ χ ∈ C.pi (fun _ ↦ (Finset.univ : Finset (MulChar (ZMod p) ℂ))),
            ‖∏ c ∈ C.attach, primRootIndCoeff p (χ c.1 c.2)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ norm_nonneg _
      have heq_prod :
          (∑ χ ∈ C.pi (fun _ ↦ (Finset.univ : Finset (MulChar (ZMod p) ℂ))),
            ‖∏ c ∈ C.attach, primRootIndCoeff p (χ c.1 c.2)‖) =
            ∏ _c ∈ C, ∑ ψ : MulChar (ZMod p) ℂ, ‖primRootIndCoeff p ψ‖ := by
        have h1 : ∀ χ ∈ C.pi (fun _ ↦ (Finset.univ : Finset (MulChar (ZMod p) ℂ))),
            ‖∏ c ∈ C.attach, primRootIndCoeff p (χ c.1 c.2)‖ =
              ∏ c ∈ C.attach, ‖primRootIndCoeff p (χ c.1 c.2)‖ := fun _ _ ↦ norm_prod _ _
        rw [Finset.sum_congr rfl h1, ← Finset.prod_sum C (fun _ ↦ Finset.univ)
          (fun _ ψ ↦ ‖primRootIndCoeff p ψ‖)]
      have hpos_sum : ∑ ψ : MulChar (ZMod p) ℂ, ‖primRootIndCoeff p ψ‖ ≤
          ((p - 1).divisors.card : ℝ) := by
        have h := sum_norm_primRootSignCoeff_pos_le hp3
        simp_rw [primRootSignCoeff_pos] at h
        linarith
      have hprod_le : (∏ _c ∈ C, ∑ ψ : MulChar (ZMod p) ℂ, ‖primRootIndCoeff p ψ‖) ≤
          ((p - 1).divisors.card : ℝ) ^ C.card := by
        calc ∏ _c ∈ C, ∑ ψ : MulChar (ZMod p) ℂ, ‖primRootIndCoeff p ψ‖
            ≤ ∏ _c ∈ C, ((p - 1).divisors.card : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
                (fun _ _ ↦ hpos_sum)
          _ = ((p - 1).divisors.card : ℝ) ^ C.card := Finset.prod_const _
      exact hsub.trans (heq_prod.le.trans hprod_le)
    have hR_bound : ‖R‖ ≤
        2 * (C.card : ℝ) * Real.sqrt p * Real.log p * ((p - 1).divisors.card : ℝ) ^ C.card := by
      calc ‖R‖ ≤ ∑ χ ∈ (C.pi (fun _ ↦ (Finset.univ : Finset (MulChar (ZMod p) ℂ)))).erase onePi,
            ‖(∏ c ∈ C.attach, primRootIndCoeff p (χ c.1 c.2)) *
              ∑ j ∈ Finset.Icc 1 (p - s),
                ∏ c ∈ C.attach, (χ c.1 c.2) ((j : ZMod p) + (c.1.1 : ZMod p))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ χ ∈ (C.pi (fun _ ↦ (Finset.univ : Finset (MulChar (ZMod p) ℂ)))).erase onePi,
              ‖∏ c ∈ C.attach, primRootIndCoeff p (χ c.1 c.2)‖ *
                (2 * (C.card : ℝ) * Real.sqrt p * Real.log p) := by
            refine Finset.sum_le_sum fun χ hχ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hchar_bound χ hχ) (norm_nonneg _)
        _ = (∑ χ ∈ (C.pi (fun _ ↦ (Finset.univ : Finset (MulChar (ZMod p) ℂ)))).erase onePi,
              ‖∏ c ∈ C.attach, primRootIndCoeff p (χ c.1 c.2)‖) *
              (2 * (C.card : ℝ) * Real.sqrt p * Real.log p) := by rw [← Finset.sum_mul]
        _ ≤ ((p - 1).divisors.card : ℝ) ^ C.card *
              (2 * (C.card : ℝ) * Real.sqrt p * Real.log p) :=
            mul_le_mul_of_nonneg_right hcoeff_sum_le (by positivity)
        _ = 2 * (C.card : ℝ) * Real.sqrt p * Real.log p *
              ((p - 1).divisors.card : ℝ) ^ C.card := by
            ring
    have hM_diff : |M₀ - M| ≤ 2 * (s : ℝ) := by
      have hsub_s : ((p - s : ℕ) : ℝ) = (p : ℝ) - (s : ℝ) := by
        rw [Nat.cast_sub hsp.le]
      have hraw := abs_sub_primRootMainTerm_le (p := p) (s := C.card) (z := C.card) hp3 le_rfl
      simp only [Nat.sub_self, pow_zero, mul_one] at hraw
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        linarith
      have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      have hη₁_nonneg : 0 ≤ η₁ := div_nonneg (Nat.cast_nonneg _) (by positivity)
      have hη₁_le_one : η₁ ≤ 1 := by
        dsimp [η₁]
        rw [div_le_one (by rw [hp1_cast]; exact hp1_pos)]
        exact_mod_cast Nat.totient_le (p - 1)
      have hpow_nonneg : 0 ≤ η₁ ^ C.card := pow_nonneg hη₁_nonneg _
      have hpow_le : η₁ ^ C.card ≤ 1 := pow_le_one₀ hη₁_nonneg hη₁_le_one
      have hdiff_sC : 0 ≤ (s : ℝ) - (C.card : ℝ) := by
        have hle : (C.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hC_card_le
        linarith
      have hterm2 : |((s : ℝ) - (C.card : ℝ)) * η₁ ^ C.card| ≤ (s : ℝ) - (C.card : ℝ) := by
        rw [abs_mul, abs_of_nonneg hdiff_sC, abs_of_nonneg hpow_nonneg]
        exact mul_le_of_le_one_right hdiff_sC hpow_le
      have hsplit : M₀ - M =
          (((p : ℝ) - (C.card : ℝ)) *
              ((Nat.totient (p - 1) : ℝ) / ((p : ℝ) - 1)) ^ C.card -
            (p : ℝ) * (primRootDensity p) ^ C.card) -
            ((s : ℝ) - (C.card : ℝ)) * η₁ ^ C.card := by
        dsimp [M₀, M, η₁]
        rw [hsub_s, hp1_cast]
        ring
      have htri1 : |M₀ - M| ≤
          |((p : ℝ) - (C.card : ℝ)) *
              ((Nat.totient (p - 1) : ℝ) / ((p : ℝ) - 1)) ^ C.card -
            (p : ℝ) * (primRootDensity p) ^ C.card| +
            |((s : ℝ) - (C.card : ℝ)) * η₁ ^ C.card| := by
        rw [hsplit]
        exact abs_sub _ _
      have hC_le_s : (C.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hC_card_le
      linarith
    have htri : |(subsetPrimRootCount p s C : ℝ) - M| ≤
        |(subsetPrimRootCount p s C : ℝ) - M₀| + |M₀ - M| := by
      rw [show (subsetPrimRootCount p s C : ℝ) - M =
          ((subsetPrimRootCount p s C : ℝ) - M₀) + (M₀ - M) by ring]
      exact abs_add_le _ _
    rw [hnorm_sub] at htri
    linarith

end Papers.arxiv_2105_08003
