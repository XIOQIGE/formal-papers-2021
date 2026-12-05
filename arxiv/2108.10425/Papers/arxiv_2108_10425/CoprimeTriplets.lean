module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanshen Xiao, Beining Zhou, Guoqiang Xiao,
   "On the Foundation of Sparse Sensing (Part II): Diophantine Sampling and Array
   Configuration", arXiv:2108.10425 (v1), https://arxiv.org/abs/2108.10425. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Totient

import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

/-!
# Coprime Triplets and Diophantine Sampling Density

This module formalizes the combinatorial and analytic counting estimates for third-order
Diophantine sampling triplets from Section 2.2 (`Coprime.tex:352-377`) of `arXiv:2108.10425v1`
(*On the Foundation of Sparse Sensing (Part II): Diophantine Sampling and Array Configuration*
by Hanshen Xiao, Beining Zhou, and Guoqiang Xiao), proved entirely under standard Lean axioms.

## Main declarations

- `coprimeTripletFinset`: the `Finset (ℕ × ℕ × ℕ)` of ordered triplets `(i₁, i₂, i₃)` in
  `{1, ..., N}` with `i₃ < i₂ < i₁` and `Nat.Coprime (i₁ - i₂) (i₂ - i₃)`.
- `card_coprimeTripletFinset`: exact counting formula
  `(coprimeTripletFinset N).card = ∑ s ∈ Finset.Icc 2 (N - 1), (N - s) * s.totient`.
- `shiftedRate_sub_natAbs`, `coprime_shiftedRate_sub_of_mem`,
  `exists_diophantine_coeff_of_mem_coprimeTripletFinset`: relation to shifted undersampling
  rates `M i = Γ + i` and existence of integer solutions to the linear Diophantine system with
  coefficients bounded in magnitude by `2 * (N - 1)`.
- `card_coprimeTripletFinset_ge_pi_sq`: elementary universal lower bound
  `((N : ℝ) * (N - 1) * (N - 2)) / Real.pi ^ 2 ≤ ((coprimeTripletFinset N).card : ℝ)` for
  all `N : ℕ`.
- `two_mul_choose_three_sub_eq`, `choose_three_sub_eq`, `eight_mul_choose_three_sub_le`,
  `choose_three_sub_le_sq_sub_two`, `not_choose_three_sub_lt_at_four`,
  `card_solvable_tripletSubsets_le`: exact algebra for Eq. (18), its parity upper bound on
  solvable triplet subsets, sharp quadratic-linear bound `N^2 * (N - 2) / 8`, and
  counterexample at `N = 4, Nₑ = 2` to the paper's literal `< N(N-1)(N-2)/8`.

## Source correspondence

- `Coprime.tex`:
  - `Coprime.tex:352-363` (``, ``): `coprimeTripletFinset`,
    `card_coprimeTripletFinset`, `exists_diophantine_coeff_of_mem_coprimeTripletFinset`.
  - `Coprime.tex:359-366` (``): `card_coprimeTripletFinset_ge_pi_sq`.
  - `Coprime.tex:373-377` (Eq. (18)): `choose_three_sub_eq`, `eight_mul_choose_three_sub_le`,
    `not_choose_three_sub_lt_at_four`, `card_solvable_tripletSubsets_le`.

## Source discrepancies

- In Eq. (18) (`Coprime.tex:375`), `N.choose 3 - Ne.choose 3 - (N - Ne).choose 3` equals
  `Ne * (N - Ne) * (N - 2) / 2 ≤ N^2 * (N - 2) / 8`, which exceeds `N * (N - 1) * (N - 2) / 8`
  already at `N = 4, Ne = 2` (`4 < 3` is false; see `not_choose_three_sub_lt_at_four`).
-/

public section

namespace Papers.arxiv_2108_10425

open scoped ArithmeticFunction.Moebius

/-! ### Coprime triplet finset and exact totient formula -/

/-- The `Finset` of ordered triplets `(i₁, i₂, i₃)` in `{1, ..., N}` satisfying `i₃ < i₂ < i₁`
and `Nat.Coprime (i₁ - i₂) (i₂ - i₃)` (`Coprime.tex:352-363`). -/
def coprimeTripletFinset (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 N) ×ˢ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N))).filter fun t ↦
    t.2.2 < t.2.1 ∧ t.2.1 < t.1 ∧ Nat.Coprime (t.1 - t.2.1) (t.2.1 - t.2.2)

/-- Definitional equality for `coprimeTripletFinset`. -/
theorem coprimeTripletFinset_def (N : ℕ) :
    coprimeTripletFinset N =
      ((Finset.Icc 1 N) ×ˢ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N))).filter fun t ↦
        t.2.2 < t.2.1 ∧ t.2.1 < t.1 ∧ Nat.Coprime (t.1 - t.2.1) (t.2.1 - t.2.2) := by
  rfl

/-- Membership characterization for `coprimeTripletFinset`. -/
@[simp]
theorem mem_coprimeTripletFinset_iff {N : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ coprimeTripletFinset N ↔
      1 ≤ t.2.2 ∧ t.2.2 < t.2.1 ∧ t.2.1 < t.1 ∧ t.1 ≤ N ∧
        Nat.Coprime (t.1 - t.2.1) (t.2.1 - t.2.2) := by
  simp only [coprimeTripletFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨_, h1N⟩, ⟨_, _⟩, ⟨h3, _⟩⟩, h32, h21, hcop⟩
    exact ⟨h3, h32, h21, h1N, hcop⟩
  · rintro ⟨h3, h32, h21, h1N, hcop⟩
    exact ⟨⟨⟨by omega, h1N⟩, ⟨by omega, by omega⟩, ⟨h3, by omega⟩⟩, h32, h21, hcop⟩

/-- `coprimeTripletFinset N` is empty whenever `N ≤ 2`. -/
theorem coprimeTripletFinset_eq_empty_of_le_two {N : ℕ} (hN : N ≤ 2) :
    coprimeTripletFinset N = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  rw [mem_coprimeTripletFinset_iff] at ht
  omega

/-- `coprimeTripletFinset 0` is empty. -/
@[simp]
theorem coprimeTripletFinset_zero : coprimeTripletFinset 0 = ∅ :=
  coprimeTripletFinset_eq_empty_of_le_two (by omega)

/-- `coprimeTripletFinset 1` is empty. -/
@[simp]
theorem coprimeTripletFinset_one : coprimeTripletFinset 1 = ∅ :=
  coprimeTripletFinset_eq_empty_of_le_two (by omega)

/-- `coprimeTripletFinset 2` is empty. -/
@[simp]
theorem coprimeTripletFinset_two : coprimeTripletFinset 2 = ∅ :=
  coprimeTripletFinset_eq_empty_of_le_two (by omega)

private lemma card_Icc_filter_coprime {s : ℕ} (hs : 2 ≤ s) :
    ((Finset.Icc 1 (s - 1)).filter (Nat.Coprime s)).card = s.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hvs⟩, hcop⟩; exact ⟨by omega, hcop⟩
  · rintro ⟨hvs, hcop⟩
    have hv0 : v ≠ 0 := by rintro rfl; rw [Nat.coprime_zero_right] at hcop; omega
    exact ⟨⟨by omega, by omega⟩, hcop⟩

/-- Exact cardinality of `coprimeTripletFinset N`:
`(coprimeTripletFinset N).card = ∑ s ∈ Finset.Icc 2 (N - 1), (N - s) * s.totient`. -/
theorem card_coprimeTripletFinset (N : ℕ) :
    (coprimeTripletFinset N).card = ∑ s ∈ Finset.Icc 2 (N - 1), (N - s) * s.totient := by
  by_cases hN : N ≤ 2
  · rw [coprimeTripletFinset_eq_empty_of_le_two hN, Finset.card_empty]
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  · let T : Finset (Σ s : ℕ, ℕ × ℕ) := (Finset.Icc 2 (N - 1)).sigma fun s ↦
      (Finset.Icc 1 (s - 1)).filter (Nat.Coprime s) ×ˢ Finset.Icc 1 (N - s)
    have hcardT : T.card = ∑ s ∈ Finset.Icc 2 (N - 1), (N - s) * s.totient := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
      rw [Finset.card_product, card_Icc_filter_coprime hs2, Nat.card_Icc,
        Nat.add_sub_cancel, mul_comm]
    rw [← hcardT]
    refine Finset.card_bij (fun t _ ↦ ⟨t.1 - t.2.2, (t.2.1 - t.2.2, t.2.2)⟩)
      (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_) (fun q hq ↦ ?_)
    · rw [mem_coprimeTripletFinset_iff] at ht
      rcases ht with ⟨h3, h32, h21, h1N, hcop⟩
      simp only [T, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
      have hcop' : Nat.Coprime (t.1 - t.2.2) (t.2.1 - t.2.2) := by
        have hadd : (t.1 - t.2.1) + (t.2.1 - t.2.2) = t.1 - t.2.2 := by omega
        rw [← hadd]; exact (Nat.coprime_add_self_right.mpr hcop.symm).symm
      exact ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, hcop'⟩, ⟨h3, by omega⟩⟩
    · rw [mem_coprimeTripletFinset_iff] at ht₁ ht₂
      have hs : t₁.1 - t₁.2.2 = t₂.1 - t₂.2.2 := congrArg Sigma.fst h
      have hp : (t₁.2.1 - t₁.2.2, t₁.2.2) = (t₂.2.1 - t₂.2.2, t₂.2.2) := by
        simpa [hs] using (Sigma.ext_iff.mp h).2
      have h2 : t₁.2.1 - t₁.2.2 = t₂.2.1 - t₂.2.2 := (Prod.ext_iff.mp hp).1
      have h3 : t₁.2.2 = t₂.2.2 := (Prod.ext_iff.mp hp).2
      ext <;> omega
    · simp only [T, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hq
      rcases hq with ⟨⟨hs2, hsN⟩, ⟨⟨hv1, hvs⟩, hcop⟩, ⟨hi3, hi3N⟩⟩
      refine ⟨(q.2.2 + q.1, q.2.2 + q.2.1, q.2.2), ?_, ?_⟩
      · rw [mem_coprimeTripletFinset_iff]
        refine ⟨hi3, by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩
        rw [show q.2.2 + q.1 - (q.2.2 + q.2.1) = q.1 - q.2.1 by omega,
          show q.2.2 + q.2.1 - q.2.2 = q.2.1 by omega]
        have hcop' := hcop
        rw [← show (q.1 - q.2.1) + q.2.1 = q.1 by omega] at hcop'
        exact (Nat.coprime_add_self_right.mp hcop'.symm).symm
      · exact Sigma.ext (by dsimp; omega) (heq_of_eq (Prod.ext (by dsimp; omega) rfl))

/-! ### Shifted sampling rates and Diophantine solutions -/

/-- Absolute gap between consecutive shifted sampling rates `M i = Γ + i` (`Coprime.tex:352`). -/
theorem shiftedRate_sub_natAbs (Γ : ℤ) {i j : ℕ} (hij : j ≤ i) :
    ((Γ + (i : ℤ)) - (Γ + (j : ℤ))).natAbs = i - j := by
  have h : (Γ + (i : ℤ)) - (Γ + (j : ℤ)) = ((i - j : ℕ) : ℤ) := by omega
  rw [h, Int.natAbs_natCast]

/-- Every triplet in `coprimeTripletFinset N` yields coprime shifted rate differences
`|(Γ + i₁) - (Γ + i₂)|` and `|(Γ + i₃) - (Γ + i₂)|` for any shift `Γ : ℤ`. -/
theorem coprime_shiftedRate_sub_of_mem {N : ℕ} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ coprimeTripletFinset N) (Γ : ℤ) :
    Nat.Coprime
      ((Γ + (t.1 : ℤ)) - (Γ + (t.2.1 : ℤ))).natAbs
      ((Γ + (t.2.2 : ℤ)) - (Γ + (t.2.1 : ℤ))).natAbs := by
  rw [mem_coprimeTripletFinset_iff] at ht
  rcases ht with ⟨_, h32, h21, _, hcop⟩
  have h1 : ((Γ + (t.1 : ℤ)) - (Γ + (t.2.1 : ℤ))).natAbs = t.1 - t.2.1 :=
    shiftedRate_sub_natAbs Γ h21.le
  have h2 : ((Γ + (t.2.2 : ℤ)) - (Γ + (t.2.1 : ℤ))).natAbs = t.2.1 - t.2.2 := by
    rw [← Int.natAbs_neg, neg_sub]
    exact shiftedRate_sub_natAbs Γ h32.le
  rwa [h1, h2]

/-- Each triplet `(i₁, i₂, i₃) ∈ coprimeTripletFinset N` admits integer solutions `a, b` to
equations `(wanted)` and `(feiyang)` (`Coprime.tex:332-363`) for `M i = Γ + i`, with sign
pattern `a₁ > 0, a₂ < 0, a₃ > 0`, `b₁ > 0, b₂ < 0, b₃ > 0`, and magnitudes bounded by
`2 * (N - 1)`. -/
theorem exists_diophantine_coeff_of_mem_coprimeTripletFinset {N : ℕ} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ coprimeTripletFinset N) (Γ : ℤ) :
    let M : ℕ → ℤ := fun i ↦ Γ + (i : ℤ)
    ∃ a₁ a₂ a₃ b₁ b₂ b₃ : ℤ,
      a₁ * M t.1 + a₂ * M t.2.1 + a₃ * M t.2.2 = 0 ∧
      a₁ + a₂ + a₃ = 0 ∧
      b₁ * M t.1 + b₂ * M t.2.1 + b₃ * M t.2.2 = 1 ∧
      b₁ + b₂ + b₃ = 0 ∧
      0 < a₁ ∧ a₂ < 0 ∧ 0 < a₃ ∧
      0 < b₁ ∧ b₂ < 0 ∧ 0 < b₃ ∧
      |a₁| ≤ 2 * ((N : ℤ) - 1) ∧ |a₂| ≤ 2 * ((N : ℤ) - 1) ∧ |a₃| ≤ 2 * ((N : ℤ) - 1) ∧
      |b₁| ≤ 2 * ((N : ℤ) - 1) ∧ |b₂| ≤ 2 * ((N : ℤ) - 1) ∧ |b₃| ≤ 2 * ((N : ℤ) - 1) := by
  intro M
  rw [mem_coprimeTripletFinset_iff] at ht
  rcases ht with ⟨h3, h32, h21, h1N, hcop⟩
  set d₁ : ℤ := (t.1 : ℤ) - (t.2.1 : ℤ)
  set d₂ : ℤ := (t.2.1 : ℤ) - (t.2.2 : ℤ)
  have hd₁ : 1 ≤ d₁ := by omega
  have hd₂ : 1 ≤ d₂ := by omega
  have hsum_d : d₁ + d₂ ≤ (N : ℤ) - 1 := by omega
  have hgcd : ((t.1 - t.2.1).gcd (t.2.1 - t.2.2) : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
  have hbez := Nat.gcd_eq_gcd_ab (t.1 - t.2.1) (t.2.1 - t.2.2)
  rw [hgcd] at hbez
  have hd₁_cast : ((t.1 - t.2.1 : ℕ) : ℤ) = d₁ := by omega
  have hd₂_cast : ((t.2.1 - t.2.2 : ℕ) : ℤ) = d₂ := by omega
  rw [hd₁_cast, hd₂_cast] at hbez
  let u₀ : ℤ := Nat.gcdA (t.1 - t.2.1) (t.2.1 - t.2.2)
  let v₀ : ℤ := -Nat.gcdB (t.1 - t.2.1) (t.2.1 - t.2.2)
  have huv₀ : u₀ * d₁ - v₀ * d₂ = 1 := by dsimp [u₀, v₀]; linarith
  let q : ℤ := (u₀ - 1) / d₂
  let u₁ : ℤ := u₀ - q * d₂
  let v₁ : ℤ := v₀ - q * d₁
  have huv₁ : u₁ * d₁ - v₁ * d₂ = 1 := by dsimp [u₁, v₁]; linarith
  have hu₁_mod : u₁ = (u₀ - 1) % d₂ + 1 := by
    have hdm := Int.emod_add_mul_ediv (u₀ - 1) d₂
    dsimp [u₁, q]; linarith
  have hu₁_ge : 1 ≤ u₁ := by
    have hrem := Int.emod_nonneg (u₀ - 1) (by linarith : d₂ ≠ 0); linarith
  have hu₁_le : u₁ ≤ d₂ := by
    have hrem := Int.emod_lt_of_pos (u₀ - 1) (by linarith : 0 < d₂); linarith
  have hv₁_ge : 0 ≤ v₁ := by
    by_contra hv
    have : v₁ ≤ -1 := by omega
    nlinarith
  have hv₁_le : v₁ ≤ d₁ - 1 := by
    by_contra hv
    have : d₁ ≤ v₁ := by omega
    nlinarith
  let b₁ : ℤ := if v₁ = 0 then u₁ + d₂ else u₁
  let b₃ : ℤ := if v₁ = 0 then v₁ + d₁ else v₁
  have hb₁₃ : b₁ * d₁ - b₃ * d₂ = 1 := by
    dsimp [b₁, b₃]; split_ifs <;> linarith
  have hb₁_pos : 0 < b₁ := by dsimp [b₁]; split_ifs <;> omega
  have hb₃_pos : 0 < b₃ := by dsimp [b₃]; split_ifs <;> omega
  have hb₁₃_sum : b₁ + b₃ ≤ 2 * ((N : ℤ) - 1) := by
    dsimp [b₁, b₃]; split_ifs <;> omega
  refine ⟨d₂, -(d₁ + d₂), d₁, b₁, -(b₁ + b₃), b₃, ?_⟩
  have hM1 : M t.1 - M t.2.1 = d₁ := by dsimp [M, d₁]; ring
  have hM3 : M t.2.2 - M t.2.1 = -d₂ := by dsimp [M, d₂]; ring
  refine ⟨?_, by ring, ?_, by ring, hd₂, by omega, hd₁, hb₁_pos, by omega, hb₃_pos,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc d₂ * M t.1 + -(d₁ + d₂) * M t.2.1 + d₁ * M t.2.2
        = d₂ * (M t.1 - M t.2.1) + d₁ * (M t.2.2 - M t.2.1) := by ring
      _ = d₂ * d₁ + d₁ * (-d₂) := by rw [hM1, hM3]
      _ = 0 := by ring
  · calc b₁ * M t.1 + -(b₁ + b₃) * M t.2.1 + b₃ * M t.2.2
        = b₁ * (M t.1 - M t.2.1) + b₃ * (M t.2.2 - M t.2.1) := by ring
      _ = b₁ * d₁ - b₃ * d₂ := by rw [hM1, hM3]; ring
      _ = 1 := hb₁₃
  all_goals rw [abs_le]; constructor <;> omega

/-! ### Universal elementary lower bound via Möbius inversion -/

private lemma small_weightedTotientSum_bound :
    ∀ N ∈ Finset.Icc 3 33,
      1000 * N * (N - 1) * (N - 2) ≤
        9869 * ∑ s ∈ Finset.Icc 2 (N - 1), (N - s) * s.totient := by
  decide

private lemma cast_fullWeightedTotientSum_eq_sum_moebius {N : ℕ} (hN : 2 ≤ N) :
    ((∑ s ∈ Finset.Icc 1 (N - 1), (N - s) * s.totient : ℕ) : ℝ) =
      ∑ d ∈ Finset.Icc 1 (N - 1), (μ d : ℝ) *
        ∑ j ∈ Finset.Icc 1 ((N - 1) / d), (j : ℝ) * ((N : ℝ) - (d : ℝ) * (j : ℝ)) := by
  let M : ℕ := N - 1
  let S := Finset.Icc 1 M
  have h1 : ((∑ s ∈ S, (N - s) * s.totient : ℕ) : ℤ) =
      ∑ s ∈ S, ∑ x ∈ s.divisorsAntidiagonal, μ x.1 * ((x.2 : ℤ) * ((N : ℤ) - (s : ℤ))) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsM : s ≤ M := (Finset.mem_Icc.mp hs).2
    have hNs : ((N - s : ℕ) : ℤ) = (N : ℤ) - (s : ℤ) := by omega
    rw [Nat.cast_mul, hNs, Nat.cast_totient_eq_sum_moebius, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have lhs_eq : (∑ s ∈ S, ∑ x ∈ s.divisorsAntidiagonal,
        μ x.1 * ((x.2 : ℤ) * ((N : ℤ) - (s : ℤ)))) =
      ∑ p ∈ S.sigma fun s ↦ s.divisorsAntidiagonal,
        μ p.2.1 * ((p.2.2 : ℤ) * ((N : ℤ) - (p.1 : ℤ))) :=
    Finset.sum_sigma' S (fun s ↦ s.divisorsAntidiagonal)
      (fun s x ↦ μ x.1 * ((x.2 : ℤ) * ((N : ℤ) - (s : ℤ))))
  have rhs_eq : (∑ d ∈ S, μ d * ∑ j ∈ Finset.Icc 1 (M / d),
        (j : ℤ) * ((N : ℤ) - (d : ℤ) * (j : ℤ))) =
      ∑ p ∈ S.sigma fun d ↦ Finset.Icc 1 (M / d),
        μ p.1 * ((p.2 : ℤ) * ((N : ℤ) - (p.1 : ℤ) * (p.2 : ℤ))) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_sigma' S (fun d ↦ Finset.Icc 1 (M / d))
      (fun d j ↦ μ d * ((j : ℤ) * ((N : ℤ) - (d : ℤ) * (j : ℤ))))
  have h2 : (∑ s ∈ S, ∑ x ∈ s.divisorsAntidiagonal,
        μ x.1 * ((x.2 : ℤ) * ((N : ℤ) - (s : ℤ)))) =
      ∑ d ∈ S, μ d * ∑ j ∈ Finset.Icc 1 (M / d),
        (j : ℤ) * ((N : ℤ) - (d : ℤ) * (j : ℤ)) := by
    rw [lhs_eq, rhs_eq]
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2.1, p.2.2⟩) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal, S] at hp ⊢
      rcases hp with ⟨⟨_, hsM⟩, ⟨hprod, hne⟩⟩
      have hdpos : 0 < p.2.1 := Nat.pos_of_ne_zero fun h0 ↦ hne (by simp [← hprod, h0])
      have hjpos : 0 < p.2.2 := Nat.pos_of_ne_zero fun h0 ↦ hne (by simp [← hprod, h0])
      refine ⟨⟨hdpos, ?_⟩, hjpos, ?_⟩
      · calc p.2.1 ≤ p.2.1 * p.2.2 := Nat.le_mul_of_pos_right p.2.1 hjpos
          _ = p.1 := hprod
          _ ≤ M := hsM
      · exact (Nat.le_div_iff_mul_le hdpos).mpr (by simpa [mul_comm, hprod] using hsM)
    · simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, S] at hp₁ hp₂
      have hd : p₁.2.1 = p₂.2.1 := congrArg Sigma.fst h
      have hj : p₁.2.2 = p₂.2.2 := by simpa [hd] using (Sigma.ext_iff.mp h).2
      have hs : p₁.1 = p₂.1 := by rw [← hp₁.2.1, ← hp₂.2.1, hd, hj]
      exact Sigma.ext hs (heq_of_eq (Prod.ext hd hj))
    · simp only [Finset.mem_sigma, Finset.mem_Icc, S] at hq
      rcases hq with ⟨⟨hd1, _⟩, ⟨hj1, hjdiv⟩⟩
      have hmulM : q.1 * q.2 ≤ M :=
        ((Nat.le_div_iff_mul_le hd1).mp hjdiv).trans' (by rw [mul_comm])
      exact ⟨⟨q.1 * q.2, (q.1, q.2)⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hj1, hmulM⟩,
         Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hd1 hj1).ne'⟩⟩, rfl⟩
    · simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, S] at hp
      rw [← hp.2.1, Nat.cast_mul]
  simpa [M, S] using congrArg (Int.cast : ℤ → ℝ) (h1.trans h2)

private lemma six_mul_sum_Icc (m : ℕ) :
    6 * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) = 3 * (m : ℝ) * ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    ring

private lemma six_mul_sum_Icc_sq (m : ℕ) :
    6 * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    ring

private lemma err_G_bounds {N d : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) :
    let m := (N - 1) / d
    let G := ∑ j ∈ Finset.Icc 1 m, (j : ℝ) * ((N : ℝ) - (d : ℝ) * (j : ℝ))
    0 ≤ (N : ℝ) ^ 3 / (6 * (d : ℝ) ^ 2) - G ∧
      (N : ℝ) ^ 3 / (6 * (d : ℝ) ^ 2) - G ≤ (N : ℝ) / 6 := by
  intro m G
  have hm_le : d * m ≤ N - 1 := by simpa [mul_comm] using Nat.div_mul_le_self (N - 1) d
  have hm_lt : N - 1 < d * m + d := by
    dsimp [m]; nlinarith [Nat.lt_div_mul_add (a := N - 1) (b := d) hd]
  let rNat : ℕ := N - d * m
  have hr1 : 1 ≤ rNat := by omega
  have hrd : rNat ≤ d := by omega
  let r : ℝ := (rNat : ℝ)
  have hr_ge : 1 ≤ r := by dsimp [r]; exact_mod_cast hr1
  have hr_le_d : r ≤ (d : ℝ) := by dsimp [r]; exact_mod_cast hrd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hdr : (d : ℝ) * (m : ℝ) = (N : ℝ) - r := by
    have hnat : d * m + rNat = N := by omega
    have hr := congrArg (Nat.cast : ℕ → ℝ) hnat
    push_cast at hr; dsimp [r]; linarith
  have hG_eq : 6 * G = (N : ℝ) * (3 * (m : ℝ) * ((m : ℝ) + 1)) -
      (d : ℝ) * ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1)) := by
    have hG_split : G = (N : ℝ) * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) -
        (d : ℝ) * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 2 := by
      dsimp [G]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hG_split, mul_sub]
    linear_combination (N : ℝ) * six_mul_sum_Icc m - (d : ℝ) * six_mul_sum_Icc_sq m
  have hpoly : (N : ℝ) ^ 3 - 6 * (d : ℝ) ^ 2 * G =
      (d : ℝ) ^ 2 * (N : ℝ) - r * ((d : ℝ) ^ 2 - r ^ 2) -
        3 * r * ((d : ℝ) - r) * ((N : ℝ) - r) := by
    calc (N : ℝ) ^ 3 - 6 * (d : ℝ) ^ 2 * G
        = (N : ℝ) ^ 3 - (d : ℝ) ^ 2 * (6 * G) := by ring
      _ = (N : ℝ) ^ 3 - (d : ℝ) ^ 2 * ((N : ℝ) * (3 * (m : ℝ) * ((m : ℝ) + 1)) -
            (d : ℝ) * ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1))) := by rw [hG_eq]
      _ = (N : ℝ) ^ 3 - (3 * (N : ℝ) * ((d : ℝ) * (m : ℝ)) * ((d : ℝ) * (m : ℝ) + (d : ℝ)) -
            ((d : ℝ) * (m : ℝ)) * ((d : ℝ) * (m : ℝ) + (d : ℝ)) *
              (2 * ((d : ℝ) * (m : ℝ)) + (d : ℝ))) := by ring
      _ = (N : ℝ) ^ 3 - (3 * (N : ℝ) * ((N : ℝ) - r) * ((N : ℝ) - r + (d : ℝ)) -
            ((N : ℝ) - r) * ((N : ℝ) - r + (d : ℝ)) * (2 * ((N : ℝ) - r) + (d : ℝ))) := by
          rw [hdr]
      _ = (d : ℝ) ^ 2 * (N : ℝ) - r * ((d : ℝ) ^ 2 - r ^ 2) -
            3 * r * ((d : ℝ) - r) * ((N : ℝ) - r) := by ring
  have hNr_nonneg : 0 ≤ (N : ℝ) - r := by rw [← hdr]; positivity
  have hr_nonneg : 0 ≤ r := by positivity
  have hlower_num : 0 ≤ (N : ℝ) ^ 3 - 6 * (d : ℝ) ^ 2 * G := by
    have h4 : 4 * ((N : ℝ) ^ 3 - 6 * (d : ℝ) ^ 2 * G) =
        ((N : ℝ) - r) * ((2 * (d : ℝ) - 3 * r) ^ 2 + 3 * r ^ 2) + 4 * r ^ 3 := by
      rw [hpoly]; ring
    have hsq : 0 ≤ (2 * (d : ℝ) - 3 * r) ^ 2 + 3 * r ^ 2 := by positivity
    nlinarith
  have hupper_num : (N : ℝ) ^ 3 - 6 * (d : ℝ) ^ 2 * G ≤ (d : ℝ) ^ 2 * (N : ℝ) := by
    rw [hpoly]
    have h1 : 0 ≤ r * (((d : ℝ) - r) * ((d : ℝ) + r)) := by
      have : 0 ≤ (d : ℝ) - r := by linarith
      have : 0 ≤ (d : ℝ) + r := by linarith
      positivity
    have h2 : 0 ≤ 3 * r * ((d : ℝ) - r) * ((N : ℝ) - r) := by
      have : 0 ≤ (d : ℝ) - r := by linarith
      positivity
    nlinarith
  have hden : 0 < 6 * (d : ℝ) ^ 2 := by positivity
  constructor
  · rw [sub_nonneg, le_div_iff₀ hden]
    linarith
  · rw [sub_le_iff_le_add]
    have hd_sq : (d : ℝ) ^ 2 ≠ 0 := by positivity
    have hdiv : (N : ℝ) ^ 3 / (6 * (d : ℝ) ^ 2) - (N : ℝ) / 6 ≤ G := by
      have hnum : (N : ℝ) ^ 3 - (d : ℝ) ^ 2 * (N : ℝ) ≤ 6 * (d : ℝ) ^ 2 * G := by linarith
      calc (N : ℝ) ^ 3 / (6 * (d : ℝ) ^ 2) - (N : ℝ) / 6
          = ((N : ℝ) ^ 3 - (d : ℝ) ^ 2 * (N : ℝ)) / (6 * (d : ℝ) ^ 2) := by field_simp [hd_sq]
        _ ≤ (6 * (d : ℝ) ^ 2 * G) / (6 * (d : ℝ) ^ 2) := div_le_div_of_nonneg_right hnum hden.le
        _ = G := by field_simp [hd_sq]
    linarith

private lemma moebius_eq_zero_of_four_dvd {d : ℕ} (hd : 4 ∣ d) : μ d = 0 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · refine ArithmeticFunction.moebius_eq_zero_of_not_squarefree ?_
    intro hsf
    exact (by decide : ¬ IsUnit (2 : ℕ)) (hsf 2 (by simpa using hd))

private lemma card_filter_not_four_dvd_Icc (M : ℕ) :
    4 * ((Finset.Icc 1 M).filter fun d ↦ ¬ 4 ∣ d).card ≤ 3 * (M + 1) := by
  have hdisj : Disjoint ((Finset.Icc 1 M).filter fun d ↦ 4 ∣ d)
      ((Finset.Icc 1 M).filter fun d ↦ ¬ 4 ∣ d) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : ((Finset.Icc 1 M).filter fun d ↦ 4 ∣ d) ∪
      ((Finset.Icc 1 M).filter fun d ↦ ¬ 4 ∣ d) = Finset.Icc 1 M := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hsplit : ((Finset.Icc 1 M).filter fun d ↦ 4 ∣ d).card +
      ((Finset.Icc 1 M).filter fun d ↦ ¬ 4 ∣ d).card = M := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc]; omega
  have himg_sub : (Finset.Icc 1 (M / 4)).image (fun k ↦ 4 * k) ⊆
      (Finset.Icc 1 M).filter (fun d ↦ 4 ∣ d) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    have h4k : 4 * k ≤ M := by have := Nat.div_mul_le_self M 4; nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h4k⟩, dvd_mul_right 4 k⟩
  have hinj : Function.Injective (fun k : ℕ ↦ 4 * k) := fun _ _ h ↦
    Nat.mul_left_cancel (by decide) h
  have hle : M / 4 ≤ ((Finset.Icc 1 M).filter (fun d ↦ 4 ∣ d)).card := by
    have hcard := Finset.card_le_card himg_sub
    rwa [Finset.card_image_of_injective _ hinj, Nat.card_Icc, Nat.add_sub_cancel] at hcard
  omega

private lemma moebius_block_ineq {a : ℝ} (ha : 0 < a) :
    1 / (a + 1) ^ 2 + 1 / (a + 2) ^ 2 + 1 / (a + 3) ^ 2 ≤
      (3 / 4) * (1 / a - 1 / (a + 4)) := by
  set u : ℝ := a * (a + 4)
  have hu : 0 < u := by positivity
  have h13 : 1 / (a + 1) ^ 2 + 1 / (a + 3) ^ 2 ≤ 2 / u := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hu]
    have hdiff : 2 * ((a + 1) ^ 2 * (a + 3) ^ 2) - u * (1 * (a + 3) ^ 2 + (a + 1) ^ 2 * 1) =
        2 * a ^ 2 + 8 * a + 18 := by
      dsimp [u]; ring
    nlinarith
  have h2 : 1 / (a + 2) ^ 2 ≤ 1 / u :=
    one_div_le_one_div_of_le hu (by dsimp [u]; nlinarith)
  have hadd : 2 / u + 1 / u = 3 / u := by ring
  have hrhs : (3 / 4) * (1 / a - 1 / (a + 4)) = 3 / u := by
    dsimp [u]; field_simp; ring
  linarith

private lemma abs_moebius_tail_le {N : ℕ} (hN : 5 ≤ N) :
    |∑ d ∈ Finset.Icc 1 (N - 1), (μ d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2| ≤
      3 / (4 * ((N : ℝ) - 4)) := by
  have hsplit := ArithmeticFunction.summable_moebius_div_sq.sum_add_tsum_nat_add N
  have hset : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hrange : (∑ d ∈ Finset.range N, (μ d : ℝ) / (d : ℝ) ^ 2) =
      ∑ d ∈ Finset.Icc 1 (N - 1), (μ d : ℝ) / (d : ℝ) ^ 2 := by
    rw [hset, Finset.sum_insert (by simp)]
    simp
  rw [hrange, ArithmeticFunction.tsum_moebius_div_sq] at hsplit
  have hdiff : ∑ d ∈ Finset.Icc 1 (N - 1), (μ d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2 =
      -∑' k : ℕ, (μ (k + N) : ℝ) / ((k + N : ℕ) : ℝ) ^ 2 := by
    linarith
  rw [hdiff, abs_neg]
  let f : ℕ → ℝ := fun n ↦ ‖(μ n : ℝ) / (n : ℝ) ^ 2‖
  have hf_sum : Summable f := ArithmeticFunction.summable_norm_moebius_div_sq
  have hnorm_N : Summable fun k : ℕ ↦ f (k + N) := (summable_nat_add_iff N).mpr hf_sum
  have hbound : |∑' k : ℕ, (μ (k + N) : ℝ) / ((k + N : ℕ) : ℝ) ^ 2| ≤ ∑' k : ℕ, f (k + N) := by
    simpa only [f, Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_N
  let k₀ : ℕ := (N - 1) / 4
  have hk₀_ge : 1 ≤ k₀ := by omega
  have hN4_le : N - 4 ≤ 4 * k₀ := by omega
  let r : ℕ := N - (4 * k₀ + 1)
  have hN_eq : r + (4 * k₀ + 1) = N := by omega
  have hnorm_A : Summable fun k : ℕ ↦ f (k + (4 * k₀ + 1)) :=
    (summable_nat_add_iff (4 * k₀ + 1)).mpr hf_sum
  have htail_le : ∑' k : ℕ, f (k + N) ≤ ∑' k : ℕ, f (k + (4 * k₀ + 1)) := by
    have hs := hnorm_A.sum_add_tsum_nat_add r
    have hshift : (∑' k : ℕ, f ((k + r) + (4 * k₀ + 1))) = ∑' k : ℕ, f (k + N) := by
      refine tsum_congr fun k ↦ ?_
      rw [Nat.add_assoc, hN_eq]
    have hnonneg : 0 ≤ ∑ k ∈ Finset.range r, f (k + (4 * k₀ + 1)) :=
      Finset.sum_nonneg fun k _ ↦ norm_nonneg _
    linarith
  have hblock_sum : ∀ M : ℕ,
      ∑ k ∈ Finset.range (4 * M), f (k + (4 * k₀ + 1)) ≤
        (3 / 4) * (1 / (4 * (k₀ : ℝ)) - 1 / (4 * ((k₀ + M : ℕ) : ℝ))) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hrange4 : ∑ k ∈ Finset.range (4 * (M + 1)), f (k + (4 * k₀ + 1)) =
          ∑ k ∈ Finset.range (4 * M), f (k + (4 * k₀ + 1)) +
            (f (4 * M + (4 * k₀ + 1)) + f (4 * M + 1 + (4 * k₀ + 1)) +
             f (4 * M + 2 + (4 * k₀ + 1)) + f (4 * M + 3 + (4 * k₀ + 1))) := by
        rw [show 4 * (M + 1) = 4 * M + 1 + 1 + 1 + 1 by omega]
        simp only [Finset.sum_range_succ]
        ring
      rw [hrange4]
      let a : ℝ := 4 * ((k₀ + M : ℕ) : ℝ)
      have ha : 0 < a := by
        have hkpos : (0 : ℝ) < (k₀ + M : ℕ) := by exact_mod_cast (by omega : 0 < k₀ + M)
        dsimp [a]; positivity
      have hterm_le : ∀ j : ℕ, f (4 * M + j + (4 * k₀ + 1)) ≤ 1 / (a + (j : ℝ) + 1) ^ 2 := by
        intro j
        have hn : ((4 * M + j + (4 * k₀ + 1) : ℕ) : ℝ) = a + (j : ℝ) + 1 := by
          dsimp [a]; push_cast; ring
        have hap : (0 : ℝ) < a + (j : ℝ) + 1 := by positivity
        simp only [f, Real.norm_eq_abs, abs_div, abs_pow, hn, abs_of_pos hap]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := 4 * M + j + (4 * k₀ + 1))
      have h0 : f (4 * M + (4 * k₀ + 1)) ≤ 1 / (a + 1) ^ 2 := by simpa using hterm_le 0
      have h1 : f (4 * M + 1 + (4 * k₀ + 1)) ≤ 1 / (a + 2) ^ 2 := by
        have ht := hterm_le 1
        rw [show a + ((1 : ℕ) : ℝ) + 1 = a + 2 by norm_num; ring] at ht
        exact ht
      have h2 : f (4 * M + 2 + (4 * k₀ + 1)) ≤ 1 / (a + 3) ^ 2 := by
        have ht := hterm_le 2
        rw [show a + ((2 : ℕ) : ℝ) + 1 = a + 3 by norm_num; ring] at ht
        exact ht
      have h3 : f (4 * M + 3 + (4 * k₀ + 1)) = 0 := by
        dsimp [f]
        have hd4 : 4 ∣ 4 * M + 3 + (4 * k₀ + 1) := ⟨M + k₀ + 1, by omega⟩
        rw [moebius_eq_zero_of_four_dvd hd4]; simp
      have hblk := moebius_block_ineq ha
      have ha4 : a + 4 = 4 * ((k₀ + (M + 1) : ℕ) : ℝ) := by dsimp [a]; push_cast; ring
      rw [← ha4]
      linarith [ih, h0, h1, h2, h3, hblk]
  have hpart_le : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, f (k + (4 * k₀ + 1)) ≤ 3 / (4 * ((N : ℝ) - 4)) := by
    intro K
    have hsub : ∑ k ∈ Finset.range K, f (k + (4 * k₀ + 1)) ≤
        ∑ k ∈ Finset.range (4 * K), f (k + (4 * k₀ + 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ ↦ norm_nonneg _)
    have hN4_pos : (0 : ℝ) < (N : ℝ) - 4 := by
      have : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hN4_leR : (N : ℝ) - 4 ≤ 4 * (k₀ : ℝ) := by
      have hcast : ((N - 4 : ℕ) : ℝ) = (N : ℝ) - 4 := by
        rw [Nat.cast_sub (by omega : 4 ≤ N)]; norm_num
      have hleR : ((N - 4 : ℕ) : ℝ) ≤ ((4 * k₀ : ℕ) : ℝ) := by exact_mod_cast hN4_le
      rw [hcast] at hleR; simpa using hleR
    have hinv : 1 / (4 * (k₀ : ℝ)) ≤ 1 / ((N : ℝ) - 4) :=
      one_div_le_one_div_of_le hN4_pos hN4_leR
    have hkM_pos : 0 ≤ 1 / (4 * ((k₀ + K : ℕ) : ℝ)) := by positivity
    have hN4_ne : (N : ℝ) - 4 ≠ 0 := hN4_pos.ne'
    calc ∑ k ∈ Finset.range K, f (k + (4 * k₀ + 1))
        ≤ ∑ k ∈ Finset.range (4 * K), f (k + (4 * k₀ + 1)) := hsub
      _ ≤ (3 / 4) * (1 / (4 * (k₀ : ℝ)) - 1 / (4 * ((k₀ + K : ℕ) : ℝ))) := hblock_sum K
      _ ≤ (3 / 4) * (1 / (4 * (k₀ : ℝ))) := by nlinarith
      _ ≤ (3 / 4) * (1 / ((N : ℝ) - 4)) := by nlinarith
      _ = 3 / (4 * ((N : ℝ) - 4)) := by field_simp [hN4_ne]
  have htsum_A : ∑' k : ℕ, f (k + (4 * k₀ + 1)) ≤ 3 / (4 * ((N : ℝ) - 4)) :=
    hnorm_A.tsum_le_of_sum_range_le hpart_le
  linarith

private lemma large_weightedTotientSum_bound {N : ℕ} (hN : 34 ≤ N) :
    ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) / Real.pi ^ 2 ≤
      ((∑ s ∈ Finset.Icc 2 (N - 1), (N - s) * s.totient : ℕ) : ℝ) := by
  have hN2 : 2 ≤ N := by omega
  have hN5 : 5 ≤ N := by omega
  let S : ℕ := ∑ s ∈ Finset.Icc 2 (N - 1), (N - s) * s.totient
  let F : ℕ := ∑ s ∈ Finset.Icc 1 (N - 1), (N - s) * s.totient
  have hFS : F = (N - 1) + S := by
    dsimp [F, S]
    have hsplit : Finset.Icc 1 (N - 1) = insert 1 (Finset.Icc 2 (N - 1)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp
  have hFS_real : (S : ℝ) = (F : ℝ) - ((N : ℝ) - 1) := by
    have hnat : S + (N - 1) = F := by omega
    have hr := congrArg (Nat.cast : ℕ → ℝ) hnat
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hr
    linarith
  let G : ℕ → ℝ := fun d ↦
    ∑ j ∈ Finset.Icc 1 ((N - 1) / d), (j : ℝ) * ((N : ℝ) - (d : ℝ) * (j : ℝ))
  have hF_eq : (F : ℝ) = ((N : ℝ) ^ 3 / 6) *
      (∑ d ∈ Finset.Icc 1 (N - 1), (μ d : ℝ) / (d : ℝ) ^ 2) -
      ∑ d ∈ Finset.Icc 1 (N - 1), (μ d : ℝ) * ((N : ℝ) ^ 3 / (6 * (d : ℝ) ^ 2) - G d) := by
    rw [cast_fullWeightedTotientSum_eq_sum_moebius hN2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp [G]; ring
  have hmain_term : (6 / Real.pi ^ 2 - 3 / (4 * ((N : ℝ) - 4))) ≤
      ∑ d ∈ Finset.Icc 1 (N - 1), (μ d : ℝ) / (d : ℝ) ^ 2 :=
    (abs_le.mp (abs_moebius_tail_le hN5)).1 |> fun h ↦ by linarith
  have herr_sum : ∑ d ∈ Finset.Icc 1 (N - 1),
      (μ d : ℝ) * ((N : ℝ) ^ 3 / (6 * (d : ℝ) ^ 2) - G d) ≤ (N : ℝ) ^ 2 / 8 := by
    calc ∑ d ∈ Finset.Icc 1 (N - 1), (μ d : ℝ) * ((N : ℝ) ^ 3 / (6 * (d : ℝ) ^ 2) - G d)
        ≤ ∑ d ∈ Finset.Icc 1 (N - 1),
            |(μ d : ℝ) * ((N : ℝ) ^ 3 / (6 * (d : ℝ) ^ 2) - G d)| :=
          Finset.sum_le_sum fun d _ ↦ le_abs_self _
      _ ≤ ∑ d ∈ Finset.Icc 1 (N - 1), if 4 ∣ d then (0 : ℝ) else (N : ℝ) / 6 := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rw [Finset.mem_Icc] at hd
          split_ifs with hd4
          · rw [moebius_eq_zero_of_four_dvd hd4]; simp
          · have hbd := err_G_bounds hd.1 hN2
            have hmu : |(μ d : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
            have habs : |(N : ℝ) ^ 3 / (6 * (d : ℝ) ^ 2) - G d| ≤ (N : ℝ) / 6 :=
              abs_le.mpr ⟨by linarith [hbd.1, (by positivity : (0 : ℝ) ≤ (N : ℝ) / 6)], hbd.2⟩
            rw [abs_mul]
            calc |(μ d : ℝ)| * |(N : ℝ) ^ 3 / (6 * (d : ℝ) ^ 2) - G d|
                ≤ 1 * ((N : ℝ) / 6) := mul_le_mul hmu habs (abs_nonneg _) zero_le_one
              _ = (N : ℝ) / 6 := one_mul _
      _ = (((Finset.Icc 1 (N - 1)).filter fun d ↦ ¬ 4 ∣ d).card : ℝ) * ((N : ℝ) / 6) := by
          simp [Finset.sum_ite, Finset.filter_not]
      _ ≤ (3 / 4 * (N : ℝ)) * ((N : ℝ) / 6) := by
          have hcnt : 4 * ((Finset.Icc 1 (N - 1)).filter fun d ↦ ¬ 4 ∣ d).card ≤ 3 * N := by
            have := card_filter_not_four_dvd_Icc (N - 1)
            rwa [Nat.sub_add_cancel (by omega : 1 ≤ N)] at this
          have hcntR : (((Finset.Icc 1 (N - 1)).filter fun d ↦ ¬ 4 ∣ d).card : ℝ) ≤
              3 / 4 * (N : ℝ) := by
            have h4 : 4 * (((Finset.Icc 1 (N - 1)).filter fun d ↦ ¬ 4 ∣ d).card : ℝ) ≤
                3 * (N : ℝ) := by exact_mod_cast hcnt
            linarith
          exact mul_le_mul_of_nonneg_right hcntR (by positivity)
      _ = (N : ℝ) ^ 2 / 8 := by ring
  have hN34 : (34 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN4_ne : (N : ℝ) - 4 ≠ 0 := by linarith
  have hS_ge : (N : ℝ) ^ 3 / Real.pi ^ 2 - (N : ℝ) ^ 3 / (8 * ((N : ℝ) - 4)) -
      (N : ℝ) ^ 2 / 8 - ((N : ℝ) - 1) ≤ (S : ℝ) := by
    have h1 : ((N : ℝ) ^ 3 / 6) * (6 / Real.pi ^ 2 - 3 / (4 * ((N : ℝ) - 4))) ≤
        ((N : ℝ) ^ 3 / 6) * ∑ d ∈ Finset.Icc 1 (N - 1), (μ d : ℝ) / (d : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hmain_term (by positivity)
    have hsimp : ((N : ℝ) ^ 3 / 6) * (6 / Real.pi ^ 2 - 3 / (4 * ((N : ℝ) - 4))) =
        (N : ℝ) ^ 3 / Real.pi ^ 2 - (N : ℝ) ^ 3 / (8 * ((N : ℝ) - 4)) := by
      field_simp [hN4_ne]; ring
    linarith [hFS_real, hF_eq, herr_sum, h1, hsimp]
  have hpi_sq : Real.pi ^ 2 < 3969 / 400 := by
    have hlt : Real.pi < 63 / 20 := by linarith [Real.pi_lt_d2]
    have hpos : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hnum_nonneg : 0 ≤ 3 * (N : ℝ) ^ 2 - 2 * (N : ℝ) := by nlinarith
  have hpi_inv : 400 / 3969 * (3 * (N : ℝ) ^ 2 - 2 * (N : ℝ)) ≤
      (3 * (N : ℝ) ^ 2 - 2 * (N : ℝ)) / Real.pi ^ 2 := by
    rw [le_div_iff₀ (pow_pos Real.pi_pos 2)]
    nlinarith
  have hpoly_nonneg : (N : ℝ) ^ 3 / (8 * ((N : ℝ) - 4)) + (N : ℝ) ^ 2 / 8 + ((N : ℝ) - 1) ≤
      400 / 3969 * (3 * (N : ℝ) ^ 2 - 2 * (N : ℝ)) := by
    have hden : 0 < 8 * ((N : ℝ) - 4) := by linarith
    rw [← sub_nonneg]
    have hid : 400 / 3969 * (3 * (N : ℝ) ^ 2 - 2 * (N : ℝ)) -
        ((N : ℝ) ^ 3 / (8 * ((N : ℝ) - 4)) + (N : ℝ) ^ 2 / 8 + ((N : ℝ) - 1)) =
        (1662 * (N : ℝ) ^ 3 - 60676 * (N : ℝ) ^ 2 + 184360 * (N : ℝ) - 127008) /
          (3969 * (8 * ((N : ℝ) - 4))) := by field_simp [hN4_ne]; ring
    rw [hid]
    refine div_nonneg ?_ (by positivity)
    have hfac : 1662 * (N : ℝ) ^ 3 - 60676 * (N : ℝ) ^ 2 + 184360 * (N : ℝ) - 127008 =
        1662 * ((N : ℝ) - 34) ^ 3 + 108848 * ((N : ℝ) - 34) ^ 2 +
          1822208 * ((N : ℝ) - 34) + 1323024 := by ring
    rw [hfac]
    have : 0 ≤ (N : ℝ) - 34 := by linarith
    positivity
  have hdiff_id : ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) / Real.pi ^ 2 =
      (N : ℝ) ^ 3 / Real.pi ^ 2 - (3 * (N : ℝ) ^ 2 - 2 * (N : ℝ)) / Real.pi ^ 2 := by ring
  linarith

/-- Universal elementary lower bound (`Coprime.tex:359-366`, ``):
for every `N : ℕ`, `((N : ℝ) * (N - 1) * (N - 2)) / Real.pi ^ 2 ≤ (coprimeTripletFinset N).card`.
-/
theorem card_coprimeTripletFinset_ge_pi_sq (N : ℕ) :
    ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) / Real.pi ^ 2 ≤
      ((coprimeTripletFinset N).card : ℝ) := by
  rw [card_coprimeTripletFinset]
  rcases lt_or_ge N 3 with hlt3 | h3
  · interval_cases N <;> simp
  · rcases lt_or_ge N 34 with hlt34 | h34
    · have hnat := small_weightedTotientSum_bound N (Finset.mem_Icc.mpr ⟨h3, by omega⟩)
      have hr : ((1000 * N * (N - 1) * (N - 2) : ℕ) : ℝ) ≤
          ((9869 * ∑ s ∈ Finset.Icc 2 (N - 1), (N - s) * s.totient : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hreal : (1000 : ℝ) * (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) ≤
          9869 * ((∑ s ∈ Finset.Icc 2 (N - 1), (N - s) * s.totient : ℕ) : ℝ) := by
        have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        have hN2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ N)]; norm_num
        have hlhs : ((1000 * N * (N - 1) * (N - 2) : ℕ) : ℝ) =
            1000 * (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hN1, hN2]; norm_num
        have hrhs : ((9869 * ∑ s ∈ Finset.Icc 2 (N - 1), (N - s) * s.totient : ℕ) : ℝ) =
            9869 * ((∑ s ∈ Finset.Icc 2 (N - 1), (N - s) * s.totient : ℕ) : ℝ) := by
          rw [Nat.cast_mul]; norm_num
        linarith
      have hpi2 : (9869 : ℝ) / 1000 < Real.pi ^ 2 := by
        have hgt : (31415 : ℝ) / 10000 < Real.pi := by linarith [Real.pi_gt_d4]
        nlinarith
      rw [div_le_iff₀ (pow_pos Real.pi_pos 2)]
      have hnum_nonneg : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) := by
        have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3
        have : 0 ≤ (N : ℝ) - 1 := by linarith
        have : 0 ≤ (N : ℝ) - 2 := by linarith
        positivity
      nlinarith
    · exact large_weightedTotientSum_bound h34

/-! ### Exact combinatorics and parity bound for Eq. (18) -/

private lemma six_mul_choose_three_cast (x : ℕ) :
    (6 * x.choose 3 : ℤ) = (x : ℤ) * ((x : ℤ) - 1) * ((x : ℤ) - 2) := by
  rcases lt_or_ge x 3 with hx | hx
  · interval_cases x <;> decide
  · have hnat : 6 * x.choose 3 = x * (x - 1) * (x - 2) := by
      have hdf := Nat.descFactorial_eq_factorial_mul_choose x 3
      rw [show Nat.factorial 3 = 6 by decide, Nat.descFactorial_succ,
        Nat.descFactorial_succ, Nat.descFactorial_one] at hdf
      linarith
    have hint := congrArg (Nat.cast : ℕ → ℤ) hnat
    have hx1 : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one]
    have hx2 : ((x - 2 : ℕ) : ℤ) = (x : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ x)]; norm_num
    push_cast at hint
    rwa [hx1, hx2] at hint

/-- Exact integer identity for Eq. (18) (`Coprime.tex:375`):
`2 * (N.choose 3 - Ne.choose 3 - (N - Ne).choose 3) = Ne * (N - Ne) * (N - 2)`. -/
theorem two_mul_choose_three_sub_eq (N Ne : ℕ) (h2 : 2 ≤ N) (hNe : Ne ≤ N) :
    2 * (N.choose 3 - Ne.choose 3 - (N - Ne).choose 3) = Ne * (N - Ne) * (N - 2) := by
  have hZ : 6 * ((N.choose 3 : ℤ) - (Ne.choose 3 : ℤ) - ((N - Ne).choose 3 : ℤ)) =
      3 * (Ne : ℤ) * ((N - Ne : ℕ) : ℤ) * ((N - 2 : ℕ) : ℤ) := by
    have hA := six_mul_choose_three_cast N
    have hB := six_mul_choose_three_cast Ne
    have hC := six_mul_choose_three_cast (N - Ne)
    have hN1 : ((N - Ne : ℕ) : ℤ) = (N : ℤ) - (Ne : ℤ) := by rw [Nat.cast_sub hNe]
    have hN2 : ((N - 2 : ℕ) : ℤ) = (N : ℤ) - 2 := by rw [Nat.cast_sub h2]; norm_num
    rw [hN1] at hC
    rw [hN1, hN2]
    linear_combination hA - hB - hC
  have hle : Ne.choose 3 + (N - Ne).choose 3 ≤ N.choose 3 := by
    have hnonneg : 0 ≤ 3 * (Ne : ℤ) * ((N - Ne : ℕ) : ℤ) * ((N - 2 : ℕ) : ℤ) := by positivity
    omega
  have hsubZ : ((N.choose 3 - Ne.choose 3 - (N - Ne).choose 3 : ℕ) : ℤ) =
      (N.choose 3 : ℤ) - (Ne.choose 3 : ℤ) - ((N - Ne).choose 3 : ℤ) := by omega
  have hmulZ : ((2 * (N.choose 3 - Ne.choose 3 - (N - Ne).choose 3) : ℕ) : ℤ) =
      ((Ne * (N - Ne) * (N - 2) : ℕ) : ℤ) := by push_cast; rw [hsubZ]; linarith
  exact Nat.cast_injective hmulZ

/-- Exact division identity for Eq. (18) (`Coprime.tex:375`). -/
theorem choose_three_sub_eq (N Ne : ℕ) (h2 : 2 ≤ N) (hNe : Ne ≤ N) :
    N.choose 3 - Ne.choose 3 - (N - Ne).choose 3 = Ne * (N - Ne) * (N - 2) / 2 := by
  have h := two_mul_choose_three_sub_eq N Ne h2 hNe
  omega

/-- Sharp algebraic upper bound for Eq. (18):
`8 * (N.choose 3 - Ne.choose 3 - (N - Ne).choose 3) ≤ N ^ 2 * (N - 2)`. -/
theorem eight_mul_choose_three_sub_le (N Ne : ℕ) (hNe : Ne ≤ N) :
    8 * (N.choose 3 - Ne.choose 3 - (N - Ne).choose 3) ≤ N ^ 2 * (N - 2) := by
  by_cases h2 : 2 ≤ N
  · have h := two_mul_choose_three_sub_eq N Ne h2 hNe
    have hsq : 4 * Ne * (N - Ne) ≤ N ^ 2 := by
      have hZ : (4 * (Ne : ℤ) * ((N - Ne : ℕ) : ℤ)) ≤ (N : ℤ) ^ 2 := by
        rw [Nat.cast_sub hNe]
        nlinarith [sq_nonneg (2 * (Ne : ℤ) - (N : ℤ))]
      exact_mod_cast hZ
    calc 8 * (N.choose 3 - Ne.choose 3 - (N - Ne).choose 3)
        = 4 * (2 * (N.choose 3 - Ne.choose 3 - (N - Ne).choose 3)) := by ring
      _ = (4 * Ne * (N - Ne)) * (N - 2) := by rw [h]; ring
      _ ≤ N ^ 2 * (N - 2) := Nat.mul_le_mul_right (N - 2) hsq
  · have hNlt : N ≤ 1 := by omega
    interval_cases N <;> simp [Nat.choose_eq_zero_of_lt]

/-- Sharp real-valued upper bound correcting Eq. (18) (`Coprime.tex:375`):
`((N.choose 3 - Ne.choose 3 - (N - Ne).choose 3 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 * ((N : ℝ) - 2) / 8`. -/
theorem choose_three_sub_le_sq_sub_two (N Ne : ℕ) (h2 : 2 ≤ N) (hNe : Ne ≤ N) :
    ((N.choose 3 - Ne.choose 3 - (N - Ne).choose 3 : ℕ) : ℝ) ≤
      (N : ℝ) ^ 2 * ((N : ℝ) - 2) / 8 := by
  have hZ : ((8 * (N.choose 3 - Ne.choose 3 - (N - Ne).choose 3) : ℕ) : ℝ) ≤
      ((N ^ 2 * (N - 2) : ℕ) : ℝ) := by
    exact_mod_cast eight_mul_choose_three_sub_le N Ne hNe
  have hN2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by rw [Nat.cast_sub h2]; norm_num
  push_cast at hZ
  rw [hN2] at hZ
  linarith

/-- Counterexample at `N = 4, Nₑ = 2` refuting the literal inequality `< N(N-1)(N-2)/8` in
Eq. (18) (`Coprime.tex:375`): `C(4,3) - C(2,3) - C(2,3) = 4`, whereas `4 * 3 * 2 / 8 = 3`. -/
theorem not_choose_three_sub_lt_at_four :
    ¬ (((4 : ℕ).choose 3 - (2 : ℕ).choose 3 - ((4 - 2 : ℕ)).choose 3 : ℝ) <
      (4 : ℝ) * (4 - 1) * (4 - 2) / 8) := by
  norm_num

/-- Parity obstruction (`Coprime.tex:377`): if `M₁, M₂, M₃` all have the same parity, then the
linear Diophantine equation `b₁ * (M₁ - M₂) + b₃ * (M₃ - M₂) = 1` has no integer solution. -/
theorem not_feiyang_solvable_of_same_parity {M₁ M₂ M₃ : ℤ}
    (h12 : M₁ % 2 = M₂ % 2) (h32 : M₃ % 2 = M₂ % 2) :
    ¬ ∃ b₁ b₃ : ℤ, b₁ * (M₁ - M₂) + b₃ * (M₃ - M₂) = 1 := by
  rintro ⟨b₁, b₃, h⟩
  have h12' : 2 ∣ M₁ - M₂ := Int.dvd_of_emod_eq_zero (by omega)
  have h32' : 2 ∣ M₃ - M₂ := Int.dvd_of_emod_eq_zero (by omega)
  have hdvd : (2 : ℤ) ∣ 1 := by
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_right h12' b₁) (dvd_mul_of_dvd_right h32' b₃)
  omega

/-- Combinatorial parity upper bound for Eq. (18) (`Coprime.tex:373-377`): for any `N`
undersampling rates `M : Fin N → ℤ` with `Nₑ` even rates, any collection `S` of 3-element
subsets on which `(wanted)` is solvable satisfies
`S.card ≤ N.choose 3 - Nₑ.choose 3 - (N - Nₑ).choose 3`. -/
theorem card_solvable_tripletSubsets_le {N : ℕ} (M : Fin N → ℤ)
    (S : Finset (Finset (Fin N)))
    (hS : S ⊆ (Finset.univ : Finset (Fin N)).powersetCard 3)
    (hsol : ∀ s ∈ S, ∃ i₁ ∈ s, ∃ i₂ ∈ s, ∃ i₃ ∈ s,
      ∃ b₁ b₂ b₃ : ℤ, b₁ * M i₁ + b₂ * M i₂ + b₃ * M i₃ = 1 ∧ b₁ + b₂ + b₃ = 0) :
    S.card ≤
      N.choose 3 - (Finset.univ.filter fun i : Fin N ↦ M i % 2 = 0).card.choose 3 -
        (N - (Finset.univ.filter fun i : Fin N ↦ M i % 2 = 0).card).choose 3 := by
  let E : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ M i % 2 = 0
  let O : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ ¬ M i % 2 = 0
  have hEO_disj : Disjoint E O := Finset.disjoint_left.mpr fun _ hiE hiO ↦
    (Finset.mem_filter.mp hiO).2 (Finset.mem_filter.mp hiE).2
  have hEO_union : E ∪ O = Finset.univ := by
    ext i; simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ]; tauto
  have hEO_card : E.card + O.card = N := by
    rw [← Finset.card_union_of_disjoint hEO_disj, hEO_union, Finset.card_univ, Fintype.card_fin]
  have hO_card : O.card = N - E.card := by omega
  let PE := E.powersetCard 3
  let PO := O.powersetCard 3
  have hdisj : Disjoint PE PO := by
    rw [Finset.disjoint_left]
    intro s hsE hsO
    rw [Finset.mem_powersetCard] at hsE hsO
    rcases Finset.card_pos.mp (by omega : 0 < s.card) with ⟨i, hi⟩
    exact (Finset.mem_filter.mp (hsO.1 hi)).2 (Finset.mem_filter.mp (hsE.1 hi)).2
  have hsub_all : PE ∪ PO ⊆ (Finset.univ : Finset (Fin N)).powersetCard 3 :=
    Finset.union_subset (Finset.powersetCard_mono (Finset.subset_univ _))
      (Finset.powersetCard_mono (Finset.subset_univ _))
  have hS_sub : S ⊆ (Finset.univ : Finset (Fin N)).powersetCard 3 \ (PE ∪ PO) := by
    intro s hs
    rw [Finset.mem_sdiff]
    refine ⟨hS hs, fun hmem ↦ ?_⟩
    rcases hsol s hs with ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, b₁, b₂, b₃, hlin, hsum⟩
    have hfeiyang : b₁ * (M i₁ - M i₂) + b₃ * (M i₃ - M i₂) = 1 := by
      have : b₂ = -(b₁ + b₃) := by linarith
      rw [this] at hlin
      linarith
    rcases Finset.mem_union.mp hmem with hsE | hsO
    · rw [Finset.mem_powersetCard] at hsE
      have h1 := (Finset.mem_filter.mp (hsE.1 hi₁)).2
      have h2 := (Finset.mem_filter.mp (hsE.1 hi₂)).2
      have h3 := (Finset.mem_filter.mp (hsE.1 hi₃)).2
      exact not_feiyang_solvable_of_same_parity (by omega) (by omega) ⟨b₁, b₃, hfeiyang⟩
    · rw [Finset.mem_powersetCard] at hsO
      have h1 := (Finset.mem_filter.mp (hsO.1 hi₁)).2
      have h2 := (Finset.mem_filter.mp (hsO.1 hi₂)).2
      have h3 := (Finset.mem_filter.mp (hsO.1 hi₃)).2
      exact not_feiyang_solvable_of_same_parity (by omega) (by omega) ⟨b₁, b₃, hfeiyang⟩
  have hcard_le := Finset.card_le_card hS_sub
  rw [Finset.card_sdiff_of_subset hsub_all, Finset.card_union_of_disjoint hdisj,
    Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, hO_card] at hcard_le
  dsimp [E] at hcard_le
  omega

end Papers.arxiv_2108_10425
