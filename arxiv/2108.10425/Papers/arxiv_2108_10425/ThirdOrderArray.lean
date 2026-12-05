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

public import Papers.arxiv_2108_10425.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-!
# Third-Order Diophantine Array for Complex-Waveform DoA Estimation

This module formalizes Section 3 and the third-order array verifications of Section 8.2 from
`arXiv:2108.10425v1` (*On the Foundation of Sparse Sensing (Part II): Diophantine Sampling and
Array Configuration* by Hanshen Xiao, Beining Zhou, and Guoqiang Xiao):

- **Co-prime ULA Bézout window lemma** (`coprime_ula_diff_cover`): every lag in
  `[-(p₁ * p₂ - 1), p₁ * p₂ - 1]` is `±(m₁ * p₁ - m₂ * p₂)` with `m₁ < 2 * p₂`, `m₂ < p₁`.
- **Third-order difference coverage** (`thirdOrderDiffSet_covers_Icc`,
  `scaleReal_thirdOrderDiffSet_covers`, `fullThirdOrderDiffSet`): for pairwise coprime
  positive `p₁, p₂, p₃`, `thirdOrderDiffSet p₁ p₂ p₃` covers `[-(p₁ * p₂ * p₃ - 1),
  p₁ * p₂ * p₃ - 1]` (`2 * p₁ * p₂ * p₃ - 1` DoF); `(2, 4, 3)` shows setwise coprimality fails
  (`not_mem_thirdOrderDiffSet_two_four_three`).
- **Sensor count and minimal spacing** (`card_thirdOrderDiophantineArray`,
  `thirdOrderDiophantineArray_hasMinSpacing`, `thirdOrderDiophantineArray_spacing_sharp`):
  `(thirdOrderDiophantineArray p₁ p₂ p₃).card = p₁ + 2 * p₂ + p₃ - 2` and sharp minimal spacing
  `min p₁ (min p₂ p₃)`.
- **Slow-fading channel and snapshot counts** (`slowFadingSensorSignal`, `slowFadingChannelSum`,
  `slowFading_triple_product_eq`, `slowFading_triple_product_ne_channelSum_at_two_sources`,
  `card_snapshotTriples_pos`, `card_snapshotTriples_Icc`, `card_snapshotTriples_nonneg`):
  triple-product cancellation for `n₁ + n₃ = n₂`, `D = 2` cross-term witness, and
  `L * (L - 1) / 2` / `L * (L + 1) / 2` snapshot counts.
- **Concrete evaluations**: `(4, 3, 5)` (`13` sensors, spacing `3`, `[-59, 59]` and `[-86, 86]`
  covering `159` lags) and `(13, 7, 11)` (`36` sensors, spacing `7`, `[-1000, 1000]` and
  `[-1168, 1168]` giving `2337` DoF).

## Source correspondence

- `Coprime.tex` (`arXiv:2108.10425v1`):
  - Sec. 3.1 (`Coprime.tex:387`): `coprime_ula_diff_cover`.
  - Sec. 3.2 (`Coprime.tex:397-421`): `slowFadingSensorSignal`, `slowFadingChannelSum`,
    `slowFading_triple_product_eq`, `slowFading_triple_product_ne_channelSum_at_two_sources`,
    `thirdOrderDiffSet_covers_Icc`, `scaleReal_thirdOrderDiffSet_covers`,
    `card_thirdOrderDiophantineArray`, `thirdOrderDiophantineArray_hasMinSpacing`,
    `card_snapshotTriples_pos`.
  - Sec. 8.1–8.2 (`Coprime.tex:831, 835`): concrete checks for `(4, 3, 5)` and `(13, 7, 11)`.
-/

public section

namespace Papers.arxiv_2108_10425

/-! ### Co-prime ULA Bézout window lemma -/

private lemma coprime_ula_diff_cover_nonneg {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hcop : Nat.Coprime p₁ p₂) {k : ℤ} (hk0 : 0 ≤ k) (hk2 : k ≤ (p₁ * p₂ : ℤ) - 1) :
    ∃ m₁ < 2 * p₂, ∃ m₂ < p₁, (m₁ : ℤ) * p₁ - (m₂ : ℤ) * p₂ = k := by
  have hp₁Z : (0 : ℤ) < (p₁ : ℤ) := Nat.cast_pos.mpr hp₁
  have hp₂Z : (0 : ℤ) < (p₂ : ℤ) := Nat.cast_pos.mpr hp₂
  have hbez : (p₁ : ℤ) * Nat.gcdA p₁ p₂ + (p₂ : ℤ) * Nat.gcdB p₁ p₂ = 1 := by
    have h := Nat.gcd_eq_gcd_ab p₁ p₂; rw [hcop] at h; exact h.symm
  let r₂ : ℤ := (-k * Nat.gcdB p₁ p₂) % (p₁ : ℤ)
  have hr₂_nonneg : 0 ≤ r₂ := Int.emod_nonneg _ hp₁Z.ne'
  have hr₂_lt : r₂ < (p₁ : ℤ) := Int.emod_lt_of_pos _ hp₁Z
  have hdvd : (p₁ : ℤ) ∣ k + r₂ * (p₂ : ℤ) := by
    refine ⟨k * Nat.gcdA p₁ p₂ - ((-k * Nat.gcdB p₁ p₂) / (p₁ : ℤ)) * (p₂ : ℤ), ?_⟩
    have h1 : 1 - (p₂ : ℤ) * Nat.gcdB p₁ p₂ = (p₁ : ℤ) * Nat.gcdA p₁ p₂ := by linarith
    change k + ((-k * Nat.gcdB p₁ p₂) % (p₁ : ℤ)) * (p₂ : ℤ) = _
    rw [Int.emod_def (-k * Nat.gcdB p₁ p₂) (p₁ : ℤ)]; linear_combination k * h1
  let r₁ : ℤ := (k + r₂ * (p₂ : ℤ)) / (p₁ : ℤ)
  have hr₁_mul : r₁ * (p₁ : ℤ) = k + r₂ * (p₂ : ℤ) := Int.ediv_mul_cancel hdvd
  have hr₁_nonneg : 0 ≤ r₁ := nonneg_of_mul_nonneg_left (by rw [hr₁_mul]; positivity) hp₁Z
  have hr₁_lt : r₁ < (2 * p₂ : ℕ) := by
    have hmul_lt : r₁ * (p₁ : ℤ) < ((2 * p₂ : ℕ) : ℤ) * (p₁ : ℤ) := by
      rw [hr₁_mul]
      have hprod : r₂ * (p₂ : ℤ) ≤ ((p₁ : ℤ) - 1) * (p₂ : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) hp₂Z.le
      push_cast; nlinarith
    exact lt_of_mul_lt_mul_right hmul_lt hp₁Z.le
  refine ⟨r₁.toNat, by omega, r₂.toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg hr₁_nonneg, Int.toNat_of_nonneg hr₂_nonneg, hr₁_mul]; ring

/-- Every integer in `[-(p₁ * p₂ - 1), p₁ * p₂ - 1]` is represented as `±(m₁ * p₁ - m₂ * p₂)`
with `m₁ < 2 * p₂` and `m₂ < p₁` when `p₁` and `p₂` are coprime positive integers. -/
theorem coprime_ula_diff_cover {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hcop : Nat.Coprime p₁ p₂) (k : ℤ)
    (hk1 : -(p₁ * p₂ : ℤ) + 1 ≤ k) (hk2 : k ≤ (p₁ * p₂ : ℤ) - 1) :
    ∃ m₁ < 2 * p₂, ∃ m₂ < p₁, ∃ ε : Bool,
      k = (if ε then (1 : ℤ) else -1) * ((m₁ : ℤ) * p₁ - (m₂ : ℤ) * p₂) := by
  by_cases hk0 : 0 ≤ k
  · obtain ⟨m₁, hm₁, m₂, hm₂, heq⟩ := coprime_ula_diff_cover_nonneg hp₁ hp₂ hcop hk0 hk2
    exact ⟨m₁, hm₁, m₂, hm₂, true, by simp [heq]⟩
  · obtain ⟨m₁, hm₁, m₂, hm₂, heq⟩ :=
      coprime_ula_diff_cover_nonneg hp₁ hp₂ hcop (k := -k) (by omega) (by omega)
    refine ⟨m₁, hm₁, m₂, hm₂, false, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]; linarith

/-! ### Third-order difference set coverage -/

/-- Sign negation preserves membership in `thirdOrderDiffSet`. -/
theorem neg_mem_thirdOrderDiffSet_iff {p₁ p₂ p₃ : ℕ} {x : ℤ} :
    -x ∈ thirdOrderDiffSet p₁ p₂ p₃ ↔ x ∈ thirdOrderDiffSet p₁ p₂ p₃ := by
  have haux : ∀ y : ℤ, y ∈ thirdOrderDiffSet p₁ p₂ p₃ → -y ∈ thirdOrderDiffSet p₁ p₂ p₃ := by
    intro y hy
    rw [mem_thirdOrderDiffSet_iff] at hy ⊢
    rcases hy with ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, ε₁, ε₂, rfl⟩
    refine ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, !ε₁, !ε₂, ?_⟩
    cases ε₁ <;> cases ε₂ <;> simp <;> ring
  exact ⟨fun h ↦ neg_neg x ▸ haux (-x) h, haux x⟩

private lemma thirdOrderDiffSet_covers_nonneg {p₁ p₂ p₃ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (h12 : Nat.Coprime p₁ p₂) (h23 : Nat.Coprime p₂ p₃) (h13 : Nat.Coprime p₁ p₃)
    {k : ℤ} (hk0 : 0 ≤ k) (hk2 : k ≤ (p₁ * p₂ * p₃ : ℤ) - 1) :
    k ∈ thirdOrderDiffSet p₁ p₂ p₃ := by
  have hp₁₂Z : (0 : ℤ) < ((p₁ * p₂ : ℕ) : ℤ) := Nat.cast_pos.mpr (Nat.mul_pos hp₁ hp₂)
  have hp₃Z : (0 : ℤ) < (p₃ : ℤ) := Nat.cast_pos.mpr hp₃
  have hbez : ((p₁ * p₂ : ℕ) : ℤ) * Nat.gcdA (p₁ * p₂) p₃ +
      (p₃ : ℤ) * Nat.gcdB (p₁ * p₂) p₃ = 1 := by
    have h := Nat.gcd_eq_gcd_ab (p₁ * p₂) p₃; rw [h13.mul_left h23] at h; exact h.symm
  let r₃ : ℤ := (k * Nat.gcdA (p₁ * p₂) p₃) % (p₃ : ℤ)
  have hr₃_nonneg : 0 ≤ r₃ := Int.emod_nonneg _ hp₃Z.ne'
  have hr₃_lt : r₃ < (p₃ : ℤ) := Int.emod_lt_of_pos _ hp₃Z
  have hdvd : (p₃ : ℤ) ∣ k - r₃ * ((p₁ * p₂ : ℕ) : ℤ) := by
    refine ⟨k * Nat.gcdB (p₁ * p₂) p₃ +
        ((k * Nat.gcdA (p₁ * p₂) p₃) / (p₃ : ℤ)) * ((p₁ * p₂ : ℕ) : ℤ), ?_⟩
    have h1 : 1 - ((p₁ * p₂ : ℕ) : ℤ) * Nat.gcdA (p₁ * p₂) p₃ =
        (p₃ : ℤ) * Nat.gcdB (p₁ * p₂) p₃ := by linarith
    change k - ((k * Nat.gcdA (p₁ * p₂) p₃) % (p₃ : ℤ)) * ((p₁ * p₂ : ℕ) : ℤ) = _
    rw [Int.emod_def (k * Nat.gcdA (p₁ * p₂) p₃) (p₃ : ℤ)]; linear_combination k * h1
  let q : ℤ := (k - r₃ * ((p₁ * p₂ : ℕ) : ℤ)) / (p₃ : ℤ)
  have hq_mul : q * (p₃ : ℤ) = k - r₃ * ((p₁ * p₂ : ℕ) : ℤ) := Int.ediv_mul_cancel hdvd
  have hq_le : q ≤ (p₁ * p₂ : ℤ) - 1 := by
    have hmul : q * (p₃ : ℤ) < (p₁ * p₂ : ℤ) * (p₃ : ℤ) := by
      rw [hq_mul]
      have h0 : 0 ≤ r₃ * ((p₁ * p₂ : ℕ) : ℤ) := mul_nonneg hr₃_nonneg hp₁₂Z.le
      push_cast at h0 ⊢; linarith
    have hq_lt : q < (p₁ * p₂ : ℤ) := lt_of_mul_lt_mul_right hmul hp₃Z.le; omega
  have hq_ge : -(p₁ * p₂ : ℤ) + 1 ≤ q := by
    have hmul : -(p₁ * p₂ : ℤ) * (p₃ : ℤ) < q * (p₃ : ℤ) := by
      rw [hq_mul]
      have hprod : r₃ * ((p₁ * p₂ : ℕ) : ℤ) ≤ ((p₃ : ℤ) - 1) * ((p₁ * p₂ : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) hp₁₂Z.le
      push_cast at hprod ⊢; nlinarith
    have hq_gt : -(p₁ * p₂ : ℤ) < q := lt_of_mul_lt_mul_right hmul hp₃Z.le; omega
  obtain ⟨m₁, hm₁, m₂, hm₂, ε₁, hq_eq⟩ := coprime_ula_diff_cover hp₁ hp₂ h12 q hq_ge hq_le
  rw [mem_thirdOrderDiffSet_iff]
  refine ⟨(m₁ : ℤ) * ((p₃ : ℤ) * (p₁ : ℤ)), mem_thirdOrderSubarray₁_iff.mpr ⟨m₁, hm₁, rfl⟩,
    (m₂ : ℤ) * ((p₃ : ℤ) * (p₂ : ℤ)), mem_thirdOrderSubarray₂_iff.mpr ⟨m₂, hm₂, rfl⟩,
    (r₃.toNat : ℤ) * ((p₁ : ℤ) * (p₂ : ℤ)),
    mem_thirdOrderSubarray₃_iff.mpr ⟨r₃.toNat, by omega, rfl⟩, ε₁, true, ?_⟩
  rw [Int.toNat_of_nonneg hr₃_nonneg]
  have hmul_eq : q * (p₃ : ℤ) = (if ε₁ then (1 : ℤ) else -1) *
      ((m₁ : ℤ) * ((p₃ : ℤ) * (p₁ : ℤ)) - (m₂ : ℤ) * ((p₃ : ℤ) * (p₂ : ℤ))) := by
    rw [hq_eq]; ring
  push_cast at hq_mul; simp only [↓reduceIte, one_mul]; linarith [hq_mul, hmul_eq]

/-- For pairwise coprime positive integers `p₁, p₂, p₃`, the third-order difference set
covers every integer lag from `-(p₁ * p₂ * p₃) + 1` to `p₁ * p₂ * p₃ - 1`. -/
theorem thirdOrderDiffSet_covers_Icc {p₁ p₂ p₃ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (h12 : Nat.Coprime p₁ p₂) (h23 : Nat.Coprime p₂ p₃) (h13 : Nat.Coprime p₁ p₃)
    (k : ℤ) (hk1 : -(p₁ * p₂ * p₃ : ℤ) + 1 ≤ k) (hk2 : k ≤ (p₁ * p₂ * p₃ : ℤ) - 1) :
    k ∈ thirdOrderDiffSet p₁ p₂ p₃ := by
  by_cases hk0 : 0 ≤ k
  · exact thirdOrderDiffSet_covers_nonneg hp₁ hp₂ hp₃ h12 h23 h13 hk0 hk2
  · rw [← neg_mem_thirdOrderDiffSet_iff]
    exact thirdOrderDiffSet_covers_nonneg hp₁ hp₂ hp₃ h12 h23 h13 (k := -k) (by omega) (by omega)

/-- The consecutive integer lag interval `[-(p₁ * p₂ * p₃) + 1, p₁ * p₂ * p₃ - 1]` has exact
cardinality `2 * (p₁ * p₂ * p₃) - 1` when `p₁, p₂, p₃ > 0`. -/
theorem card_thirdOrderLagInterval {p₁ p₂ p₃ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃) :
    (Finset.Icc (-(p₁ * p₂ * p₃ : ℤ) + 1) ((p₁ * p₂ * p₃ : ℤ) - 1)).card =
      2 * (p₁ * p₂ * p₃) - 1 := by
  have hp : 1 ≤ p₁ * p₂ * p₃ := Nat.mul_pos (Nat.mul_pos hp₁ hp₂) hp₃
  have heq : (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) = ((p₁ * p₂ * p₃ : ℕ) : ℤ) := by push_cast; ring
  rw [Int.card_Icc, heq]
  zify [show 1 ≤ 2 * (p₁ * p₂ * p₃) by omega]
  omega

/-- Physical-coordinate lag coverage (`d : ℝ`) of the third-order Diophantine array. -/
theorem scaleReal_thirdOrderDiffSet_covers {p₁ p₂ p₃ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (h12 : Nat.Coprime p₁ p₂) (h23 : Nat.Coprime p₂ p₃) (h13 : Nat.Coprime p₁ p₃)
    (d : ℝ) (k : ℤ) (hk1 : -(p₁ * p₂ * p₃ : ℤ) + 1 ≤ k)
    (hk2 : k ≤ (p₁ * p₂ * p₃ : ℤ) - 1) :
    (k : ℝ) * d ∈ scaleReal d (thirdOrderDiffSet p₁ p₂ p₃) :=
  cast_mul_mem_scaleReal (thirdOrderDiffSet_covers_Icc hp₁ hp₂ hp₃ h12 h23 h13 k hk1 hk2)

/-- Full third-order signed difference set `{±(a - b + c) | a, b, c ∈ S}` of an integer
sensor grid `S`. -/
def fullThirdOrderDiffSet (S : Finset ℤ) : Set ℤ :=
  {x | ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, x = a - b + c ∨ x = -(a - b + c)}

/-- Definitional unfolding lemma for `fullThirdOrderDiffSet`. -/
theorem fullThirdOrderDiffSet_def (S : Finset ℤ) :
    fullThirdOrderDiffSet S =
      {x | ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, x = a - b + c ∨ x = -(a - b + c)} := by
  rfl

/-- Membership characterization for `fullThirdOrderDiffSet`. -/
@[simp]
theorem mem_fullThirdOrderDiffSet_iff {S : Finset ℤ} {x : ℤ} :
    x ∈ fullThirdOrderDiffSet S ↔
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, x = a - b + c ∨ x = -(a - b + c) := by
  rfl

/-- Sign negation preserves membership in `fullThirdOrderDiffSet`. -/
theorem neg_mem_fullThirdOrderDiffSet_iff {S : Finset ℤ} {x : ℤ} :
    -x ∈ fullThirdOrderDiffSet S ↔ x ∈ fullThirdOrderDiffSet S := by
  have haux : ∀ y : ℤ, y ∈ fullThirdOrderDiffSet S → -y ∈ fullThirdOrderDiffSet S := by
    intro y hy
    rw [mem_fullThirdOrderDiffSet_iff] at hy ⊢
    rcases hy with ⟨a, ha, b, hb, c, hc, rfl | rfl⟩
    · exact ⟨a, ha, b, hb, c, hc, Or.inr rfl⟩
    · exact ⟨a, ha, b, hb, c, hc, Or.inl (neg_neg _)⟩
  exact ⟨fun h ↦ neg_neg x ▸ haux (-x) h, haux x⟩

/-- Every element of `thirdOrderDiffSet p₁ p₂ p₃` lies in the full third-order signed
difference set of `thirdOrderDiophantineArray p₁ p₂ p₃`. -/
theorem thirdOrderDiffSet_subset_fullThirdOrderDiffSet (p₁ p₂ p₃ : ℕ) :
    thirdOrderDiffSet p₁ p₂ p₃ ⊆ fullThirdOrderDiffSet (thirdOrderDiophantineArray p₁ p₂ p₃) := by
  intro x hx
  rw [mem_thirdOrderDiffSet_iff] at hx
  rw [mem_fullThirdOrderDiffSet_iff]
  rcases hx with ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, ε₁, ε₂, rfl⟩
  have h1 : s₁ ∈ thirdOrderDiophantineArray p₁ p₂ p₃ := by
    rw [thirdOrderDiophantineArray_def]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hs₁)
  have h2 : s₂ ∈ thirdOrderDiophantineArray p₁ p₂ p₃ := by
    rw [thirdOrderDiophantineArray_def]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hs₂)
  have h3 : s₃ ∈ thirdOrderDiophantineArray p₁ p₂ p₃ := by
    rw [thirdOrderDiophantineArray_def]
    exact Finset.mem_union_right _ hs₃
  cases ε₁ <;> cases ε₂
  · exact ⟨s₁, h1, s₂, h2, s₃, h3, Or.inr (by simp only [Bool.false_eq_true, ↓reduceIte]; ring)⟩
  · exact ⟨s₂, h2, s₁, h1, s₃, h3, Or.inl (by simp only [Bool.false_eq_true, ↓reduceIte]; ring)⟩
  · exact ⟨s₂, h2, s₁, h1, s₃, h3, Or.inr (by simp only [Bool.false_eq_true, ↓reduceIte]; ring)⟩
  · exact ⟨s₁, h1, s₂, h2, s₃, h3, Or.inl (by simp only [↓reduceIte]; ring)⟩

/-- Setwise coprimality `gcd(p₁, p₂, p₃) = 1` without pairwise coprimality does not guarantee
full lag coverage: for `(2, 4, 3)`, every third-order difference is even, so `1` is missing. -/
theorem not_mem_thirdOrderDiffSet_two_four_three :
    Nat.gcd 2 (Nat.gcd 4 3) = 1 ∧ (1 : ℤ) ∉ thirdOrderDiffSet 2 4 3 := by
  refine ⟨by decide, ?_⟩
  intro hmem
  rw [mem_thirdOrderDiffSet_iff] at hmem
  rcases hmem with ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, ε₁, ε₂, heq⟩
  rw [mem_thirdOrderSubarray₁_iff] at hs₁
  rw [mem_thirdOrderSubarray₂_iff] at hs₂
  rw [mem_thirdOrderSubarray₃_iff] at hs₃
  rcases hs₁ with ⟨m₁, _, rfl⟩
  rcases hs₂ with ⟨m₂, _, rfl⟩
  rcases hs₃ with ⟨m₃, _, rfl⟩
  cases ε₁ <;> cases ε₂ <;> simp at heq <;> omega

/-! ### Exact sensor count and minimal spacing -/

private theorem card_thirdOrderSubarray₁ {p₁ p₂ p₃ : ℕ} (hp₁ : 0 < p₁) (hp₃ : 0 < p₃) :
    (thirdOrderSubarray₁ p₁ p₂ p₃).card = 2 * p₂ := by
  rw [show thirdOrderSubarray₁ p₁ p₂ p₃ = (Finset.range (2 * p₂)).image
      (fun m₁ : ℕ ↦ (m₁ : ℤ) * ((p₃ : ℤ) * (p₁ : ℤ))) from by
        ext x; simp [mem_thirdOrderSubarray₁_iff],
    Finset.card_image_of_injective _ (fun a b h ↦ by
      exact_mod_cast mul_right_cancel₀ (by positivity : (p₃ : ℤ) * (p₁ : ℤ) ≠ 0) h),
    Finset.card_range]

private theorem card_thirdOrderSubarray₂ {p₁ p₂ p₃ : ℕ} (hp₂ : 0 < p₂) (hp₃ : 0 < p₃) :
    (thirdOrderSubarray₂ p₁ p₂ p₃).card = p₁ := by
  rw [show thirdOrderSubarray₂ p₁ p₂ p₃ = (Finset.range p₁).image
      (fun m₂ : ℕ ↦ (m₂ : ℤ) * ((p₃ : ℤ) * (p₂ : ℤ))) from by
        ext x; simp [mem_thirdOrderSubarray₂_iff],
    Finset.card_image_of_injective _ (fun a b h ↦ by
      exact_mod_cast mul_right_cancel₀ (by positivity : (p₃ : ℤ) * (p₂ : ℤ) ≠ 0) h),
    Finset.card_range]

private theorem card_thirdOrderSubarray₃ {p₁ p₂ p₃ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    (thirdOrderSubarray₃ p₁ p₂ p₃).card = p₃ := by
  rw [show thirdOrderSubarray₃ p₁ p₂ p₃ = (Finset.range p₃).image
      (fun m₃ : ℕ ↦ (m₃ : ℤ) * ((p₁ : ℤ) * (p₂ : ℤ))) from by
        ext x; simp [mem_thirdOrderSubarray₃_iff],
    Finset.card_image_of_injective _ (fun a b h ↦ by
      exact_mod_cast mul_right_cancel₀ (by positivity : (p₁ : ℤ) * (p₂ : ℤ) ≠ 0) h),
    Finset.card_range]

private theorem thirdOrderSubarray₁_inter_two {p₁ p₂ p₃ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃) (h12 : Nat.Coprime p₁ p₂) :
    thirdOrderSubarray₁ p₁ p₂ p₃ ∩ thirdOrderSubarray₂ p₁ p₂ p₃ = {0} := by
  ext x
  simp only [Finset.mem_inter, mem_thirdOrderSubarray₁_iff, mem_thirdOrderSubarray₂_iff,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨m₁, _, rfl⟩, ⟨m₂, hm₂, heq⟩⟩
    have hN : m₂ * p₂ = m₁ * p₁ := by
      exact_mod_cast (mul_right_cancel₀ (by positivity : (p₃ : ℤ) ≠ 0) (by linarith [heq]) :
        (m₂ : ℤ) * p₂ = (m₁ : ℤ) * p₁)
    rw [Nat.eq_zero_of_dvd_of_lt (h12.dvd_of_dvd_mul_right ⟨m₁, by linarith⟩) hm₂] at heq
    simpa using heq.symm
  · rintro rfl; exact ⟨⟨0, by omega, by simp⟩, ⟨0, hp₁, by simp⟩⟩

private theorem thirdOrderSubarray₁_inter_three {p₁ p₂ p₃ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃) (h23 : Nat.Coprime p₂ p₃) :
    thirdOrderSubarray₁ p₁ p₂ p₃ ∩ thirdOrderSubarray₃ p₁ p₂ p₃ = {0} := by
  ext x
  simp only [Finset.mem_inter, mem_thirdOrderSubarray₁_iff, mem_thirdOrderSubarray₃_iff,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨m₁, _, rfl⟩, ⟨m₃, hm₃, heq⟩⟩
    have hN : m₃ * p₂ = m₁ * p₃ := by
      exact_mod_cast (mul_right_cancel₀ (by positivity : (p₁ : ℤ) ≠ 0) (by linarith [heq]) :
        (m₃ : ℤ) * p₂ = (m₁ : ℤ) * p₃)
    rw [Nat.eq_zero_of_dvd_of_lt (h23.symm.dvd_of_dvd_mul_right ⟨m₁, by linarith⟩) hm₃] at heq
    simpa using heq.symm
  · rintro rfl; exact ⟨⟨0, by omega, by simp⟩, ⟨0, hp₃, by simp⟩⟩

private theorem thirdOrderSubarray₂_inter_three {p₁ p₂ p₃ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃) (h13 : Nat.Coprime p₁ p₃) :
    thirdOrderSubarray₂ p₁ p₂ p₃ ∩ thirdOrderSubarray₃ p₁ p₂ p₃ = {0} := by
  ext x
  simp only [Finset.mem_inter, mem_thirdOrderSubarray₂_iff, mem_thirdOrderSubarray₃_iff,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨m₂, hm₂, rfl⟩, ⟨m₃, _, heq⟩⟩
    have hN : m₂ * p₃ = m₃ * p₁ := by
      exact_mod_cast (mul_right_cancel₀ (by positivity : (p₂ : ℤ) ≠ 0) (by linarith [heq]) :
        (m₂ : ℤ) * p₃ = (m₃ : ℤ) * p₁)
    rw [Nat.eq_zero_of_dvd_of_lt (h13.dvd_of_dvd_mul_right ⟨m₃, by linarith⟩) hm₂]; simp
  · rintro rfl; exact ⟨⟨0, hp₁, by simp⟩, ⟨0, hp₃, by simp⟩⟩

/-- The third-order Diophantine array has exact sensor count `p₁ + 2 * p₂ + p₃ - 2` for
pairwise coprime positive integers `p₁, p₂, p₃`. -/
theorem card_thirdOrderDiophantineArray {p₁ p₂ p₃ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (h12 : Nat.Coprime p₁ p₂) (h23 : Nat.Coprime p₂ p₃) (h13 : Nat.Coprime p₁ p₃) :
    (thirdOrderDiophantineArray p₁ p₂ p₃).card = p₁ + 2 * p₂ + p₃ - 2 := by
  rw [thirdOrderDiophantineArray_def]
  have hu12 : (thirdOrderSubarray₁ p₁ p₂ p₃ ∪ thirdOrderSubarray₂ p₁ p₂ p₃).card + 1 =
      2 * p₂ + p₁ := by
    have h := Finset.card_union_add_card_inter
      (thirdOrderSubarray₁ p₁ p₂ p₃) (thirdOrderSubarray₂ p₁ p₂ p₃)
    rw [card_thirdOrderSubarray₁ hp₁ hp₃, card_thirdOrderSubarray₂ hp₂ hp₃,
      thirdOrderSubarray₁_inter_two hp₁ hp₂ hp₃ h12, Finset.card_singleton] at h; exact h
  have hi123 : (thirdOrderSubarray₁ p₁ p₂ p₃ ∪ thirdOrderSubarray₂ p₁ p₂ p₃) ∩
      thirdOrderSubarray₃ p₁ p₂ p₃ = {0} := by
    rw [Finset.union_inter_distrib_right, thirdOrderSubarray₁_inter_three hp₁ hp₂ hp₃ h23,
      thirdOrderSubarray₂_inter_three hp₁ hp₂ hp₃ h13, Finset.union_self]
  have hu123 := Finset.card_union_add_card_inter
    (thirdOrderSubarray₁ p₁ p₂ p₃ ∪ thirdOrderSubarray₂ p₁ p₂ p₃) (thirdOrderSubarray₃ p₁ p₂ p₃)
  rw [hi123, Finset.card_singleton, card_thirdOrderSubarray₃ hp₁ hp₂] at hu123; omega

private lemma min_le_abs_sub_of_dvd {δ c x y : ℤ} (hδ : δ ≤ c) (hdvd : c ∣ x - y) (hxy : x ≠ y) :
    δ ≤ |x - y| := by
  rcases hdvd with ⟨k, hk⟩
  have hk0 : k ≠ 0 := by intro h0; apply hxy; rw [h0, mul_zero] at hk; omega
  have h1 : 1 ≤ |k| := Int.one_le_abs hk0
  rw [hk, abs_mul]
  nlinarith [le_abs_self c, abs_nonneg c]

private lemma mem_subarray_dvd_min {p₁ p₂ p₃ : ℕ} {x y : ℤ}
    (hx : x ∈ thirdOrderDiophantineArray p₁ p₂ p₃)
    (hy : y ∈ thirdOrderDiophantineArray p₁ p₂ p₃) :
    ∃ c : ℤ, ((min p₁ (min p₂ p₃) : ℕ) : ℤ) ≤ c ∧ c ∣ x - y := by
  rw [thirdOrderDiophantineArray_def] at hx hy
  simp only [Finset.mem_union, mem_thirdOrderSubarray₁_iff, mem_thirdOrderSubarray₂_iff,
    mem_thirdOrderSubarray₃_iff] at hx hy
  rcases hx with (⟨m₁, _, rfl⟩ | ⟨m₂, _, rfl⟩) | ⟨m₃, _, rfl⟩ <;>
    rcases hy with (⟨n₁, _, rfl⟩ | ⟨n₂, _, rfl⟩) | ⟨n₃, _, rfl⟩
  · exact ⟨(p₁ : ℤ), by omega, ⟨(m₁ : ℤ) * (p₃ : ℤ) - (n₁ : ℤ) * (p₃ : ℤ), by ring⟩⟩
  · exact ⟨(p₃ : ℤ), by omega, ⟨(m₁ : ℤ) * (p₁ : ℤ) - (n₂ : ℤ) * (p₂ : ℤ), by ring⟩⟩
  · exact ⟨(p₁ : ℤ), by omega, ⟨(m₁ : ℤ) * (p₃ : ℤ) - (n₃ : ℤ) * (p₂ : ℤ), by ring⟩⟩
  · exact ⟨(p₃ : ℤ), by omega, ⟨(m₂ : ℤ) * (p₂ : ℤ) - (n₁ : ℤ) * (p₁ : ℤ), by ring⟩⟩
  · exact ⟨(p₂ : ℤ), by omega, ⟨(m₂ : ℤ) * (p₃ : ℤ) - (n₂ : ℤ) * (p₃ : ℤ), by ring⟩⟩
  · exact ⟨(p₂ : ℤ), by omega, ⟨(m₂ : ℤ) * (p₃ : ℤ) - (n₃ : ℤ) * (p₁ : ℤ), by ring⟩⟩
  · exact ⟨(p₁ : ℤ), by omega, ⟨(m₃ : ℤ) * (p₂ : ℤ) - (n₁ : ℤ) * (p₃ : ℤ), by ring⟩⟩
  · exact ⟨(p₂ : ℤ), by omega, ⟨(m₃ : ℤ) * (p₁ : ℤ) - (n₂ : ℤ) * (p₃ : ℤ), by ring⟩⟩
  · exact ⟨(p₁ : ℤ), by omega, ⟨(m₃ : ℤ) * (p₂ : ℤ) - (n₃ : ℤ) * (p₂ : ℤ), by ring⟩⟩

/-- Any two distinct sensors in `thirdOrderDiophantineArray p₁ p₂ p₃` are separated by at
least `min p₁ (min p₂ p₃)` grid units, for all positive integers `p₁, p₂, p₃`. -/
theorem thirdOrderDiophantineArray_hasMinSpacing {p₁ p₂ p₃ : ℕ}
    (_hp₁ : 0 < p₁) (_hp₂ : 0 < p₂) (_hp₃ : 0 < p₃) :
    HasMinSpacing (thirdOrderDiophantineArray p₁ p₂ p₃ : Set ℤ) (min p₁ (min p₂ p₃)) := by
  rw [hasMinSpacing_iff]
  intro x hx y hy hxy
  simp only [Finset.mem_coe] at hx hy
  obtain ⟨c, hle, hdvd⟩ := mem_subarray_dvd_min hx hy
  exact min_le_abs_sub_of_dvd hle hdvd hxy

private lemma exists_coprime_mul_sub_eq_one {A B : ℕ} (hA : 1 ≤ A) (hB : 2 ≤ B)
    (hcop : Nat.Coprime A B) :
    ∃ a < B, ∃ b < A, (a : ℤ) * (A : ℤ) - (b : ℤ) * (B : ℤ) = 1 := by
  have hBZ : (0 : ℤ) < (B : ℤ) := by omega
  have hbez : (A : ℤ) * Nat.gcdA A B + (B : ℤ) * Nat.gcdB A B = 1 := by
    have h := Nat.gcd_eq_gcd_ab A B; rw [hcop] at h; exact h.symm
  let aZ : ℤ := Nat.gcdA A B % (B : ℤ)
  have haZ_nonneg : 0 ≤ aZ := Int.emod_nonneg _ hBZ.ne'
  have haZ_lt : aZ < (B : ℤ) := Int.emod_lt_of_pos _ hBZ
  have hdvd : (B : ℤ) ∣ aZ * (A : ℤ) - 1 := by
    refine ⟨-Nat.gcdB A B - (Nat.gcdA A B / (B : ℤ)) * (A : ℤ), ?_⟩
    have h1 : (A : ℤ) * Nat.gcdA A B - 1 = -(B : ℤ) * Nat.gcdB A B := by linarith
    change (Nat.gcdA A B % (B : ℤ)) * (A : ℤ) - 1 = _
    rw [Int.emod_def (Nat.gcdA A B) (B : ℤ)]
    linear_combination h1
  have haZ_ne : aZ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_sub] at hdvd
    have hB1 : (B : ℤ) ∣ 1 := dvd_neg.mp hdvd
    have := Int.le_of_dvd zero_lt_one hB1
    omega
  let bZ : ℤ := (aZ * (A : ℤ) - 1) / (B : ℤ)
  have hbZ_mul : bZ * (B : ℤ) = aZ * (A : ℤ) - 1 := Int.ediv_mul_cancel hdvd
  have haZ_ge : 1 ≤ aZ := by omega
  have hbZ_nonneg : 0 ≤ bZ := by
    have hprod : 0 ≤ bZ * (B : ℤ) := by
      rw [hbZ_mul]
      have : (1 : ℤ) ≤ aZ * (A : ℤ) := by nlinarith
      omega
    exact nonneg_of_mul_nonneg_left hprod hBZ
  have hbZ_lt : bZ < (A : ℤ) := by
    have hmul_lt : bZ * (B : ℤ) < (A : ℤ) * (B : ℤ) := by
      rw [hbZ_mul]
      have : aZ * (A : ℤ) ≤ ((B : ℤ) - 1) * (A : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      nlinarith
    exact lt_of_mul_lt_mul_right hmul_lt hBZ.le
  refine ⟨aZ.toNat, by omega, bZ.toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg haZ_nonneg, Int.toNat_of_nonneg hbZ_nonneg]
  linarith

/-- Sharpness of minimal sensor spacing `min p₁ (min p₂ p₃)` (`Coprime.tex:419`) for all
pairwise-coprime positive integers `p₁, p₂, p₃`. -/
theorem thirdOrderDiophantineArray_spacing_sharp {p₁ p₂ p₃ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (h12 : Nat.Coprime p₁ p₂) (h23 : Nat.Coprime p₂ p₃) (h13 : Nat.Coprime p₁ p₃) :
    ¬ HasMinSpacing (thirdOrderDiophantineArray p₁ p₂ p₃ : Set ℤ)
        (min p₁ (min p₂ p₃) + 1) := by
  intro hsp
  rw [hasMinSpacing_iff] at hsp
  have hmem₁ : ∀ m₁ < 2 * p₂,
      (m₁ : ℤ) * ((p₃ : ℤ) * (p₁ : ℤ)) ∈ (thirdOrderDiophantineArray p₁ p₂ p₃ : Set ℤ) := by
    intro m₁ hm₁
    rw [Finset.mem_coe, thirdOrderDiophantineArray_def]
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (mem_thirdOrderSubarray₁_iff.mpr ⟨m₁, hm₁, rfl⟩))
  have hmem₂ : ∀ m₂ < p₁,
      (m₂ : ℤ) * ((p₃ : ℤ) * (p₂ : ℤ)) ∈ (thirdOrderDiophantineArray p₁ p₂ p₃ : Set ℤ) := by
    intro m₂ hm₂
    rw [Finset.mem_coe, thirdOrderDiophantineArray_def]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (mem_thirdOrderSubarray₂_iff.mpr ⟨m₂, hm₂, rfl⟩))
  have hmem₃ : ∀ m₃ < p₃,
      (m₃ : ℤ) * ((p₁ : ℤ) * (p₂ : ℤ)) ∈ (thirdOrderDiophantineArray p₁ p₂ p₃ : Set ℤ) := by
    intro m₃ hm₃
    rw [Finset.mem_coe, thirdOrderDiophantineArray_def]
    exact Finset.mem_union_right _ (mem_thirdOrderSubarray₃_iff.mpr ⟨m₃, hm₃, rfl⟩)
  have hle₃ : ((min p₁ (min p₂ p₃) + 1 : ℕ) : ℤ) ≤ (p₃ : ℤ) := by
    by_cases hp12 : p₁ * p₂ = 1
    · have hp1_eq : p₁ = 1 := Nat.eq_one_of_mul_eq_one_right hp12
      have hp2_eq : p₂ = 1 := Nat.eq_one_of_mul_eq_one_left hp12
      subst hp1_eq hp2_eq
      have h0 : (0 : ℤ) ∈ (thirdOrderDiophantineArray 1 1 p₃ : Set ℤ) := by
        simpa using hmem₂ 0 (by omega)
      have hp3_mem : (p₃ : ℤ) ∈ (thirdOrderDiophantineArray 1 1 p₃ : Set ℤ) := by
        simpa using hmem₁ 1 (by omega)
      have hbound := hsp _ hp3_mem _ h0 (by positivity)
      rw [sub_zero, abs_of_pos (Nat.cast_pos.mpr hp₃)] at hbound
      exact hbound
    · have hp12_ge : 2 ≤ p₁ * p₂ := by
        have : 1 ≤ p₁ * p₂ := Nat.mul_pos hp₁ hp₂
        omega
      obtain ⟨m₁, hm₁, m₂, hm₂, ε, heq⟩ :=
        coprime_ula_diff_cover hp₁ hp₂ h12 1 (by nlinarith) (by nlinarith)
      have hdiff : |(m₁ : ℤ) * ((p₃ : ℤ) * (p₁ : ℤ)) - (m₂ : ℤ) * ((p₃ : ℤ) * (p₂ : ℤ))| =
          (p₃ : ℤ) := by
        have hfac : (m₁ : ℤ) * ((p₃ : ℤ) * (p₁ : ℤ)) - (m₂ : ℤ) * ((p₃ : ℤ) * (p₂ : ℤ)) =
            (p₃ : ℤ) * ((m₁ : ℤ) * (p₁ : ℤ) - (m₂ : ℤ) * (p₂ : ℤ)) := by ring
        rw [hfac, abs_mul, abs_of_pos (Nat.cast_pos.mpr hp₃)]
        have habs1 : |(m₁ : ℤ) * (p₁ : ℤ) - (m₂ : ℤ) * (p₂ : ℤ)| = 1 := by
          cases ε
          · change (1 : ℤ) = (-1) * ((m₁ : ℤ) * (p₁ : ℤ) - (m₂ : ℤ) * (p₂ : ℤ)) at heq
            rw [abs_eq zero_le_one]; omega
          · change (1 : ℤ) = (1 : ℤ) * ((m₁ : ℤ) * (p₁ : ℤ) - (m₂ : ℤ) * (p₂ : ℤ)) at heq
            rw [abs_eq zero_le_one]; omega
        rw [habs1, mul_one]
      have hne : (m₁ : ℤ) * ((p₃ : ℤ) * (p₁ : ℤ)) ≠ (m₂ : ℤ) * ((p₃ : ℤ) * (p₂ : ℤ)) := by
        intro h; rw [h, sub_self, abs_zero] at hdiff; omega
      have hbound := hsp _ (hmem₁ m₁ hm₁) _ (hmem₂ m₂ hm₂) hne
      omega
  have hle₁ : ((min p₁ (min p₂ p₃) + 1 : ℕ) : ℤ) ≤ (p₁ : ℤ) := by
    by_cases hp32 : p₃ * p₂ = 1
    · have hp3_eq : p₃ = 1 := Nat.eq_one_of_mul_eq_one_right hp32
      have hp2_eq : p₂ = 1 := Nat.eq_one_of_mul_eq_one_left hp32
      subst hp3_eq hp2_eq
      have h0 : (0 : ℤ) ∈ (thirdOrderDiophantineArray p₁ 1 1 : Set ℤ) := by
        simpa using hmem₃ 0 (by omega)
      have hp1_mem : (p₁ : ℤ) ∈ (thirdOrderDiophantineArray p₁ 1 1 : Set ℤ) := by
        simpa using hmem₁ 1 (by omega)
      have hbound := hsp _ hp1_mem _ h0 (by positivity)
      rw [sub_zero, abs_of_pos (Nat.cast_pos.mpr hp₁)] at hbound
      exact hbound
    · have hp32_ge : 2 ≤ p₃ * p₂ := by
        have : 1 ≤ p₃ * p₂ := Nat.mul_pos hp₃ hp₂
        omega
      obtain ⟨m₁, hm₁, m₃, hm₃, ε, heq⟩ :=
        coprime_ula_diff_cover hp₃ hp₂ h23.symm 1 (by nlinarith) (by nlinarith)
      have hdiff : |(m₁ : ℤ) * ((p₃ : ℤ) * (p₁ : ℤ)) - (m₃ : ℤ) * ((p₁ : ℤ) * (p₂ : ℤ))| =
          (p₁ : ℤ) := by
        have hfac : (m₁ : ℤ) * ((p₃ : ℤ) * (p₁ : ℤ)) - (m₃ : ℤ) * ((p₁ : ℤ) * (p₂ : ℤ)) =
            (p₁ : ℤ) * ((m₁ : ℤ) * (p₃ : ℤ) - (m₃ : ℤ) * (p₂ : ℤ)) := by ring
        rw [hfac, abs_mul, abs_of_pos (Nat.cast_pos.mpr hp₁)]
        have habs1 : |(m₁ : ℤ) * (p₃ : ℤ) - (m₃ : ℤ) * (p₂ : ℤ)| = 1 := by
          cases ε
          · change (1 : ℤ) = (-1) * ((m₁ : ℤ) * (p₃ : ℤ) - (m₃ : ℤ) * (p₂ : ℤ)) at heq
            rw [abs_eq zero_le_one]; omega
          · change (1 : ℤ) = (1 : ℤ) * ((m₁ : ℤ) * (p₃ : ℤ) - (m₃ : ℤ) * (p₂ : ℤ)) at heq
            rw [abs_eq zero_le_one]; omega
        rw [habs1, mul_one]
      have hne : (m₁ : ℤ) * ((p₃ : ℤ) * (p₁ : ℤ)) ≠ (m₃ : ℤ) * ((p₁ : ℤ) * (p₂ : ℤ)) := by
        intro h; rw [h, sub_self, abs_zero] at hdiff; omega
      have hbound := hsp _ (hmem₁ m₁ hm₁) _ (hmem₃ m₃ hm₃) hne
      omega
  rcases eq_or_ne p₁ 1 with rfl | hp₁_ne
  · omega
  · obtain ⟨m₂, hm₂, m₃, hm₃, heq⟩ :=
      exists_coprime_mul_sub_eq_one hp₃ (by omega : 2 ≤ p₁) h13.symm
    have hdiff : |(m₂ : ℤ) * ((p₃ : ℤ) * (p₂ : ℤ)) - (m₃ : ℤ) * ((p₁ : ℤ) * (p₂ : ℤ))| =
        (p₂ : ℤ) := by
      have hfac : (m₂ : ℤ) * ((p₃ : ℤ) * (p₂ : ℤ)) - (m₃ : ℤ) * ((p₁ : ℤ) * (p₂ : ℤ)) =
          (p₂ : ℤ) * ((m₂ : ℤ) * (p₃ : ℤ) - (m₃ : ℤ) * (p₁ : ℤ)) := by ring
      rw [hfac, heq, mul_one, abs_of_pos (Nat.cast_pos.mpr hp₂)]
    have hne : (m₂ : ℤ) * ((p₃ : ℤ) * (p₂ : ℤ)) ≠ (m₃ : ℤ) * ((p₁ : ℤ) * (p₂ : ℤ)) := by
      intro h; rw [h, sub_self, abs_zero] at hdiff; omega
    have hbound := hsp _ (hmem₂ m₂ hm₂) _ (hmem₃ m₃ hm₃) hne
    omega

/-- Physical-unit sensor separation for `scaleReal d (thirdOrderDiophantineArray p₁ p₂ p₃)`. -/
theorem scaleReal_thirdOrderDiophantineArray_spacing {p₁ p₂ p₃ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃) (d : ℝ) {x y : ℝ}
    (hx : x ∈ scaleReal d (thirdOrderDiophantineArray p₁ p₂ p₃ : Set ℤ))
    (hy : y ∈ scaleReal d (thirdOrderDiophantineArray p₁ p₂ p₃ : Set ℤ)) (hxy : x ≠ y) :
    ((min p₁ (min p₂ p₃) : ℕ) : ℝ) * |d| ≤ |x - y| := by
  rw [mem_scaleReal_iff] at hx hy
  rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
  have hmin := (hasMinSpacing_iff.mp
    (thirdOrderDiophantineArray_hasMinSpacing hp₁ hp₂ hp₃)) a ha b hb (fun h ↦ hxy (by rw [h]))
  have hreal : ((min p₁ (min p₂ p₃) : ℕ) : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
    have hcast : (((min p₁ (min p₂ p₃) : ℕ) : ℤ) : ℝ) ≤ (|a - b| : ℝ) := by exact_mod_cast hmin
    simpa using hcast
  calc
    ((min p₁ (min p₂ p₃) : ℕ) : ℝ) * |d| ≤ |(a : ℝ) - (b : ℝ)| * |d| :=
      mul_le_mul_of_nonneg_right hreal (abs_nonneg d)
    _ = |(a : ℝ) * d - (b : ℝ) * d| := by rw [← abs_mul]; congr 1; ring

/-- AM-GM DoF comparison for a co-prime array with `M₁ + 2 * M₂ - 1` sensors:
`2 * M₁ * M₂ - 1 ≤ ((M₁ + 2 * M₂) / 2)^2 - 1`. -/
theorem coprimeArray_dof_le_amgm {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) :
    ((2 * (M₁ * M₂) - 1 : ℕ) : ℝ) ≤ (((M₁ : ℝ) + 2 * (M₂ : ℝ)) / 2) ^ 2 - 1 := by
  have h1 : 1 ≤ 2 * (M₁ * M₂) := by nlinarith
  rw [Nat.cast_sub h1, Nat.cast_one]
  push_cast
  nlinarith [sq_nonneg ((M₁ : ℝ) - 2 * (M₂ : ℝ))]

/-- Balanced parameter comparison for `(p₁, p₂, p₃) = (2 * m + 1, m, 2 * m - 1)` (`m ≥ 1`) with
`N = 6 * m - 2` sensors and wavelength `lam ≥ 0`: the minimal physical spacing `m * (lam / 2)` is
at least `N * lam / 12` and the consecutive DoF `2 * (p₁ * p₂ * p₃) - 1` is at least
`N ^ 3 / 27 - 1`. -/
theorem thirdOrder_balanced_table1_bounds {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 ≤ lam) :
    let N := (thirdOrderDiophantineArray (2 * m + 1) m (2 * m - 1)).card
    N = 6 * m - 2 ∧
      (N : ℝ) * lam / 12 ≤ (m : ℝ) * (lam / 2) ∧
      (N : ℝ) ^ 3 / 27 - 1 ≤
        ((2 * ((2 * m + 1) * m * (2 * m - 1)) - 1 : ℕ) : ℝ) := by
  have h12 : Nat.Coprime (2 * m + 1) m := by
    refine Nat.coprime_of_dvd' fun k _ hk1 hk2 ↦ ?_
    have hd : k ∣ 2 * m + 1 - 2 * m := Nat.dvd_sub hk1 (dvd_mul_of_dvd_right hk2 2)
    simpa [Nat.add_sub_cancel_left] using hd
  have h23 : Nat.Coprime m (2 * m - 1) := by
    refine Nat.coprime_of_dvd' fun k _ hk1 hk2 ↦ ?_
    have hd : k ∣ 2 * m - (2 * m - 1) := Nat.dvd_sub (dvd_mul_of_dvd_right hk1 2) hk2
    have hsub : 2 * m - (2 * m - 1) = 1 := by omega
    rwa [hsub] at hd
  have h13 : Nat.Coprime (2 * m + 1) (2 * m - 1) := by
    refine Nat.coprime_of_dvd' fun k hk hk1 hk2 ↦ ?_
    have hd : k ∣ 2 * m + 1 - (2 * m - 1) := Nat.dvd_sub hk1 hk2
    have hsub : 2 * m + 1 - (2 * m - 1) = 2 := by omega
    rw [hsub] at hd
    have hk2eq : k = 2 := (Nat.prime_dvd_prime_iff_eq hk Nat.prime_two).mp hd
    subst hk2eq
    rcases hk1 with ⟨a, ha⟩
    omega
  intro N
  have hN : N = 6 * m - 2 := by
    dsimp only [N]
    rw [card_thirdOrderDiophantineArray (by omega) (by omega) (by omega) h12 h23 h13]
    omega
  refine ⟨hN, ?_, ?_⟩
  · have hN_le : (N : ℝ) ≤ 6 * (m : ℝ) := by
      have : N ≤ 6 * m := by omega
      exact_mod_cast this
    nlinarith
  · have hN_cast : (N : ℝ) = 6 * (m : ℝ) - 2 := by
      rw [hN, Nat.cast_sub (by omega)]
      push_cast
      ring
    have hprod_pos : 0 < (2 * m + 1) * m * (2 * m - 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hprod_ge : 1 ≤ 2 * ((2 * m + 1) * m * (2 * m - 1)) := by omega
    rw [hN_cast, Nat.cast_sub hprod_ge, Nat.cast_one]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
    push_cast
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [sq_nonneg ((m : ℝ) - 1)]

/-! ### Slow-fading channel triple product and snapshot counts -/

/-- Narrowband baseband signal at sensor position `p : ℤ` and sample instant `n : ℕ` under a
slow-fading coherence-block channel with constant real source amplitudes `s`, frequencies `f`,
directions of arrival `θ`, wavelength `lam`, and grid spacing `d`. -/
noncomputable def slowFadingSensorSignal {D : ℕ} (s f θ : Fin D → ℝ) (lam d : ℝ)
    (p : ℤ) (n : ℕ) : ℂ :=
  complexSignal s (fun i ↦ 2 * Real.pi * f i)
    (fun i ↦ (2 * Real.pi / lam) * ((p : ℝ) * d) * Real.sin (θ i)) (n : ℝ)

/-- Definitional unfolding lemma for `slowFadingSensorSignal`. -/
theorem slowFadingSensorSignal_def {D : ℕ} (s f θ : Fin D → ℝ) (lam d : ℝ) (p : ℤ) (n : ℕ) :
    slowFadingSensorSignal s f θ lam d p n =
      complexSignal s (fun i ↦ 2 * Real.pi * f i)
        (fun i ↦ (2 * Real.pi / lam) * ((p : ℝ) * d) * Real.sin (θ i)) (n : ℝ) := by
  rfl

/-- Spatial third-order steering correlation sum `∑ i, sᵢ^3 exp(j (2π/λ) · lag · d · sin θᵢ)`
for an integer virtual lag `lag`. -/
noncomputable def slowFadingChannelSum {D : ℕ} (s θ : Fin D → ℝ) (lam d : ℝ) (lag : ℤ) : ℂ :=
  ∑ i : Fin D, (s i : ℂ) ^ 3 *
    Complex.exp (Complex.I *
      (((2 * Real.pi / lam) * ((lag : ℝ) * d) * Real.sin (θ i) : ℝ) : ℂ))

/-- Definitional unfolding lemma for `slowFadingChannelSum`. -/
theorem slowFadingChannelSum_def {D : ℕ} (s θ : Fin D → ℝ) (lam d : ℝ) (lag : ℤ) :
    slowFadingChannelSum s θ lam d lag =
      ∑ i : Fin D, (s i : ℂ) ^ 3 *
        Complex.exp (Complex.I *
          (((2 * Real.pi / lam) * ((lag : ℝ) * d) * Real.sin (θ i) : ℝ) : ℂ)) := by
  rfl

/-- At half-wavelength spacing `d = lam / 2` (`lam ≠ 0`), the spatial phase in
`slowFadingChannelSum` simplifies to `π * lag * sin θᵢ`. -/
theorem slowFadingChannelSum_halfWavelength {D : ℕ} (s θ : Fin D → ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (lag : ℤ) :
    slowFadingChannelSum s θ lam (lam / 2) lag =
      ∑ i : Fin D, (s i : ℂ) ^ 3 *
        Complex.exp (Complex.I * ((Real.pi * (lag : ℝ) * Real.sin (θ i) : ℝ) : ℂ)) := by
  rw [slowFadingChannelSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have harg : (2 * Real.pi / lam) * ((lag : ℝ) * (lam / 2)) * Real.sin (θ i) =
      Real.pi * (lag : ℝ) * Real.sin (θ i) := by field_simp
  rw [harg]

private lemma star_complexSignal_eq {D : ℕ} (A ω φ : Fin D → ℝ) (t : ℝ) :
    star (complexSignal A ω φ t) =
      ∑ i : Fin D, (A i : ℂ) * Complex.exp (Complex.I * ((-(ω i * t + φ i) : ℝ) : ℂ)) := by
  rw [complexSignal_def, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, mul_comm]
  congr 2
  simp only [Complex.conj_I]
  push_cast; ring

/-- When `n₁ + n₃ = n₂`, the temporal factors cancel on every diagonal term `i₁ = i₂ = i₃` of
the triple sensor product `x_{p₁}[n₁] * star x_{p₂}[n₂] * x_{p₃}[n₃]`, isolating
`slowFadingChannelSum s θ lam d (p₁ - p₂ + p₃)` plus oscillating off-diagonal terms. -/
theorem slowFading_triple_product_eq {D : ℕ} (s f θ : Fin D → ℝ) (lam d : ℝ)
    (p₁ p₂ p₃ : ℤ) {n₁ n₂ n₃ : ℕ} (hn : n₁ + n₃ = n₂) :
    slowFadingSensorSignal s f θ lam d p₁ n₁ *
        star (slowFadingSensorSignal s f θ lam d p₂ n₂) *
        slowFadingSensorSignal s f θ lam d p₃ n₃ =
      slowFadingChannelSum s θ lam d (p₁ - p₂ + p₃) +
        ∑ i₁ : Fin D, ∑ i₂ : Fin D, ∑ i₃ : Fin D,
          if i₁ = i₂ ∧ i₂ = i₃ then 0
          else (s i₁ : ℂ) * (s i₂ : ℂ) * (s i₃ : ℂ) *
            Complex.exp (Complex.I *
              ((2 * Real.pi * ((f i₁ - f i₂) * (n₁ : ℝ) + (f i₃ - f i₂) * (n₃ : ℝ)) +
                (2 * Real.pi / lam) * d *
                  ((p₁ : ℝ) * Real.sin (θ i₁) - (p₂ : ℝ) * Real.sin (θ i₂) +
                    (p₃ : ℝ) * Real.sin (θ i₃)) : ℝ) : ℂ)) := by
  simp only [slowFadingSensorSignal_def, slowFadingChannelSum_def]
  rw [star_complexSignal_eq]
  simp only [complexSignal_def, Finset.sum_mul, Finset.mul_sum]
  have hmul : ∀ (a₁ a₂ a₃ : ℝ) (z₁ z₂ z₃ : ℂ),
      (a₁ : ℂ) * z₁ * ((a₂ : ℂ) * z₂) * ((a₃ : ℂ) * z₃) =
        (a₁ : ℂ) * (a₂ : ℂ) * (a₃ : ℂ) * (z₁ * z₂ * z₃) := fun _ _ _ _ _ _ ↦ by ring
  have hnR : (n₂ : ℝ) = (n₁ : ℝ) + (n₃ : ℝ) := by exact_mod_cast hn.symm
  let term : Fin D → Fin D → Fin D → ℂ := fun i₁ i₂ i₃ ↦
    (s i₁ : ℂ) * (s i₂ : ℂ) * (s i₃ : ℂ) *
      Complex.exp (Complex.I *
        ((2 * Real.pi * ((f i₁ - f i₂) * (n₁ : ℝ) + (f i₃ - f i₂) * (n₃ : ℝ)) +
          (2 * Real.pi / lam) * d *
            ((p₁ : ℝ) * Real.sin (θ i₁) - (p₂ : ℝ) * Real.sin (θ i₂) +
              (p₃ : ℝ) * Real.sin (θ i₃)) : ℝ) : ℂ))
  have hreord :
      (∑ i₃ : Fin D, ∑ i₂ : Fin D, ∑ i₁ : Fin D, term i₁ i₂ i₃) =
        ∑ i₁ : Fin D, ∑ i₂ : Fin D, ∑ i₃ : Fin D, term i₁ i₂ i₃ := by
    calc
      (∑ i₃ : Fin D, ∑ i₂ : Fin D, ∑ i₁ : Fin D, term i₁ i₂ i₃)
          = ∑ i₂ : Fin D, ∑ i₃ : Fin D, ∑ i₁ : Fin D, term i₁ i₂ i₃ := Finset.sum_comm
      _ = ∑ i₂ : Fin D, ∑ i₁ : Fin D, ∑ i₃ : Fin D, term i₁ i₂ i₃ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i₁ : Fin D, ∑ i₂ : Fin D, ∑ i₃ : Fin D, term i₁ i₂ i₃ := Finset.sum_comm
  trans ∑ i₁ : Fin D, ∑ i₂ : Fin D, ∑ i₃ : Fin D, term i₁ i₂ i₃
  · rw [← hreord]
    refine Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      Finset.sum_congr rfl fun i₁ _ ↦ ?_
    dsimp only [term]
    rw [hmul, ← Complex.exp_add, ← Complex.exp_add]
    congr 3; rw [hnR]; push_cast; ring
  have hsplit :
      (∑ i₁ : Fin D, ∑ i₂ : Fin D, ∑ i₃ : Fin D, term i₁ i₂ i₃) =
      (∑ i₁ : Fin D, ∑ i₂ : Fin D, ∑ i₃ : Fin D,
        if i₁ = i₂ ∧ i₂ = i₃ then term i₁ i₂ i₃ else 0) +
      (∑ i₁ : Fin D, ∑ i₂ : Fin D, ∑ i₃ : Fin D,
        if i₁ = i₂ ∧ i₂ = i₃ then 0 else term i₁ i₂ i₃) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      Finset.sum_congr rfl fun i₃ _ ↦ by split_ifs <;> ring
  rw [hsplit]
  congr 1
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [term]
  have hamp : (s i : ℂ) * (s i : ℂ) * (s i : ℂ) = (s i : ℂ) ^ 3 := by ring
  have harg :
      2 * Real.pi * ((f i - f i) * (n₁ : ℝ) + (f i - f i) * (n₃ : ℝ)) +
        (2 * Real.pi / lam) * d *
          ((p₁ : ℝ) * Real.sin (θ i) - (p₂ : ℝ) * Real.sin (θ i) +
            (p₃ : ℝ) * Real.sin (θ i)) =
      (2 * Real.pi / lam) * (((p₁ - p₂ + p₃ : ℤ) : ℝ) * d) * Real.sin (θ i) := by
    push_cast; ring
  rw [hamp, harg]

/-- Conjugate triple product identity yielding virtual lag `-p₁ + p₂ - p₃`. -/
theorem slowFading_triple_product_conj_eq {D : ℕ} (s f θ : Fin D → ℝ) (lam d : ℝ)
    (p₁ p₂ p₃ : ℤ) {n₁ n₂ n₃ : ℕ} (hn : n₁ + n₃ = n₂) :
    star (slowFadingSensorSignal s f θ lam d p₁ n₁) *
        slowFadingSensorSignal s f θ lam d p₂ n₂ *
        star (slowFadingSensorSignal s f θ lam d p₃ n₃) =
      slowFadingChannelSum s θ lam d (-p₁ + p₂ - p₃) +
        star (∑ i₁ : Fin D, ∑ i₂ : Fin D, ∑ i₃ : Fin D,
          if i₁ = i₂ ∧ i₂ = i₃ then 0
          else (s i₁ : ℂ) * (s i₂ : ℂ) * (s i₃ : ℂ) *
            Complex.exp (Complex.I *
              ((2 * Real.pi * ((f i₁ - f i₂) * (n₁ : ℝ) + (f i₃ - f i₂) * (n₃ : ℝ)) +
                (2 * Real.pi / lam) * d *
                  ((p₁ : ℝ) * Real.sin (θ i₁) - (p₂ : ℝ) * Real.sin (θ i₂) +
                    (p₃ : ℝ) * Real.sin (θ i₃)) : ℝ) : ℂ))) := by
  have hconj := congrArg star (slowFading_triple_product_eq s f θ lam d p₁ p₂ p₃ hn)
  have hstar_lhs :
      star (slowFadingSensorSignal s f θ lam d p₁ n₁ *
          star (slowFadingSensorSignal s f θ lam d p₂ n₂) *
          slowFadingSensorSignal s f θ lam d p₃ n₃) =
        star (slowFadingSensorSignal s f θ lam d p₁ n₁) *
          slowFadingSensorSignal s f θ lam d p₂ n₂ *
          star (slowFadingSensorSignal s f θ lam d p₃ n₃) := by
    simp [mul_assoc]
  have hstar_sum :
      star (slowFadingChannelSum s θ lam d (p₁ - p₂ + p₃)) =
        slowFadingChannelSum s θ lam d (-p₁ + p₂ - p₃) := by
    simp only [slowFadingChannelSum_def, star_sum, star_mul, Complex.star_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow : starRingEnd ℂ ((s i : ℂ) ^ 3) = (s i : ℂ) ^ 3 := by
      rw [map_pow, Complex.conj_ofReal]
    have hexp :
        starRingEnd ℂ (Complex.exp (Complex.I * (((2 * Real.pi / lam) *
          (((p₁ - p₂ + p₃ : ℤ) : ℝ) * d) * Real.sin (θ i) : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (((2 * Real.pi / lam) *
          (((-p₁ + p₂ - p₃ : ℤ) : ℝ) * d) * Real.sin (θ i) : ℝ) : ℂ)) := by
      rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
    rw [hpow, hexp, mul_comm]
  rw [hstar_lhs, star_add, hstar_sum] at hconj
  exact hconj

/-- Single-source (`D = 1`) exact slow-fading identity with no off-diagonal residual. -/
theorem slowFading_triple_product_single_source (s f θ : Fin 1 → ℝ) (lam d : ℝ)
    (p₁ p₂ p₃ : ℤ) {n₁ n₂ n₃ : ℕ} (hn : n₁ + n₃ = n₂) :
    slowFadingSensorSignal s f θ lam d p₁ n₁ *
        star (slowFadingSensorSignal s f θ lam d p₂ n₂) *
        slowFadingSensorSignal s f θ lam d p₃ n₃ =
      slowFadingChannelSum s θ lam d (p₁ - p₂ + p₃) := by
  rw [slowFading_triple_product_eq s f θ lam d p₁ p₂ p₃ hn]; simp

/-- Counterexample at `D = 2` sources showing that Eq. (20) (`Coprime.tex:403`) requires
cross-term cancellation (e.g., via time-averaging distinct frequencies): even for distinct
directions `θ = ![0, Real.pi / 2]` and distinct frequencies `f = ![0, 1]`, a single-snapshot
product at `n₁ = n₂ = n₃ = 0`, `p₁ = p₂ = p₃ = 0` equals `8`, whereas `slowFadingChannelSum`
equals `2` (and for `f = ![0, 0]`, equality fails for all snapshots `n₁ + n₃ = n₂`). -/
theorem slowFading_triple_product_ne_channelSum_at_two_sources :
    (slowFadingSensorSignal ![1, 1] ![0, 1] ![0, Real.pi / 2] 2 1 0 0 *
        star (slowFadingSensorSignal ![1, 1] ![0, 1] ![0, Real.pi / 2] 2 1 0 0) *
        slowFadingSensorSignal ![1, 1] ![0, 1] ![0, Real.pi / 2] 2 1 0 0 ≠
      slowFadingChannelSum ![1, 1] ![0, Real.pi / 2] 2 1 (0 - 0 + 0)) ∧
      (∀ {n₁ n₂ n₃ : ℕ}, n₁ + n₃ = n₂ →
        slowFadingSensorSignal ![1, 1] ![0, 0] ![0, Real.pi / 2] 2 1 0 n₁ *
          star (slowFadingSensorSignal ![1, 1] ![0, 0] ![0, Real.pi / 2] 2 1 0 n₂) *
          slowFadingSensorSignal ![1, 1] ![0, 0] ![0, Real.pi / 2] 2 1 0 n₃ ≠
          slowFadingChannelSum ![1, 1] ![0, Real.pi / 2] 2 1 (0 - 0 + 0)) := by
  have hval : ∀ (f : Fin 2 → ℝ) (n : ℕ),
      slowFadingSensorSignal ![1, 1] f ![0, Real.pi / 2] 2 1 0 n =
        Complex.exp (Complex.I * ((2 * Real.pi * f 0 * (n : ℝ) : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((2 * Real.pi * f 1 * (n : ℝ) : ℝ) : ℂ)) := fun f n ↦ by
    simp [slowFadingSensorSignal_def, complexSignal_def, Fin.sum_univ_two]
  have hsum : slowFadingChannelSum ![1, 1] ![0, Real.pi / 2] 2 1 (0 - 0 + 0) = 2 := by
    simp [slowFadingChannelSum_def, Fin.sum_univ_two]; norm_num
  constructor
  · have hsig : slowFadingSensorSignal ![1, 1] ![0, 1] ![0, Real.pi / 2] 2 1 0 0 = 2 := by
      rw [hval]; simp; norm_num
    rw [hsig, hsum]; norm_num
  · intro n₁ n₂ n₃ _
    have hsig : ∀ n, slowFadingSensorSignal ![1, 1] ![0, 0] ![0, Real.pi / 2] 2 1 0 n = 2 := by
      intro n; rw [hval]; simp; norm_num
    rw [hsig n₁, hsig n₂, hsig n₃, hsum]; norm_num

private theorem card_pairs_lt (L : ℕ) :
    ((Finset.range L ×ˢ Finset.range L).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)).card =
      L * (L - 1) / 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hsplit :
        (Finset.range (L + 1) ×ˢ Finset.range (L + 1)).filter (fun p : ℕ × ℕ ↦ p.1 < p.2) =
          (Finset.range L ×ˢ Finset.range L).filter (fun p : ℕ × ℕ ↦ p.1 < p.2) ∪
            (Finset.range L).image (fun a ↦ (a, L)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases hbL : b < L
        · exact Or.inl ⟨⟨by omega, hbL⟩, hab⟩
        · exact Or.inr ⟨a, by omega, rfl, by omega⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨a', ha', rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hab⟩
        · exact ⟨⟨by omega, Nat.lt_succ_self L⟩, ha'⟩
    have hdisj : Disjoint
        ((Finset.range L ×ˢ Finset.range L).filter (fun p : ℕ × ℕ ↦ p.1 < p.2))
        ((Finset.range L).image (fun a ↦ (a, L))) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
      rintro ⟨a, b⟩ ⟨⟨_, hb⟩, _⟩ ⟨a', _, h_eq⟩
      have hbL : b = L := (Prod.mk.inj h_eq).2.symm
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih,
      Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Finset.card_range]
    cases L with
    | zero => simp
    | succ m =>
      have h2 : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨(m + 1) * k, by rw [hk]; ring⟩
        · exact ⟨(k + 1) * (2 * k + 1), by rw [hk]; ring⟩
      rcases h2 with ⟨q, hq⟩
      have h3 : (m + 1) * (m + 2) = 2 * (q + m + 1) := by nlinarith [hq]
      simp only [Nat.add_sub_cancel]
      rw [hq, Nat.mul_comm (m + 2) (m + 1), h3]; omega

/-- Number of ordered positive-lag snapshot triples `(n₁, n₂, n₃) ∈ [0, L)^3` satisfying
`n₁ + n₃ = n₂` and `0 < n₃` equals `L * (L - 1) / 2`. -/
theorem card_snapshotTriples_pos (L : ℕ) :
    ((Finset.range L ×ˢ Finset.range L ×ˢ Finset.range L).filter
      (fun t : ℕ × ℕ × ℕ ↦ t.1 + t.2.2 = t.2.1 ∧ 0 < t.2.2)).card = L * (L - 1) / 2 := by
  have heq :
      (Finset.range L ×ˢ Finset.range L ×ˢ Finset.range L).filter
          (fun t : ℕ × ℕ × ℕ ↦ t.1 + t.2.2 = t.2.1 ∧ 0 < t.2.2) =
        ((Finset.range L ×ˢ Finset.range L).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)).image
          (fun p : ℕ × ℕ ↦ (p.1, p.2, p.2 - p.1)) := by
    ext ⟨n₁, n₂, n₃⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2, _⟩, hsum, hpos⟩
      exact ⟨(n₁, n₂), ⟨⟨h1, h2⟩, by omega⟩, rfl, rfl, by omega⟩
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl, rfl, rfl⟩
      exact ⟨⟨ha, hb, by omega⟩, by omega, by omega⟩
  rw [heq, Finset.card_image_of_injective _ (fun p q h ↦ by
    rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h1 (Prod.mk.inj h2).1), card_pairs_lt]

/-- Number of 1-indexed snapshot triples `(n₁, n₂, n₃) ∈ {1, ..., L}^3` satisfying `n₁ + n₃ = n₂`
equals `L * (L - 1) / 2`. -/
theorem card_snapshotTriples_Icc (L : ℕ) :
    ((Finset.Icc 1 L ×ˢ Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter
      (fun t : ℕ × ℕ × ℕ ↦ t.1 + t.2.2 = t.2.1)).card = L * (L - 1) / 2 := by
  have heq :
      (Finset.Icc 1 L ×ˢ Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter
          (fun t : ℕ × ℕ × ℕ ↦ t.1 + t.2.2 = t.2.1) =
        ((Finset.range L ×ˢ Finset.range L).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)).image
          (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2 + 1, p.2 - p.1)) := by
    ext ⟨n₁, n₂, n₃⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩, ⟨h3l, _⟩⟩, hsum⟩
      exact ⟨(n₁ - 1, n₂ - 1), ⟨⟨by omega, by omega⟩, by omega⟩, by omega, by omega, by omega⟩
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl, rfl, rfl⟩
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
  rw [heq, Finset.card_image_of_injective _ (fun p q h ↦ by
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (by omega) (by have := (Prod.mk.inj h2).1; omega)), card_pairs_lt]

/-- Number of non-negative snapshot triples `(n₁, n₂, n₃) ∈ [0, L)^3` satisfying `n₁ + n₃ = n₂`
equals `L * (L + 1) / 2`. -/
theorem card_snapshotTriples_nonneg (L : ℕ) :
    ((Finset.range L ×ˢ Finset.range L ×ˢ Finset.range L).filter
      (fun t : ℕ × ℕ × ℕ ↦ t.1 + t.2.2 = t.2.1)).card = L * (L + 1) / 2 := by
  have heq :
      (Finset.range L ×ˢ Finset.range L ×ˢ Finset.range L).filter
          (fun t : ℕ × ℕ × ℕ ↦ t.1 + t.2.2 = t.2.1) =
        ((Finset.range (L + 1) ×ˢ Finset.range (L + 1)).filter
            (fun p : ℕ × ℕ ↦ p.1 < p.2)).image
          (fun p : ℕ × ℕ ↦ (p.1, p.2 - 1, p.2 - 1 - p.1)) := by
    ext ⟨n₁, n₂, n₃⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2, _⟩, hsum⟩
      exact ⟨(n₁, n₂ + 1), ⟨⟨by omega, by omega⟩, by omega⟩, rfl, by omega, by omega⟩
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl, rfl, rfl⟩
      exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ (p.1, p.2 - 1, p.2 - 1 - p.1))
      ↑((Finset.range (L + 1) ×ˢ Finset.range (L + 1)).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 h_eq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at h1 h2
    rcases Prod.mk.inj h_eq with ⟨ha, hb⟩
    have hb1 : b₁ - 1 = b₂ - 1 := (Prod.mk.inj hb).1
    exact Prod.ext ha (by omega)
  rw [heq, Finset.card_image_of_injOn hinj, card_pairs_lt]
  simp [Nat.mul_comm]

/-! ### Section 8.2 concrete array verifications -/

private def inThirdOrderArrayBool (p₁ p₂ p₃ : ℕ) (x : ℤ) : Bool :=
  let m₁ := (p₃ : ℤ) * (p₁ : ℤ)
  let m₂ := (p₃ : ℤ) * (p₂ : ℤ)
  let m₃ := (p₁ : ℤ) * (p₂ : ℤ)
  (0 ≤ x && x % m₁ == 0 && x / m₁ < (2 * p₂ : ℕ)) ||
  (0 ≤ x && x % m₂ == 0 && x / m₂ < (p₁ : ℤ)) ||
  (0 ≤ x && x % m₃ == 0 && x / m₃ < (p₃ : ℤ))

private lemma mem_thirdOrderArray_of_bool {p₁ p₂ p₃ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃) {x : ℤ}
    (h : inThirdOrderArrayBool p₁ p₂ p₃ x = true) :
    x ∈ thirdOrderDiophantineArray p₁ p₂ p₃ := by
  have hmul : ∀ m : ℤ, 0 < m → 0 ≤ x → x % m = 0 → ((x / m).toNat : ℤ) * m = x := by
    intro m hm hx0 hd
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg hx0 hm.le)]
    exact Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hd)
  rw [thirdOrderDiophantineArray_def]
  simp only [inThirdOrderArrayBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with (⟨⟨hx0, hmod⟩, hlt⟩ | ⟨⟨hx0, hmod⟩, hlt⟩) | ⟨⟨hx0, hmod⟩, hlt⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_thirdOrderSubarray₁_iff.mpr
      ⟨_, by omega, hmul _ (by positivity) hx0 hmod⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_thirdOrderSubarray₂_iff.mpr
      ⟨_, by omega, hmul _ (by positivity) hx0 hmod⟩))
  · exact Finset.mem_union_right _ (mem_thirdOrderSubarray₃_iff.mpr
      ⟨_, by omega, hmul _ (by positivity) hx0 hmod⟩)

private def checkWitnesses (p₁ p₂ p₃ : ℕ) (start : ℤ) : List (ℤ × ℤ × ℤ) → Bool
  | [] => true
  | (a, b, c) :: rest =>
    inThirdOrderArrayBool p₁ p₂ p₃ a && inThirdOrderArrayBool p₁ p₂ p₃ b &&
    inThirdOrderArrayBool p₁ p₂ p₃ c && (a - b + c == start) &&
    checkWitnesses p₁ p₂ p₃ (start + 1) rest

private lemma mem_of_checkWitnesses {p₁ p₂ p₃ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃) :
    ∀ (xs : List (ℤ × ℤ × ℤ)) (start m : ℤ),
      checkWitnesses p₁ p₂ p₃ start xs = true → start ≤ m → m < start + xs.length →
      m ∈ fullThirdOrderDiffSet (thirdOrderDiophantineArray p₁ p₂ p₃)
  | [], start, m, _, h1, h2 => by simp at h2; omega
  | (a, b, c) :: rest, start, m, hchk, h1, h2 => by
    simp only [checkWitnesses, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨ha, hb⟩, hc⟩, heq⟩, hrest⟩
    by_cases hm : m = start
    · rw [hm, ← heq, mem_fullThirdOrderDiffSet_iff]
      exact ⟨a, mem_thirdOrderArray_of_bool hp₁ hp₂ hp₃ ha,
        b, mem_thirdOrderArray_of_bool hp₁ hp₂ hp₃ hb,
        c, mem_thirdOrderArray_of_bool hp₁ hp₂ hp₃ hc, Or.inl rfl⟩
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h2
      exact mem_of_checkWitnesses hp₁ hp₂ hp₃ rest (start + 1) m hrest (by omega) (by omega)

private def witness435 : List (ℤ × ℤ × ℤ) := [
  (0, 0, 60), (36, 15, 40), (12, 30, 80), (15, 0, 48), (0, 36, 100), (0, 15, 80), (30, 0, 36),
  (12, 45, 100), (0, 12, 80), (24, 0, 45), (0, 30, 100), (15, 24, 80), (12, 0, 60),
  (40, 12, 45), (24, 30, 80), (15, 0, 60), (0, 24, 100), (12, 15, 80), (30, 0, 48),
  (15, 36, 100), (0, 0, 80), (36, 0, 45), (12, 30, 100), (15, 12, 80), (20, 36, 100),
  (0, 15, 100), (30, 24, 80)]

private def witness13711a : List (ℤ × ℤ × ℤ) := [
  (0, 0, 1001), (364, 77, 715), (429, 154, 728), (91, 231, 1144), (455, 143, 693),
  (572, 182, 616), (182, 462, 1287), (462, 0, 546), (385, 91, 715), (273, 693, 1430),
  (231, 364, 1144), (0, 847, 1859), (77, 637, 1573), (0, 273, 1287), (91, 0, 924),
  (455, 154, 715), (429, 182, 770), (182, 308, 1144), (546, 143, 616), (539, 91, 572),
  (273, 539, 1287), (385, 0, 637), (0, 693, 1716), (231, 637, 1430), (154, 273, 1144),
  (77, 910, 1859), (0, 546, 1573), (286, 77, 819), (182, 0, 847), (546, 231, 715),
  (429, 91, 693), (273, 385, 1144), (539, 143, 637), (0, 539, 1573), (364, 616, 1287),
  (308, 0, 728), (91, 770, 1716), (154, 546, 1430), (77, 182, 1144), (0, 819, 1859),
  (546, 77, 572), (286, 91, 847), (273, 0, 770), (637, 286, 693), (0, 385, 1430),
  (364, 462, 1144), (462, 143, 728), (91, 616, 1573), (308, 546, 1287), (231, 0, 819),
  (154, 819, 1716), (77, 455, 1430), (0, 91, 1144), (273, 77, 858), (572, 154, 637),
  (0, 231, 1287), (364, 0, 693), (616, 273, 715), (91, 462, 1430), (455, 539, 1144),
  (385, 143, 819), (182, 693, 1573), (231, 455, 1287), (154, 0, 910), (77, 728, 1716),
  (0, 364, 1430), (0, 77, 1144), (364, 143, 847), (572, 231, 728), (91, 308, 1287),
  (455, 0, 616), (539, 182, 715), (182, 539, 1430), (385, 455, 1144), (308, 91, 858),
  (231, 728, 1573), (154, 364, 1287), (77, 0, 1001), (0, 637, 1716), (429, 77, 728),
  (91, 154, 1144), (455, 143, 770), (572, 182, 693), (182, 385, 1287)]

private def witness13711b : List (ℤ × ℤ × ℤ) := [
  (539, 0, 546), (462, 91, 715), (273, 616, 1430), (308, 364, 1144), (0, 770, 1859),
  (154, 637, 1573), (77, 273, 1287), (91, 0, 1001), (455, 77, 715), (429, 154, 819),
  (182, 231, 1144), (546, 143, 693), (572, 91, 616), (273, 462, 1287), (462, 0, 637),
  (0, 616, 1716), (308, 637, 1430), (231, 273, 1144), (91, 847, 1859), (77, 546, 1573),
  (0, 182, 1287), (182, 0, 924), (546, 154, 715), (429, 91, 770), (273, 308, 1144),
  (616, 143, 637), (0, 462, 1573), (364, 539, 1287), (385, 0, 728), (91, 693, 1716),
  (231, 546, 1430), (154, 182, 1144), (77, 819, 1859), (0, 455, 1573), (286, 77, 910),
  (273, 0, 847), (637, 231, 715), (0, 308, 1430), (364, 385, 1144), (539, 143, 728),
  (91, 539, 1573), (385, 546, 1287), (308, 0, 819), (182, 770, 1716), (154, 455, 1430),
  (77, 91, 1144), (0, 728, 1859), (572, 77, 637), (0, 154, 1287), (364, 0, 770),
  (693, 273, 715), (91, 385, 1430), (455, 462, 1144), (462, 143, 819), (182, 616, 1573),
  (308, 455, 1287), (231, 0, 910), (154, 728, 1716), (77, 364, 1430), (0, 0, 1144),
  (364, 77, 858), (572, 154, 728), (91, 231, 1287), (455, 0, 693), (616, 182, 715),
  (182, 462, 1430), (462, 455, 1144), (385, 91, 858), (273, 693, 1573), (231, 364, 1287),
  (143, 847, 1859), (77, 637, 1716), (0, 273, 1430), (91, 77, 1144), (455, 143, 847),
  (572, 182, 770), (182, 308, 1287), (546, 0, 616), (539, 91, 715), (273, 539, 1430),
  (385, 364, 1144), (0, 693, 1859), (231, 637, 1573), (154, 273, 1287)]

/-- The `(4, 3, 5)` third-order Diophantine array has `13` sensors. -/
theorem card_thirdOrderDiophantineArray_4_3_5 :
    (thirdOrderDiophantineArray 4 3 5).card = 13 := by
  have h := card_thirdOrderDiophantineArray
    (p₁ := 4) (p₂ := 3) (p₃ := 5) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide)
  omega

/-- The `(4, 3, 5)` third-order Diophantine array has minimal spacing `3`. -/
theorem hasMinSpacing_thirdOrderDiophantineArray_4_3_5 :
    HasMinSpacing (thirdOrderDiophantineArray 4 3 5 : Set ℤ) 3 := by
  simpa using thirdOrderDiophantineArray_hasMinSpacing
    (p₁ := 4) (p₂ := 3) (p₃ := 5) (by omega) (by omega) (by omega)

/-- Third-order difference coverage gives at least `119` consecutive lags `[-59, 59]` for
`(4, 3, 5)`. -/
theorem thirdOrderDiffSet_4_3_5_covers_Icc :
    ∀ k ∈ Finset.Icc (-59 : ℤ) 59, k ∈ thirdOrderDiffSet 4 3 5 := by
  intro k hk; rw [Finset.mem_Icc] at hk
  exact thirdOrderDiffSet_covers_Icc (p₁ := 4) (p₂ := 3) (p₃ := 5)
    (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) k (by omega) (by omega)

/-- Full signed third-order differences of the `(4, 3, 5)` array cover `[-86, 86]` (`173` lags,
including the `159` lags `[-79, 79]`). -/
theorem fullThirdOrderDiffSet_4_3_5_covers_Icc :
    ∀ k ∈ Finset.Icc (-86 : ℤ) 86,
      k ∈ fullThirdOrderDiffSet (thirdOrderDiophantineArray 4 3 5) := by
  have hchk : checkWitnesses 4 3 5 60 witness435 = true := by decide
  have hlen : (witness435.length : ℤ) = 27 := by decide
  have hpos : ∀ m : ℤ, 0 ≤ m → m ≤ 86 →
      m ∈ fullThirdOrderDiffSet (thirdOrderDiophantineArray 4 3 5) := by
    intro m hm0 hm86
    by_cases hm59 : m ≤ 59
    · exact thirdOrderDiffSet_subset_fullThirdOrderDiffSet 4 3 5
        (thirdOrderDiffSet_4_3_5_covers_Icc m (Finset.mem_Icc.mpr ⟨by omega, hm59⟩))
    · exact mem_of_checkWitnesses (by omega) (by omega) (by omega)
        witness435 60 m hchk (by omega) (by omega)
  intro k hk; rw [Finset.mem_Icc] at hk
  by_cases hk0 : 0 ≤ k
  · exact hpos k hk0 hk.2
  · rw [← neg_mem_fullThirdOrderDiffSet_iff]; exact hpos (-k) (by omega) (by omega)

/-- The `(13, 7, 11)` third-order Diophantine array has `36` sensors. -/
theorem card_thirdOrderDiophantineArray_13_7_11 :
    (thirdOrderDiophantineArray 13 7 11).card = 36 := by
  have h := card_thirdOrderDiophantineArray
    (p₁ := 13) (p₂ := 7) (p₃ := 11) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide)
  omega

/-- The `(13, 7, 11)` third-order Diophantine array has minimal spacing `7`. -/
theorem hasMinSpacing_thirdOrderDiophantineArray_13_7_11 :
    HasMinSpacing (thirdOrderDiophantineArray 13 7 11 : Set ℤ) 7 := by
  simpa using thirdOrderDiophantineArray_hasMinSpacing
    (p₁ := 13) (p₂ := 7) (p₃ := 11) (by omega) (by omega) (by omega)

/-- Third-order difference coverage gives at least `2001` consecutive lags `[-1000, 1000]` for
`(13, 7, 11)`. -/
theorem thirdOrderDiffSet_13_7_11_covers_Icc :
    ∀ k ∈ Finset.Icc (-1000 : ℤ) 1000, k ∈ thirdOrderDiffSet 13 7 11 := by
  intro k hk; rw [Finset.mem_Icc] at hk
  exact thirdOrderDiffSet_covers_Icc (p₁ := 13) (p₂ := 7) (p₃ := 11)
    (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) k (by omega) (by omega)

/-- Full signed third-order differences of the `(13, 7, 11)` array cover `[-1168, 1168]`,
providing `2337` consecutive lags. -/
theorem fullThirdOrderDiffSet_13_7_11_covers_Icc :
    ∀ k ∈ Finset.Icc (-1168 : ℤ) 1168,
      k ∈ fullThirdOrderDiffSet (thirdOrderDiophantineArray 13 7 11) := by
  have hchka : checkWitnesses 13 7 11 1001 witness13711a = true := by decide
  have hchkb : checkWitnesses 13 7 11 1085 witness13711b = true := by decide
  have hlena : (witness13711a.length : ℤ) = 84 := by decide
  have hlenb : (witness13711b.length : ℤ) = 84 := by decide
  have hpos : ∀ m : ℤ, 0 ≤ m → m ≤ 1168 →
      m ∈ fullThirdOrderDiffSet (thirdOrderDiophantineArray 13 7 11) := by
    intro m hm0 hm1168
    by_cases hm1000 : m ≤ 1000
    · exact thirdOrderDiffSet_subset_fullThirdOrderDiffSet 13 7 11
        (thirdOrderDiffSet_13_7_11_covers_Icc m (Finset.mem_Icc.mpr ⟨by omega, hm1000⟩))
    · by_cases hm1084 : m ≤ 1084
      · exact mem_of_checkWitnesses (by omega) (by omega) (by omega)
          witness13711a 1001 m hchka (by omega) (by omega)
      · exact mem_of_checkWitnesses (by omega) (by omega) (by omega)
          witness13711b 1085 m hchkb (by omega) (by omega)
  intro k hk; rw [Finset.mem_Icc] at hk
  by_cases hk0 : 0 ≤ k
  · exact hpos k hk0 hk.2
  · rw [← neg_mem_fullThirdOrderDiffSet_iff]; exact hpos (-k) (by omega) (by omega)

end Papers.arxiv_2108_10425
