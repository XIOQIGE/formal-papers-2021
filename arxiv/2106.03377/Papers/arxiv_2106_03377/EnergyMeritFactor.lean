module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Dimitrov, "On the Skew-Symmetric
   Binary Sequences and the Merit Factor Problem", arXiv:2106.03377 (v1),
   https://arxiv.org/abs/2106.03377. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2106_03377.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sidelobe Energy Difference, In-Memory Flip Probing, and Merit Factor Monotonicity

Formalization of Section IV (`sec:fitness`) of Miroslav Dimitrov, *On the Skew-Symmetric Binary
Sequences and the Merit Factor Problem* (`arXiv:2106.03377v1`), establishing the exact sidelobe
energy increment `\mathbb{E}(L^q) - \mathbb{E}(L)` under a symmetric bit-pair flip, the linear-time
in-memory derivative algorithm (`Derivative(q, L, S)`), the strict merit factor improvement
criterion, and concrete non-vacuity benchmarks.

## Main declarations

- `Papers.arxiv_2106_03377.flipEnergyDerivative`: Algorithm 2 (`Derivative(q, L, S)`), computing
  the sidelobe energy change `\mathbb{E}(L^q) - \mathbb{E}(L)` in `O(n)` steps.
- `Papers.arxiv_2106_03377.flipEnergyDerivative_eq_three_sums`: equivalence between
  `flipEnergyDerivative` and the sum of the three explicit odd-`r` range sums in Theorem 2.
- `Papers.arxiv_2106_03377.energy_flipPair_eq_add_flipEnergyDerivative`: Theorem 2, proving
  `energy (flipPair l q L) = energy L + flipEnergyDerivative l q L`.
- `Papers.arxiv_2106_03377.flipEnergyDerivative_eq_energy_sub`: correctness of Algorithm 2,
  `flipEnergyDerivative l q L = energy (flipPair l q L) - energy L`.
- `Papers.arxiv_2106_03377.meritFactor_lt_of_flipEnergyDerivative_neg`: strict energy decrease
  and merit factor increase when `flipEnergyDerivative l q L < 0`.
- `Papers.arxiv_2106_03377.barkerThirteen` and `Papers.arxiv_2106_03377.skewSymSevenSample`:
  concrete skew-symmetric binary sequence benchmarks.

## Source correspondence

- `bare_jrnl.tex:378-388` (`theorem:meritFactor`): `energy_flipPair_eq_add_flipEnergyDerivative`
  and `flipEnergyDerivative_eq_three_sums`.
- `bare_jrnl.tex:395-527`: squared-difference proof of Theorem 2 via `δ_3`, `δ_5`, `δ_6`.
- `bare_jrnl.tex:531-536`: `meritFactor_lt_of_flipEnergyDerivative_neg`.
- `bare_jrnl.tex:590-622` (`algor:InMemoryProbing`): `flipEnergyDerivative` and
  `flipEnergyDerivative_eq_energy_sub`.

## Formalization Notes

- In `bare_jrnl.tex:384`, `507`, `525`, and `615`, the third branch (`r = 2 * q + 1`,
  `r ≥ n - q`) is written with summand `16 + \kappa \sigma \epsilon_2` (from `\delta_6 = -4 \sigma
  L[q] \epsilon_2`). Because `L[n - q - 1] = \sigma L[q]` and `L[2n - q - r - 1] = \sigma
  L[q + r - n] = \sigma \epsilon_2`, their product is `\sigma^2 L[q] \epsilon_2 = L[q] \epsilon_2`,
  so `\delta_6 = -4 L[q] \epsilon_2` and the true summand is `16 + \kappa \epsilon_2`.
-/

namespace Papers.arxiv_2106_03377

public section

/-- Algorithm 2 (`Derivative(q, L, S)`): exact sidelobe energy increment
`\mathbb{E}(L^q) - \mathbb{E}(L)` under flipping the symmetric bit pair `(q, 2 * l - q)` of a
skew-symmetric binary sequence `L` of odd length `2 * l + 1`. -/
@[expose] def flipEnergyDerivative (l q : ℕ) (L : Fin (2 * l + 1) → ℤ) : ℤ :=
  if hq : q < l then
    let σ : ℤ := (-1 : ℤ) ^ (l - q)
    ∑ r ∈ (Finset.Icc 1 (2 * l - 1)).filter Odd,
      if hrq : q < r then
        let κ : ℤ := -8 * sidelobeOneBased L r * L ⟨q, by omega⟩
        let ε₁ : ℤ := if h1 : r - q - 1 < 2 * l + 1 then L ⟨r - q - 1, h1⟩ else 0
        if hr : r < 2 * l + 1 - q then
          if q ≠ r - q - 1 then 16 + κ * σ * ε₁ else 0
        else
          let ε₂ : ℤ :=
            if h2 : q + r - (2 * l + 1) < 2 * l + 1 then L ⟨q + r - (2 * l + 1), h2⟩ else 0
          if q ≠ r - q - 1 then
            32 + κ * (ε₂ + ε₁ * σ) + 32 * ε₂ * ε₁ * σ
          else
            16 + κ * ε₂
      else 0
  else 0

/-- Unfolding equation for `flipEnergyDerivative`. -/
theorem flipEnergyDerivative_def (l q : ℕ) (L : Fin (2 * l + 1) → ℤ) :
    flipEnergyDerivative l q L =
      if hq : q < l then
        let σ : ℤ := (-1 : ℤ) ^ (l - q)
        ∑ r ∈ (Finset.Icc 1 (2 * l - 1)).filter Odd,
          if hrq : q < r then
            let κ : ℤ := -8 * sidelobeOneBased L r * L ⟨q, by omega⟩
            let ε₁ : ℤ := if h1 : r - q - 1 < 2 * l + 1 then L ⟨r - q - 1, h1⟩ else 0
            if hr : r < 2 * l + 1 - q then
              if q ≠ r - q - 1 then 16 + κ * σ * ε₁ else 0
            else
              let ε₂ : ℤ :=
                if h2 : q + r - (2 * l + 1) < 2 * l + 1 then L ⟨q + r - (2 * l + 1), h2⟩ else 0
              if q ≠ r - q - 1 then
                32 + κ * (ε₂ + ε₁ * σ) + 32 * ε₂ * ε₁ * σ
              else
                16 + κ * ε₂
          else 0
      else 0 := rfl

private def flipEnergyDerivativeTerm (l q : ℕ) (hq : q < l)
    (L : Fin (2 * l + 1) → ℤ) (r : ℕ) : ℤ :=
  let σ : ℤ := (-1 : ℤ) ^ (l - q)
  if hrq : q < r then
    let κ : ℤ := -8 * sidelobeOneBased L r * L ⟨q, by omega⟩
    let ε₁ : ℤ := if h1 : r - q - 1 < 2 * l + 1 then L ⟨r - q - 1, h1⟩ else 0
    if hr : r < 2 * l + 1 - q then
      if q ≠ r - q - 1 then 16 + κ * σ * ε₁ else 0
    else
      let ε₂ : ℤ :=
        if h2 : q + r - (2 * l + 1) < 2 * l + 1 then L ⟨q + r - (2 * l + 1), h2⟩ else 0
      if q ≠ r - q - 1 then
        32 + κ * (ε₂ + ε₁ * σ) + 32 * ε₂ * ε₁ * σ
      else
        16 + κ * ε₂
  else 0

private theorem flipEnergyDerivative_of_lt {l q : ℕ} (hq : q < l) (L : Fin (2 * l + 1) → ℤ) :
    flipEnergyDerivative l q L =
      ∑ r ∈ (Finset.Icc 1 (2 * l - 1)).filter Odd, flipEnergyDerivativeTerm l q hq L r :=
  dite_eq_left_of_eq_true (eq_true hq)

/-- Equivalence between `flipEnergyDerivative l q L` and the sum of the three explicit odd-`r`
range sums in Theorem 2 (`q + 1 ≤ r ≤ 2 * l - q` with `r ≠ 2 * q + 1`, `2 * l + 1 - q ≤ r ≤ 2 * l`
with `r ≠ 2 * q + 1`, and `2 * l + 1 - q ≤ r ≤ 2 * l` with `r = 2 * q + 1`). -/
theorem flipEnergyDerivative_eq_three_sums {l q : ℕ} (hq : q < l) (L : Fin (2 * l + 1) → ℤ) :
    flipEnergyDerivative l q L =
      (∑ r ∈ (Finset.Icc (q + 1) (2 * l - q)).filter fun r ↦ Odd r ∧ r ≠ 2 * q + 1,
        if h : r - q - 1 < 2 * l + 1 then
          16 + (-1 : ℤ) ^ (l - q) * (-8 * sidelobeOneBased L r * L ⟨q, by omega⟩) *
            L ⟨r - q - 1, h⟩
        else 0) +
      (∑ r ∈ (Finset.Icc (2 * l + 1 - q) (2 * l)).filter fun r ↦ Odd r ∧ r ≠ 2 * q + 1,
        if h : r - q - 1 < 2 * l + 1 ∧ q + r - (2 * l + 1) < 2 * l + 1 then
          let σ : ℤ := (-1 : ℤ) ^ (l - q)
          let κ : ℤ := -8 * sidelobeOneBased L r * L ⟨q, by omega⟩
          let ε₁ : ℤ := L ⟨r - q - 1, h.1⟩
          let ε₂ : ℤ := L ⟨q + r - (2 * l + 1), h.2⟩
          κ * (ε₂ + σ * ε₁) + 32 + 32 * σ * ε₁ * ε₂
        else 0) +
      (∑ r ∈ (Finset.Icc (2 * l + 1 - q) (2 * l)).filter fun r ↦ Odd r ∧ r = 2 * q + 1,
        if h : q + r - (2 * l + 1) < 2 * l + 1 then
          16 + (-8 * sidelobeOneBased L r * L ⟨q, by omega⟩) * L ⟨q + r - (2 * l + 1), h⟩
        else 0) := by
  rw [flipEnergyDerivative_of_lt hq]
  set σ : ℤ := (-1 : ℤ) ^ (l - q)
  set U := (Finset.Icc 1 (2 * l - 1)).filter Odd
  let f₁ (r : ℕ) : ℤ :=
    if h : r - q - 1 < 2 * l + 1 then
      16 + σ * (-8 * sidelobeOneBased L r * L ⟨q, by omega⟩) * L ⟨r - q - 1, h⟩
    else 0
  let f₂ (r : ℕ) : ℤ :=
    if h : r - q - 1 < 2 * l + 1 ∧ q + r - (2 * l + 1) < 2 * l + 1 then
      let κ : ℤ := -8 * sidelobeOneBased L r * L ⟨q, by omega⟩
      let ε₁ : ℤ := L ⟨r - q - 1, h.1⟩
      let ε₂ : ℤ := L ⟨q + r - (2 * l + 1), h.2⟩
      κ * (ε₂ + σ * ε₁) + 32 + 32 * σ * ε₁ * ε₂
    else 0
  let f₃ (r : ℕ) : ℤ :=
    if h : q + r - (2 * l + 1) < 2 * l + 1 then
      16 + (-8 * sidelobeOneBased L r * L ⟨q, by omega⟩) * L ⟨q + r - (2 * l + 1), h⟩
    else 0
  have hsplit :
      (∑ r ∈ U, flipEnergyDerivativeTerm l q hq L r) =
      (∑ r ∈ U, if q < r ∧ r < 2 * l + 1 - q ∧ q ≠ r - q - 1 then f₁ r else 0) +
      (∑ r ∈ U, if q < r ∧ ¬(r < 2 * l + 1 - q) ∧ q ≠ r - q - 1 then f₂ r else 0) +
      (∑ r ∈ U, if q < r ∧ ¬(r < 2 * l + 1 - q) ∧ ¬(q ≠ r - q - 1) then f₃ r else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
    dsimp only [flipEnergyDerivativeTerm, f₁, f₂, f₃]
    split_ifs <;> first | omega | ring
  rw [hsplit, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  · congr 1
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext r
      simp only [U, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hr1, hr2⟩, hodd⟩, hrq, hlt, hne⟩
        exact ⟨⟨by omega, by omega⟩, hodd, by omega⟩
      · rintro ⟨⟨hr1, hr2⟩, hodd, hne⟩
        obtain ⟨k, rfl⟩ := hodd
        exact ⟨⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩, by omega, by omega, by omega⟩
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext r
      simp only [U, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hr1, hr2⟩, hodd⟩, hrq, hlt, hne⟩
        exact ⟨⟨by omega, by omega⟩, hodd, by omega⟩
      · rintro ⟨⟨hr1, hr2⟩, hodd, hne⟩
        obtain ⟨k, rfl⟩ := hodd
        exact ⟨⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩, by omega, by omega, by omega⟩
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext r
    simp only [U, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hr1, hr2⟩, hodd⟩, hrq, hlt, hne⟩
      exact ⟨⟨by omega, by omega⟩, hodd, by omega⟩
    · rintro ⟨⟨hr1, hr2⟩, hodd, heq⟩
      exact ⟨⟨⟨by omega, by omega⟩, hodd⟩, by omega, by omega, by omega⟩

private theorem sum_range_eq_two {r a b : ℕ} (ha : a < r) (hb : b < r) (hab : a ≠ b)
    (d : ℕ → ℤ) (h0 : ∀ j ∈ Finset.range r, j ≠ a → j ≠ b → d j = 0) :
    ∑ j ∈ Finset.range r, d j = d a + d b := by
  have ha' : a ∈ Finset.range r := Finset.mem_range.mpr ha
  have hb' : b ∈ (Finset.range r).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_range.mpr hb⟩
  rw [← Finset.add_sum_erase _ _ ha', ← Finset.add_sum_erase _ _ hb']
  have hrest : ∑ j ∈ ((Finset.range r).erase a).erase b, d j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rcases Finset.mem_erase.mp hj with ⟨hjb, hj1⟩
    rcases Finset.mem_erase.mp hj1 with ⟨hja, hj2⟩
    exact h0 j hj2 hja hjb
  linarith

private theorem sum_range_eq_four {r a₁ a₂ a₃ a₄ : ℕ}
    (ha₁ : a₁ < r) (ha₂ : a₂ < r) (ha₃ : a₃ < r) (ha₄ : a₄ < r)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄)
    (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h34 : a₃ ≠ a₄)
    (d : ℕ → ℤ) (h0 : ∀ j ∈ Finset.range r, j ≠ a₁ → j ≠ a₂ → j ≠ a₃ → j ≠ a₄ → d j = 0) :
    ∑ j ∈ Finset.range r, d j = d a₁ + d a₂ + d a₃ + d a₄ := by
  have hm1 : a₁ ∈ Finset.range r := Finset.mem_range.mpr ha₁
  have hm2 : a₂ ∈ (Finset.range r).erase a₁ :=
    Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_range.mpr ha₂⟩
  have hm3 : a₃ ∈ ((Finset.range r).erase a₁).erase a₂ :=
    Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_range.mpr ha₃⟩⟩
  have hm4 : a₄ ∈ (((Finset.range r).erase a₁).erase a₂).erase a₃ :=
    Finset.mem_erase.mpr ⟨h34.symm, Finset.mem_erase.mpr ⟨h24.symm,
      Finset.mem_erase.mpr ⟨h14.symm, Finset.mem_range.mpr ha₄⟩⟩⟩
  rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2,
    ← Finset.add_sum_erase _ _ hm3, ← Finset.add_sum_erase _ _ hm4]
  have hrest : ∑ j ∈ ((((Finset.range r).erase a₁).erase a₂).erase a₃).erase a₄, d j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rcases Finset.mem_erase.mp hj with ⟨hj4, h1⟩
    rcases Finset.mem_erase.mp h1 with ⟨hj3, h2⟩
    rcases Finset.mem_erase.mp h2 with ⟨hj2, h3⟩
    rcases Finset.mem_erase.mp h3 with ⟨hj1, hjr⟩
    exact h0 j hjr hj1 hj2 hj3 hj4
  linarith

private theorem sidelobeOneBased_flipPair_sub {l q r : ℕ} (hq : q < l)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * l - 1) (L : Fin (2 * l + 1) → ℤ) :
    sidelobeOneBased (flipPair l q L) r - sidelobeOneBased L r =
      if hrq : q < r then
        if hr : r < 2 * l + 1 - q then
          if q ≠ r - q - 1 then
            -2 * (L ⟨q, by omega⟩ * L ⟨2 * l + 1 + q - r, by omega⟩ +
              L ⟨r - q - 1, by omega⟩ * L ⟨2 * l - q, by omega⟩)
          else 0
        else
          if q ≠ r - q - 1 then
            -2 * (L ⟨q, by omega⟩ * L ⟨2 * l + 1 + q - r, by omega⟩ +
              L ⟨q + r - (2 * l + 1), by omega⟩ * L ⟨q, by omega⟩ +
              L ⟨2 * l - q, by omega⟩ * L ⟨4 * l + 1 - q - r, by omega⟩ +
              L ⟨r - q - 1, by omega⟩ * L ⟨2 * l - q, by omega⟩)
          else
            -2 * (L ⟨q + r - (2 * l + 1), by omega⟩ * L ⟨q, by omega⟩ +
              L ⟨2 * l - q, by omega⟩ * L ⟨4 * l + 1 - q - r, by omega⟩)
      else 0 := by
  rw [sidelobeOneBased_eq_sum_range (flipPair l q L) hr1 (by omega),
    sidelobeOneBased_eq_sum_range L hr1 (by omega), ← Finset.sum_sub_distrib]
  let d (j : ℕ) : ℤ :=
    (if h : 2 * l + 1 + j - r < 2 * l + 1 then
      flipPair l q L ⟨j, by omega⟩ * flipPair l q L ⟨2 * l + 1 + j - r, h⟩ else 0) -
    (if h : 2 * l + 1 + j - r < 2 * l + 1 then
      L ⟨j, by omega⟩ * L ⟨2 * l + 1 + j - r, h⟩ else 0)
  change ∑ j ∈ Finset.range r, d j = _
  have hd_zero : ∀ j, (hj : j < r) →
      ((j = q ∨ j = 2 * l - q) ↔ (2 * l + 1 + j - r = q ∨ 2 * l + 1 + j - r = 2 * l - q)) →
      d j = 0 := by
    intro j hj hiff
    have hb : 2 * l + 1 + j - r < 2 * l + 1 := by omega
    simp only [d, dite_eq_left_of_eq_true (eq_true hb), flipPair_apply]
    by_cases h1 : j = q ∨ j = 2 * l - q <;>
      by_cases h2 : 2 * l + 1 + j - r = q ∨ 2 * l + 1 + j - r = 2 * l - q
    · simp only [h1, h2, ↓reduceIte]
      ring
    · exact False.elim (h2 (hiff.mp h1))
    · exact False.elim (h1 (hiff.mpr h2))
    · simp only [h1, h2, ↓reduceIte]
      ring
  have hd_neg : ∀ j, (hj : j < r) →
      ¬((j = q ∨ j = 2 * l - q) ↔ (2 * l + 1 + j - r = q ∨ 2 * l + 1 + j - r = 2 * l - q)) →
      d j = -2 * (L ⟨j, by omega⟩ * L ⟨2 * l + 1 + j - r, by omega⟩) := by
    intro j hj hiff
    have hb : 2 * l + 1 + j - r < 2 * l + 1 := by omega
    simp only [d, dite_eq_left_of_eq_true (eq_true hb), flipPair_apply]
    by_cases h1 : j = q ∨ j = 2 * l - q <;>
      by_cases h2 : 2 * l + 1 + j - r = q ∨ 2 * l + 1 + j - r = 2 * l - q
    · exact False.elim (hiff ⟨fun _ ↦ h2, fun _ ↦ h1⟩)
    · simp only [h1, h2, ↓reduceIte]
      ring
    · simp only [h1, h2, ↓reduceIte]
      ring
    · exact False.elim (hiff ⟨fun h ↦ False.elim (h1 h), fun h ↦ False.elim (h2 h)⟩)
  by_cases hrq : q < r
  · rw [dite_eq_left_of_eq_true (eq_true hrq)]
    by_cases hlt : r < 2 * l + 1 - q
    · rw [dite_eq_left_of_eq_true (eq_true hlt)]
      split_ifs with hne
      · rw [sum_range_eq_two (a := q) (b := r - q - 1) (by omega) (by omega) hne d]
        · rw [hd_neg q (by omega) (by intro h; have := h.mp (Or.inl rfl); omega),
            hd_neg (r - q - 1) (by omega)
              (by intro h; have := h.mpr (Or.inr (by omega)); omega)]
          have hidx : (⟨2 * l + 1 + (r - q - 1) - r, by omega⟩ : Fin (2 * l + 1)) =
              ⟨2 * l - q, by omega⟩ := by ext; dsimp; omega
          rw [hidx]
          ring
        · intro j hj hja hjb
          have hj' : j < r := Finset.mem_range.mp hj
          exact hd_zero j hj' (by constructor <;> intro h <;> omega)
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj' : j < r := Finset.mem_range.mp hj
        exact hd_zero j hj' (by constructor <;> intro h <;> omega)
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]
      split_ifs with hne
      · rw [sum_range_eq_four (a₁ := q) (a₂ := q + r - (2 * l + 1))
          (a₃ := 2 * l - q) (a₄ := r - q - 1)
          (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) hne (by omega) (by omega) (by omega) d]
        · rw [hd_neg q (by omega) (by intro h; have := h.mp (Or.inl rfl); omega),
            hd_neg (q + r - (2 * l + 1)) (by omega)
              (by intro h; have := h.mpr (Or.inl (by omega)); omega),
            hd_neg (2 * l - q) (by omega) (by intro h; have := h.mp (Or.inr rfl); omega),
            hd_neg (r - q - 1) (by omega)
              (by intro h; have := h.mpr (Or.inr (by omega)); omega)]
          have hi2 : (⟨2 * l + 1 + (q + r - (2 * l + 1)) - r, by omega⟩ : Fin (2 * l + 1)) =
              ⟨q, by omega⟩ := by ext; dsimp; omega
          have hi3 : (⟨2 * l + 1 + (2 * l - q) - r, by omega⟩ : Fin (2 * l + 1)) =
              ⟨4 * l + 1 - q - r, by omega⟩ := by ext; dsimp; omega
          have hi4 : (⟨2 * l + 1 + (r - q - 1) - r, by omega⟩ : Fin (2 * l + 1)) =
              ⟨2 * l - q, by omega⟩ := by ext; dsimp; omega
          rw [hi2, hi3, hi4]
          ring
        · intro j hj h1 h2 h3 h4
          have hj' : j < r := Finset.mem_range.mp hj
          exact hd_zero j hj' (by constructor <;> intro h <;> omega)
      · rw [sum_range_eq_two (a := q + r - (2 * l + 1)) (b := 2 * l - q)
          (by omega) (by omega) (by omega) d]
        · rw [hd_neg (q + r - (2 * l + 1)) (by omega)
              (by intro h; have := h.mpr (Or.inl (by omega)); omega),
            hd_neg (2 * l - q) (by omega) (by intro h; have := h.mp (Or.inr rfl); omega)]
          have hi2 : (⟨2 * l + 1 + (q + r - (2 * l + 1)) - r, by omega⟩ : Fin (2 * l + 1)) =
              ⟨q, by omega⟩ := by ext; dsimp; omega
          have hi3 : (⟨2 * l + 1 + (2 * l - q) - r, by omega⟩ : Fin (2 * l + 1)) =
              ⟨4 * l + 1 - q - r, by omega⟩ := by ext; dsimp; omega
          rw [hi2, hi3]
          ring
        · intro j hj h2 h3
          have hj' : j < r := Finset.mem_range.mp hj
          exact hd_zero j hj' (by constructor <;> intro h <;> omega)
  · rw [dite_eq_right_of_eq_false (eq_false hrq)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' : j < r := Finset.mem_range.mp hj
    exact hd_zero j hj' (by constructor <;> intro h <;> omega)

private theorem energy_eq_sum_odd_sidelobeOneBased {l : ℕ} {b : Fin (2 * l + 1) → ℤ}
    (hs : IsSkewSymmetric l b) :
    energy b = ∑ r ∈ (Finset.Icc 1 (2 * l - 1)).filter Odd, sidelobeOneBased b r ^ 2 := by
  rw [energy_eq_sum_sidelobeOneBased b]
  have hsub : (2 * l + 1) - 1 = 2 * l := by omega
  rw [hsub, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * l)) Odd]
  have heven :
      ∑ r ∈ (Finset.Icc 1 (2 * l)).filter (fun r ↦ ¬Odd r), sidelobeOneBased b r ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have he : Even r := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hr).2
    rw [hs.sidelobeOneBased_eq_zero_of_even he]
    ring
  rw [heven, add_zero]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext r
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hr1, hr2⟩, hodd⟩
    obtain ⟨k, rfl⟩ := hodd
    exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
  · rintro ⟨⟨hr1, hr2⟩, hodd⟩
    exact ⟨⟨by omega, by omega⟩, hodd⟩

/-- Theorem 2 (`theorem:meritFactor`): for a skew-symmetric binary sequence `L` of length
`2 * l + 1` and `q < l`, the sidelobe energy of the symmetric bit-pair flip `flipPair l q L`
equals `energy L + flipEnergyDerivative l q L`. -/
theorem energy_flipPair_eq_add_flipEnergyDerivative {l q : ℕ} {L : Fin (2 * l + 1) → ℤ}
    (hb : IsBinarySeq L) (hs : IsSkewSymmetric l L) (hq : q < l) :
    energy (flipPair l q L) = energy L + flipEnergyDerivative l q L := by
  have hsub : energy (flipPair l q L) - energy L = flipEnergyDerivative l q L := by
    rw [energy_eq_sum_odd_sidelobeOneBased (hs.flipPair hq), energy_eq_sum_odd_sidelobeOneBased hs,
      flipEnergyDerivative_of_lt hq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hmem := Finset.mem_filter.mp hr
    have hr' := Finset.mem_Icc.mp hmem.1
    have hodd : Odd r := hmem.2
    have hdiff := sidelobeOneBased_flipPair_sub hq hr'.1 hr'.2 L
    have hsq : sidelobeOneBased (flipPair l q L) r ^ 2 - sidelobeOneBased L r ^ 2 =
        2 * sidelobeOneBased L r * (sidelobeOneBased (flipPair l q L) r - sidelobeOneBased L r) +
          (sidelobeOneBased (flipPair l q L) r - sidelobeOneBased L r) ^ 2 := by ring
    rw [hsq, hdiff]
    dsimp only [flipEnergyDerivativeTerm]
    have hsqσ : ((-1 : ℤ) ^ (l - q)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm (l - q) 2, pow_mul, neg_one_sq, one_pow]
    set σ : ℤ := (-1 : ℤ) ^ (l - q)
    have hσ2 : σ * σ = 1 := by linarith [sq σ, hsqσ]
    have hLq2 : L ⟨q, by omega⟩ * L ⟨q, by omega⟩ = 1 := hb.mul_self ⟨q, by omega⟩
    have hLnq : L ⟨2 * l - q, by omega⟩ = σ * L ⟨q, by omega⟩ := by
      have href := hs.reflected (2 * l - q) (by omega)
      have hidx : (⟨2 * l - (2 * l - q), by omega⟩ : Fin (2 * l + 1)) = ⟨q, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx, neg_one_pow_eq_of_mod_two (by omega : (l + (2 * l - q)) % 2 = (l - q) % 2)] at href
      exact href
    by_cases hrq : q < r
    · rw [dite_eq_left_of_eq_true (eq_true hrq), dite_eq_left_of_eq_true (eq_true hrq)]
      have hb1 : r - q - 1 < 2 * l + 1 := by omega
      rw [dite_eq_left_of_eq_true (eq_true hb1)]
      set ε₁ : ℤ := L ⟨r - q - 1, hb1⟩
      have hε₁2 : ε₁ * ε₁ = 1 := hb.mul_self ⟨r - q - 1, hb1⟩
      have hL1 : L ⟨2 * l + 1 + q - r, by omega⟩ = σ * ε₁ := by
        have href := hs.reflected (2 * l + 1 + q - r) (by omega)
        have hidx : (⟨2 * l - (2 * l + 1 + q - r), by omega⟩ : Fin (2 * l + 1)) =
            ⟨r - q - 1, hb1⟩ := by ext; dsimp; omega
        obtain ⟨k, hk⟩ := hodd
        rw [hidx,
          neg_one_pow_eq_of_mod_two (by omega : (l + (2 * l + 1 + q - r)) % 2 = (l - q) % 2)]
          at href
        exact href
      by_cases hlt : r < 2 * l + 1 - q
      · rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hlt)]
        split_ifs with hne
        · rw [hL1, hLnq]
          set x : ℤ := L ⟨q, by omega⟩
          have hx2 : x * x = 1 := hLq2
          calc
            2 * sidelobeOneBased L r * (-2 * (x * (σ * ε₁) + ε₁ * (σ * x))) +
                (-2 * (x * (σ * ε₁) + ε₁ * (σ * x))) ^ 2 =
              -8 * sidelobeOneBased L r * x * σ * ε₁ +
                16 * (σ * σ) * (x * x) * (ε₁ * ε₁) := by ring
            _ = 16 + -8 * sidelobeOneBased L r * x * σ * ε₁ := by
              rw [hσ2, hx2, hε₁2]
              ring
        · ring
      · rw [dite_eq_right_of_eq_false (eq_false hlt), dite_eq_right_of_eq_false (eq_false hlt)]
        have hb2 : q + r - (2 * l + 1) < 2 * l + 1 := by omega
        rw [dite_eq_left_of_eq_true (eq_true hb2)]
        set ε₂ : ℤ := L ⟨q + r - (2 * l + 1), hb2⟩
        have hε₂2 : ε₂ * ε₂ = 1 := hb.mul_self ⟨q + r - (2 * l + 1), hb2⟩
        have hL2 : L ⟨4 * l + 1 - q - r, by omega⟩ = σ * ε₂ := by
          have href := hs.reflected (4 * l + 1 - q - r) (by omega)
          have hidx : (⟨2 * l - (4 * l + 1 - q - r), by omega⟩ : Fin (2 * l + 1)) =
              ⟨q + r - (2 * l + 1), hb2⟩ := by ext; dsimp; omega
          obtain ⟨k, hk⟩ := hodd
          rw [hidx,
            neg_one_pow_eq_of_mod_two (by omega : (l + (4 * l + 1 - q - r)) % 2 = (l - q) % 2)]
            at href
          exact href
        split_ifs with hne
        · rw [hL1, hL2, hLnq]
          set x : ℤ := L ⟨q, by omega⟩
          have hx2 : x * x = 1 := hLq2
          have hstep1 :
              x * (σ * ε₁) + ε₂ * x + σ * x * (σ * ε₂) + ε₁ * (σ * x) =
                2 * x * (ε₂ + ε₁ * σ) + x * ε₂ * (σ * σ - 1) := by ring
          rw [hstep1, hσ2]
          calc
            2 * sidelobeOneBased L r * (-2 * (2 * x * (ε₂ + ε₁ * σ) + x * ε₂ * (1 - 1))) +
                (-2 * (2 * x * (ε₂ + ε₁ * σ) + x * ε₂ * (1 - 1))) ^ 2 =
              -8 * sidelobeOneBased L r * x * (ε₂ + ε₁ * σ) +
                16 * (x * x) * (ε₂ * ε₂ + 2 * ε₂ * ε₁ * σ + (ε₁ * ε₁) * (σ * σ)) := by ring
            _ = 32 + -8 * sidelobeOneBased L r * x * (ε₂ + ε₁ * σ) + 32 * ε₂ * ε₁ * σ := by
              rw [hx2, hε₂2, hε₁2, hσ2]
              ring
        · rw [hL2, hLnq]
          set x : ℤ := L ⟨q, by omega⟩
          have hx2 : x * x = 1 := hLq2
          have hstep2 :
              ε₂ * x + σ * x * (σ * ε₂) = 2 * x * ε₂ + x * ε₂ * (σ * σ - 1) := by ring
          rw [hstep2, hσ2]
          calc
            2 * sidelobeOneBased L r * (-2 * (2 * x * ε₂ + x * ε₂ * (1 - 1))) +
                (-2 * (2 * x * ε₂ + x * ε₂ * (1 - 1))) ^ 2 =
              -8 * sidelobeOneBased L r * x * ε₂ + 16 * (x * x) * (ε₂ * ε₂) := by ring
            _ = 16 + -8 * sidelobeOneBased L r * x * ε₂ := by
              rw [hx2, hε₂2]
              ring
    · rw [dite_eq_right_of_eq_false (eq_false hrq), dite_eq_right_of_eq_false (eq_false hrq)]
      ring
  omega

/-- Correctness of Algorithm 2 (`Derivative(q, L, S)`): `flipEnergyDerivative l q L` equals
`energy (flipPair l q L) - energy L` for every skew-symmetric binary sequence `L` of length
`2 * l + 1` and bit index `q < l`. -/
theorem flipEnergyDerivative_eq_energy_sub {l q : ℕ} {L : Fin (2 * l + 1) → ℤ}
    (hb : IsBinarySeq L) (hs : IsSkewSymmetric l L) (hq : q < l) :
    flipEnergyDerivative l q L = energy (flipPair l q L) - energy L := by
  have h := energy_flipPair_eq_add_flipEnergyDerivative hb hs hq
  omega

/-- Monotonicity of sidelobe energy and merit factor: when `flipEnergyDerivative l q L < 0`
for a skew-symmetric binary sequence `L` of length `2 * l + 1` and `q < l`, flipping
`(q, 2 * l - q)` strictly decreases sidelobe energy and strictly increases the merit factor. -/
theorem meritFactor_lt_of_flipEnergyDerivative_neg {l q : ℕ} {L : Fin (2 * l + 1) → ℤ}
    (hb : IsBinarySeq L) (hs : IsSkewSymmetric l L) (hq : q < l)
    (hneg : flipEnergyDerivative l q L < 0) :
    energy (flipPair l q L) < energy L ∧ meritFactor L < meritFactor (flipPair l q L) := by
  have heq := energy_flipPair_eq_add_flipEnergyDerivative hb hs hq
  have helt : energy (flipPair l q L) < energy L := by omega
  refine ⟨helt, ?_⟩
  rw [meritFactor_def, meritFactor_def]
  have hn2 : 2 ≤ 2 * l + 1 := by omega
  have hepos : (1 : ℝ) ≤ (energy (flipPair l q L) : ℝ) := by
    exact_mod_cast one_le_energy_of_isBinarySeq hn2 (hb.flipPair q)
  have hden : 2 * (energy (flipPair l q L) : ℝ) < 2 * (energy L : ℝ) := by
    have : (energy (flipPair l q L) : ℝ) < (energy L : ℝ) := by exact_mod_cast helt
    linarith
  have hnum : (0 : ℝ) < ((2 * l + 1 : ℕ) : ℝ) ^ 2 := by positivity
  exact div_lt_div_of_pos_left hnum (by positivity) hden

/-- The length-13 Barker sequence `[1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1]`. -/
def barkerThirteen : Fin 13 → ℤ :=
  ![1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1]

/-- `barkerThirteen` takes values in `{-1, 1}`. -/
theorem isBinarySeq_barkerThirteen : IsBinarySeq barkerThirteen := by
  intro i
  fin_cases i <;> decide

/-- `barkerThirteen` is skew-symmetric for `l = 6` (`n = 13`). -/
theorem isSkewSymmetric_barkerThirteen : IsSkewSymmetric 6 barkerThirteen := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +revert

/-- Sidelobe energy of `barkerThirteen` equals `6`. -/
theorem energy_barkerThirteen : energy barkerThirteen = 6 := by
  decide

/-- Merit factor of `barkerThirteen` equals `169 / 12`. -/
theorem meritFactor_barkerThirteen : meritFactor barkerThirteen = 169 / 12 := by
  rw [meritFactor_def, energy_barkerThirteen]
  norm_num

/-- Sample length-7 skew-symmetric binary sequence `[1, 1, 1, 1, -1, 1, -1]`. -/
def skewSymSevenSample : Fin 7 → ℤ :=
  ![1, 1, 1, 1, -1, 1, -1]

/-- `skewSymSevenSample` takes values in `{-1, 1}`. -/
theorem isBinarySeq_skewSymSevenSample : IsBinarySeq skewSymSevenSample := by
  intro i
  fin_cases i <;> decide

/-- `skewSymSevenSample` is skew-symmetric for `l = 3` (`n = 7`). -/
theorem isSkewSymmetric_skewSymSevenSample : IsSkewSymmetric 3 skewSymSevenSample := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    decide +revert

/-- Flipping index pair `(0, 6)` of `skewSymSevenSample` preserves sidelobe energy (`Δ = 0`). -/
theorem flipEnergyDerivative_skewSymSevenSample_zero :
    flipEnergyDerivative 3 0 skewSymSevenSample = 0 := by
  decide

/-- Flipping index pair `(1, 5)` of `skewSymSevenSample` decreases sidelobe energy by `8`. -/
theorem flipEnergyDerivative_skewSymSevenSample_one :
    flipEnergyDerivative 3 1 skewSymSevenSample = -8 := by
  decide

/-- Flipping index pair `(1, 5)` of `skewSymSevenSample` strictly increases its merit factor. -/
theorem meritFactor_skewSymSevenSample_lt_flipPair_one :
    meritFactor skewSymSevenSample < meritFactor (flipPair 3 1 skewSymSevenSample) :=
  (meritFactor_lt_of_flipEnergyDerivative_neg
    isBinarySeq_skewSymSevenSample isSkewSymmetric_skewSymSevenSample (by omega)
    (by rw [flipEnergyDerivative_skewSymSevenSample_one]; omega)).2

end

end Papers.arxiv_2106_03377
