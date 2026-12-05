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

public import Papers.arxiv_2106_03377.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Bit-Pair Flip Sidelobe Transformation and Linear-Time Update

Formalization of Theorem 1 (Properties I–VI), the 6-case sidelobe partition, and Algorithm 1
(`Flip`) with its correctness proof for skew-symmetric binary sequences of length `n = 2 * l + 1`.

## Main declarations

- `Papers.arxiv_2106_03377.inMemoryFlipSidelobe`: Algorithm 1 (`Flip`) computing updated 1-based
  sidelobes `S^q_r` in `O(1)` time per sidelobe (`O(n)` overall).
- `Papers.arxiv_2106_03377.sidelobe_flipPair_sub_of_even`: Property I (`S^q_e - S_e = 0` for even
  `e`).
- `Papers.arxiv_2106_03377.sidelobe_flipPair_sub_of_odd_le`: Property II (`S^q_r - S_r = 0` for
  odd `1 ≤ r ≤ q`).
- `Papers.arxiv_2106_03377.sidelobe_flipPair_sub_of_odd_mid_ne`: Property III (`S^q_r - S_r` for
  odd `q < r < 2 * l + 1 - q` with `q ≠ r - q - 1`).
- `Papers.arxiv_2106_03377.sidelobe_flipPair_sub_of_odd_mid_eq`: Property IV (`S^q_r - S_r = 0`
  for odd `q < r < 2 * l + 1 - q` with `q = r - q - 1`).
- `Papers.arxiv_2106_03377.sidelobe_flipPair_sub_of_odd_high_ne`: Property V (`S^q_r - S_r` for
  odd `2 * l + 1 - q ≤ r ≤ 2 * l` with `q ≠ r - q - 1`).
- `Papers.arxiv_2106_03377.sidelobe_flipPair_sub_of_odd_high_eq`: Property VI (`S^q_r - S_r` for
  odd `2 * l + 1 - q ≤ r ≤ 2 * l` with `q = r - q - 1`).
- `Papers.arxiv_2106_03377.sidelobe_case_partition`: completeness and mutual disjointness of the
  six sidelobe cases for `1 ≤ r ≤ 2 * l` and `q < l`.
- `Papers.arxiv_2106_03377.inMemoryFlipSidelobe_eq_sidelobeOneBased_flipPair`: correctness of
  Algorithm 1 (`inMemoryFlipSidelobe l q L r = sidelobeOneBased (flipPair l q L) r`).

## Source correspondence

- `bare_jrnl.tex:147-312` (`theorem:transformation`): Properties I–VI.
- `bare_jrnl.tex:314-335`: completeness and mutual disjointness of the six cases `δ_1, ..., δ_6`.
- `bare_jrnl.tex:345-373` (`algor:InMemoryFlip`): Algorithm 1 (`Flip`) and its equivalence to
  computing the sidelobe array `S^q` of `L^q`.
-/

namespace Papers.arxiv_2106_03377

public section

/-- One-based sidelobe entry `S^q_r` computed by Algorithm 1 (`Flip`) from `L` and `S_r` without
forming `L^q` explicitly or storing an `O(n^2)` tau table. -/
@[expose] def inMemoryFlipSidelobe (l q : ℕ) (L : Fin (2 * l + 1) → ℤ) (r : ℕ) : ℤ :=
  if _ : Odd r ∧ r ≤ 2 * l ∧ q < r ∧ q < l then
    let eps1 := L ⟨q, by omega⟩
    let eps2 := L ⟨(2 * l + 1) + q - r, by omega⟩
    let eps3 := L ⟨r - q - 1, by omega⟩
    let eps4 := L ⟨2 * l - q, by omega⟩
    if _ : r < 2 * l + 1 - q then
      if q ≠ r - q - 1 then
        sidelobeOneBased L r - 2 * (eps1 * eps2 + eps3 * eps4)
      else
        sidelobeOneBased L r
    else
      let eps5 := L ⟨2 * (2 * l + 1) - q - r - 1, by omega⟩
      let eps6 := L ⟨q + r - (2 * l + 1), by omega⟩
      if q ≠ r - q - 1 then
        sidelobeOneBased L r - 2 * (eps1 * eps2 + eps3 * eps4 + eps4 * eps5 + eps6 * eps1)
      else
        sidelobeOneBased L r - 2 * (eps4 * eps5 + eps6 * eps1)
  else
    sidelobeOneBased L r

/-- Definitional unfolding lemma for `inMemoryFlipSidelobe`. -/
theorem inMemoryFlipSidelobe_def (l q : ℕ) (L : Fin (2 * l + 1) → ℤ) (r : ℕ) :
    inMemoryFlipSidelobe l q L r =
      if _ : Odd r ∧ r ≤ 2 * l ∧ q < r ∧ q < l then
        let eps1 := L ⟨q, by omega⟩
        let eps2 := L ⟨(2 * l + 1) + q - r, by omega⟩
        let eps3 := L ⟨r - q - 1, by omega⟩
        let eps4 := L ⟨2 * l - q, by omega⟩
        if _ : r < 2 * l + 1 - q then
          if q ≠ r - q - 1 then
            sidelobeOneBased L r - 2 * (eps1 * eps2 + eps3 * eps4)
          else
            sidelobeOneBased L r
        else
          let eps5 := L ⟨2 * (2 * l + 1) - q - r - 1, by omega⟩
          let eps6 := L ⟨q + r - (2 * l + 1), by omega⟩
          if q ≠ r - q - 1 then
            sidelobeOneBased L r - 2 * (eps1 * eps2 + eps3 * eps4 + eps4 * eps5 + eps6 * eps1)
          else
            sidelobeOneBased L r - 2 * (eps4 * eps5 + eps6 * eps1)
      else
        sidelobeOneBased L r := rfl

private def flipTermDiff (l q r : ℕ) (L : Fin (2 * l + 1) → ℤ) (j : ℕ) : ℤ :=
  if h : j < 2 * l + 1 ∧ (2 * l + 1) + j - r < 2 * l + 1 then
    flipPair l q L ⟨j, h.1⟩ * flipPair l q L ⟨(2 * l + 1) + j - r, h.2⟩ -
      L ⟨j, h.1⟩ * L ⟨(2 * l + 1) + j - r, h.2⟩
  else 0

private theorem sidelobeOneBased_flipPair_sub_eq_sum {l q r : ℕ} (L : Fin (2 * l + 1) → ℤ)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * l) :
    sidelobeOneBased (flipPair l q L) r - sidelobeOneBased L r =
      ∑ j ∈ Finset.range r, flipTermDiff l q r L j := by
  rw [sidelobeOneBased_eq_sum_range (flipPair l q L) hr1 (by omega),
    sidelobeOneBased_eq_sum_range L hr1 (by omega), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : j < r := Finset.mem_range.mp hj
  have h1 : j < 2 * l + 1 := by omega
  have h2 : (2 * l + 1) + j - r < 2 * l + 1 := by omega
  simp only [flipTermDiff, h1, h2, and_self, ↓reduceDIte]

private theorem flipTermDiff_eq_zero_of_iff (l q r j : ℕ) (L : Fin (2 * l + 1) → ℤ)
    (h1 : j < 2 * l + 1) (h2 : (2 * l + 1) + j - r < 2 * l + 1)
    (hiff : (j = q ∨ j = 2 * l - q) ↔
      ((2 * l + 1) + j - r = q ∨ (2 * l + 1) + j - r = 2 * l - q)) :
    flipTermDiff l q r L j = 0 := by
  simp only [flipTermDiff, h1, h2, and_self, ↓reduceDIte, flipPair_apply]
  by_cases hp : j = q ∨ j = 2 * l - q
  · have hp2 : (2 * l + 1) + j - r = q ∨ (2 * l + 1) + j - r = 2 * l - q := hiff.mp hp
    simp only [hp, hp2, ↓reduceIte]
    ring
  · have hp2 : ¬((2 * l + 1) + j - r = q ∨ (2 * l + 1) + j - r = 2 * l - q) :=
      fun h ↦ hp (hiff.mpr h)
    simp only [hp, hp2, ↓reduceIte]
    ring

private theorem flipTermDiff_eq_neg_two_of_left (l q r j : ℕ) (L : Fin (2 * l + 1) → ℤ)
    (h1 : j < 2 * l + 1) (h2 : (2 * l + 1) + j - r < 2 * l + 1)
    (hp1 : j = q ∨ j = 2 * l - q)
    (hp2 : ¬((2 * l + 1) + j - r = q ∨ (2 * l + 1) + j - r = 2 * l - q)) :
    flipTermDiff l q r L j = -2 * (L ⟨j, h1⟩ * L ⟨(2 * l + 1) + j - r, h2⟩) := by
  simp only [flipTermDiff, h1, h2, and_self, ↓reduceDIte, flipPair_apply, hp1, hp2, ↓reduceIte]
  ring

private theorem flipTermDiff_eq_neg_two_of_right (l q r j : ℕ) (L : Fin (2 * l + 1) → ℤ)
    (h1 : j < 2 * l + 1) (h2 : (2 * l + 1) + j - r < 2 * l + 1)
    (hp1 : ¬(j = q ∨ j = 2 * l - q))
    (hp2 : (2 * l + 1) + j - r = q ∨ (2 * l + 1) + j - r = 2 * l - q) :
    flipTermDiff l q r L j = -2 * (L ⟨j, h1⟩ * L ⟨(2 * l + 1) + j - r, h2⟩) := by
  simp only [flipTermDiff, h1, h2, and_self, ↓reduceDIte, flipPair_apply, hp1, hp2, ↓reduceIte]
  ring

/-- Property I of Theorem 1: for any even 1-based sidelobe index `e`, `S^q_e - S_e = 0`. -/
theorem sidelobe_flipPair_sub_of_even {l q e : ℕ} {L : Fin (2 * l + 1) → ℤ}
    (hL : IsSkewSymmetric l L) (hq : q < l) (he : Even e) :
    sidelobeOneBased (flipPair l q L) e - sidelobeOneBased L e = 0 := by
  rw [(hL.flipPair hq).sidelobeOneBased_eq_zero_of_even he,
    hL.sidelobeOneBased_eq_zero_of_even he, sub_self]

/-- Property II of Theorem 1: for any odd 1-based sidelobe index `1 ≤ r ≤ q`, `S^q_r - S_r = 0`. -/
theorem sidelobe_flipPair_sub_of_odd_le {l q r : ℕ} {L : Fin (2 * l + 1) → ℤ} :
    IsSkewSymmetric l L → q < l → Odd r → 1 ≤ r → r ≤ 2 * l → r ≤ q →
      sidelobeOneBased (flipPair l q L) r - sidelobeOneBased L r = 0 := by
  intro _ hq _ hr1 hr2 hrq
  rw [sidelobeOneBased_flipPair_sub_eq_sum L hr1 hr2]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjr : j < r := Finset.mem_range.mp hj
  exact flipTermDiff_eq_zero_of_iff l q r j L (by omega) (by omega)
    ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Property III of Theorem 1: for odd `q < r < n - q` with `q ≠ r - q - 1`,
`S^q_r - S_r = -2 * (L[q] * L[n + q - r] + L[r - q - 1] * L[n - q - 1])`. -/
theorem sidelobe_flipPair_sub_of_odd_mid_ne {l q r : ℕ} {L : Fin (2 * l + 1) → ℤ}
    (_ : IsSkewSymmetric l L) (hq : q < l) (_ : Odd r) (hqr : q < r) (hrmid : r < 2 * l + 1 - q)
    (hqne : q ≠ r - q - 1) :
    sidelobeOneBased (flipPair l q L) r - sidelobeOneBased L r =
      -2 * (L ⟨q, by omega⟩ * L ⟨(2 * l + 1) + q - r, by omega⟩ +
        L ⟨r - q - 1, by omega⟩ * L ⟨2 * l - q, by omega⟩) := by
  have hr1 : 1 ≤ r := by omega
  have hr2 : r ≤ 2 * l := by omega
  rw [sidelobeOneBased_flipPair_sub_eq_sum L hr1 hr2]
  have hmem1 : q ∈ Finset.range r := Finset.mem_range.mpr hqr
  have hmem2 : r - q - 1 ∈ (Finset.range r).erase q :=
    Finset.mem_erase.mpr ⟨hqne.symm, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
  have hrest : ∑ j ∈ ((Finset.range r).erase q).erase (r - q - 1), flipTermDiff l q r L j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : j ≠ r - q - 1 := (Finset.mem_erase.mp hj).1
    have hj2 : j ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hjr : j < r := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2
    exact flipTermDiff_eq_zero_of_iff l q r j L (by omega) (by omega)
      ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [hrest, add_zero]
  have ht1 : flipTermDiff l q r L q =
      -2 * (L ⟨q, by omega⟩ * L ⟨(2 * l + 1) + q - r, by omega⟩) :=
    flipTermDiff_eq_neg_two_of_left l q r q L (by omega) (by omega) (Or.inl rfl) (by omega)
  have ht2 : flipTermDiff l q r L (r - q - 1) =
      -2 * (L ⟨r - q - 1, by omega⟩ * L ⟨2 * l - q, by omega⟩) := by
    rw [flipTermDiff_eq_neg_two_of_right l q r (r - q - 1) L (by omega) (by omega) (by omega)
      (Or.inr (by omega : (2 * l + 1) + (r - q - 1) - r = 2 * l - q))]
    congr 3
    ext
    dsimp
    omega
  rw [ht1, ht2]
  ring

/-- Property IV of Theorem 1: for odd `q < r < n - q` with `q = r - q - 1`, `S^q_r - S_r = 0`. -/
theorem sidelobe_flipPair_sub_of_odd_mid_eq {l q r : ℕ} {L : Fin (2 * l + 1) → ℤ} :
    IsSkewSymmetric l L → q < l → Odd r → q < r → r < 2 * l + 1 - q → q = r - q - 1 →
      sidelobeOneBased (flipPair l q L) r - sidelobeOneBased L r = 0 := by
  intro _ hq _ hqr hrmid hqeq
  rw [sidelobeOneBased_flipPair_sub_eq_sum L (by omega) (by omega)]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjr : j < r := Finset.mem_range.mp hj
  exact flipTermDiff_eq_zero_of_iff l q r j L (by omega) (by omega)
    ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Property V of Theorem 1: for odd `n - q ≤ r ≤ 2 * l` with `q ≠ r - q - 1`,
`S^q_r - S_r` equals the four-term difference formula. -/
theorem sidelobe_flipPair_sub_of_odd_high_ne {l q r : ℕ} {L : Fin (2 * l + 1) → ℤ}
    (_ : IsSkewSymmetric l L) (hq : q < l) (_ : Odd r) (hrlow : 2 * l + 1 - q ≤ r)
    (hrhigh : r ≤ 2 * l) (hqne : q ≠ r - q - 1) :
    sidelobeOneBased (flipPair l q L) r - sidelobeOneBased L r =
      -2 * L ⟨2 * l - q, by omega⟩ * L ⟨2 * (2 * l + 1) - q - r - 1, by omega⟩ -
        2 * L ⟨q + r - (2 * l + 1), by omega⟩ * L ⟨q, by omega⟩ -
        2 * L ⟨q, by omega⟩ * L ⟨(2 * l + 1) + q - r, by omega⟩ -
        2 * L ⟨r - q - 1, by omega⟩ * L ⟨2 * l - q, by omega⟩ := by
  rw [sidelobeOneBased_flipPair_sub_eq_sum L (by omega) hrhigh]
  set s0 := Finset.range r
  have hm1 : 2 * l - q ∈ s0 := Finset.mem_range.mpr (by omega)
  set s1 := s0.erase (2 * l - q)
  have hm2 : q + r - (2 * l + 1) ∈ s1 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  set s2 := s1.erase (q + r - (2 * l + 1))
  have hm3 : q ∈ s2 :=
    Finset.mem_erase.mpr ⟨by omega,
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
  set s3 := s2.erase q
  have hm4 : r - q - 1 ∈ s3 :=
    Finset.mem_erase.mpr ⟨hqne.symm, Finset.mem_erase.mpr ⟨by omega,
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩⟩
  rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2,
    ← Finset.add_sum_erase _ _ hm3, ← Finset.add_sum_erase _ _ hm4]
  have hrest : ∑ j ∈ s3.erase (r - q - 1), flipTermDiff l q r L j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj4 : j ≠ r - q - 1 := (Finset.mem_erase.mp hj).1
    have hj3 : j ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hj2 : j ≠ q + r - (2 * l + 1) :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
    have hj1 : j ≠ 2 * l - q :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
        (Finset.mem_erase.mp hj).2).2).2).1
    have hjr : j < r := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
      (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).2).2
    exact flipTermDiff_eq_zero_of_iff l q r j L (by omega) (by omega)
      ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [hrest, add_zero]
  have ht1 : flipTermDiff l q r L (2 * l - q) =
      -2 * (L ⟨2 * l - q, by omega⟩ * L ⟨2 * (2 * l + 1) - q - r - 1, by omega⟩) := by
    rw [flipTermDiff_eq_neg_two_of_left l q r (2 * l - q) L (by omega) (by omega)
      (Or.inr rfl) (by omega)]
    congr 3
    ext
    dsimp
    omega
  have ht2 : flipTermDiff l q r L (q + r - (2 * l + 1)) =
      -2 * (L ⟨q + r - (2 * l + 1), by omega⟩ * L ⟨q, by omega⟩) := by
    rw [flipTermDiff_eq_neg_two_of_right l q r (q + r - (2 * l + 1)) L (by omega) (by omega)
      (by omega) (Or.inl (by omega : (2 * l + 1) + (q + r - (2 * l + 1)) - r = q))]
    congr 3
    ext
    dsimp
    omega
  have ht3 : flipTermDiff l q r L q =
      -2 * (L ⟨q, by omega⟩ * L ⟨(2 * l + 1) + q - r, by omega⟩) :=
    flipTermDiff_eq_neg_two_of_left l q r q L (by omega) (by omega) (Or.inl rfl) (by omega)
  have ht4 : flipTermDiff l q r L (r - q - 1) =
      -2 * (L ⟨r - q - 1, by omega⟩ * L ⟨2 * l - q, by omega⟩) := by
    rw [flipTermDiff_eq_neg_two_of_right l q r (r - q - 1) L (by omega) (by omega) (by omega)
      (Or.inr (by omega : (2 * l + 1) + (r - q - 1) - r = 2 * l - q))]
    congr 3
    ext
    dsimp
    omega
  rw [ht1, ht2, ht3, ht4]
  ring

/-- Property VI of Theorem 1: for odd `n - q ≤ r ≤ 2 * l` with `q = r - q - 1`,
`S^q_r - S_r = -2 * L[n - q - 1] * L[2n - q - r - 1] - 2 * L[q + r - n] * L[q]`. -/
theorem sidelobe_flipPair_sub_of_odd_high_eq {l q r : ℕ} {L : Fin (2 * l + 1) → ℤ}
    (_ : IsSkewSymmetric l L) (hq : q < l) (_ : Odd r) (hrlow : 2 * l + 1 - q ≤ r)
    (hrhigh : r ≤ 2 * l) (hqeq : q = r - q - 1) :
    sidelobeOneBased (flipPair l q L) r - sidelobeOneBased L r =
      -2 * L ⟨2 * l - q, by omega⟩ * L ⟨2 * (2 * l + 1) - q - r - 1, by omega⟩ -
        2 * L ⟨q + r - (2 * l + 1), by omega⟩ * L ⟨q, by omega⟩ := by
  rw [sidelobeOneBased_flipPair_sub_eq_sum L (by omega) hrhigh]
  set s0 := Finset.range r
  have hm1 : 2 * l - q ∈ s0 := Finset.mem_range.mpr (by omega)
  set s1 := s0.erase (2 * l - q)
  have hm2 : q + r - (2 * l + 1) ∈ s1 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2]
  have hrest : ∑ j ∈ s1.erase (q + r - (2 * l + 1)), flipTermDiff l q r L j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj2 : j ≠ q + r - (2 * l + 1) := (Finset.mem_erase.mp hj).1
    have hj1 : j ≠ 2 * l - q := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hjr : j < r := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2
    exact flipTermDiff_eq_zero_of_iff l q r j L (by omega) (by omega)
      ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [hrest, add_zero]
  have ht1 : flipTermDiff l q r L (2 * l - q) =
      -2 * (L ⟨2 * l - q, by omega⟩ * L ⟨2 * (2 * l + 1) - q - r - 1, by omega⟩) := by
    rw [flipTermDiff_eq_neg_two_of_left l q r (2 * l - q) L (by omega) (by omega)
      (Or.inr rfl) (by omega)]
    congr 3
    ext
    dsimp
    omega
  have ht2 : flipTermDiff l q r L (q + r - (2 * l + 1)) =
      -2 * (L ⟨q + r - (2 * l + 1), by omega⟩ * L ⟨q, by omega⟩) := by
    rw [flipTermDiff_eq_neg_two_of_right l q r (q + r - (2 * l + 1)) L (by omega) (by omega)
      (by omega) (Or.inl (by omega : (2 * l + 1) + (q + r - (2 * l + 1)) - r = q))]
    congr 3
    ext
    dsimp
    omega
  rw [ht1, ht2]
  ring

/-- The six disjoint sidelobe case predicates `δ_1, ..., δ_6` corresponding to Properties I–VI. -/
@[expose] def sidelobeCase (l q r : ℕ) (k : Fin 6) : Prop :=
  match k with
  | 0 => Even r
  | 1 => Odd r ∧ r ≤ q
  | 2 => Odd r ∧ q < r ∧ r < 2 * l + 1 - q ∧ q ≠ r - q - 1
  | 3 => Odd r ∧ q < r ∧ r < 2 * l + 1 - q ∧ q = r - q - 1
  | 4 => Odd r ∧ 2 * l + 1 - q ≤ r ∧ q ≠ r - q - 1
  | 5 => Odd r ∧ 2 * l + 1 - q ≤ r ∧ q = r - q - 1

/-- Definitional unfolding lemma for `sidelobeCase`. -/
theorem sidelobeCase_def (l q r : ℕ) (k : Fin 6) :
    sidelobeCase l q r k =
      match k with
      | 0 => Even r
      | 1 => Odd r ∧ r ≤ q
      | 2 => Odd r ∧ q < r ∧ r < 2 * l + 1 - q ∧ q ≠ r - q - 1
      | 3 => Odd r ∧ q < r ∧ r < 2 * l + 1 - q ∧ q = r - q - 1
      | 4 => Odd r ∧ 2 * l + 1 - q ≤ r ∧ q ≠ r - q - 1
      | 5 => Odd r ∧ 2 * l + 1 - q ≤ r ∧ q = r - q - 1 := rfl

/-- Completeness and mutual disjointness of the six sidelobe cases `δ_1, ..., δ_6` for
`1 ≤ r ≤ 2 * l` and `q < l`. -/
theorem sidelobe_case_partition {l q r : ℕ} :
    q < l → 1 ≤ r → r ≤ 2 * l → ∃! k : Fin 6, sidelobeCase l q r k := by
  intro _ _ _
  rcases Nat.even_or_odd r with he | ho
  · refine ⟨0, he, fun k hk ↦ ?_⟩
    fin_cases k <;> simp only [sidelobeCase_def] at hk
    all_goals first | rfl | exact absurd he (Nat.not_even_iff_odd.mpr hk.1)
  · by_cases hrq : r ≤ q
    · refine ⟨1, ⟨ho, hrq⟩, fun k hk ↦ ?_⟩
      fin_cases k <;> simp only [sidelobeCase_def] at hk
      all_goals first | rfl | exact absurd hk (Nat.not_even_iff_odd.mpr ho) | omega
    · by_cases hrmid : r < 2 * l + 1 - q
      · by_cases hqeq : q = r - q - 1
        · refine ⟨3, ⟨ho, by omega, hrmid, hqeq⟩, fun k hk ↦ ?_⟩
          fin_cases k <;> simp only [sidelobeCase_def] at hk
          all_goals first | rfl | exact absurd hk (Nat.not_even_iff_odd.mpr ho) | omega
        · refine ⟨2, ⟨ho, by omega, hrmid, hqeq⟩, fun k hk ↦ ?_⟩
          fin_cases k <;> simp only [sidelobeCase_def] at hk
          all_goals first | rfl | exact absurd hk (Nat.not_even_iff_odd.mpr ho) | omega
      · by_cases hqeq : q = r - q - 1
        · refine ⟨5, ⟨ho, by omega, hqeq⟩, fun k hk ↦ ?_⟩
          fin_cases k <;> simp only [sidelobeCase_def] at hk
          all_goals first | rfl | exact absurd hk (Nat.not_even_iff_odd.mpr ho) | omega
        · refine ⟨4, ⟨ho, by omega, hqeq⟩, fun k hk ↦ ?_⟩
          fin_cases k <;> simp only [sidelobeCase_def] at hk
          all_goals first | rfl | exact absurd hk (Nat.not_even_iff_odd.mpr ho) | omega

/-- Correctness of Algorithm 1 (`Flip`): for every skew-symmetric sequence `L` of length
`2 * l + 1`, pivot `q < l`, and index `r ≤ 2 * l`, `inMemoryFlipSidelobe l q L r` equals
`sidelobeOneBased (flipPair l q L) r`. -/
theorem inMemoryFlipSidelobe_eq_sidelobeOneBased_flipPair {l q r : ℕ} {L : Fin (2 * l + 1) → ℤ}
    (hL : IsSkewSymmetric l L) (hq : q < l) (hr : r ≤ 2 * l) :
    inMemoryFlipSidelobe l q L r = sidelobeOneBased (flipPair l q L) r := by
  rw [inMemoryFlipSidelobe_def]
  split_ifs with hcond hrmid hqne1 hqne2
  · have hdiff := sidelobe_flipPair_sub_of_odd_mid_ne hL hq hcond.1 hcond.2.2.1 hrmid hqne1
    dsimp only
    linarith
  · have hqeq : q = r - q - 1 := Classical.not_not.mp hqne1
    have hdiff := sidelobe_flipPair_sub_of_odd_mid_eq hL hq hcond.1 hcond.2.2.1 hrmid hqeq
    linarith
  · have hdiff := sidelobe_flipPair_sub_of_odd_high_ne hL hq hcond.1 (by omega) hr hqne2
    dsimp only
    linarith
  · have hqeq : q = r - q - 1 := Classical.not_not.mp hqne2
    have hdiff := sidelobe_flipPair_sub_of_odd_high_eq hL hq hcond.1 (by omega) hr hqeq
    dsimp only
    linarith
  · rcases Nat.even_or_odd r with he | ho
    · have hdiff := sidelobe_flipPair_sub_of_even hL hq he
      linarith
    · have hrq : r ≤ q := by
        by_contra hgt
        exact hcond ⟨ho, hr, by omega, hq⟩
      have hdiff := sidelobe_flipPair_sub_of_odd_le hL hq ho ho.pos hr hrq
      linarith

end

end Papers.arxiv_2106_03377
