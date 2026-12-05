module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Morteza Monemizadeh, Yu
   Zhong, "$k$-Center Clustering with Outliers in the Sliding-Window Model", arXiv:2109.11853,
   https://arxiv.org/abs/2109.11853. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2109_11853.LowerBoundsConst

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `(1 + ε)`-Approximation Space Lower Bounds (`th:lower-bound-eps`)

This module completes Section 3 of de Berg, Monemizadeh, and Zhong (`arXiv:2109.11853`,
`main.tex:1032-1170`):

* `theorem_lower_bound_eps_small`: explicit uniform constant `1 / 32` for `0 < ε ≤ 1 / 4` using
  the paper's base-2 geometric construction (`M = ⌊1 / (4ε)⌋` subgroups per group).
* `epsLowerBoundConst` and `theorem_lower_bound_eps` (Theorem `th:lower-bound-eps`,
  `main.tex:1164-1169`): full storage lower bound `Ω((k * z * log₂ σ) / ε)` for every `0 < ε < 1`
  and spread `σ ≥ (3kz / ε)^2` (combining the base-2 construction for `0 < ε ≤ 1/4` with a
  base-`B(ε)` construction and Theorem `th:lower-bound-constant` for `1/4 < ε < 1`).
-/

namespace Papers.arxiv_2109_11853

private theorem range_in_clusters {k : ℕ} {U x : ℝ} (hU : 0 < U) (i : Fin k)
    (hlo : -U / 2 ≤ x) (hhi : x ≤ U) :
    -U / 2 ≤ (i.1 : ℝ) * (3 * U) + x ∧ (i.1 : ℝ) * (3 * U) + x ≤ (3 * (k : ℝ) - 2) * U := by
  have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
  have hi_le : (i.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
  constructor <;> nlinarith

private theorem sep_between_clusters {k : ℕ} {U x₁ x₂ : ℝ} (hU : 0 < U)
    {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂)
    (h1lo : -U / 2 ≤ x₁) (h1hi : x₁ ≤ U) (h2lo : -U / 2 ≤ x₂) (h2hi : x₂ ≤ U) :
    3 * U / 2 ≤ dist ((i₁.1 : ℝ) * (3 * U) + x₁) ((i₂.1 : ℝ) * (3 * U) + x₂) := by
  rw [Real.dist_eq]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hi : (i₁.1 : ℝ) + 1 ≤ (i₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [abs_sub_comm]
    exact (by nlinarith : 3 * U / 2 ≤ _).trans (le_abs_self _)
  · have hi : (i₂.1 : ℝ) + 1 ≤ (i₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    exact (by nlinarith : 3 * U / 2 ≤ _).trans (le_abs_self _)

/-- Base-2 layered lower-bound core for abstract positive integers `s ≥ 2` and `M ≥ 1` with
`4 * M ≤ 1 / ε` and spread ceiling `6 * k * M * 2^s * z ≤ σ`. -/
private theorem base2_layered_bound {k z s M : ℕ} {W ε σ : ℝ}
    (hk : 0 < k) (hz : 0 < z) (hs : 2 ≤ s) (hM : 0 < M) (hW : 0 < W)
    (hε0 : 0 < ε) (hM_le : (M : ℝ) ≤ 1 / (4 * ε)) (hσ1 : 1 ≤ σ)
    (hspread : 6 * (k : ℝ) * (M : ℝ) * (2 : ℝ) ^ s * (z : ℝ) ≤ σ)
    (alg : SlidingWindowAlg k z W 1 σ (1 + ε)) :
    ∃ (stream : Finset (TimedPoint ℝ)) (t : ℝ),
      ValidStream stream W ∧
      HasSpreadBounds stream 1 σ ∧
      k * (s - 1) * M * (z + 1) ≤ (alg.state stream t).card := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  let U : ℝ := 2 * (M : ℝ) * (2 : ℝ) ^ s * (z : ℝ)
  have hU_pos : 0 < U := by positivity
  have h3kU_le_σ : 3 * (k : ℝ) * U ≤ σ := by
    have heq : 3 * (k : ℝ) * U = 6 * (k : ℝ) * (M : ℝ) * (2 : ℝ) ^ s * (z : ℝ) := by
      dsimp only [U]; ring
    linarith
  let base : Fin k → ℝ := fun i ↦ (i.1 : ℝ) * (3 * U)
  let subStep : Fin s → ℝ := fun j ↦ (2 : ℝ) ^ j.1
  let subStart : Fin s → Fin M → ℝ := fun j ℓ ↦
    (((2 * M * (2 ^ j.1 - 1) + (2 * ℓ.1 + 1) * 2 ^ j.1 : ℕ) * z : ℕ) : ℝ)
  let gNewStart : Fin s → ℝ := fun j ↦ (z : ℝ) - 2 * (2 : ℝ) ^ j.1 * (z : ℝ)
  let Wplus : Fin s → Fin M → ℝ := fun j ℓ ↦ subStart j ℓ + (2 : ℝ) ^ j.1 * (z : ℝ) - (z : ℝ)
  let Wminus : Fin s → Fin M → ℝ := fun j ℓ ↦ Wplus j ℓ + (2 : ℝ) ^ j.1 * (z : ℝ)
  have h2j_mul2_le : ∀ j : Fin s, (2 : ℝ) ^ j.1 * 2 ≤ (2 : ℝ) ^ s := fun j ↦ by
    have : 2 ^ (j.1 + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt j.2)
    have hcast : ((2 ^ (j.1 + 1) : ℕ) : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := Nat.cast_le.2 this
    simpa [pow_succ] using hcast
  have hsubStart_eq : ∀ j ℓ,
      subStart j ℓ =
        (2 * (M : ℝ) * ((2 : ℝ) ^ j.1 - 1) + (2 * (ℓ.1 : ℝ) + 1) * (2 : ℝ) ^ j.1) * (z : ℝ) := by
    intro j ℓ
    have h2ge1 : 1 ≤ 2 ^ j.1 := Nat.one_le_pow _ _ (by decide)
    dsimp only [subStart]
    push_cast [h2ge1]
    ring
  have hsubStart_00 : subStart ⟨0, by omega⟩ ⟨0, hM⟩ = (z : ℝ) := by
    rw [hsubStart_eq]; norm_num
  have hsubStart_ge_z : ∀ j ℓ, (z : ℝ) ≤ subStart j ℓ := by
    intro j ℓ
    rw [hsubStart_eq]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j.1 := one_le_pow₀ (by norm_num)
    have hℓ0 : (0 : ℝ) ≤ (ℓ.1 : ℝ) := Nat.cast_nonneg _
    have hge : (1 : ℝ) ≤ 2 * (M : ℝ) * ((2 : ℝ) ^ j.1 - 1) +
        (2 * (ℓ.1 : ℝ) + 1) * (2 : ℝ) ^ j.1 := by nlinarith
    exact le_mul_of_one_le_left hz_pos.le hge
  have hWplus_lt : ∀ j ℓ, Wplus j ℓ < 4 * (M : ℝ) * (2 : ℝ) ^ j.1 * (z : ℝ) := by
    intro j ℓ
    dsimp only [Wplus]
    rw [hsubStart_eq]
    have hℓ : (ℓ.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ℓ.2
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j.1 := by positivity
    have hinner : 2 * (M : ℝ) * ((2 : ℝ) ^ j.1 - 1) + (2 * (ℓ.1 : ℝ) + 1) * (2 : ℝ) ^ j.1 +
        (2 : ℝ) ^ j.1 - 1 < 4 * (M : ℝ) * (2 : ℝ) ^ j.1 := by nlinarith
    have hmul := mul_lt_mul_of_pos_right hinner hz_pos
    linarith
  have h4M2j_le_U : ∀ j : Fin s, 4 * (M : ℝ) * (2 : ℝ) ^ j.1 * (z : ℝ) ≤ U := fun j ↦ by
    have heq : 4 * (M : ℝ) * (2 : ℝ) ^ j.1 * (z : ℝ) =
        (2 * (M : ℝ) * (z : ℝ)) * ((2 : ℝ) ^ j.1 * 2) := by ring
    have heqU : U = (2 * (M : ℝ) * (z : ℝ)) * (2 : ℝ) ^ s := by dsimp only [U]; ring
    rw [heq, heqU]
    exact mul_le_mul_of_nonneg_left (h2j_mul2_le j) (by positivity)
  have hsubEnd_le_U : ∀ j ℓ (r : Fin (z + 1)),
      subStart j ℓ + (r.1 : ℝ) * subStep j ≤ U := by
    intro j ℓ r
    have hr : (r.1 : ℝ) ≤ (z : ℝ) := Nat.cast_le.2 (Nat.le_of_lt_succ r.2)
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j.1 := by positivity
    have hr2 : (r.1 : ℝ) * subStep j ≤ (2 : ℝ) ^ j.1 * (z : ℝ) := by
      dsimp only [subStep]
      linarith [mul_le_mul_of_nonneg_right hr h2j_pos.le]
    have hℓ : (ℓ.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ℓ.2
    have h3 : 2 * (M : ℝ) * ((2 : ℝ) ^ j.1 - 1) + (2 * (ℓ.1 : ℝ) + 1) * (2 : ℝ) ^ j.1 +
        (2 : ℝ) ^ j.1 ≤ 4 * (M : ℝ) * (2 : ℝ) ^ j.1 := by nlinarith
    have h4 : subStart j ℓ + (2 : ℝ) ^ j.1 * (z : ℝ) ≤ 4 * (M : ℝ) * (2 : ℝ) ^ j.1 * (z : ℝ) := by
      rw [hsubStart_eq]
      have hm := mul_le_mul_of_nonneg_right h3 hz_pos.le
      linarith
    linarith [h4M2j_le_U j]
  have h2j_le_halfU : ∀ j : Fin s, 2 * (2 : ℝ) ^ j.1 * (z : ℝ) ≤ U / 2 := fun j ↦ by
    calc 2 * (2 : ℝ) ^ j.1 * (z : ℝ) = ((2 : ℝ) ^ j.1 * 2) * (z : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ s * (z : ℝ) := mul_le_mul_of_nonneg_right (h2j_mul2_le j) hz_pos.le
      _ ≤ (M : ℝ) * ((2 : ℝ) ^ s * (z : ℝ)) := le_mul_of_one_le_left (by positivity) hM1
      _ = U / 2 := by dsimp only [U]; ring
  have hgNew_bounds : ∀ j (r : Fin (z + 1)),
      -U / 2 ≤ gNewStart j + (r.1 : ℝ) * subStep j ∧
        gNewStart j + (r.1 : ℝ) * subStep j ≤ (z : ℝ) := by
    intro j r
    dsimp only [gNewStart, subStep]
    have hhalf := h2j_le_halfU j
    have hr : (r.1 : ℝ) ≤ (z : ℝ) := Nat.cast_le.2 (Nat.le_of_lt_succ r.2)
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j.1 := by positivity
    have hmul_nn : 0 ≤ (r.1 : ℝ) * (2 : ℝ) ^ j.1 := by positivity
    have hmul_le : (r.1 : ℝ) * (2 : ℝ) ^ j.1 ≤ (z : ℝ) * (2 : ℝ) ^ j.1 :=
      mul_le_mul_of_nonneg_right hr h2j_pos.le
    have h2j_z_nn : 0 ≤ (2 : ℝ) ^ j.1 * (z : ℝ) := by positivity
    constructor <;> linarith
  have hz_le_U : (z : ℝ) ≤ U := by
    have h := hsubEnd_le_U ⟨0, by omega⟩ ⟨0, hM⟩ ⟨0, Nat.succ_pos z⟩
    rw [hsubStart_00] at h
    simpa using h
  have hsubEnd_le_prev : ∀ jStar ℓStar j ℓ (r : Fin (z + 1)),
      (j.1 < jStar.1 ∨ (j = jStar ∧ ℓ.1 < ℓStar.1)) →
      subStart j ℓ + (r.1 : ℝ) * subStep j ≤
        subStart jStar ℓStar - (2 : ℝ) ^ jStar.1 * (z : ℝ) := by
    intro jStar ℓStar j ℓ r hlt
    rw [hsubStart_eq, hsubStart_eq]
    dsimp only [subStep]
    have hr : (r.1 : ℝ) ≤ (z : ℝ) := Nat.cast_le.2 (Nat.le_of_lt_succ r.2)
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j.1 := by positivity
    have hr2 : (r.1 : ℝ) * (2 : ℝ) ^ j.1 ≤ (z : ℝ) * (2 : ℝ) ^ j.1 :=
      mul_le_mul_of_nonneg_right hr h2j_pos.le
    rcases hlt with hj_lt | ⟨rfl, hℓ_lt⟩
    · have hℓ : (ℓ.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ℓ.2
      have h2_le : (2 : ℝ) ^ j.1 * 2 ≤ (2 : ℝ) ^ jStar.1 := by
        have : 2 ^ (j.1 + 1) ≤ 2 ^ jStar.1 :=
          Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hj_lt)
        have hcast : ((2 ^ (j.1 + 1) : ℕ) : ℝ) ≤ ((2 ^ jStar.1 : ℕ) : ℝ) := Nat.cast_le.2 this
        simpa [pow_succ] using hcast
      have h2jS_pos : (0 : ℝ) < (2 : ℝ) ^ jStar.1 := by positivity
      have h1 : 2 * (M : ℝ) * ((2 : ℝ) ^ j.1 - 1) + (2 * (ℓ.1 : ℝ) + 1) * (2 : ℝ) ^ j.1 +
          (2 : ℝ) ^ j.1 ≤ 2 * (M : ℝ) * ((2 : ℝ) ^ j.1 * 2 - 1) := by
        have := mul_le_mul_of_nonneg_right (by linarith : 2 * (ℓ.1 : ℝ) + 2 ≤ 2 * (M : ℝ))
          h2j_pos.le
        linarith
      have h2 : 2 * (M : ℝ) * ((2 : ℝ) ^ j.1 * 2 - 1) ≤
          2 * (M : ℝ) * ((2 : ℝ) ^ jStar.1 - 1) := by
        have := mul_le_mul_of_nonneg_left
          (by linarith : (2 : ℝ) ^ j.1 * 2 - 1 ≤ (2 : ℝ) ^ jStar.1 - 1)
          (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ))
        linarith
      have h3 : 2 * (M : ℝ) * ((2 : ℝ) ^ jStar.1 - 1) ≤
          2 * (M : ℝ) * ((2 : ℝ) ^ jStar.1 - 1) + (2 * (ℓStar.1 : ℝ) + 1) * (2 : ℝ) ^ jStar.1 -
            (2 : ℝ) ^ jStar.1 := by
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (ℓStar.1 : ℝ)) h2jS_pos.le
        linarith
      have hmul := mul_le_mul_of_nonneg_right (h1.trans (h2.trans h3)) hz_pos.le
      linarith
    · have hℓ : (ℓ.1 : ℝ) + 1 ≤ (ℓStar.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hℓ_lt
      have hinner : 2 * (M : ℝ) * ((2 : ℝ) ^ j.1 - 1) + (2 * (ℓ.1 : ℝ) + 1) * (2 : ℝ) ^ j.1 +
          (2 : ℝ) ^ j.1 ≤
          2 * (M : ℝ) * ((2 : ℝ) ^ j.1 - 1) + (2 * (ℓStar.1 : ℝ) + 1) * (2 : ℝ) ^ j.1 -
            (2 : ℝ) ^ j.1 := by
        have := mul_le_mul_of_nonneg_right
          (by linarith : 2 * (ℓ.1 : ℝ) + 2 ≤ 2 * (ℓStar.1 : ℝ)) h2j_pos.le
        linarith
      have hmul := mul_le_mul_of_nonneg_right hinner hz_pos.le
      linarith
  let lo : ℝ := -U / 2
  let hi : ℝ := (3 * (k : ℝ) - 2) * U
  have hU_int : ∃ n : ℤ, U = (n : ℝ) :=
    ⟨((2 * M * 2 ^ s * z : ℕ) : ℤ), by dsimp only [U]; push_cast; ring⟩
  exact layered_cluster_lower_bound (k := k) (z := z) (s := s) (M := M)
    (W := W) (c := 1 + ε) (dmax := σ) (lo := lo) (hi := hi) (sep := 3 * U / 2)
    hk hs hM hW (by linarith) hσ1 (by dsimp only [lo, hi]; linarith)
    base subStart subStep gNewStart Wplus Wminus
    (fun j ↦ by dsimp only [subStep]; positivity)
    (fun i j ℓ r ↦ by
      obtain ⟨nU, hnU⟩ := hU_int
      refine ⟨(i.1 : ℤ) * (3 * nU) +
        (((2 * M * (2 ^ j.1 - 1) + (2 * ℓ.1 + 1) * 2 ^ j.1) * z : ℕ) : ℤ) +
        (r.1 : ℤ) * ((2 ^ j.1 : ℕ) : ℤ), ?_⟩
      dsimp only [base, subStart, subStep]; rw [hnU]; push_cast; ring)
    (fun i j r _ ↦ by
      obtain ⟨nU, hnU⟩ := hU_int
      refine ⟨(i.1 : ℤ) * (3 * nU) + (z : ℤ) - 2 * ((2 ^ j.1 : ℕ) : ℤ) * (z : ℤ) +
        (r.1 : ℤ) * ((2 ^ j.1 : ℕ) : ℤ), ?_⟩
      dsimp only [base, gNewStart, subStep]; rw [hnU]; push_cast; ring)
    (fun i j ℓ r ↦ by
      have h1 : -U / 2 ≤ subStart j ℓ + (r.1 : ℝ) * subStep j := by
        have := hsubStart_ge_z j ℓ
        have : (0 : ℝ) ≤ (r.1 : ℝ) * subStep j := by dsimp only [subStep]; positivity
        linarith
      simpa only [base, lo, hi, add_assoc] using
        range_in_clusters hU_pos i h1 (hsubEnd_le_U j ℓ r))
    (fun i j r _ ↦ by
      obtain ⟨h1, h2⟩ := hgNew_bounds j r
      simpa only [base, lo, hi, add_assoc] using
        range_in_clusters hU_pos i h1 (h2.trans hz_le_U))
    (fun i₁ i₂ hne j₁ ℓ₁ r₁ j₂ ℓ₂ r₂ ↦ by
      have h1lo : -U / 2 ≤ subStart j₁ ℓ₁ + (r₁.1 : ℝ) * subStep j₁ := by
        have := hsubStart_ge_z j₁ ℓ₁
        have : (0 : ℝ) ≤ (r₁.1 : ℝ) * subStep j₁ := by dsimp only [subStep]; positivity
        linarith
      have h2lo : -U / 2 ≤ subStart j₂ ℓ₂ + (r₂.1 : ℝ) * subStep j₂ := by
        have := hsubStart_ge_z j₂ ℓ₂
        have : (0 : ℝ) ≤ (r₂.1 : ℝ) * subStep j₂ := by dsimp only [subStep]; positivity
        linarith
      simpa only [base, add_assoc] using
        sep_between_clusters hU_pos hne h1lo (hsubEnd_le_U j₁ ℓ₁ r₁) h2lo (hsubEnd_le_U j₂ ℓ₂ r₂))
    (fun i₁ i₂ hne j₁ r₁ _ j₂ ℓ₂ r₂ ↦ by
      obtain ⟨h1lo, h1hi⟩ := hgNew_bounds j₁ r₁
      have h2lo : -U / 2 ≤ subStart j₂ ℓ₂ + (r₂.1 : ℝ) * subStep j₂ := by
        have := hsubStart_ge_z j₂ ℓ₂
        have : (0 : ℝ) ≤ (r₂.1 : ℝ) * subStep j₂ := by dsimp only [subStep]; positivity
        linarith
      simpa only [base, add_assoc] using
        sep_between_clusters hU_pos hne h1lo (h1hi.trans hz_le_U) h2lo (hsubEnd_le_U j₂ ℓ₂ r₂))
    (fun j ℓ _ ↦ by dsimp only [Wminus, Wplus, gNewStart]; ring)
    (fun j ℓ _ ↦ by
      dsimp only [Wminus]
      linarith [hWplus_lt j ℓ, h4M2j_le_U j, h2j_le_halfU j])
    (fun j ℓ _ ↦ by
      dsimp only [Wplus]
      have : (0 : ℝ) ≤ (2 : ℝ) ^ j.1 * (z : ℝ) := by positivity
      linarith [hsubStart_ge_z j ℓ])
    (fun j ℓ _ ↦ by
      have hεM : ε * (4 * (M : ℝ)) ≤ 1 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ε)).1 hM_le
        linarith
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j.1 * (z : ℝ) := by positivity
      have hεW : ε * Wplus j ℓ < (2 : ℝ) ^ j.1 * (z : ℝ) :=
        calc ε * Wplus j ℓ < ε * (4 * (M : ℝ) * (2 : ℝ) ^ j.1 * (z : ℝ)) :=
              mul_lt_mul_of_pos_left (hWplus_lt j ℓ) hε0
          _ = (ε * (4 * (M : ℝ))) * ((2 : ℝ) ^ j.1 * (z : ℝ)) := by ring
          _ ≤ 1 * ((2 : ℝ) ^ j.1 * (z : ℝ)) := mul_le_mul_of_nonneg_right hεM h2j_pos.le
          _ = (2 : ℝ) ^ j.1 * (z : ℝ) := one_mul _
      dsimp only [Wminus]
      linarith)
    (fun jStar ℓStar _ j ℓ r hle ↦ by
      rw [hsubStart_00]
      have hlo : (z : ℝ) ≤ subStart j ℓ + (r.1 : ℝ) * subStep j := by
        have : (0 : ℝ) ≤ (r.1 : ℝ) * subStep j := by dsimp only [subStep]; positivity
        linarith [hsubStart_ge_z j ℓ]
      refine ⟨hlo, ?_⟩
      dsimp only [Wplus]
      rcases hle with hj_lt | ⟨rfl, hℓ_le⟩
      · have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ jStar.1 * (z : ℝ) := by positivity
        linarith [hsubEnd_le_prev jStar ℓStar j ℓ r (Or.inl hj_lt)]
      · rcases eq_or_lt_of_le hℓ_le with hℓ_eq | hℓ_lt
        · have hℓf : ℓ = ℓStar := Fin.ext hℓ_eq
          subst hℓf
          dsimp only [subStep]
          have hr : (r.1 : ℝ) ≤ (z : ℝ) := Nat.cast_le.2 (Nat.le_of_lt_succ r.2)
          have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j.1 := by positivity
          linarith [mul_le_mul_of_nonneg_right hr h2j_pos.le]
        · have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j.1 * (z : ℝ) := by positivity
          linarith [hsubEnd_le_prev j ℓStar j ℓ r (Or.inr ⟨rfl, hℓ_lt⟩)])
    (fun jStar ℓStar _ j ℓ r hlt ↦ by
      have h1 := hsubStart_ge_z j ℓ
      have h2 : 0 ≤ (r.1 : ℝ) * subStep j := by dsimp only [subStep]; positivity
      have h3 : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ jStar.1 * (z : ℝ) := by positivity
      have hprev := hsubEnd_le_prev jStar ℓStar j ℓ r hlt
      dsimp only [gNewStart, Wplus]
      constructor <;> linarith)
    (fun jStar ℓStar _ r ↦ by
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ jStar.1 := by positivity
      have hr : (r.1 : ℝ) ≤ (z : ℝ) := Nat.cast_le.2 (Nat.le_of_lt_succ r.2)
      have hmul := mul_le_mul_of_nonneg_right hr h2j_pos.le
      have hnn : (0 : ℝ) ≤ (r.1 : ℝ) * (2 : ℝ) ^ jStar.1 := by positivity
      dsimp only [Wplus, subStep]
      constructor <;> linarith [hsubStart_ge_z jStar ℓStar])
    alg

/-- Base-`B` layered lower-bound core (`M = 1`) for abstract integers `s ≥ 2`, `B ≥ 4` with
`6 / B < 1 - ε` and spread ceiling `6 * k * B^(s - 1) * z ≤ σ`. -/
private theorem baseB_layered_bound {k z s B : ℕ} {W ε σ : ℝ}
    (hk : 0 < k) (hz : 0 < z) (hs : 2 ≤ s) (hB4 : 4 ≤ B) (hW : 0 < W)
    (hε0 : 0 < ε) (h6B : 6 / (B : ℝ) < 1 - ε) (hσ1 : 1 ≤ σ)
    (hspread : 6 * (k : ℝ) * (B : ℝ) ^ (s - 1) * (z : ℝ) ≤ σ)
    (alg : SlidingWindowAlg k z W 1 σ (1 + ε)) :
    ∃ (stream : Finset (TimedPoint ℝ)) (t : ℝ),
      ValidStream stream W ∧
      HasSpreadBounds stream 1 σ ∧
      k * (s - 1) * 1 * (z + 1) ≤ (alg.state stream t).card := by
  have hBR4 : (4 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB4
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  let U : ℝ := 2 * (B : ℝ) ^ (s - 1) * (z : ℝ)
  have hU_pos : 0 < U := by positivity
  have h3kU_le_σ : 3 * (k : ℝ) * U ≤ σ := by
    have heq : 3 * (k : ℝ) * U = 6 * (k : ℝ) * (B : ℝ) ^ (s - 1) * (z : ℝ) := by
      dsimp only [U]; ring
    linarith
  let base : Fin k → ℝ := fun i ↦ (i.1 : ℝ) * (3 * U)
  let subStart : Fin s → Fin 1 → ℝ := fun j _ ↦ ((B ^ j.1 * z : ℕ) : ℝ)
  let subStep : Fin s → ℝ := fun _ ↦ 1
  let gNewStart : Fin s → ℝ := fun j ↦ -((B ^ j.1 * z : ℕ) : ℝ)
  let Wplus : Fin s → Fin 1 → ℝ := fun j _ ↦
    (((B ^ j.1 + B ^ (j.1 - 1) + 1 : ℕ) * z : ℕ) : ℝ)
  let Wminus : Fin s → Fin 1 → ℝ := fun j _ ↦ 2 * ((B ^ j.1 * z : ℕ) : ℝ)
  have hBj_le : ∀ j : Fin s, (B : ℝ) ^ j.1 ≤ (B : ℝ) ^ (s - 1) := fun j ↦ by
    have : B ^ j.1 ≤ B ^ (s - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  have hU_int : ∃ n : ℤ, U = (n : ℝ) :=
    ⟨((2 * B ^ (s - 1) * z : ℕ) : ℤ), by dsimp only [U]; push_cast; ring⟩
  have hsub_bounds : ∀ j ℓ (r : Fin (z + 1)),
      (z : ℝ) ≤ subStart j ℓ + (r.1 : ℝ) * subStep j ∧
        subStart j ℓ + (r.1 : ℝ) * subStep j ≤ U := by
    intro j ℓ r
    dsimp only [subStart, subStep, U]
    push_cast
    have h1 : (1 : ℝ) ≤ (B : ℝ) ^ j.1 := one_le_pow₀ (by linarith)
    have h1s : (1 : ℝ) ≤ (B : ℝ) ^ (s - 1) := one_le_pow₀ (by linarith)
    have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := Nat.cast_nonneg _
    have hr : (r.1 : ℝ) ≤ (z : ℝ) := Nat.cast_le.2 (Nat.le_of_lt_succ r.2)
    have h1z : (z : ℝ) ≤ (B : ℝ) ^ j.1 * (z : ℝ) := le_mul_of_one_le_left hz_pos.le h1
    have h1sz : (z : ℝ) ≤ (B : ℝ) ^ (s - 1) * (z : ℝ) := le_mul_of_one_le_left hz_pos.le h1s
    have hBjz : (B : ℝ) ^ j.1 * (z : ℝ) ≤ (B : ℝ) ^ (s - 1) * (z : ℝ) :=
      mul_le_mul_of_nonneg_right (hBj_le j) hz_pos.le
    rw [mul_one]
    constructor <;> linarith
  have hgNew_bounds : ∀ j (r : Fin (z + 1)),
      -U / 2 ≤ gNewStart j + (r.1 : ℝ) * subStep j ∧
        gNewStart j + (r.1 : ℝ) * subStep j ≤ 0 := by
    intro j r
    dsimp only [gNewStart, subStep, U]
    push_cast
    have h1 : (1 : ℝ) ≤ (B : ℝ) ^ j.1 := one_le_pow₀ (by linarith)
    have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := Nat.cast_nonneg _
    have hr : (r.1 : ℝ) ≤ (z : ℝ) := Nat.cast_le.2 (Nat.le_of_lt_succ r.2)
    have h1z : (z : ℝ) ≤ (B : ℝ) ^ j.1 * (z : ℝ) := le_mul_of_one_le_left hz_pos.le h1
    have hBjz : (B : ℝ) ^ j.1 * (z : ℝ) ≤ (B : ℝ) ^ (s - 1) * (z : ℝ) :=
      mul_le_mul_of_nonneg_right (hBj_le j) hz_pos.le
    rw [mul_one]
    constructor <;> linarith
  let lo : ℝ := -U / 2
  let hi : ℝ := (3 * (k : ℝ) - 2) * U
  exact layered_cluster_lower_bound (k := k) (z := z) (s := s) (M := 1)
    (W := W) (c := 1 + ε) (dmax := σ) (lo := lo) (hi := hi) (sep := 3 * U / 2)
    hk hs Nat.zero_lt_one hW (by linarith) hσ1 (by dsimp only [lo, hi]; linarith)
    base subStart subStep gNewStart Wplus Wminus
    (fun _ ↦ zero_le_one)
    (fun i j _ r ↦ by
      obtain ⟨nU, hnU⟩ := hU_int
      refine ⟨(i.1 : ℤ) * (3 * nU) + ((B ^ j.1 * z : ℕ) : ℤ) + (r.1 : ℤ), ?_⟩
      dsimp only [base, subStart, subStep]; rw [hnU]; push_cast; ring)
    (fun i j r _ ↦ by
      obtain ⟨nU, hnU⟩ := hU_int
      refine ⟨(i.1 : ℤ) * (3 * nU) - ((B ^ j.1 * z : ℕ) : ℤ) + (r.1 : ℤ), ?_⟩
      dsimp only [base, gNewStart, subStep]; rw [hnU]; push_cast; ring)
    (fun i j ℓ r ↦ by
      obtain ⟨h1, h2⟩ := hsub_bounds j ℓ r
      simpa only [base, lo, hi, add_assoc] using
        range_in_clusters hU_pos i (by linarith : -U / 2 ≤ _) h2)
    (fun i j r _ ↦ by
      obtain ⟨h1, h2⟩ := hgNew_bounds j r
      simpa only [base, lo, hi, add_assoc] using
        range_in_clusters hU_pos i h1 (by linarith : _ ≤ U))
    (fun i₁ i₂ hne j₁ ℓ₁ r₁ j₂ ℓ₂ r₂ ↦ by
      obtain ⟨h1lo, h1hi⟩ := hsub_bounds j₁ ℓ₁ r₁
      obtain ⟨h2lo, h2hi⟩ := hsub_bounds j₂ ℓ₂ r₂
      simpa only [base, add_assoc] using
        sep_between_clusters hU_pos hne (by linarith) h1hi (by linarith) h2hi)
    (fun i₁ i₂ hne j₁ r₁ _ j₂ ℓ₂ r₂ ↦ by
      obtain ⟨h1lo, h1hi⟩ := hgNew_bounds j₁ r₁
      obtain ⟨h2lo, h2hi⟩ := hsub_bounds j₂ ℓ₂ r₂
      simpa only [base, add_assoc] using
        sep_between_clusters hU_pos hne h1lo (by linarith) (by linarith) h2hi)
    (fun j _ _ ↦ by dsimp only [Wminus, subStart, gNewStart]; ring)
    (fun j _ _ ↦ by
      dsimp only [Wminus, U]; push_cast
      have h := mul_le_mul_of_nonneg_right (hBj_le j) hz_pos.le
      have h0 : (0 : ℝ) ≤ (B : ℝ) ^ (s - 1) * (z : ℝ) := by positivity
      linarith)
    (fun j _ _ ↦ by dsimp only [Wplus]; positivity)
    (fun j _ hj1 ↦ by
      dsimp only [Wplus, Wminus]
      push_cast
      have hBjm1_ge1 : (1 : ℝ) ≤ (B : ℝ) ^ (j.1 - 1) := one_le_pow₀ (by linarith)
      have hBj_eq : (B : ℝ) ^ j.1 = (B : ℝ) ^ (j.1 - 1) * (B : ℝ) := by
        have : j.1 = (j.1 - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      have hratioB : (1 + ε) * (1 + 2 / (B : ℝ)) < 2 := by
        have h6 : 6 < (1 - ε) * (B : ℝ) := (div_lt_iff₀ hB_pos).1 h6B
        have hε1 : ε < 1 := by linarith [div_pos (by norm_num : (0 : ℝ) < 6) hB_pos]
        have hmul : (1 + ε) * ((B : ℝ) + 2) < 2 * (B : ℝ) := by linarith
        have heq : (1 + ε) * (1 + 2 / (B : ℝ)) = (1 + ε) * ((B : ℝ) + 2) / (B : ℝ) := by
          field_simp [hB_pos.ne']
        rw [heq, div_lt_iff₀ hB_pos]
        exact hmul
      have hsum_le : (B : ℝ) ^ j.1 + (B : ℝ) ^ (j.1 - 1) + 1 ≤
          (B : ℝ) ^ j.1 * (1 + 2 / (B : ℝ)) := by
        have h1 : (B : ℝ) ^ j.1 * (1 + 2 / (B : ℝ)) =
            (B : ℝ) ^ j.1 + 2 * (B : ℝ) ^ (j.1 - 1) := by
          rw [hBj_eq]
          field_simp [hB_pos.ne']
        linarith
      have hBjz_pos : (0 : ℝ) < (B : ℝ) ^ j.1 * (z : ℝ) := by positivity
      have h1 : (1 + ε) * (((B : ℝ) ^ j.1 + (B : ℝ) ^ (j.1 - 1) + 1) * (z : ℝ)) ≤
          (1 + ε) * ((B : ℝ) ^ j.1 * (1 + 2 / (B : ℝ)) * (z : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_le hz_pos.le) (by linarith)
      have h2 : (1 + ε) * ((B : ℝ) ^ j.1 * (1 + 2 / (B : ℝ)) * (z : ℝ)) <
          2 * ((B : ℝ) ^ j.1 * (z : ℝ)) := by
        have heq : (1 + ε) * ((B : ℝ) ^ j.1 * (1 + 2 / (B : ℝ)) * (z : ℝ)) =
            ((1 + ε) * (1 + 2 / (B : ℝ))) * ((B : ℝ) ^ j.1 * (z : ℝ)) := by ring
        rw [heq]
        exact mul_lt_mul_of_pos_right hratioB hBjz_pos
      linarith)
    (fun jStar _ _ j _ r hle ↦ by
      dsimp only [subStart, subStep, Wplus]
      push_cast
      have h1 : (1 : ℝ) ≤ (B : ℝ) ^ j.1 := one_le_pow₀ (by linarith)
      have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := Nat.cast_nonneg _
      have hr : (r.1 : ℝ) ≤ (z : ℝ) := Nat.cast_le.2 (Nat.le_of_lt_succ r.2)
      have hj_le : j.1 ≤ jStar.1 := by
        rcases hle with hlt | ⟨rfl, _⟩
        · exact hlt.le
        · exact le_rfl
      have hBj : (B : ℝ) ^ j.1 ≤ (B : ℝ) ^ jStar.1 := by
        have : B ^ j.1 ≤ B ^ jStar.1 := Nat.pow_le_pow_right (by omega) hj_le
        exact_mod_cast this
      have hBjm1 : (0 : ℝ) ≤ (B : ℝ) ^ (jStar.1 - 1) * (z : ℝ) := by positivity
      have hBjz : (B : ℝ) ^ j.1 * (z : ℝ) ≤ (B : ℝ) ^ jStar.1 * (z : ℝ) :=
        mul_le_mul_of_nonneg_right hBj hz_pos.le
      have h1z : (z : ℝ) ≤ (B : ℝ) ^ j.1 * (z : ℝ) := le_mul_of_one_le_left hz_pos.le h1
      rw [pow_zero, one_mul, mul_one]
      constructor <;> linarith)
    (fun jStar _ _ j _ r hlt ↦ by
      dsimp only [subStart, subStep, gNewStart, Wplus]
      push_cast
      have hj_le : j.1 ≤ jStar.1 - 1 := by
        rcases hlt with h1 | ⟨_, h2⟩
        · omega
        · exact absurd h2 (by omega)
      have hBj : (B : ℝ) ^ j.1 ≤ (B : ℝ) ^ (jStar.1 - 1) := by
        have : B ^ j.1 ≤ B ^ (jStar.1 - 1) := Nat.pow_le_pow_right (by omega) hj_le
        exact_mod_cast this
      have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := Nat.cast_nonneg _
      have hr : (r.1 : ℝ) ≤ (z : ℝ) := Nat.cast_le.2 (Nat.le_of_lt_succ r.2)
      have hB0 : (0 : ℝ) ≤ (B : ℝ) ^ j.1 * (z : ℝ) := by positivity
      have hBS0 : (0 : ℝ) ≤ (B : ℝ) ^ jStar.1 * (z : ℝ) := by positivity
      have hBjz : (B : ℝ) ^ j.1 * (z : ℝ) ≤ (B : ℝ) ^ (jStar.1 - 1) * (z : ℝ) :=
        mul_le_mul_of_nonneg_right hBj hz_pos.le
      rw [mul_one]
      constructor <;> linarith)
    (fun jStar _ _ r ↦ by
      dsimp only [gNewStart, subStep, Wplus]
      push_cast
      have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := Nat.cast_nonneg _
      have hr : (r.1 : ℝ) ≤ (z : ℝ) := Nat.cast_le.2 (Nat.le_of_lt_succ r.2)
      have hB1 : (0 : ℝ) ≤ (B : ℝ) ^ jStar.1 * (z : ℝ) := by positivity
      have hB2 : (0 : ℝ) ≤ (B : ℝ) ^ (jStar.1 - 1) * (z : ℝ) := by positivity
      rw [mul_one]
      constructor <;> linarith)
    alg

public section

/-! ### Theorem `th:lower-bound-eps` for `0 < ε ≤ 1 / 4` (base-2 construction) -/

/-- Base-2 construction (`main.tex:1055-1169`) for `0 < ε ≤ 1 / 4`: with `M = ⌊1 / (4ε)⌋`
subgroups per group and `s = ⌊log₂(σ / (6kMz))⌋`, any `(1 + ε)`-approximation algorithm in
`SlidingWindowAlg` must store at least `(1 / 32) * (k * z * log₂ σ / ε)` objects (uniform
constant `1 / 32`). -/
theorem theorem_lower_bound_eps_small {k z : ℕ} {W ε σ : ℝ}
    (hk : 0 < k) (hz : 0 < z) (hW : 0 < W)
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (hσ : (3 * (k : ℝ) * (z : ℝ) / ε) ^ 2 ≤ σ)
    (alg : SlidingWindowAlg k z W 1 σ (1 + ε)) :
    ∃ (stream : Finset (TimedPoint ℝ)) (t : ℝ),
      ValidStream stream W ∧
      HasSpreadBounds stream 1 σ ∧
      (1 / 32 : ℝ) * ((k : ℝ) * (z : ℝ) * Real.logb 2 σ / ε) ≤
        ((alg.state stream t).card : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  let x : ℝ := 1 / (4 * ε)
  have hx1 : 1 ≤ x := by
    dsimp only [x]
    rw [one_le_div (by positivity)]
    linarith
  let M : ℕ := Nat.floor x
  have hM_pos : 0 < M := Nat.floor_pos.2 hx1
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have hM_le : (M : ℝ) ≤ 1 / (4 * ε) := Nat.floor_le (by positivity)
  have hM_ge : 1 / (8 * ε) ≤ (M : ℝ) := by
    have hlt : x < (M : ℝ) + 1 := Nat.lt_floor_add_one x
    have hx2 : x / 2 = 1 / (8 * ε) := by dsimp only [x]; ring
    linarith
  let A : ℝ := 6 * (k : ℝ) * (M : ℝ) * (z : ℝ)
  have hA_pos : 0 < A := by positivity
  have hA_le : 2 * A ≤ 3 * (k : ℝ) * (z : ℝ) / ε := by
    have h4M : 4 * (M : ℝ) ≤ 1 / ε := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ε)).1 hM_le
      rw [le_div_iff₀ hε0]
      linarith
    have h1 := mul_le_mul_of_nonneg_right h4M (by positivity : (0 : ℝ) ≤ 3 * (k : ℝ) * (z : ℝ))
    have h2 : 1 / ε * (3 * (k : ℝ) * (z : ℝ)) = 3 * (k : ℝ) * (z : ℝ) / ε := by ring
    dsimp only [A]
    linarith
  have h3kz_ge : (12 : ℝ) ≤ 3 * (k : ℝ) * (z : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    nlinarith
  have h4A2_le_σ : 4 * A ^ 2 ≤ σ := by
    have hsq : (2 * A) ^ 2 ≤ (3 * (k : ℝ) * (z : ℝ) / ε) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hA_le 2
    linarith
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  have hσ1 : 1 ≤ σ := by
    have : (12 : ℝ) ^ 2 ≤ (3 * (k : ℝ) * (z : ℝ) / ε) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h3kz_ge 2
    linarith
  have hσ_ge_16A : 16 * A ≤ σ := by
    have h3 : 2 * A * (3 * (k : ℝ) * (z : ℝ) / ε) ≤ (3 * (k : ℝ) * (z : ℝ) / ε) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hA_le (by positivity)
    have h4 : 2 * A * 12 ≤ 2 * A * (3 * (k : ℝ) * (z : ℝ) / ε) :=
      mul_le_mul_of_nonneg_left h3kz_ge (by positivity)
    linarith
  have hratio_ge16 : (16 : ℝ) ≤ σ / A := (le_div_iff₀ hA_pos).2 hσ_ge_16A
  have hlog_ge4 : (4 : ℝ) ≤ Real.logb 2 (σ / A) := by
    have h16 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    linarith
  let s : ℕ := Nat.floor (Real.logb 2 (σ / A))
  have hs_ge4 : 4 ≤ s := (Nat.le_floor_iff (by linarith)).2 hlog_ge4
  have h2s_le : (2 : ℝ) ^ s ≤ σ / A := by
    have hfl : (s : ℝ) ≤ Real.logb 2 (σ / A) := Nat.floor_le (by linarith)
    have hrpow : (2 : ℝ) ^ (s : ℝ) ≤ σ / A :=
      (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).1 hfl
    simpa [Real.rpow_natCast] using hrpow
  have hspread : 6 * (k : ℝ) * (M : ℝ) * (2 : ℝ) ^ s * (z : ℝ) ≤ σ := by
    have heq : 6 * (k : ℝ) * (M : ℝ) * (2 : ℝ) ^ s * (z : ℝ) = A * (2 : ℝ) ^ s := by
      dsimp only [A]; ring
    rw [heq]
    exact (le_div_iff₀' hA_pos).1 h2s_le
  obtain ⟨stream, t, hval, hsp, hcard⟩ :=
    base2_layered_bound hk hz (by omega : 2 ≤ s) hM_pos hW hε0 hM_le hσ1 hspread alg
  refine ⟨stream, t, hval, hsp, ?_⟩
  have hlog_half : 1 + Real.logb 2 σ / 2 ≤ Real.logb 2 (σ / A) := by
    have hsq : 4 * σ ≤ (σ / A) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left h4A2_le_σ hσ_pos.le
      linarith [show σ * σ = σ ^ 2 by ring]
    have hlog_sq : Real.logb 2 (4 * σ) ≤ Real.logb 2 ((σ / A) ^ 2) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) hsq
    have hlog4 : Real.logb 2 (4 * σ) = 2 + Real.logb 2 σ := by
      rw [Real.logb_mul (by norm_num) hσ_pos.ne']
      have h4 : Real.logb 2 4 = 2 := by
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
        norm_num
      linarith
    have hlogp : Real.logb 2 ((σ / A) ^ 2) = 2 * Real.logb 2 (σ / A) := by
      rw [Real.logb_pow]; norm_num
    linarith
  have hs_gt : Real.logb 2 σ / 2 < (s : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.logb 2 (σ / A))
    change Real.logb 2 (σ / A) < (s : ℝ) + 1 at hlt
    linarith
  have hs1_ge : 3 / 8 * Real.logb 2 σ ≤ ((s - 1 : ℕ) : ℝ) := by
    have hs4 : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge4
    have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    linarith
  have hlogσ_nn : 0 ≤ Real.logb 2 σ := Real.logb_nonneg one_lt_two hσ1
  have hcard_R : ((k * (s - 1) * M * (z + 1) : ℕ) : ℝ) ≤ ((alg.state stream t).card : ℝ) :=
    Nat.cast_le.2 hcard
  have hchain : (1 / 32 : ℝ) * ((k : ℝ) * (z : ℝ) * Real.logb 2 σ / ε) ≤
      ((k * (s - 1) * M * (z + 1) : ℕ) : ℝ) := by
    push_cast
    have hkz_nn : 0 ≤ (k : ℝ) * (z : ℝ) := by positivity
    have h1 : (3 / 8 * Real.logb 2 σ) * (1 / (8 * ε)) ≤
        ((s - 1 : ℕ) : ℝ) * (M : ℝ) :=
      mul_le_mul hs1_ge hM_ge (by positivity) (Nat.cast_nonneg _)
    have h2 : (k : ℝ) * (z : ℝ) * ((3 / 8 * Real.logb 2 σ) * (1 / (8 * ε))) ≤
        (k : ℝ) * (z : ℝ) * (((s - 1 : ℕ) : ℝ) * (M : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hkz_nn
    have hnn_ksm : 0 ≤ (k : ℝ) * ((s - 1 : ℕ) : ℝ) * (M : ℝ) := by positivity
    have h3 : (k : ℝ) * (z : ℝ) * (((s - 1 : ℕ) : ℝ) * (M : ℝ)) ≤
        (k : ℝ) * ((s - 1 : ℕ) : ℝ) * (M : ℝ) * ((z : ℝ) + 1) := by linarith
    have heq : (k : ℝ) * (z : ℝ) * ((3 / 8 * Real.logb 2 σ) * (1 / (8 * ε))) =
        (3 / 64 : ℝ) * ((k : ℝ) * (z : ℝ) * Real.logb 2 σ / ε) := by ring
    have hnn : 0 ≤ (k : ℝ) * (z : ℝ) * Real.logb 2 σ / ε := by positivity
    linarith
  exact hchain.trans hcard_R

/-! ### Theorem `th:lower-bound-eps` for all `0 < ε < 1` (`main.tex:1164-1169`) -/

/-- Explicit positive asymptotic constant `C(ε)` for Theorem `th:lower-bound-eps`: uniform `1 / 32`
on `(0, 1/4]` and `1 / (32 * log₂(max 4 (⌈6 / (1 - ε)⌉ + 1)))` on `(1/4, 1)`. -/
noncomputable def epsLowerBoundConst (ε : ℝ) : ℝ :=
  if ε ≤ 1 / 4 then 1 / 32
  else 1 / (32 * Real.logb 2 ((max 4 (Nat.ceil (6 / (1 - ε)) + 1) : ℕ) : ℝ))

/-- Positivity of `epsLowerBoundConst ε` for all `0 < ε < 1`. -/
theorem epsLowerBoundConst_pos {ε : ℝ} (hε1 : ε < 1) : 0 < epsLowerBoundConst ε := by
  unfold epsLowerBoundConst
  split_ifs
  · norm_num
  · have hB4 : 4 ≤ max 4 (Nat.ceil (6 / (1 - ε)) + 1) := le_max_left _ _
    have hB_gt1 : (1 : ℝ) < ((max 4 (Nat.ceil (6 / (1 - ε)) + 1) : ℕ) : ℝ) := by
      have : (4 : ℝ) ≤ ((max 4 (Nat.ceil (6 / (1 - ε)) + 1) : ℕ) : ℝ) := by exact_mod_cast hB4
      linarith
    have hlog_pos : 0 < Real.logb 2 ((max 4 (Nat.ceil (6 / (1 - ε)) + 1) : ℕ) : ℝ) :=
      Real.logb_pos one_lt_two hB_gt1
    positivity

/-- Theorem `th:lower-bound-eps` (`main.tex:1164-1169`): for every `0 < ε < 1`, there is an
explicit constant `C = epsLowerBoundConst ε > 0` (independent of `k, z, W, σ, alg`, and equal to
the uniform constant `1 / 32` for `0 < ε ≤ 1 / 4`) such that for any `k ≥ 1`, `z ≥ 1`, `W > 0`,
spread `σ ≥ (3kz / ε)^2`, and any `(1 + ε)`-approximation algorithm in `SlidingWindowAlg`, there
exists a valid stream of spread at most `σ` and time `t` requiring at least
`C * (k * z * log₂ σ / ε)` stored objects. -/
theorem theorem_lower_bound_eps {k z : ℕ} {W ε σ : ℝ}
    (hk : 0 < k) (hz : 0 < z) (hW : 0 < W)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hσ : (3 * (k : ℝ) * (z : ℝ) / ε) ^ 2 ≤ σ)
    (alg : SlidingWindowAlg k z W 1 σ (1 + ε)) :
    ∃ (stream : Finset (TimedPoint ℝ)) (t : ℝ),
      ValidStream stream W ∧
      HasSpreadBounds stream 1 σ ∧
      epsLowerBoundConst ε * ((k : ℝ) * (z : ℝ) * Real.logb 2 σ / ε) ≤
        ((alg.state stream t).card : ℝ) := by
  by_cases hsmall : ε ≤ 1 / 4
  · rw [epsLowerBoundConst]
    simp only [hsmall, ↓reduceIte]
    exact theorem_lower_bound_eps_small hk hz hW hε0 hsmall hσ alg
  · push Not at hsmall
    rw [epsLowerBoundConst]
    simp only [not_le.2 hsmall, ↓reduceIte]
    set B : ℕ := max 4 (Nat.ceil (6 / (1 - ε)) + 1)
    have hB4 : 4 ≤ B := le_max_left _ _
    have hBR4 : (4 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB4
    have hBR_gt1 : (1 : ℝ) < (B : ℝ) := by linarith
    have hlog2B_pos : 0 < Real.logb 2 (B : ℝ) := Real.logb_pos one_lt_two hBR_gt1
    have h6B : 6 / (B : ℝ) < 1 - ε := by
      have hceil : 6 / (1 - ε) ≤ (Nat.ceil (6 / (1 - ε)) : ℝ) := Nat.le_ceil _
      have hB_ge : (Nat.ceil (6 / (1 - ε)) : ℝ) + 1 ≤ (B : ℝ) := by
        exact_mod_cast le_max_right 4 (Nat.ceil (6 / (1 - ε)) + 1)
      have hlt : 6 / (1 - ε) < (B : ℝ) := by linarith
      have h1 : 6 < (B : ℝ) * (1 - ε) := (div_lt_iff₀ (by linarith)).1 hlt
      exact (div_lt_iff₀ (by linarith)).2 (by linarith)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    let A : ℝ := 6 * (k : ℝ) * (z : ℝ)
    have hA_pos : 0 < A := by positivity
    have h3kz_lt : 3 * (k : ℝ) * (z : ℝ) < 3 * (k : ℝ) * (z : ℝ) / ε := by
      rw [lt_div_iff₀ hε0]
      exact mul_lt_of_lt_one_right (by positivity) hε1
    have hA2_lt_4σ : A ^ 2 < 4 * σ := by
      have hsq : (3 * (k : ℝ) * (z : ℝ)) ^ 2 < (3 * (k : ℝ) * (z : ℝ) / ε) ^ 2 :=
        pow_lt_pow_left₀ h3kz_lt (by positivity) (by decide)
      have hEq : A ^ 2 = 4 * (3 * (k : ℝ) * (z : ℝ)) ^ 2 := by dsimp only [A]; ring
      linarith
    have hσ_ge9 : (9 : ℝ) ≤ σ := by
      have h3 : (3 : ℝ) ≤ 3 * (k : ℝ) * (z : ℝ) / ε := by
        rw [le_div_iff₀ hε0]
        have hkz1 : (1 : ℝ) ≤ (k : ℝ) * (z : ℝ) := by exact_mod_cast Nat.mul_pos hk hz
        linarith
      have hsq : (3 : ℝ) ^ 2 ≤ (3 * (k : ℝ) * (z : ℝ) / ε) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) h3 2
      linarith
    have hσ_pos : 0 < σ := by linarith
    have hlogσ_nn : 0 ≤ Real.logb 2 σ := Real.logb_nonneg one_lt_two (by linarith)
    by_cases hlarge : A * (B : ℝ) ^ 2 ≤ σ
    · -- Case A (`σ ≥ 6kz * B^2`): base-`B` layered construction with `M = 1`.
      have hσ_ge16 : (16 : ℝ) ≤ σ := by
        have hA6 : (6 : ℝ) ≤ A := by
          have hkz1 : (1 : ℝ) ≤ (k : ℝ) * (z : ℝ) := by exact_mod_cast Nat.mul_pos hk hz
          dsimp only [A]; linarith
        have hB2 : (16 : ℝ) ≤ (B : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hBR4 2
          linarith
        have := mul_le_mul hA6 hB2 (by positivity) (by positivity)
        linarith
      have hratio_geB2 : (B : ℝ) ^ 2 ≤ σ / A := (le_div_iff₀' hA_pos).2 hlarge
      have hlogB_ge2 : (2 : ℝ) ≤ Real.logb (B : ℝ) (σ / A) := by
        rw [Real.le_logb_iff_rpow_le hBR_gt1 (by positivity)]
        simpa [Real.rpow_natCast] using hratio_geB2
      let sm1 : ℕ := Nat.floor (Real.logb (B : ℝ) (σ / A))
      have hsm1_ge2 : 2 ≤ sm1 := (Nat.le_floor_iff (by linarith)).2 hlogB_ge2
      let s : ℕ := sm1 + 1
      have hBs_le : (B : ℝ) ^ (s - 1) ≤ σ / A := by
        have hsub : s - 1 = sm1 := by omega
        rw [hsub]
        have hfl : (sm1 : ℝ) ≤ Real.logb (B : ℝ) (σ / A) := Nat.floor_le (by linarith)
        have hrpow := (Real.le_logb_iff_rpow_le hBR_gt1 (by positivity)).1 hfl
        simpa [Real.rpow_natCast] using hrpow
      have hspread : 6 * (k : ℝ) * (B : ℝ) ^ (s - 1) * (z : ℝ) ≤ σ := by
        have heq : 6 * (k : ℝ) * (B : ℝ) ^ (s - 1) * (z : ℝ) = A * (B : ℝ) ^ (s - 1) := by
          dsimp only [A]; ring
        rw [heq]
        exact (le_div_iff₀' hA_pos).1 hBs_le
      obtain ⟨stream, t, hval, hsp, hcard⟩ :=
        baseB_layered_bound hk hz (by omega : 2 ≤ s) hB4 hW hε0 h6B (by linarith) hspread alg
      refine ⟨stream, t, hval, hsp, ?_⟩
      have hpow4 : σ ≤ (σ / A) ^ 4 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        have hA4 : A ^ 4 ≤ 16 * σ ^ 2 := by
          have h := pow_le_pow_left₀ (by positivity) hA2_lt_4σ.le 2
          linarith [show (A ^ 2) ^ 2 = A ^ 4 by ring, show (4 * σ) ^ 2 = 16 * σ ^ 2 by ring]
        have h16σ : 16 * σ ^ 2 ≤ σ ^ 3 := by
          have h := mul_le_mul_of_nonneg_right hσ_ge16 (sq_nonneg σ)
          linarith [show σ * σ ^ 2 = σ ^ 3 by ring]
        have h4 := mul_le_mul_of_nonneg_left (hA4.trans h16σ) hσ_pos.le
        linarith [show σ * σ ^ 3 = σ ^ 4 by ring]
      have hlogB_ge : Real.logb (B : ℝ) σ / 4 ≤ Real.logb (B : ℝ) (σ / A) := by
        have h := Real.logb_le_logb_of_le hBR_gt1 hσ_pos hpow4
        rw [Real.logb_pow] at h
        norm_num at h
        linarith
      have hchange : Real.logb (B : ℝ) σ = Real.logb 2 σ / Real.logb 2 (B : ℝ) := by
        have hlogB_ne : Real.log (B : ℝ) ≠ 0 := (Real.log_pos hBR_gt1).ne'
        have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
        simp only [Real.logb]
        field_simp [hlogB_ne, hlog2_ne]
      have hsm1_ge : Real.logb 2 σ / (8 * Real.logb 2 (B : ℝ)) ≤ (sm1 : ℝ) := by
        have hlt := Nat.lt_floor_add_one (Real.logb (B : ℝ) (σ / A))
        change Real.logb (B : ℝ) (σ / A) < (sm1 : ℝ) + 1 at hlt
        have hsm1_2 : (2 : ℝ) ≤ (sm1 : ℝ) := by exact_mod_cast hsm1_ge2
        have hhalf : Real.logb (B : ℝ) (σ / A) / 2 ≤ (sm1 : ℝ) := by linarith
        rw [hchange] at hlogB_ge
        have heq : Real.logb 2 σ / (8 * Real.logb 2 (B : ℝ)) =
            Real.logb 2 σ / Real.logb 2 (B : ℝ) / 4 / 2 := by ring
        linarith
      have hcard_R : ((k * (s - 1) * 1 * (z + 1) : ℕ) : ℝ) ≤ ((alg.state stream t).card : ℝ) :=
        Nat.cast_le.2 hcard
      have hs_sub : s - 1 = sm1 := by omega
      rw [hs_sub] at hcard_R
      have hchain : 1 / (32 * Real.logb 2 (B : ℝ)) * ((k : ℝ) * (z : ℝ) * Real.logb 2 σ / ε) ≤
          ((k * sm1 * 1 * (z + 1) : ℕ) : ℝ) := by
        push_cast
        have h1ε : 1 / ε ≤ 4 := (div_le_iff₀ hε0).2 (by linarith)
        have hkz_nn : 0 ≤ (k : ℝ) * (z : ℝ) := by positivity
        have hstep : 1 / (32 * Real.logb 2 (B : ℝ)) * ((k : ℝ) * (z : ℝ) * Real.logb 2 σ / ε) ≤
            (k : ℝ) * (z : ℝ) * (Real.logb 2 σ / (8 * Real.logb 2 (B : ℝ))) := by
          have heq1 : 1 / (32 * Real.logb 2 (B : ℝ)) * ((k : ℝ) * (z : ℝ) * Real.logb 2 σ / ε) =
              ((k : ℝ) * (z : ℝ) * (Real.logb 2 σ / (32 * Real.logb 2 (B : ℝ)))) * (1 / ε) := by
            ring
          have heq2 : (k : ℝ) * (z : ℝ) * (Real.logb 2 σ / (8 * Real.logb 2 (B : ℝ))) =
              ((k : ℝ) * (z : ℝ) * (Real.logb 2 σ / (32 * Real.logb 2 (B : ℝ)))) * 4 := by ring
          rw [heq1, heq2]
          exact mul_le_mul_of_nonneg_left h1ε (by positivity)
        have hstep2 : (k : ℝ) * (z : ℝ) * (Real.logb 2 σ / (8 * Real.logb 2 (B : ℝ))) ≤
            (k : ℝ) * (sm1 : ℝ) * 1 * ((z : ℝ) + 1) := by
          have h1 := mul_le_mul_of_nonneg_left hsm1_ge hkz_nn
          have hnn : 0 ≤ (k : ℝ) * (sm1 : ℝ) := by positivity
          linarith
        exact hstep.trans hstep2
      exact hchain.trans hcard_R
    · -- Case B (`σ < 6kz * B^2`): `σ ≤ B^5` so `log₂ σ ≤ 5 * log₂ B`; reduce to
      -- `theorem_lower_bound_constant_of_spread_le` with `c = 1 + ε`.
      push Not at hlarge
      have hσ_lt_B5 : σ ≤ (B : ℝ) ^ 5 := by
        have h1 : σ ^ 2 < A ^ 2 * (B : ℝ) ^ 4 := by
          have hsq : σ ^ 2 < (A * (B : ℝ) ^ 2) ^ 2 :=
            pow_lt_pow_left₀ hlarge hσ_pos.le (by decide)
          have heq : (A * (B : ℝ) ^ 2) ^ 2 = A ^ 2 * (B : ℝ) ^ 4 := by ring
          linarith
        have h2 : A ^ 2 * (B : ℝ) ^ 4 < 4 * σ * (B : ℝ) ^ 4 :=
          mul_lt_mul_of_pos_right hA2_lt_4σ (by positivity)
        have h3 : σ < 4 * (B : ℝ) ^ 4 :=
          lt_of_mul_lt_mul_left (by linarith [show σ * σ = σ ^ 2 by ring]) hσ_pos.le
        have h4 : 4 * (B : ℝ) ^ 4 ≤ (B : ℝ) ^ 5 := by
          have : (B : ℝ) ^ 5 = (B : ℝ) * (B : ℝ) ^ 4 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hBR4 (by positivity)
        linarith
      have hlogσ_le : Real.logb 2 σ ≤ 5 * Real.logb 2 (B : ℝ) := by
        have h := Real.logb_le_logb_of_le one_lt_two hσ_pos hσ_lt_B5
        rw [Real.logb_pow] at h
        simpa using h
      have hconst_sp : constLowerBoundSpread k z (1 + ε) ≤ σ := by
        have h1 : constLowerBoundSpread k z (1 + ε) ≤ 5 * (k : ℝ) * (z : ℝ) :=
          constLowerBoundSpread_le_five_mul hk hz (by linarith)
        have hkz1 : (1 : ℝ) ≤ (k : ℝ) * (z : ℝ) := by exact_mod_cast Nat.mul_pos hk hz
        have hsq : (k : ℝ) * (z : ℝ) ≤ ((k : ℝ) * (z : ℝ)) ^ 2 := le_self_pow₀ hkz1 (by decide)
        have h2 : 5 * (k : ℝ) * (z : ℝ) ≤ (3 * (k : ℝ) * (z : ℝ)) ^ 2 := by
          linarith [show (3 * (k : ℝ) * (z : ℝ)) ^ 2 = 9 * ((k : ℝ) * (z : ℝ)) ^ 2 by ring]
        have h3 : (3 * (k : ℝ) * (z : ℝ)) ^ 2 ≤ (3 * (k : ℝ) * (z : ℝ) / ε) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h3kz_lt.le 2
        linarith
      obtain ⟨stream, t, hval, hsp, hcard⟩ :=
        theorem_lower_bound_constant_of_spread_le hk hz hW (by linarith) hconst_sp alg
      refine ⟨stream, t, hval, hsp, ?_⟩
      have hcard_R : (((k + 1) * (z + 1) : ℕ) : ℝ) ≤ ((alg.state stream t).card : ℝ) :=
        Nat.cast_le.2 hcard
      have hkz_le : (k : ℝ) * (z : ℝ) ≤ (((k + 1) * (z + 1) : ℕ) : ℝ) := by
        push_cast
        have h0 : (0 : ℝ) ≤ (k : ℝ) + (z : ℝ) + 1 := by positivity
        linarith
      have hfrac : 1 / (32 * Real.logb 2 (B : ℝ)) * (Real.logb 2 σ / ε) ≤ 1 := by
        have h1ε : 1 / ε ≤ 4 := (div_le_iff₀ hε0).2 (by linarith)
        have hmul : Real.logb 2 σ / ε ≤ 20 * Real.logb 2 (B : ℝ) := by
          have h1 : Real.logb 2 σ * (1 / ε) ≤ (5 * Real.logb 2 (B : ℝ)) * 4 :=
            mul_le_mul hlogσ_le h1ε (by positivity) (by positivity)
          have heq : Real.logb 2 σ / ε = Real.logb 2 σ * (1 / ε) := by ring
          linarith
        have heq : 1 / (32 * Real.logb 2 (B : ℝ)) * (Real.logb 2 σ / ε) =
            (Real.logb 2 σ / ε) / (32 * Real.logb 2 (B : ℝ)) := by ring
        rw [heq, div_le_one (by positivity)]
        linarith
      have hchain : 1 / (32 * Real.logb 2 (B : ℝ)) * ((k : ℝ) * (z : ℝ) * Real.logb 2 σ / ε) ≤
          (k : ℝ) * (z : ℝ) := by
        have heq : 1 / (32 * Real.logb 2 (B : ℝ)) * ((k : ℝ) * (z : ℝ) * Real.logb 2 σ / ε) =
            (k : ℝ) * (z : ℝ) * (1 / (32 * Real.logb 2 (B : ℝ)) * (Real.logb 2 σ / ε)) := by ring
        rw [heq]
        exact mul_le_of_le_one_right (by positivity) hfrac
      exact (hchain.trans hkz_le).trans hcard_R

end

end Papers.arxiv_2109_11853
