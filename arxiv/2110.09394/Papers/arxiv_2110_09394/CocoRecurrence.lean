module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephane Ouvry, Alexios P. Polychronakos,
   "Signed area enumeration for lattice walks", arXiv:2110.09394 (v3),
   https://arxiv.org/abs/2110.09394, DOI: https://doi.org/10.48550/arXiv.2110.09394. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09394.CocoCounts

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Recurrence and Initial Values for `` Summand Counts

Exact integer and natural-number recurrence (`OuvryPolychronakos.tex:369, 380`) for
`cocoSummandCount` from Ouvry--Polychronakos (*Signed area enumeration for lattice walks*,
`arXiv:2110.09394v3`), proved under standard Lean axioms:

* `cocoSummandCount_rec_int`, `cocoSummandCount_rec`, and `cocoSummandCount_initial_values`:
  recurrence `r(n + 2) = 5 r(n + 1) - 2 r(n) - 2` (`n ≥ 1`) and initial values
  `[1, 2, 6, 24, 106, 480, 2186, 9968, 45466]`.
-/

public section

namespace Papers.arxiv_2110_09394

private theorem coeff_X_mul_ps (p : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * p) =
      if n = 0 then 0 else PowerSeries.coeff (n - 1) p := by
  rw [← pow_one (PowerSeries.X : PowerSeries ℚ), PowerSeries.coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · exfalso; omega
  · rfl
  · rfl
  · exfalso; omega

private theorem coeff_X_sq_mul_ps (p : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ 2 * p) =
      if n ≤ 1 then 0 else PowerSeries.coeff (n - 2) p := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · exfalso; omega
  · rfl
  · rfl
  · exfalso; omega

private theorem coeff_natCast_mul_ps' (c : ℕ) (p : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n ((c : PowerSeries ℚ) * p) = (c : ℚ) * PowerSeries.coeff n p := by
  rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul]

private theorem coeff_two_mul_ps (p : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n ((2 : PowerSeries ℚ) * p) = 2 * PowerSeries.coeff n p :=
  coeff_natCast_mul_ps' 2 p n

private theorem coeff_four_mul_ps (p : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n ((4 : PowerSeries ℚ) * p) = 4 * PowerSeries.coeff n p :=
  coeff_natCast_mul_ps' 4 p n

private theorem coeff_five_mul_ps (p : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n ((5 : PowerSeries ℚ) * p) = 5 * PowerSeries.coeff n p :=
  coeff_natCast_mul_ps' 5 p n

/-- Integer recurrence for `cocoSummandCount` (`OuvryPolychronakos.tex:380`):
`(r(n + 2) : ℤ) = 5 * r(n + 1) - 2 * r(n) - 2` for all `n ≥ 1`. -/
theorem cocoSummandCount_rec_int {n : ℕ} (hn : 1 ≤ n) :
    (cocoSummandCount (n + 2) : ℤ) =
      5 * (cocoSummandCount (n + 1) : ℤ) - 2 * (cocoSummandCount n : ℤ) - 2 := by
  let Rser : PowerSeries ℚ :=
    PowerSeries.mk fun m ↦ if m = 0 then (0 : ℚ) else (cocoSummandCount m : ℚ)
  let Qser : PowerSeries ℚ := (1 - 5 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * Rser
  have hQeq : (1 - PowerSeries.X) * Qser =
      PowerSeries.X * (1 - 4 * PowerSeries.X + PowerSeries.X ^ 2) := by
    dsimp only [Qser]
    rw [← mul_assoc]
    exact cocoSummandCount_powerSeries_eq
  have hpolyR :
      (PowerSeries.X : PowerSeries ℚ) * (1 - 4 * PowerSeries.X + PowerSeries.X ^ 2) =
        PowerSeries.X - 4 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
    ring
  have hcoeffQ : ∀ m : ℕ,
      PowerSeries.coeff m Qser - (if m = 0 then 0 else PowerSeries.coeff (m - 1) Qser) =
        PowerSeries.coeff m (PowerSeries.X - 4 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) := by
    intro m
    have h1 := congrArg (PowerSeries.coeff m) (hQeq.trans hpolyR)
    rw [sub_mul, one_mul, map_sub, coeff_X_mul_ps] at h1
    exact h1
  have hq0 : PowerSeries.coeff 0 Qser = 0 := by
    simpa using hcoeffQ 0
  have hq1 : PowerSeries.coeff 1 Qser = 1 := by
    have h := hcoeffQ 1
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, hq0, sub_zero, map_add, map_sub,
      PowerSeries.coeff_X, coeff_four_mul_ps, PowerSeries.coeff_X_pow] at h
    norm_num at h
    exact h
  have hq2 : PowerSeries.coeff 2 Qser = -3 := by
    have h := hcoeffQ 2
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub, hq1, map_add, map_sub,
      PowerSeries.coeff_X, coeff_four_mul_ps, PowerSeries.coeff_X_pow] at h
    norm_num at h
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    norm_num
  have hq3 : PowerSeries.coeff 3 Qser = -2 := by
    have h := hcoeffQ 3
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub, hq2, map_add, map_sub,
      PowerSeries.coeff_X, coeff_four_mul_ps, PowerSeries.coeff_X_pow] at h
    norm_num at h
    rw [eq_sub_of_add_eq h]
    norm_num
  have hq_ge3 : ∀ k : ℕ, PowerSeries.coeff (k + 3) Qser = -2 := by
    intro k
    induction k with
    | zero => exact hq3
    | succ k ih =>
      have h := hcoeffQ (k + 4)
      have hne : k + 4 ≠ 0 := by omega
      have h1 : k + 4 ≠ 1 := by omega
      have h2 : k + 4 ≠ 2 := by omega
      have h3 : k + 4 ≠ 3 := by omega
      simp only [hne, ↓reduceIte, show k + 4 - 1 = k + 3 by omega, ih,
        map_add, map_sub, PowerSeries.coeff_X, coeff_four_mul_ps, PowerSeries.coeff_X_pow,
        h1, h2, h3] at h
      norm_num at h
      rw [show k + 1 + 3 = k + 4 by omega, eq_neg_of_add_eq_zero_left h]
  have hQn : PowerSeries.coeff (n + 2) Qser = -2 := by
    rw [show n + 2 = (n - 1) + 3 by omega]
    exact hq_ge3 (n - 1)
  have hQexpand : Qser =
      Rser - 5 * (PowerSeries.X * Rser) + 2 * (PowerSeries.X ^ 2 * Rser) := by
    dsimp only [Qser]; ring
  have hQn2 := congrArg (PowerSeries.coeff (n + 2)) hQexpand
  rw [hQn, map_add, map_sub, coeff_five_mul_ps, coeff_two_mul_ps, coeff_X_mul_ps,
    coeff_X_sq_mul_ps] at hQn2
  have hn0 : n ≠ 0 := by omega
  have hn1 : n + 1 ≠ 0 := by omega
  have hn2 : n + 2 ≠ 0 := by omega
  have hle : ¬ (n + 2 ≤ 1) := by omega
  simp only [hn2, ↓reduceIte, hn1, hle,
    show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega, PowerSeries.coeff_mk,
    Rser, hn0] at hQn2
  have hrat : ((cocoSummandCount (n + 2) : ℤ) : ℚ) =
      ((5 * (cocoSummandCount (n + 1) : ℤ) - 2 * (cocoSummandCount n : ℤ) - 2 : ℤ) : ℚ) := by
    push_cast
    calc
      (cocoSummandCount (n + 2) : ℚ)
        = (cocoSummandCount (n + 2) : ℚ) - 5 * (cocoSummandCount (n + 1) : ℚ) +
            2 * (cocoSummandCount n : ℚ) +
            (5 * (cocoSummandCount (n + 1) : ℚ) - 2 * (cocoSummandCount n : ℚ)) := by ring
      _ = -2 + (5 * (cocoSummandCount (n + 1) : ℚ) - 2 * (cocoSummandCount n : ℚ)) := by
            rw [← hQn2]
      _ = 5 * (cocoSummandCount (n + 1) : ℚ) - 2 * (cocoSummandCount n : ℚ) - 2 := by ring
  exact Int.cast_injective hrat

/-- Natural-number recurrence for `cocoSummandCount` (`OuvryPolychronakos.tex:380`):
`r(n + 2) = 5 * r(n + 1) - 2 * r(n) - 2` for all `n ≥ 1`. -/
theorem cocoSummandCount_rec {n : ℕ} (hn : 1 ≤ n) :
    cocoSummandCount (n + 2) =
      5 * cocoSummandCount (n + 1) - 2 * cocoSummandCount n - 2 := by
  have hZ := cocoSummandCount_rec_int hn
  omega

/-- First nine values of `cocoSummandCount` (`OuvryPolychronakos.tex:369`):
`(r(n))_{n = 1}^9 = (1, 2, 6, 24, 106, 480, 2186, 9968, 45466)`. -/
theorem cocoSummandCount_initial_values :
    [1, 2, 3, 4, 5, 6, 7, 8, 9].map cocoSummandCount =
      [1, 2, 6, 24, 106, 480, 2186, 9968, 45466] := by
  have h1 := cocoSummandCount_one
  have h2 := cocoSummandCount_two
  have h3 : cocoSummandCount 3 = 6 := by rw [cocoSummandCount_rec (by decide : 1 ≤ 1), h2, h1]
  have h4 : cocoSummandCount 4 = 24 := by rw [cocoSummandCount_rec (by decide : 1 ≤ 2), h3, h2]
  have h5 : cocoSummandCount 5 = 106 := by rw [cocoSummandCount_rec (by decide : 1 ≤ 3), h4, h3]
  have h6 : cocoSummandCount 6 = 480 := by rw [cocoSummandCount_rec (by decide : 1 ≤ 4), h5, h4]
  have h7 : cocoSummandCount 7 = 2186 := by rw [cocoSummandCount_rec (by decide : 1 ≤ 5), h6, h5]
  have h8 : cocoSummandCount 8 = 9968 := by rw [cocoSummandCount_rec (by decide : 1 ≤ 6), h7, h6]
  have h9 : cocoSummandCount 9 = 45466 := by rw [cocoSummandCount_rec (by decide : 1 ≤ 7), h8, h7]
  simp only [List.map_cons, List.map_nil, h1, h2, h3, h4, h5, h6, h7, h8, h9]

end Papers.arxiv_2110_09394
