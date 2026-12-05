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

public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import Mathlib.Data.Fintype.Pi
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generating Functions for `` Summand Counts

Exact summand count `r(n)`, colored-composition count `s(n)` (OEIS A060801), and rational
generating functions (`OuvryPolychronakos.tex:365-379`) for Theorem `` from
Ouvry--Polychronakos (*Signed area enumeration for lattice walks*, `arXiv:2110.09394v3`), proved
under standard Lean axioms:

* `cocoSummandCount`, `cocoSummandCount_eq_card_piFinset`, and `coloredCompCount`: exact summand
  count `r(n)` of `` and the colored-composition sequence OEIS A060801.
* `coloredCompCount_powerSeries_eq` and `cocoSummandCount_powerSeries_eq`: rational generating
  functions `S(z) = (1 - z)^2 / (1 - 5z + 2z^2)` and
  `R(z) = z (1 - 4z + z^2) / ((1 - z)(1 - 5z + 2z^2))`.
* `cocoSummandCount_one` and `cocoSummandCount_two`: base values `r(1) = 1`, `r(2) = 2`.
-/

public section

namespace Papers.arxiv_2110_09394

/-! ### 1. Exact summand count `r(n)` and OEIS A060801 (`OuvryPolychronakos.tex:365-374`) -/

/-- Exact number `r(n)` of inner summands in Theorem ``
(`OuvryPolychronakos.tex:367`):
`∑_{l ∈ posCompositions n} ∏_{r < l.length - 2} (2 * l_{r+2} + 1)`. -/
def cocoSummandCount (n : ℕ) : ℕ :=
  ∑ l ∈ Combinatorics.posCompositions n,
    ∏ r : Fin (l.length - 2), (2 * l.getD (r.val + 2) 0 + 1)

/-- Definitional expansion of `cocoSummandCount`. -/
theorem cocoSummandCount_def (n : ℕ) :
    cocoSummandCount n =
      ∑ l ∈ Combinatorics.posCompositions n,
        ∏ r : Fin (l.length - 2), (2 * l.getD (r.val + 2) 0 + 1) := by
  rfl

/-- `cocoSummandCount n` equals the total number of inner `k`-tuples summed in
`SquareEnumeration.squareEnumSum` (``). -/
theorem cocoSummandCount_eq_card_piFinset (n : ℕ) :
    cocoSummandCount n =
      ∑ l ∈ Combinatorics.posCompositions n,
        (Fintype.piFinset
          (fun r : Fin (l.length - 2) ↦
            Finset.range (2 * l.getD (r.val + 2) 0 + 1))).card := by
  rw [cocoSummandCount_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Finset.card_range]

/-- Number `s(n)` of compositions of `n` in which every part `l_i` carries `2 l_i + 1` colors
(OEIS A060801, `OuvryPolychronakos.tex:370-374`), with `coloredCompCount 0 = 1`. -/
def coloredCompCount (n : ℕ) : ℕ :=
  if n = 0 then 1
  else ∑ l ∈ Combinatorics.posCompositions n, ∏ i : Fin l.length, (2 * l.getD i.val 0 + 1)

/-- Definitional expansion of `coloredCompCount`. -/
theorem coloredCompCount_def (n : ℕ) :
    coloredCompCount n =
      if n = 0 then 1
      else ∑ l ∈ Combinatorics.posCompositions n,
        ∏ i : Fin l.length, (2 * l.getD i.val 0 + 1) := by
  rfl

/-- At `n = 0`, `coloredCompCount 0 = 1`. -/
@[simp]
theorem coloredCompCount_zero : coloredCompCount 0 = 1 := by
  rfl

/-- Uniform composition-sum expression for `coloredCompCount n` valid for all `n : ℕ` (including
`n = 0`). -/
theorem coloredCompCount_eq_sum (n : ℕ) :
    coloredCompCount n =
      ∑ l ∈ Combinatorics.posCompositions n, ∏ i : Fin l.length, (2 * l.getD i.val 0 + 1) := by
  cases n with
  | zero => simp [coloredCompCount_def]
  | succ n => simp [coloredCompCount_def]

private theorem prod_fin_getD_eq_list_map_prod {α : Type*} [CommMonoid α] (f : ℕ → α)
    (l : List ℕ) :
    ∏ i : Fin l.length, f (l.getD i.val 0) = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Fin.prod_univ_succ, List.map_cons, List.prod_cons]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    rw [ih]

private theorem signed_prod_colored (l : List ℕ) :
    (-1 : ℚ) ^ l.length * (l.map fun k ↦ -((2 * k + 1 : ℕ) : ℚ)).prod =
      ((∏ i : Fin l.length, (2 * l.getD i.val 0 + 1) : ℕ) : ℚ) := by
  rw [← prod_fin_getD_eq_list_map_prod (fun k ↦ -((2 * k + 1 : ℕ) : ℚ)) l, Finset.prod_neg]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_prod]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Identification of `(coloredCompCount n : ℚ)` with
`Combinatorics.posCompositionSignedSum (fun k ↦ -((2 * k + 1 : ℕ) : ℚ)) n`. -/
theorem coloredCompCount_eq_posCompositionSignedSum (n : ℕ) :
    (coloredCompCount n : ℚ) =
      Combinatorics.posCompositionSignedSum (fun k ↦ -((2 * k + 1 : ℕ) : ℚ)) n := by
  rw [coloredCompCount_eq_sum, Combinatorics.posCompositionSignedSum_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun l _ ↦ (signed_prod_colored l).symm

/-! ### 2. Generating functions `S(z)` and `R(z)` (`OuvryPolychronakos.tex:372-379`) -/

private theorem coeff_X_mul (p : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * p) =
      if n = 0 then 0 else PowerSeries.coeff (n - 1) p := by
  rw [← pow_one (PowerSeries.X : PowerSeries ℚ), PowerSeries.coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · exfalso; omega
  · rfl
  · rfl
  · exfalso; omega

private theorem coeff_X_sq_mul (p : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ 2 * p) =
      if n ≤ 1 then 0 else PowerSeries.coeff (n - 2) p := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · exfalso; omega
  · rfl
  · rfl
  · exfalso; omega

private theorem coeff_natCast_mul_ps (c : ℕ) (p : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n ((c : PowerSeries ℚ) * p) = (c : ℚ) * PowerSeries.coeff n p := by
  rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul]

private theorem coeff_two_mul (p : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n ((2 : PowerSeries ℚ) * p) = 2 * PowerSeries.coeff n p :=
  coeff_natCast_mul_ps 2 p n

private theorem coeff_five_mul (p : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n ((5 : PowerSeries ℚ) * p) = 5 * PowerSeries.coeff n p :=
  coeff_natCast_mul_ps 5 p n

/-- Generating function identity for `coloredCompCount` (`OuvryPolychronakos.tex:373`, OEIS
A060801): `(1 - 5 X + 2 X^2) * S(X) = (1 - X)^2`. -/
theorem coloredCompCount_powerSeries_eq :
    (1 - 5 * PowerSeries.X + 2 * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n ↦ (coloredCompCount n : ℚ)) =
      (1 - PowerSeries.X) ^ 2 := by
  let y : ℕ → ℚ := fun k ↦ -((2 * k + 1 : ℕ) : ℚ)
  let Y : PowerSeries ℚ := PowerSeries.mk fun n ↦ if n = 0 then (1 : ℚ) else y n
  have hmk : PowerSeries.mk (fun n ↦ (coloredCompCount n : ℚ)) =
      PowerSeries.mk (Combinatorics.posCompositionSignedSum y) := by
    ext n
    simp only [PowerSeries.coeff_mk]
    exact coloredCompCount_eq_posCompositionSignedSum n
  have hinv : Y * PowerSeries.mk (Combinatorics.posCompositionSignedSum y) = 1 :=
    Combinatorics.one_add_mul_mk_posCompositionSignedSum y
  have hpoly : (1 - PowerSeries.X) ^ 2 * Y = 1 - 5 * PowerSeries.X + 2 * PowerSeries.X ^ 2 := by
    ext n
    have hsplit : (1 - PowerSeries.X) ^ 2 * Y =
        Y - 2 * (PowerSeries.X * Y) + PowerSeries.X ^ 2 * Y := by
      ring
    rw [hsplit]
    simp only [map_add, map_sub, coeff_two_mul, coeff_X_mul, coeff_X_sq_mul, coeff_five_mul,
      PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    rcases n with _ | _ | _ | k
    · simp [Y]
    · simp [Y, y]; norm_num
    · simp [Y, y]; norm_num
    · have h0 : k + 3 ≠ 0 := by omega
      have h1 : k + 3 ≠ 1 := by omega
      have h2 : k + 3 ≠ 2 := by omega
      have hle : ¬ (k + 3 ≤ 1) := by omega
      simp only [h0, ↓reduceIte, h1, h2, hle, PowerSeries.coeff_mk, Y, y]
      have ha : k + 3 - 1 ≠ 0 := by omega
      have hb : k + 3 - 2 ≠ 0 := by omega
      simp only [ha, ↓reduceIte, hb]
      push_cast
      ring
  calc
    (1 - 5 * PowerSeries.X + 2 * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n ↦ (coloredCompCount n : ℚ))
      = ((1 - PowerSeries.X) ^ 2 * Y) *
          PowerSeries.mk (Combinatorics.posCompositionSignedSum y) := by
          rw [hmk, hpoly]
    _ = (1 - PowerSeries.X) ^ 2 *
          (Y * PowerSeries.mk (Combinatorics.posCompositionSignedSum y)) := by
          ring
    _ = (1 - PowerSeries.X) ^ 2 := by
          rw [hinv, mul_one]

private theorem cocoSummandCount_eq_one_add_sum {n : ℕ} (hn : 1 ≤ n) :
    cocoSummandCount n =
      1 + ∑ l₁ ∈ Finset.Icc 1 n, ∑ l₂ ∈ Finset.Icc 1 (n - l₁),
        coloredCompCount (n - l₁ - l₂) := by
  let g : List ℕ → ℕ := fun l ↦ ∏ r : Fin (l.length - 2), (2 * l.getD (r.val + 2) 0 + 1)
  have h1 : cocoSummandCount n =
      ∑ l₁ ∈ Finset.Icc 1 n, ∑ L₁ ∈ Combinatorics.posCompositions (n - l₁), g (l₁ :: L₁) := by
    rw [cocoSummandCount_def]
    exact Combinatorics.sum_posCompositions_cons hn g
  have hterm : ∀ l₁ ∈ Finset.Icc 1 n,
      ∑ L₁ ∈ Combinatorics.posCompositions (n - l₁), g (l₁ :: L₁) =
        (if l₁ = n then 1 else 0) +
          ∑ l₂ ∈ Finset.Icc 1 (n - l₁), coloredCompCount (n - l₁ - l₂) := by
    intro l₁ hl₁
    rw [Finset.mem_Icc] at hl₁
    by_cases heq : l₁ = n
    · subst heq
      simp only [Nat.sub_self, Combinatorics.posCompositions_zero, Finset.sum_singleton,
        ↓reduceIte, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty, add_zero]
      dsimp only [g]
      simp
    · have hpos : 1 ≤ n - l₁ := by omega
      simp only [heq, ↓reduceIte, zero_add]
      rw [Combinatorics.sum_posCompositions_cons hpos]
      refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
      rw [coloredCompCount_eq_sum]
      refine Finset.sum_congr rfl fun L₂ _ ↦ ?_
      have hlen : (l₁ :: l₂ :: L₂).length - 2 = L₂.length := by simp
      refine Fintype.prod_equiv (finCongr hlen) _ _ fun r ↦ ?_
      rw [List.getD_cons_succ, List.getD_cons_succ]
      rfl
  rw [h1, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hsingle : (∑ l₁ ∈ Finset.Icc 1 n, if l₁ = n then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_Icc, hn]
  rw [hsingle]

/-- Generating function identity for `cocoSummandCount` (`OuvryPolychronakos.tex:377-379`):
`(1 - X) * (1 - 5 X + 2 X^2) * R(X) = X * (1 - 4 X + X^2)`, where `R(X) = ∑_{n ≥ 1} r(n) X^n`.
-/
theorem cocoSummandCount_powerSeries_eq :
    (1 - PowerSeries.X) * (1 - 5 * PowerSeries.X + 2 * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n ↦ if n = 0 then (0 : ℚ) else (cocoSummandCount n : ℚ)) =
      PowerSeries.X * (1 - 4 * PowerSeries.X + PowerSeries.X ^ 2) := by
  let Rser : PowerSeries ℚ :=
    PowerSeries.mk fun n ↦ if n = 0 then (0 : ℚ) else (cocoSummandCount n : ℚ)
  let Sser : PowerSeries ℚ := PowerSeries.mk fun n ↦ (coloredCompCount n : ℚ)
  let Z : PowerSeries ℚ := PowerSeries.mk fun n ↦ if n = 0 then (0 : ℚ) else (1 : ℚ)
  have hZX : (1 - PowerSeries.X) * Z = PowerSeries.X := by
    ext n
    rw [sub_mul, one_mul, map_sub, coeff_X_mul]
    rcases n with _ | _ | k
    · simp [Z]
    · simp [Z]
    · simp [Z, PowerSeries.coeff_X]
  have hmulZ : ∀ A : PowerSeries ℚ, ∀ m : ℕ,
      PowerSeries.coeff m (Z * A) =
        ∑ i ∈ Finset.Icc 1 m, PowerSeries.coeff (m - i) A := by
    intro A m
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i Z * PowerSeries.coeff j A)]
    cases m with
    | zero => simp [Z]
    | succ m =>
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (m + 1))]
      simp only [Z, PowerSeries.coeff_mk, ↓reduceIte, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hi0 : i ≠ 0 := by omega
      simp [hi0]
  have hRS : Rser = Z + Z ^ 2 * Sser := by
    ext n
    rw [map_add, sq, mul_assoc, hmulZ (Z * Sser) n]
    simp_rw [hmulZ Sser]
    cases n with
    | zero => simp [Rser, Z]
    | succ n =>
      have hn : 1 ≤ n + 1 := Nat.succ_pos n
      simp only [PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte, Rser, Z, Sser]
      have hnat := cocoSummandCount_eq_one_add_sum hn
      exact_mod_cast hnat
  have hS : (1 - 5 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * Sser = (1 - PowerSeries.X) ^ 2 :=
    coloredCompCount_powerSeries_eq
  have hrearr :
      (1 - PowerSeries.X) * Z ^ 2 * (1 - PowerSeries.X) ^ 2 =
        ((1 - PowerSeries.X) * Z) ^ 2 * (1 - PowerSeries.X) := by
    ring
  calc
    (1 - PowerSeries.X) * (1 - 5 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * Rser
      = (1 - PowerSeries.X) * (1 - 5 * PowerSeries.X + 2 * PowerSeries.X ^ 2) *
          (Z + Z ^ 2 * Sser) := by rw [hRS]
    _ = (1 - 5 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * Z) +
          (1 - PowerSeries.X) * Z ^ 2 *
            ((1 - 5 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * Sser) := by ring
    _ = (1 - 5 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * PowerSeries.X +
          (1 - PowerSeries.X) * Z ^ 2 * (1 - PowerSeries.X) ^ 2 := by rw [hZX, hS]
    _ = (1 - 5 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * PowerSeries.X +
          ((1 - PowerSeries.X) * Z) ^ 2 * (1 - PowerSeries.X) := by rw [hrearr]
    _ = PowerSeries.X * (1 - 4 * PowerSeries.X + PowerSeries.X ^ 2) := by rw [hZX]; ring

/-- Base value `r(1) = 1`. -/
theorem cocoSummandCount_one : cocoSummandCount 1 = 1 := by
  rw [cocoSummandCount_def, Combinatorics.posCompositions_one]
  simp

/-- Base value `r(2) = 2`. -/
theorem cocoSummandCount_two : cocoSummandCount 2 = 2 := by
  rw [cocoSummandCount_def, Combinatorics.posCompositions_two, Finset.sum_pair (by decide)]
  simp

end Papers.arxiv_2110_09394
