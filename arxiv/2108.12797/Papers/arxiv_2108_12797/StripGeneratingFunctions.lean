module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Lattice paths with
   infinitely many down steps -- the negative boundary model", arXiv:2108.12797 (v1),
   https://arxiv.org/abs/2108.12797. Original paper copyright (c) 2021 Helmut Prodinger, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2108_12797.PowerSeriesParam
public import Papers.arxiv_2108_12797.StripMatrix

/-!
# Strip Generating Functions, Boundary-Removal Limits, and the Negative-Boundary Model

Formalization of Section 3 generating functions, boundary-removal limits, and negative-boundary
identities from Helmut Prodinger, *Lattice paths with infinitely many down steps -- the negative
boundary model* (`arXiv:2108.12797v1`, `main.tex`, lines 171–211
and 266–334):

1. **Strip linear system & closed forms**: proves the strip linear system for `deutschStripGF`
   and its `deutschSubstSeries R`-substituted form, deriving closed formulas over `[CommRing R]` in
   units form and over `[Field K]` in `LaurentSeries K`, plus Cramer's ratio `D(m; t, j) / D_m`.
2. **Upper-boundary removal (`m → ∞`)**: defines `deutschHalfPlaneSolUnits`, proves
   `(deutschNonnegGF R t j).subst (deutschSubstSeries R) = deutschHalfPlaneSolUnits R t j` over any
   `[CommRing R]`, deduces `LaurentSeries K` fractions, and proves `m → ∞` convergence in
   `PowerSeries.WithPiTopology`.
3. **Negative-boundary strip `[-t, h]`, discrepancy witness, and `t, h → ∞` limits**: proves the
   repaired generating functions on `[-t, h]` (with `(1 + v) ^ (-i - 2)` for `i < 0`), refutes the
   printed `(1 + v) ^ (i - 2)` exponent at `(t, h, i) = (1, 0, -1)` in `LaurentSeries ℚ`, and
   establishes `h → ∞`, `t → ∞`, and unconstrained `(t, h) → ∞` walk limits (`deutschWalkCount`,
   `deutschWalkGF`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2108_12797`:
- **Strip linear system & closed forms**: `deutschStripMatrix_mulVec_deutschStripGF`,
  `deutschStripMatrix_mulVec_subst_deutschStripGF`, `subst_deutschStripGF_eq_deutschStripSolUnits`,
  `subst_deutschStripGF_lt_units`, `subst_deutschStripGF_ge_units`, `coe_subst_deutschStripGF_lt`,
  `coe_subst_deutschStripGF_ge`, `coe_subst_deutschStripGF_eq_cramer_div`.
- **Upper-boundary removal (`m → ∞`)**: `deutschHalfPlaneSolUnits`, `deutschHalfPlaneSolUnits_def`,
  `deutschHalfPlaneSolUnits_lt`, `deutschHalfPlaneSolUnits_ge`,
  `subst_deutschNonnegGF_eq_deutschHalfPlaneSolUnits`, `coe_subst_deutschNonnegGF_lt`,
  `coe_subst_deutschNonnegGF_ge`, `coe_subst_deutschNonnegGF_zero_left`,
  `coe_subst_deutschNonnegGF_zero_right`, `tendsto_deutschStripGF_atTop`,
  `tendsto_subst_deutschStripGF_atTop`.
- **Negative-boundary strip `[-t, h]`**: `subst_deutschNegStripGF_lt_zero_units`,
  `subst_deutschNegStripGF_ge_zero_units`, `coe_subst_deutschNegStripGF_lt_zero`,
  `coe_subst_deutschNegStripGF_ge_zero`, `deutschNegStripGF_printed_lt_zero_counterexample`.
- **Boundary-removal limits & unconstrained Deutsch walks**: `deutschWalkCount`,
  `deutschWalkCount_def`, `deutschWalkGF`, `deutschWalkGF_def`, `coeff_deutschWalkGF`,
  `inStrip_of_final_eq_of_le`, `deutschNegStripCount_eq_deutschWalkCount_of_le`,
  `coeff_deutschNegStripGF_eq_coeff_deutschNonnegGF_of_le`,
  `tendsto_deutschNegStripGF_atTop_right`, `tendsto_subst_deutschNegStripGF_atTop_right`,
  `deutschUpperBoundSolUnits`, `deutschUpperBoundSolUnits_def`,
  `deutschUpperBoundSolUnits_lt_zero`, `deutschUpperBoundSolUnits_ge_zero`,
  `tendsto_subst_deutschNegStripGF_atTop_left`, `deutschWalkSolUnits`, `deutschWalkSolUnits_def`,
  `deutschWalkSolUnits_lt_zero`, `deutschWalkSolUnits_ge_zero`,
  `subst_deutschWalkGF_eq_deutschWalkSolUnits`, `tendsto_deutschNegStripGF_diag_atTop`,
  `tendsto_subst_deutschNegStripGF_diag_atTop`, `coe_subst_deutschWalkGF_lt_zero`,
  `coe_subst_deutschWalkGF_ge_zero`, `coeff_two_deutschStripSolUnits_four_two_one`.

## Source correspondence

- `main.tex` (`arXiv:2108.12797v1`, Section 3):
  - Strip linear system (lines 172–209): `deutschStripMatrix_mulVec_deutschStripGF`,
    `deutschStripMatrix_mulVec_subst_deutschStripGF`.
  - Cramer ratio and strip `[0, m - 1]` generating functions (lines 268–277, 307–318):
    `subst_deutschStripGF_eq_deutschStripSolUnits`, `coe_subst_deutschStripGF_lt`,
    `coe_subst_deutschStripGF_ge`, `coe_subst_deutschStripGF_eq_cramer_div`.
  - Upper-boundary removal `m → ∞` and half-plane formulas (lines 284–305):
    `deutschHalfPlaneSolUnits`, `subst_deutschNonnegGF_eq_deutschHalfPlaneSolUnits`,
    `coe_subst_deutschNonnegGF_lt`, `coe_subst_deutschNonnegGF_ge`,
    `coe_subst_deutschNonnegGF_zero_left`, `coe_subst_deutschNonnegGF_zero_right`,
    `tendsto_deutschStripGF_atTop`, `tendsto_subst_deutschStripGF_atTop`.
  - Negative-boundary strip `[-t, h]` and `t → ∞` / `h → ∞` limits (lines 319–333):
    `coe_subst_deutschNegStripGF_lt_zero`, `coe_subst_deutschNegStripGF_ge_zero`,
    `deutschNegStripGF_printed_lt_zero_counterexample`, `tendsto_deutschNegStripGF_atTop_right`,
    `tendsto_subst_deutschNegStripGF_atTop_left`, `tendsto_deutschNegStripGF_diag_atTop`,
    `coe_subst_deutschWalkGF_lt_zero`, `coe_subst_deutschWalkGF_ge_zero`.

## Formalization Notes

- In `main.tex` (`arXiv:2108.12797v1`, line 325), the `i < 0`
  branch of the negative-boundary strip generating function prints `(1 + v)^{i - 2}` instead of
  `(1 + v)^{-i - 2}` (since `t - j - 2 = -i - 2` under `i = j - t`). At `t = 1`, `h = 0`, `i = -1`,
  the repaired formula (`coe_subst_deutschNegStripGF_lt_zero`) and the printed expression disagree
  in `LaurentSeries ℚ` (`deutschNegStripGF_printed_lt_zero_counterexample`).
-/

namespace Papers.arxiv_2108_12797

@[expose] public section

open Matrix

/-! ### 1. Strip generating-function linear system -/

/-- The univariate generating functions `deutschStripGF R m t j` of Deutsch paths in `[0, m - 1]`
starting at height `t < m` satisfy the strip linear system
`deutschStripMatrix m X *ᵥ φ = Pi.single ⟨t, ht⟩ 1` over any commutative ring `R`. -/
theorem deutschStripMatrix_mulVec_deutschStripGF {R : Type*} [CommRing R] {m t : ℕ}
    (ht : t < m) :
    deutschStripMatrix m (PowerSeries.X : PowerSeries R) *ᵥ
        (fun j : Fin m ↦ deutschStripGF R m t j) =
      Pi.single ⟨t, ht⟩ 1 := by
  ext i n
  rw [Matrix.mulVec, dotProduct, map_sum]
  cases n with
  | zero =>
    have hsum :
        (∑ j : Fin m, (PowerSeries.coeff 0)
            (deutschStripMatrix m (PowerSeries.X : PowerSeries R) i j * deutschStripGF R m t j)) =
          (PowerSeries.coeff 0) (deutschStripGF R m t i) := by
      rw [Finset.sum_eq_single i]
      · rw [deutschStripMatrix_diag, one_mul]
      · intro j _ hji
        rw [deutschStripMatrix_apply, ite_eq_right (fun h ↦ hji (Fin.ext h.symm))]
        split_ifs <;> simp
      · exact fun hmem ↦ absurd (Finset.mem_univ i) hmem
    rw [hsum, coeff_deutschStripGF, deutschStripCount_zero]
    by_cases hti : i = ⟨t, ht⟩
    · subst hti; simp [ht]
    · rw [Pi.single_eq_of_ne hti, map_zero,
        ite_eq_right (fun h ↦ hti (Fin.ext h.1.symm)), Nat.cast_zero]
  | succ n =>
    have hterm (j : Fin m) :
        (PowerSeries.coeff (n + 1))
            (deutschStripMatrix m (PowerSeries.X : PowerSeries R) i j * deutschStripGF R m t j) =
          (if (i : ℕ) = j then (deutschStripCount m t j (n + 1) : R) else 0) +
            (if (i : ℕ) = (j : ℕ) + 1 then -(deutschStripCount m t j n : R) else 0) +
            (if (i : ℕ) < j then -(deutschStripCount m t j n : R) else 0) := by
      rw [deutschStripMatrix_apply]
      by_cases h1 : (i : ℕ) = j
      · simp [h1]
      · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
        · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2,
            ite_eq_right (by omega)]; simp
        · by_cases h3 : (i : ℕ) < j <;> simp [h1, h2, h3]
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : (∑ x : Fin m, if (i : ℕ) = x then (deutschStripCount m t x (n + 1) : R) else 0) =
        deutschStripCount m t i (n + 1) := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ ite_eq_right (fun h ↦ hj (Fin.ext h.symm)))
        (fun h ↦ absurd (Finset.mem_univ i) h), ite_eq_left rfl]
    have h2 : (∑ j : Fin m, if (i : ℕ) = (j : ℕ) + 1 then -(deutschStripCount m t j n : R) else 0) =
        -(if 0 < (i : ℕ) then (deutschStripCount m t ((i : ℕ) - 1) n : R) else 0) := by
      by_cases hi0 : 0 < (i : ℕ)
      · let im1 : Fin m := ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
        rw [ite_eq_left hi0, Finset.sum_eq_single im1
          (fun j _ hj ↦ ite_eq_right (fun h ↦ hj (Fin.ext (by simp [im1]; omega))))
          (fun h ↦ absurd (Finset.mem_univ im1) h), ite_eq_left (by simp [im1]; omega)]
      · rw [ite_eq_right hi0, neg_zero]; exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)
    have h3 : (∑ j : Fin m, if (i : ℕ) < j then -(deutschStripCount m t j n : R) else 0) =
        -∑ k ∈ Finset.Ico ((i : ℕ) + 1) m, (deutschStripCount m t k n : R) := by
      rw [← Finset.sum_filter, Finset.sum_neg_distrib]
      exact congrArg Neg.neg (Finset.sum_bij (fun (j : Fin m) _ ↦ (j : ℕ))
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hj).2; omega, j.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by change (i : ℕ) < k; have := (Finset.mem_Ico.mp hk).1; omega⟩, rfl⟩) (fun _ _ ↦ rfl))
    have hrhs : (PowerSeries.coeff (n + 1))
        ((Pi.single ⟨t, ht⟩ (1 : PowerSeries R) : Fin m → _) i) = 0 := by
      by_cases hti : i = ⟨t, ht⟩
      · subst hti; simp
      · rw [Pi.single_eq_of_ne hti, map_zero]
    rw [h1, h2, h3, hrhs, deutschStripCount_succ m t i.1 n i.isLt, Nat.cast_add, Nat.cast_sum]
    by_cases hi0 : 0 < (i : ℕ)
    · rw [ite_eq_left hi0, ite_eq_left hi0]; ring
    · rw [ite_eq_right hi0, ite_eq_right hi0, Nat.cast_zero]; ring

/-- After substituting `deutschSubstSeries R` (`z = X / (1 + X + X ^ 2)`), the strip generating
functions satisfy `deutschStripMatrix m (deutschSubstSeries R) *ᵥ φ = Pi.single ⟨t, ht⟩ 1`. -/
theorem deutschStripMatrix_mulVec_subst_deutschStripGF {R : Type*} [CommRing R] {m t : ℕ}
    (ht : t < m) :
    deutschStripMatrix m (deutschSubstSeries R) *ᵥ
        (fun j : Fin m ↦ (deutschStripGF R m t j).subst (deutschSubstSeries R)) =
      Pi.single ⟨t, ht⟩ 1 := by
  let φ : PowerSeries R →+* PowerSeries R := (deutschSubstAlgHom R).toRingHom
  funext i
  have hrow := congrArg φ (congrFun (deutschStripMatrix_mulVec_deutschStripGF (R := R) ht) i)
  rw [Matrix.mulVec, dotProduct, map_sum] at hrow
  have hmat : (deutschStripMatrix m (PowerSeries.X : PowerSeries R)).map φ =
      deutschStripMatrix m (deutschSubstSeries R) := by
    rw [map_deutschStripMatrix]
    exact congrArg (deutschStripMatrix m) ((deutschSubstAlgHom_apply PowerSeries.X).trans
      (PowerSeries.subst_X (hasSubst_deutschSubstSeries R)))
  have hlhs : (∑ j : Fin m,
        φ (deutschStripMatrix m (PowerSeries.X : PowerSeries R) i j * deutschStripGF R m t j)) =
      (deutschStripMatrix m (deutschSubstSeries R) *ᵥ
        fun j : Fin m ↦ (deutschStripGF R m t j).subst (deutschSubstSeries R)) i := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hentry : φ (deutschStripMatrix m (PowerSeries.X : PowerSeries R) i j) =
        deutschStripMatrix m (deutschSubstSeries R) i j := by rw [← hmat]; rfl
    rw [map_mul, hentry]
    exact congrArg _ (deutschSubstAlgHom_apply _)
  have hrhs : φ ((Pi.single ⟨t, ht⟩ (1 : PowerSeries R) : Fin m → PowerSeries R) i) =
      (Pi.single ⟨t, ht⟩ (1 : PowerSeries R) : Fin m → PowerSeries R) i := by
    by_cases hti : i = ⟨t, ht⟩ <;> [subst hti; skip] <;> simp [Pi.single_eq_of_ne, *]
  rwa [hlhs, hrhs] at hrow

/-! ### 2. Strip `[0, m - 1]` generating functions and Cramer ratio -/

/-- Over any commutative ring `R`, substituting `deutschSubstSeries R` into the strip generating
function `deutschStripGF R m t j` yields the explicit units solution `deutschStripSolUnits`. -/
theorem subst_deutschStripGF_eq_deutschStripSolUnits {R : Type*} [CommRing R] {m t : ℕ}
    (ht : t < m) (j : Fin m) :
    (deutschStripGF R m t j).subst (deutschSubstSeries R) =
      deutschStripSolUnits m t PowerSeries.X (oneAddXUnit R) (oneSubXUnit R)
        (oneSubXPowUnit R (by omega : 1 ≤ m + 2)) j :=
  congrFun (eq_deutschStripSolUnits_of_mulVec_eq ht (deutschSubstSeries_mul_trinom R)
    (val_oneAddXUnit R) (val_oneSubXUnit R) (val_oneSubXPowUnit R (by omega : 1 ≤ m + 2))
    (deutschStripMatrix_mulVec_subst_deutschStripGF (R := R) ht)) j

/-- Explicit `PowerSeries R` units formula for
`(deutschStripGF R m t j).subst (deutschSubstSeries R)` in the lower regime `j < t < m`. -/
theorem subst_deutschStripGF_lt_units {R : Type*} [CommRing R] {m t j : ℕ}
    (ht : t < m) (hjt : j < t) :
    (deutschStripGF R m t j).subst (deutschSubstSeries R) =
      (((oneAddXUnit R) ^ ((t : ℤ) - j - 2) : (PowerSeries R)ˣ) : PowerSeries R) *
        (1 - PowerSeries.X ^ (j + 1)) * PowerSeries.X * (1 - PowerSeries.X ^ (m - t)) *
        (1 + PowerSeries.X + PowerSeries.X ^ 2) * (↑(oneSubXUnit R)⁻¹ : PowerSeries R) *
        (↑(oneSubXPowUnit R (by omega : 1 ≤ m + 2))⁻¹ : PowerSeries R) := by
  let jFin : Fin m := ⟨j, Nat.lt_trans hjt ht⟩
  have heq := subst_deutschStripGF_eq_deutschStripSolUnits (R := R) ht jFin
  rwa [deutschStripSolUnits_lt t PowerSeries.X _ _ _ (show (jFin : ℕ) < t from hjt)] at heq

/-- Explicit `PowerSeries R` units formula for
`(deutschStripGF R m t j).subst (deutschSubstSeries R)` in the upper regime `t ≤ j < m`. -/
theorem subst_deutschStripGF_ge_units {R : Type*} [CommRing R] {m t j : ℕ}
    (ht : t < m) (hjm : j < m) (htj : t ≤ j) :
    (deutschStripGF R m t j).subst (deutschSubstSeries R) =
      PowerSeries.X ^ (j - t) * (1 - PowerSeries.X ^ (t + 2)) *
        (1 - PowerSeries.X ^ (1 + m - j)) * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
        (↑(oneSubXUnit R)⁻¹ : PowerSeries R) *
        (((oneAddXUnit R) ^ (-((j : ℤ) - t + 2)) : (PowerSeries R)ˣ) : PowerSeries R) *
        (↑(oneSubXPowUnit R (by omega : 1 ≤ m + 2))⁻¹ : PowerSeries R) := by
  let jFin : Fin m := ⟨j, hjm⟩
  have heq := subst_deutschStripGF_eq_deutschStripSolUnits (R := R) ht jFin
  rwa [deutschStripSolUnits_ge t PowerSeries.X _ _ _ (show t ≤ (jFin : ℕ) from htj)] at heq

/-- Over any field `K`, coercing `(deutschStripGF K m t j).subst (deutschSubstSeries K)` into
`LaurentSeries K` for `j < t < m` gives the closed rational fraction in
`v = ((PowerSeries.X : PowerSeries K) : LaurentSeries K)`. -/
theorem coe_subst_deutschStripGF_lt {K : Type*} [Field K] {m t j : ℕ}
    (ht : t < m) (hjt : j < t) :
    (((deutschStripGF K m t j).subst (deutschSubstSeries K) : PowerSeries K) : LaurentSeries K) =
      let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
      (1 + v) ^ ((t : ℤ) - j - 2) * (1 - v ^ (j + 1)) * v * (1 - v ^ (m - t)) *
        (1 + v + v ^ 2) / ((1 - v) * (1 - v ^ (m + 2))) := by
  rw [subst_deutschStripGF_lt_units ht hjt]
  dsimp only
  simp only [PowerSeries.coe_mul, coe_powerSeries_unit_zpow, coe_powerSeries_unit_inv,
    val_oneAddXUnit, val_oneSubXUnit, val_oneSubXPowUnit, PowerSeries.coe_add,
    PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_pow, div_eq_mul_inv, mul_inv]
  ring

/-- Over any field `K`, coercing `(deutschStripGF K m t j).subst (deutschSubstSeries K)` into
`LaurentSeries K` for `t ≤ j < m` gives the closed rational fraction in
`v = ((PowerSeries.X : PowerSeries K) : LaurentSeries K)`. -/
theorem coe_subst_deutschStripGF_ge {K : Type*} [Field K] {m t j : ℕ}
    (ht : t < m) (hjm : j < m) (htj : t ≤ j) :
    (((deutschStripGF K m t j).subst (deutschSubstSeries K) : PowerSeries K) : LaurentSeries K) =
      let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
      v ^ (j - t) * (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - j)) * (1 + v + v ^ 2) /
        ((1 - v) * (1 + v) ^ (j - t + 2) * (1 - v ^ (m + 2))) := by
  rw [subst_deutschStripGF_ge_units ht hjm htj]
  dsimp only
  let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
  simp only [PowerSeries.coe_mul, coe_powerSeries_unit_zpow, coe_powerSeries_unit_inv,
    val_oneAddXUnit, val_oneSubXUnit, val_oneSubXPowUnit, PowerSeries.coe_add,
    PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_pow]
  have hpow : (1 + v) ^ (-((j : ℤ) - t + 2)) = ((1 + v) ^ (j - t + 2))⁻¹ := by
    rw [zpow_neg, show (j : ℤ) - t + 2 = ((j - t + 2 : ℕ) : ℤ) by omega, zpow_natCast]
  change v ^ (j - t) * (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - j)) * (1 + v + v ^ 2) *
      (1 - v)⁻¹ * (1 + v) ^ (-((j : ℤ) - t + 2)) * (1 - v ^ (m + 2))⁻¹ =
    v ^ (j - t) * (1 - v ^ (t + 2)) * (1 - v ^ (1 + m - j)) * (1 + v + v ^ 2) /
      ((1 - v) * (1 + v) ^ (j - t + 2) * (1 - v ^ (m + 2)))
  rw [hpow, div_eq_mul_inv, mul_inv, mul_inv]; ring

/-- Over any field `K`, the substituted strip generating function in `LaurentSeries K` equals
Cramer's determinant ratio `D(m; t, j) / D_m` at `z = v / (1 + v + v ^ 2)`. -/
theorem coe_subst_deutschStripGF_eq_cramer_div {K : Type*} [Field K] {m t : ℕ}
    (ht : t < m) (j : Fin m) :
    (((deutschStripGF K m t j.1).subst (deutschSubstSeries K) : PowerSeries K) : LaurentSeries K) =
      let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
      let z : LaurentSeries K := v / (1 + v + v ^ 2)
      ((deutschStripMatrix m z).updateCol j (Pi.single ⟨t, ht⟩ 1)).det /
        (deutschStripMatrix m z).det := by
  dsimp only
  let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
  let z : LaurentSeries K := v / (1 + v + v ^ 2)
  have hv1 := laurent_one_sub_X_ne_zero K
  have hv2 := laurent_one_add_X_ne_zero K
  have hv3 := laurent_trinom_X_ne_zero K
  have hv4 := laurent_one_sub_X_pow_ne_zero K (by omega : 1 ≤ m + 2)
  have hdet_ne : (deutschStripMatrix m z).det ≠ 0 := by
    rw [det_deutschStripMatrix_div m hv1 hv2 hv3 rfl]
    exact mul_ne_zero (div_ne_zero (zpow_ne_zero _ hv2) (pow_ne_zero _ hv3)) (div_ne_zero hv4 hv1)
  rw [det_updateCol_deutschStripMatrix_eq_det_mul_deutschStripSolUnits ht (div_mul_cancel₀ v hv3)
      (uAdd := Units.mk0 (1 + v) hv2) (uSub := Units.mk0 (1 - v) hv1)
      (uCyc := Units.mk0 (1 - v ^ (m + 2)) hv4) rfl rfl rfl j,
    mul_div_cancel_left₀ _ hdet_ne]
  by_cases hjt : (j : ℕ) < t
  · rw [coe_subst_deutschStripGF_lt ht hjt, deutschStripSolUnits_lt t v _ _ _ hjt]
    dsimp only
    simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_inv_eq_inv_val,
      div_eq_mul_inv, mul_inv]; ring
  · have htj : t ≤ (j : ℕ) := Nat.not_lt.mp hjt
    rw [coe_subst_deutschStripGF_ge ht j.isLt htj, deutschStripSolUnits_ge t v _ _ _ htj]
    dsimp only
    simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_inv_eq_inv_val]
    rw [zpow_neg, show (j : ℤ) - t + 2 = (((j : ℕ) - t + 2 : ℕ) : ℤ) by omega, zpow_natCast,
      div_eq_mul_inv, mul_inv, mul_inv]; ring

/-! ### 3. Removing the upper boundary (`m → ∞` limits and half-plane generating function) -/

/-- Explicit `PowerSeries R` units formula for the substituted nonnegative half-plane generating
function `(deutschNonnegGF R t j).subst (deutschSubstSeries R)` obtained by removing the upper
strip boundary (`m → ∞`). -/
noncomputable def deutschHalfPlaneSolUnits (R : Type*) [CommRing R] (t j : ℕ) : PowerSeries R :=
  if j < t then
    (((oneAddXUnit R) ^ ((t : ℤ) - j - 2) : (PowerSeries R)ˣ) : PowerSeries R) *
      (1 - PowerSeries.X ^ (j + 1)) * PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
      (↑(oneSubXUnit R)⁻¹ : PowerSeries R)
  else
    PowerSeries.X ^ (j - t) * (1 - PowerSeries.X ^ (t + 2)) *
      (1 + PowerSeries.X + PowerSeries.X ^ 2) * (↑(oneSubXUnit R)⁻¹ : PowerSeries R) *
      (((oneAddXUnit R) ^ (-((j : ℤ) - t + 2)) : (PowerSeries R)ˣ) : PowerSeries R)

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschHalfPlaneSolUnits`. -/
theorem deutschHalfPlaneSolUnits_def (R : Type*) [CommRing R] (t j : ℕ) :
    deutschHalfPlaneSolUnits R t j =
      if j < t then
        (((oneAddXUnit R) ^ ((t : ℤ) - j - 2) : (PowerSeries R)ˣ) : PowerSeries R) *
          (1 - PowerSeries.X ^ (j + 1)) * PowerSeries.X *
          (1 + PowerSeries.X + PowerSeries.X ^ 2) * (↑(oneSubXUnit R)⁻¹ : PowerSeries R)
      else
        PowerSeries.X ^ (j - t) * (1 - PowerSeries.X ^ (t + 2)) *
          (1 + PowerSeries.X + PowerSeries.X ^ 2) * (↑(oneSubXUnit R)⁻¹ : PowerSeries R) *
          (((oneAddXUnit R) ^ (-((j : ℤ) - t + 2)) : (PowerSeries R)ˣ) : PowerSeries R) := rfl

/-- Evaluation of `deutschHalfPlaneSolUnits R t j` in the lower regime `j < t`. -/
theorem deutschHalfPlaneSolUnits_lt {R : Type*} [CommRing R] {t j : ℕ} (hjt : j < t) :
    deutschHalfPlaneSolUnits R t j =
      (((oneAddXUnit R) ^ ((t : ℤ) - j - 2) : (PowerSeries R)ˣ) : PowerSeries R) *
        (1 - PowerSeries.X ^ (j + 1)) * PowerSeries.X *
        (1 + PowerSeries.X + PowerSeries.X ^ 2) * (↑(oneSubXUnit R)⁻¹ : PowerSeries R) := by
  rw [deutschHalfPlaneSolUnits_def, ite_eq_left hjt]

/-- Evaluation of `deutschHalfPlaneSolUnits R t j` in the upper regime `t ≤ j`. -/
theorem deutschHalfPlaneSolUnits_ge {R : Type*} [CommRing R] {t j : ℕ} (htj : t ≤ j) :
    deutschHalfPlaneSolUnits R t j =
      PowerSeries.X ^ (j - t) * (1 - PowerSeries.X ^ (t + 2)) *
        (1 + PowerSeries.X + PowerSeries.X ^ 2) * (↑(oneSubXUnit R)⁻¹ : PowerSeries R) *
        (((oneAddXUnit R) ^ (-((j : ℤ) - t + 2)) : (PowerSeries R)ˣ) : PowerSeries R) := by
  rw [deutschHalfPlaneSolUnits_def, ite_eq_right (Nat.not_lt.mpr htj)]

private lemma coeff_mul_one_sub_X_pow_of_lt {R : Type*} [CommRing R] {d k : ℕ} (hdk : d < k)
    (g : PowerSeries R) :
    PowerSeries.coeff d (g * (1 - PowerSeries.X ^ k)) = PowerSeries.coeff d g := by
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', ite_eq_right (by omega), sub_zero]

/-- Over any commutative ring `R`, substituting `deutschSubstSeries R` into the nonnegative
half-plane generating function `deutschNonnegGF R t j` yields `deutschHalfPlaneSolUnits R t j`. -/
theorem subst_deutschNonnegGF_eq_deutschHalfPlaneSolUnits (R : Type*) [CommRing R] (t j : ℕ) :
    (deutschNonnegGF R t j).subst (deutschSubstSeries R) = deutschHalfPlaneSolUnits R t j := by
  ext d
  let m : ℕ := max t j + d + 1
  rw [(coeff_subst_deutschSubstSeries_congr fun k hk ↦
    coeff_deutschStripGF_eq_coeff_deutschNonnegGF_of_lt (R := R) (j := j)
      (by omega : t + k < m)).symm]
  by_cases hjt : j < t
  · rw [subst_deutschStripGF_lt_units (by omega : t < m) hjt,
      coeff_mul_inv_oneSubXPowUnit_of_lt (by omega : 1 ≤ m + 2) (by omega : d < m + 2),
      show (((oneAddXUnit R) ^ ((t : ℤ) - j - 2) : (PowerSeries R)ˣ) : PowerSeries R) *
          (1 - PowerSeries.X ^ (j + 1)) * PowerSeries.X * (1 - PowerSeries.X ^ (m - t)) *
          (1 + PowerSeries.X + PowerSeries.X ^ 2) * (↑(oneSubXUnit R)⁻¹ : PowerSeries R) =
        deutschHalfPlaneSolUnits R t j * (1 - PowerSeries.X ^ (m - t)) by
          rw [deutschHalfPlaneSolUnits_lt hjt]; ring,
      coeff_mul_one_sub_X_pow_of_lt (by omega : d < m - t)]
  · have htj : t ≤ j := Nat.not_lt.mp hjt
    rw [subst_deutschStripGF_ge_units (by omega : t < m) (by omega : j < m) htj,
      coeff_mul_inv_oneSubXPowUnit_of_lt (by omega : 1 ≤ m + 2) (by omega : d < m + 2),
      show PowerSeries.X ^ (j - t) * (1 - PowerSeries.X ^ (t + 2)) *
          (1 - PowerSeries.X ^ (1 + m - j)) * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
          (↑(oneSubXUnit R)⁻¹ : PowerSeries R) *
          (((oneAddXUnit R) ^ (-((j : ℤ) - t + 2)) : (PowerSeries R)ˣ) : PowerSeries R) =
        deutschHalfPlaneSolUnits R t j * (1 - PowerSeries.X ^ (1 + m - j)) by
          rw [deutschHalfPlaneSolUnits_ge htj]; ring,
      coeff_mul_one_sub_X_pow_of_lt (by omega : d < 1 + m - j)]

/-- Over any field `K`, coercing `(deutschNonnegGF K t j).subst (deutschSubstSeries K)` into
`LaurentSeries K` for `j < t` gives the boundary-free rational formula
`(1 + v) ^ (t - j - 2) * (1 - v ^ (j + 1)) * v * (1 + v + v ^ 2) / (1 - v)`. -/
theorem coe_subst_deutschNonnegGF_lt {K : Type*} [Field K] {t j : ℕ} (hjt : j < t) :
    (((deutschNonnegGF K t j).subst (deutschSubstSeries K) : PowerSeries K) : LaurentSeries K) =
      let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
      (1 + v) ^ ((t : ℤ) - j - 2) * (1 - v ^ (j + 1)) * v * (1 + v + v ^ 2) / (1 - v) := by
  rw [subst_deutschNonnegGF_eq_deutschHalfPlaneSolUnits, deutschHalfPlaneSolUnits_lt hjt]
  dsimp only
  simp only [PowerSeries.coe_mul, coe_powerSeries_unit_zpow, coe_powerSeries_unit_inv,
    val_oneAddXUnit, val_oneSubXUnit, PowerSeries.coe_add, PowerSeries.coe_sub,
    PowerSeries.coe_one, PowerSeries.coe_pow, div_eq_mul_inv]

/-- Over any field `K`, coercing `(deutschNonnegGF K t j).subst (deutschSubstSeries K)` into
`LaurentSeries K` for `t ≤ j` gives the boundary-free rational formula
`v ^ (j - t) * (1 - v ^ (t + 2)) * (1 + v + v ^ 2) / ((1 - v) * (1 + v) ^ (j - t + 2))`. -/
theorem coe_subst_deutschNonnegGF_ge {K : Type*} [Field K] {t j : ℕ} (htj : t ≤ j) :
    (((deutschNonnegGF K t j).subst (deutschSubstSeries K) : PowerSeries K) : LaurentSeries K) =
      let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
      v ^ (j - t) * (1 - v ^ (t + 2)) * (1 + v + v ^ 2) /
        ((1 - v) * (1 + v) ^ (j - t + 2)) := by
  rw [subst_deutschNonnegGF_eq_deutschHalfPlaneSolUnits, deutschHalfPlaneSolUnits_ge htj]
  dsimp only
  let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
  simp only [PowerSeries.coe_mul, coe_powerSeries_unit_zpow, coe_powerSeries_unit_inv,
    val_oneAddXUnit, val_oneSubXUnit, PowerSeries.coe_add, PowerSeries.coe_sub,
    PowerSeries.coe_one, PowerSeries.coe_pow]
  change v ^ (j - t) * (1 - v ^ (t + 2)) * (1 + v + v ^ 2) * (1 - v)⁻¹ *
      (1 + v) ^ (-((j : ℤ) - t + 2)) =
    v ^ (j - t) * (1 - v ^ (t + 2)) * (1 + v + v ^ 2) / ((1 - v) * (1 + v) ^ (j - t + 2))
  rw [zpow_neg, show (j : ℤ) - t + 2 = ((j - t + 2 : ℕ) : ℤ) by omega, zpow_natCast,
    div_eq_mul_inv, mul_inv]; ring

/-- Special case `t = 0` of the half-plane generating function in `LaurentSeries K`:
`v ^ j * (1 + v + v ^ 2) / (1 + v) ^ (j + 1)`. -/
theorem coe_subst_deutschNonnegGF_zero_left {K : Type*} [Field K] (j : ℕ) :
    (((deutschNonnegGF K 0 j).subst (deutschSubstSeries K) : PowerSeries K) : LaurentSeries K) =
      let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
      v ^ j * (1 + v + v ^ 2) / (1 + v) ^ (j + 1) := by
  rw [coe_subst_deutschNonnegGF_ge (Nat.zero_le j)]
  dsimp only
  have hv1 := laurent_one_sub_X_ne_zero K
  have hv2 := laurent_one_add_X_ne_zero K
  simp only [Nat.sub_zero, zero_add]
  field_simp [hv1, hv2]; ring

/-- Special case `j = 0`, `1 ≤ t` of the half-plane generating function in `LaurentSeries K`:
`v * (1 + v + v ^ 2) * (1 + v) ^ (t - 2)`. -/
theorem coe_subst_deutschNonnegGF_zero_right {K : Type*} [Field K] {t : ℕ} (ht : 1 ≤ t) :
    (((deutschNonnegGF K t 0).subst (deutschSubstSeries K) : PowerSeries K) : LaurentSeries K) =
      let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
      v * (1 + v + v ^ 2) * (1 + v) ^ ((t : ℤ) - 2) := by
  rw [coe_subst_deutschNonnegGF_lt (Nat.pos_of_ne_zero (by omega))]
  dsimp only
  have hv1 := laurent_one_sub_X_ne_zero K
  simp only [Nat.cast_zero, sub_zero, zero_add, pow_one]
  field_simp [hv1]

open scoped PowerSeries.WithPiTopology in
/-- As the upper boundary `m → ∞`, the strip generating function `deutschStripGF R m t j`
converges coefficientwise (in `PowerSeries.WithPiTopology`) to `deutschNonnegGF R t j`. -/
theorem tendsto_deutschStripGF_atTop (R : Type*) [CommRing R] [TopologicalSpace R] (t j : ℕ) :
    Filter.Tendsto (fun m ↦ deutschStripGF R m t j) Filter.atTop
      (nhds (deutschNonnegGF R t j)) := by
  refine tendsto_of_eventually_coeff_eq fun k ↦ ?_
  filter_upwards [Filter.eventually_gt_atTop (t + k)] with m hm
  exact coeff_deutschStripGF_eq_coeff_deutschNonnegGF_of_lt hm

open scoped PowerSeries.WithPiTopology in
/-- As the upper boundary `m → ∞`, the substituted strip generating function
`(deutschStripGF R m t j).subst (deutschSubstSeries R)` converges in `PowerSeries.WithPiTopology`
to `deutschHalfPlaneSolUnits R t j`. -/
theorem tendsto_subst_deutschStripGF_atTop (R : Type*) [CommRing R] [TopologicalSpace R]
    (t j : ℕ) :
    Filter.Tendsto (fun m ↦ (deutschStripGF R m t j).subst (deutschSubstSeries R)) Filter.atTop
      (nhds (deutschHalfPlaneSolUnits R t j)) := by
  rw [← subst_deutschNonnegGF_eq_deutschHalfPlaneSolUnits]
  refine tendsto_subst_deutschSubstSeries_of_eventually_coeff_eq fun k ↦ ?_
  filter_upwards [Filter.eventually_gt_atTop (t + k)] with m hm
  exact coeff_deutschStripGF_eq_coeff_deutschNonnegGF_of_lt hm

/-! ### 4. Negative-boundary strip `[-t, h]` and statement discrepancy counterexample -/

/-- Explicit `PowerSeries R` units formula for the substituted negative-boundary strip generating
function `(deutschNegStripGF R t h i).subst (deutschSubstSeries R)` when `-t ≤ i < 0` (`i ≤ h`),
carrying the repaired exponent `-i - 2` on `1 + X`. -/
theorem subst_deutschNegStripGF_lt_zero_units {R : Type*} [CommRing R] {t h : ℕ} {i : ℤ}
    (hi_lo : -(t : ℤ) ≤ i) (hi_hi : i ≤ (h : ℤ)) (hi_neg : i < 0) :
    (deutschNegStripGF R t h i).subst (deutschSubstSeries R) =
      (((oneAddXUnit R) ^ (-i - 2) : (PowerSeries R)ˣ) : PowerSeries R) *
        (1 - PowerSeries.X ^ (i + (t : ℤ) + 1).toNat) * PowerSeries.X *
        (1 - PowerSeries.X ^ (h + 1)) * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
        (↑(oneSubXUnit R)⁻¹ : PowerSeries R) *
        (↑(oneSubXPowUnit R (by omega : 1 ≤ h + t + 3))⁻¹ : PowerSeries R) := by
  rw [deutschNegStripGF_eq_deutschStripGF hi_lo hi_hi,
    subst_deutschStripGF_lt_units (by omega : t < h + t + 1) (by omega : (i + t).toNat < t)]
  have hcyc :
      (↑(oneSubXPowUnit R (by omega : 1 ≤ (h + t + 1) + 2))⁻¹ : PowerSeries R) =
        (↑(oneSubXPowUnit R (by omega : 1 ≤ h + t + 3))⁻¹ : PowerSeries R) :=
    congrArg (fun u : (PowerSeries R)ˣ ↦ (↑u⁻¹ : PowerSeries R))
      (Units.ext (by simp [show h + t + 1 + 2 = h + t + 3 by omega]))
  rw [show (t : ℤ) - ((i + (t : ℤ)).toNat : ℤ) - 2 = -i - 2 by omega,
    show (i + (t : ℤ)).toNat + 1 = (i + (t : ℤ) + 1).toNat by omega,
    show h + t + 1 - t = h + 1 by omega, hcyc]

/-- Explicit `PowerSeries R` units formula for the substituted negative-boundary strip generating
function `(deutschNegStripGF R t h i).subst (deutschSubstSeries R)` when `0 ≤ i ≤ h` (`-t ≤ i`). -/
theorem subst_deutschNegStripGF_ge_zero_units {R : Type*} [CommRing R] {t h : ℕ} {i : ℤ}
    (hi_lo : -(t : ℤ) ≤ i) (hi_hi : i ≤ (h : ℤ)) (hi_nonneg : 0 ≤ i) :
    (deutschNegStripGF R t h i).subst (deutschSubstSeries R) =
      PowerSeries.X ^ i.toNat * (1 - PowerSeries.X ^ (t + 2)) *
        (1 - PowerSeries.X ^ (2 - i + (h : ℤ)).toNat) *
        (1 + PowerSeries.X + PowerSeries.X ^ 2) * (↑(oneSubXUnit R)⁻¹ : PowerSeries R) *
        (((oneAddXUnit R) ^ (-(i + 2)) : (PowerSeries R)ˣ) : PowerSeries R) *
        (↑(oneSubXPowUnit R (by omega : 1 ≤ h + t + 3))⁻¹ : PowerSeries R) := by
  rw [deutschNegStripGF_eq_deutschStripGF hi_lo hi_hi,
    subst_deutschStripGF_ge_units (by omega : t < h + t + 1)
      (by omega : (i + t).toNat < h + t + 1) (by omega : t ≤ (i + t).toNat)]
  have hcyc :
      (↑(oneSubXPowUnit R (by omega : 1 ≤ (h + t + 1) + 2))⁻¹ : PowerSeries R) =
        (↑(oneSubXPowUnit R (by omega : 1 ≤ h + t + 3))⁻¹ : PowerSeries R) :=
    congrArg (fun u : (PowerSeries R)ˣ ↦ (↑u⁻¹ : PowerSeries R))
      (Units.ext (by simp [show h + t + 1 + 2 = h + t + 3 by omega]))
  rw [show (i + (t : ℤ)).toNat - t = i.toNat by omega,
    show 1 + (h + t + 1) - (i + (t : ℤ)).toNat = (2 - i + (h : ℤ)).toNat by omega,
    show -(((i + (t : ℤ)).toNat : ℤ) - t + 2) = -(i + 2) by omega, hcyc]

/-- Over any field `K`, coercing `(deutschNegStripGF K t h i).subst (deutschSubstSeries K)` into
`LaurentSeries K` for `-t ≤ i < 0` (`i ≤ h`) yields the repaired rational formula with factor
`(1 + v) ^ (-i - 2)`. -/
theorem coe_subst_deutschNegStripGF_lt_zero {K : Type*} [Field K] {t h : ℕ} {i : ℤ}
    (hi_lo : -(t : ℤ) ≤ i) (hi_hi : i ≤ (h : ℤ)) (hi_neg : i < 0) :
    (((deutschNegStripGF K t h i).subst (deutschSubstSeries K) : PowerSeries K) :
        LaurentSeries K) =
      let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
      (1 + v) ^ (-i - 2) * (1 - v ^ (i + (t : ℤ) + 1)) * v * (1 - v ^ (h + 1)) *
        (1 + v + v ^ 2) / ((1 - v) * (1 - v ^ (h + t + 3))) := by
  rw [subst_deutschNegStripGF_lt_zero_units hi_lo hi_hi hi_neg]
  dsimp only
  let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
  simp only [PowerSeries.coe_mul, coe_powerSeries_unit_zpow, coe_powerSeries_unit_inv,
    val_oneAddXUnit, val_oneSubXUnit, val_oneSubXPowUnit, PowerSeries.coe_add,
    PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_pow]
  have hvpow : v ^ (i + (t : ℤ) + 1).toNat = v ^ (i + (t : ℤ) + 1) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  change (1 + v) ^ (-i - 2) * (1 - v ^ (i + (t : ℤ) + 1).toNat) * v * (1 - v ^ (h + 1)) *
      (1 + v + v ^ 2) * (1 - v)⁻¹ * (1 - v ^ (h + t + 3))⁻¹ =
    (1 + v) ^ (-i - 2) * (1 - v ^ (i + (t : ℤ) + 1)) * v * (1 - v ^ (h + 1)) *
      (1 + v + v ^ 2) / ((1 - v) * (1 - v ^ (h + t + 3)))
  rw [hvpow, div_eq_mul_inv, mul_inv]; ring

/-- Over any field `K`, coercing `(deutschNegStripGF K t h i).subst (deutschSubstSeries K)` into
`LaurentSeries K` for `0 ≤ i ≤ h` (`-t ≤ i`) yields the closed rational formula in
`v = ((PowerSeries.X : PowerSeries K) : LaurentSeries K)`. -/
theorem coe_subst_deutschNegStripGF_ge_zero {K : Type*} [Field K] {t h : ℕ} {i : ℤ}
    (hi_lo : -(t : ℤ) ≤ i) (hi_hi : i ≤ (h : ℤ)) (hi_nonneg : 0 ≤ i) :
    (((deutschNegStripGF K t h i).subst (deutschSubstSeries K) : PowerSeries K) :
        LaurentSeries K) =
      let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
      v ^ i * (1 - v ^ (t + 2)) * (1 - v ^ (2 - i + (h : ℤ))) * (1 + v + v ^ 2) /
        ((1 - v) * (1 + v) ^ (i + 2) * (1 - v ^ (h + t + 3))) := by
  rw [subst_deutschNegStripGF_ge_zero_units hi_lo hi_hi hi_nonneg]
  dsimp only
  let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
  simp only [PowerSeries.coe_mul, coe_powerSeries_unit_zpow, coe_powerSeries_unit_inv,
    val_oneAddXUnit, val_oneSubXUnit, val_oneSubXPowUnit, PowerSeries.coe_add,
    PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_pow]
  have hvi : v ^ i.toNat = v ^ i := by rw [← zpow_natCast, Int.toNat_of_nonneg hi_nonneg]
  have hv2 : v ^ (2 - i + (h : ℤ)).toNat = v ^ (2 - i + (h : ℤ)) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  change v ^ i.toNat * (1 - v ^ (t + 2)) * (1 - v ^ (2 - i + (h : ℤ)).toNat) *
      (1 + v + v ^ 2) * (1 - v)⁻¹ * (1 + v) ^ (-(i + 2)) * (1 - v ^ (h + t + 3))⁻¹ =
    v ^ i * (1 - v ^ (t + 2)) * (1 - v ^ (2 - i + (h : ℤ))) * (1 + v + v ^ 2) /
      ((1 - v) * (1 + v) ^ (i + 2) * (1 - v ^ (h + t + 3)))
  rw [hvi, hv2, zpow_neg, div_eq_mul_inv, mul_inv, mul_inv]; ring

/-- Counterexample witnessing the sign discrepancy in the printed `i < 0` formula for the
negative-boundary strip generating function: at `t = 1`, `h = 0`, and `i = -1` (satisfying
`-t ≤ i ≤ h` and `i < 0`), replacing `(1 + v) ^ (-i - 2)` by `(1 + v) ^ (i - 2)` produces an
unequal Laurent series over `ℚ`. -/
theorem deutschNegStripGF_printed_lt_zero_counterexample :
    let v : LaurentSeries ℚ := ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ)
    (((deutschNegStripGF ℚ 1 0 (-1)).subst (deutschSubstSeries ℚ) : PowerSeries ℚ) :
        LaurentSeries ℚ) ≠
      (1 + v) ^ ((-1 : ℤ) - 2) * (1 - v ^ ((-1 : ℤ) + (1 : ℕ) + 1)) * v *
        (1 - v ^ (0 + 1)) * (1 + v + v ^ 2) / ((1 - v) * (1 - v ^ (0 + 1 + 3))) := by
  dsimp only
  let v : LaurentSeries ℚ := ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ)
  rw [coe_subst_deutschNegStripGF_lt_zero (by omega) (by omega) (by omega)]
  dsimp only
  intro heq
  have hv1 := laurent_one_sub_X_ne_zero ℚ
  have hv2 := laurent_one_add_X_ne_zero ℚ
  have hden : (1 - v) * (1 - v ^ 4) ≠ 0 :=
    mul_ne_zero hv1 (laurent_one_sub_X_pow_ne_zero ℚ (by omega))
  have hnum :
      (1 + v) ^ (-(-1 : ℤ) - 2) * (1 - v ^ ((-1 : ℤ) + (1 : ℕ) + 1)) * v *
          (1 - v ^ (0 + 1)) * (1 + v + v ^ 2) =
        (1 + v) ^ ((-1 : ℤ) - 2) * (1 - v ^ ((-1 : ℤ) + (1 : ℕ) + 1)) * v *
          (1 - v ^ (0 + 1)) * (1 + v + v ^ 2) := by
    simpa only [Nat.zero_add, show (1 + 3 : ℕ) = 4 from rfl] using (div_left_inj₀ hden).mp heq
  rw [show -(-1 : ℤ) - 2 = -1 from rfl, zpow_neg_one, show (-1 : ℤ) - 2 = -(3 : ℕ) from rfl,
    zpow_neg, zpow_natCast, show (-1 : ℤ) + (1 : ℕ) + 1 = 1 by omega, zpow_one,
    show (0 + 1 : ℕ) = 1 from rfl, pow_one] at hnum
  have hclear := congrArg (fun x : LaurentSeries ℚ ↦ (1 + v) ^ 3 * x) hnum
  have hlhs : (1 + v) ^ 3 * ((1 + v)⁻¹ * (1 - v) * v * (1 - v) * (1 + v + v ^ 2)) =
      (1 + v) ^ 2 * (1 - v) ^ 2 * v * (1 + v + v ^ 2) := by
    calc (1 + v) ^ 3 * ((1 + v)⁻¹ * (1 - v) * v * (1 - v) * (1 + v + v ^ 2))
        = (1 + v) ^ 2 * ((1 + v) * (1 + v)⁻¹) * ((1 - v) ^ 2 * v * (1 + v + v ^ 2)) := by ring
      _ = (1 + v) ^ 2 * (1 - v) ^ 2 * v * (1 + v + v ^ 2) := by rw [mul_inv_cancel₀ hv2]; ring
  have hrhs : (1 + v) ^ 3 * (((1 + v) ^ 3)⁻¹ * (1 - v) * v * (1 - v) * (1 + v + v ^ 2)) =
      (1 - v) ^ 2 * v * (1 + v + v ^ 2) := by
    calc (1 + v) ^ 3 * (((1 + v) ^ 3)⁻¹ * (1 - v) * v * (1 - v) * (1 + v + v ^ 2))
        = ((1 + v) ^ 3 * ((1 + v) ^ 3)⁻¹) * ((1 - v) ^ 2 * v * (1 + v + v ^ 2)) := by ring
      _ = (1 - v) ^ 2 * v * (1 + v + v ^ 2) := by rw [mul_inv_cancel₀ (pow_ne_zero 3 hv2)]; ring
  rw [hlhs, hrhs] at hclear
  have hdiff : v ^ 2 * (2 + v) * (1 - v) ^ 2 * (1 + v + v ^ 2) = 0 := by
    calc v ^ 2 * (2 + v) * (1 - v) ^ 2 * (1 + v + v ^ 2)
        = (1 + v) ^ 2 * (1 - v) ^ 2 * v * (1 + v + v ^ 2) -
            (1 - v) ^ 2 * v * (1 + v + v ^ 2) := by ring
      _ = 0 := sub_eq_zero.mpr hclear
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hc := congrArg (fun x : LaurentSeries ℚ ↦ x.coeff 1) hv0; simp [v] at hc
  have h2v_ne : (2 : LaurentSeries ℚ) + v ≠ 0 := fun h20 ↦ by
    have hcoe : (((2 + PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ)) = 2 + v := by
      rw [PowerSeries.coe_add, show ((2 : PowerSeries ℚ) : LaurentSeries ℚ) = 2 from
        map_ofNat (HahnSeries.ofPowerSeries ℤ ℚ) 2]
    have hps := HahnSeries.ofPowerSeries_injective
      ((hcoe.trans h20).trans PowerSeries.coe_zero.symm)
    have hc := congrArg (PowerSeries.constantCoeff (R := ℚ)) hps
    rw [map_add, map_ofNat, PowerSeries.constantCoeff_X, add_zero, map_zero] at hc
    norm_num at hc
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hv_ne) h2v_ne) (pow_ne_zero 2 hv1))
    (laurent_trinom_X_ne_zero ℚ) hdiff

/-! ### 5. Unconstrained Deutsch walks and `h → ∞`, `t → ∞`, `(t, h) → ∞` limits -/

/-- Number of unconstrained Deutsch walks of length `n` starting at `(0, 0)` and ending at
`(n, i)`. -/
noncomputable def deutschWalkCount (i : ℤ) (n : ℕ) : ℕ :=
  Set.ncard { p : DeutschPath 0 n | p.final = i }

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschWalkCount`. -/
theorem deutschWalkCount_def (i : ℤ) (n : ℕ) :
    deutschWalkCount i n = Set.ncard { p : DeutschPath 0 n | p.final = i } := rfl

/-- Univariate formal power series $\sum_{n \ge 0} \mathrm{deutschWalkCount}(i, n) X^n$ over `R`
enumerating unconstrained Deutsch walks from `(0, 0)` to `(n, i)`. -/
noncomputable def deutschWalkGF (R : Type*) [Semiring R] (i : ℤ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (deutschWalkCount i n : R)

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschWalkGF`. -/
theorem deutschWalkGF_def (R : Type*) [Semiring R] (i : ℤ) :
    deutschWalkGF R i = PowerSeries.mk fun n ↦ (deutschWalkCount i n : R) := rfl

@[simp, grind =]
theorem coeff_deutschWalkGF (R : Type*) [Semiring R] (i : ℤ) (n : ℕ) :
    PowerSeries.coeff n (deutschWalkGF R i) = (deutschWalkCount i n : R) :=
  PowerSeries.coeff_mk n _

private lemma height_le_step_of_zero {n : ℕ} (p : DeutschPath 0 n) {k : ℕ} (hk : k ≤ n) :
    p.height k ≤ (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt := Nat.lt_of_succ_le hk; have h1 := ih hlt.le; have h2 := p.step_le_one ⟨k, hlt⟩
    rw [p.height_succ hlt]; omega

private lemma final_le_height_add_rem {n : ℕ} (p : DeutschPath 0 n) {k : ℕ} (hk : k ≤ n) :
    p.final ≤ p.height k + ((n : ℤ) - k) := by
  have hd : ∀ d : ℕ, k + d ≤ n → p.height (k + d) ≤ p.height k + (d : ℤ) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hkd
      have hlt : k + d < n := Nat.lt_of_succ_le hkd
      have hprev := ih (Nat.le_of_lt hlt)
      have hstep := p.step_le_one ⟨k + d, hlt⟩
      rw [Nat.add_succ, p.height_succ hlt]; omega
  have hspec := hd (n - k) (by omega)
  rw [Nat.add_sub_of_le hk, p.height_self] at hspec; omega

/-- Any Deutsch path `p : DeutschPath 0 n` ending at height `i` automatically stays inside the
strip `[-t, h]` whenever `n - i ≤ t` and `n ≤ h`. -/
theorem inStrip_of_final_eq_of_le {t h n : ℕ} {i : ℤ} {p : DeutschPath 0 n}
    (hfin : p.final = i) (ht : (n : ℤ) - i ≤ (t : ℤ)) (hh : n ≤ h) :
    p.InStrip (-(t : ℤ)) (h : ℤ) := by
  rw [DeutschPath.inStrip_def]
  intro k hk
  have hup := height_le_step_of_zero p hk
  have hlo := final_le_height_add_rem p hk
  rw [hfin] at hlo
  exact ⟨by omega, by omega⟩

/-- When `n - i ≤ t` and `n ≤ h`, neither boundary `-t` nor `h` can be violated by a Deutsch walk
of length `n` from `(0, 0)` to `(n, i)`, so `deutschNegStripCount t h i n` equals
`deutschWalkCount i n`. -/
theorem deutschNegStripCount_eq_deutschWalkCount_of_le {t h n : ℕ} {i : ℤ}
    (ht : (n : ℤ) - i ≤ (t : ℤ)) (hh : n ≤ h) :
    deutschNegStripCount t h i n = deutschWalkCount i n := by
  rw [deutschNegStripCount_eq_ncard, deutschWalkCount_def]
  congr 1; ext p
  exact ⟨fun hp ↦ hp.2, fun hp ↦ ⟨inStrip_of_final_eq_of_le hp ht hh, hp⟩⟩

/-- For `n ≤ h` and `-t ≤ i`, the upper boundary `h` is inactive at length `n`, so
`deutschNegStripCount t h i n` agrees with `deutschNonnegCount t (i + t).toNat n`. -/
theorem coeff_deutschNegStripGF_eq_coeff_deutschNonnegGF_of_le {R : Type*} [Semiring R]
    {t h n : ℕ} {i : ℤ} (hi_lo : -(t : ℤ) ≤ i) (hh : n ≤ h) :
    PowerSeries.coeff n (deutschNegStripGF R t h i) =
      PowerSeries.coeff n (deutschNonnegGF R t (i + t).toNat) := by
  by_cases hi_hi : i ≤ (h : ℤ)
  · rw [deutschNegStripGF_eq_deutschStripGF hi_lo hi_hi,
      coeff_deutschStripGF_eq_coeff_deutschNonnegGF_of_lt (by omega : t + n < h + t + 1)]
  · have hneg0 : deutschNegStripCount t h i n = 0 := by
      rw [deutschNegStripCount_eq_ncard, show { p : DeutschPath 0 n |
          p.InStrip (-(t : ℤ)) (h : ℤ) ∧ p.final = i } = ∅ by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hp, hfin⟩
        have hup := (DeutschPath.inStrip_def _ _ _ |>.mp hp n le_rfl).2
        rw [p.height_self, hfin] at hup; exact hi_hi hup, Set.ncard_empty]
    simp [hneg0, deutschNonnegCount_eq_zero_of_lt (by omega : t + n < (i + (t : ℤ)).toNat)]

open scoped PowerSeries.WithPiTopology in
/-- Removing the upper boundary `h → ∞` at fixed lower boundary `-t` (`-t ≤ i`):
`deutschNegStripGF R t h i` converges in `PowerSeries.WithPiTopology` to
`deutschNonnegGF R t (i + t).toNat`. -/
theorem tendsto_deutschNegStripGF_atTop_right (R : Type*) [CommRing R] [TopologicalSpace R]
    {t : ℕ} {i : ℤ} (hi_lo : -(t : ℤ) ≤ i) :
    Filter.Tendsto (fun h ↦ deutschNegStripGF R t h i) Filter.atTop
      (nhds (deutschNonnegGF R t (i + t).toNat)) := by
  refine tendsto_of_eventually_coeff_eq fun n ↦ ?_
  filter_upwards [Filter.eventually_ge_atTop n] with h hh
  exact coeff_deutschNegStripGF_eq_coeff_deutschNonnegGF_of_le hi_lo hh

open scoped PowerSeries.WithPiTopology in
/-- Removing the upper boundary `h → ∞` after substituting `deutschSubstSeries R` (`-t ≤ i`):
`(deutschNegStripGF R t h i).subst (deutschSubstSeries R)` converges in
`PowerSeries.WithPiTopology` to `deutschHalfPlaneSolUnits R t (i + t).toNat`. -/
theorem tendsto_subst_deutschNegStripGF_atTop_right (R : Type*) [CommRing R] [TopologicalSpace R]
    {t : ℕ} {i : ℤ} (hi_lo : -(t : ℤ) ≤ i) :
    Filter.Tendsto (fun h ↦ (deutschNegStripGF R t h i).subst (deutschSubstSeries R))
      Filter.atTop (nhds (deutschHalfPlaneSolUnits R t (i + t).toNat)) := by
  rw [← subst_deutschNonnegGF_eq_deutschHalfPlaneSolUnits]
  refine tendsto_subst_deutschSubstSeries_of_eventually_coeff_eq fun n ↦ ?_
  filter_upwards [Filter.eventually_ge_atTop n] with h hh
  exact coeff_deutschNegStripGF_eq_coeff_deutschNonnegGF_of_le hi_lo hh

/-- Explicit `PowerSeries R` units formula for the substituted generating function with upper
boundary `h` and no lower boundary (`t → ∞`), for `i ≤ h`. -/
noncomputable def deutschUpperBoundSolUnits (R : Type*) [CommRing R] (h : ℕ) (i : ℤ) :
    PowerSeries R :=
  if i < 0 then
    (((oneAddXUnit R) ^ (-i - 2) : (PowerSeries R)ˣ) : PowerSeries R) * PowerSeries.X *
      (1 - PowerSeries.X ^ (h + 1)) * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
      (↑(oneSubXUnit R)⁻¹ : PowerSeries R)
  else
    PowerSeries.X ^ i.toNat * (1 - PowerSeries.X ^ (2 - i + (h : ℤ)).toNat) *
      (1 + PowerSeries.X + PowerSeries.X ^ 2) * (↑(oneSubXUnit R)⁻¹ : PowerSeries R) *
      (((oneAddXUnit R) ^ (-(i + 2)) : (PowerSeries R)ˣ) : PowerSeries R)

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschUpperBoundSolUnits`. -/
theorem deutschUpperBoundSolUnits_def (R : Type*) [CommRing R] (h : ℕ) (i : ℤ) :
    deutschUpperBoundSolUnits R h i =
      if i < 0 then
        (((oneAddXUnit R) ^ (-i - 2) : (PowerSeries R)ˣ) : PowerSeries R) * PowerSeries.X *
          (1 - PowerSeries.X ^ (h + 1)) * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
          (↑(oneSubXUnit R)⁻¹ : PowerSeries R)
      else
        PowerSeries.X ^ i.toNat * (1 - PowerSeries.X ^ (2 - i + (h : ℤ)).toNat) *
          (1 + PowerSeries.X + PowerSeries.X ^ 2) * (↑(oneSubXUnit R)⁻¹ : PowerSeries R) *
          (((oneAddXUnit R) ^ (-(i + 2)) : (PowerSeries R)ˣ) : PowerSeries R) := rfl

/-- Evaluation of `deutschUpperBoundSolUnits R h i` for `i < 0`. -/
theorem deutschUpperBoundSolUnits_lt_zero {R : Type*} [CommRing R] (h : ℕ) {i : ℤ}
    (hi_neg : i < 0) :
    deutschUpperBoundSolUnits R h i =
      (((oneAddXUnit R) ^ (-i - 2) : (PowerSeries R)ˣ) : PowerSeries R) * PowerSeries.X *
        (1 - PowerSeries.X ^ (h + 1)) * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
        (↑(oneSubXUnit R)⁻¹ : PowerSeries R) := by
  rw [deutschUpperBoundSolUnits_def, ite_eq_left hi_neg]

/-- Evaluation of `deutschUpperBoundSolUnits R h i` for `0 ≤ i`. -/
theorem deutschUpperBoundSolUnits_ge_zero {R : Type*} [CommRing R] (h : ℕ) {i : ℤ}
    (hi_nonneg : 0 ≤ i) :
    deutschUpperBoundSolUnits R h i =
      PowerSeries.X ^ i.toNat * (1 - PowerSeries.X ^ (2 - i + (h : ℤ)).toNat) *
        (1 + PowerSeries.X + PowerSeries.X ^ 2) * (↑(oneSubXUnit R)⁻¹ : PowerSeries R) *
        (((oneAddXUnit R) ^ (-(i + 2)) : (PowerSeries R)ˣ) : PowerSeries R) := by
  rw [deutschUpperBoundSolUnits_def, ite_eq_right (not_lt.mpr hi_nonneg)]

open scoped PowerSeries.WithPiTopology in
/-- Removing the lower boundary `t → ∞` at fixed upper boundary `h` (`i ≤ h`):
`(deutschNegStripGF R t h i).subst (deutschSubstSeries R)` converges in
`PowerSeries.WithPiTopology` to `deutschUpperBoundSolUnits R h i`. -/
theorem tendsto_subst_deutschNegStripGF_atTop_left (R : Type*) [CommRing R] [TopologicalSpace R]
    {h : ℕ} {i : ℤ} (hi_hi : i ≤ (h : ℤ)) :
    Filter.Tendsto (fun t ↦ (deutschNegStripGF R t h i).subst (deutschSubstSeries R))
      Filter.atTop (nhds (deutschUpperBoundSolUnits R h i)) := by
  refine tendsto_of_eventually_coeff_eq fun d ↦ ?_
  filter_upwards [Filter.eventually_ge_atTop ((-i).toNat + d + 1)] with t ht
  have hi_lo : -(t : ℤ) ≤ i := by omega
  by_cases hi_neg : i < 0
  · rw [subst_deutschNegStripGF_lt_zero_units hi_lo hi_hi hi_neg,
      coeff_mul_inv_oneSubXPowUnit_of_lt (by omega : 1 ≤ h + t + 3) (by omega : d < h + t + 3),
      show (((oneAddXUnit R) ^ (-i - 2) : (PowerSeries R)ˣ) : PowerSeries R) *
          (1 - PowerSeries.X ^ (i + (t : ℤ) + 1).toNat) * PowerSeries.X *
          (1 - PowerSeries.X ^ (h + 1)) * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
          (↑(oneSubXUnit R)⁻¹ : PowerSeries R) =
        deutschUpperBoundSolUnits R h i * (1 - PowerSeries.X ^ (i + (t : ℤ) + 1).toNat) by
          rw [deutschUpperBoundSolUnits_lt_zero h hi_neg]; ring,
      coeff_mul_one_sub_X_pow_of_lt (by omega : d < (i + (t : ℤ) + 1).toNat)]
  · have hi_nonneg : 0 ≤ i := not_lt.mp hi_neg
    rw [subst_deutschNegStripGF_ge_zero_units hi_lo hi_hi hi_nonneg,
      coeff_mul_inv_oneSubXPowUnit_of_lt (by omega : 1 ≤ h + t + 3) (by omega : d < h + t + 3),
      show PowerSeries.X ^ i.toNat * (1 - PowerSeries.X ^ (t + 2)) *
          (1 - PowerSeries.X ^ (2 - i + (h : ℤ)).toNat) *
          (1 + PowerSeries.X + PowerSeries.X ^ 2) * (↑(oneSubXUnit R)⁻¹ : PowerSeries R) *
          (((oneAddXUnit R) ^ (-(i + 2)) : (PowerSeries R)ˣ) : PowerSeries R) =
        deutschUpperBoundSolUnits R h i * (1 - PowerSeries.X ^ (t + 2)) by
          rw [deutschUpperBoundSolUnits_ge_zero h hi_nonneg]; ring,
      coeff_mul_one_sub_X_pow_of_lt (by omega : d < t + 2)]

/-- Explicit `PowerSeries R` units formula for the substituted unconstrained Deutsch walk
generating function `(deutschWalkGF R i).subst (deutschSubstSeries R)`. -/
noncomputable def deutschWalkSolUnits (R : Type*) [CommRing R] (i : ℤ) : PowerSeries R :=
  if i < 0 then
    (((oneAddXUnit R) ^ (-i - 2) : (PowerSeries R)ˣ) : PowerSeries R) * PowerSeries.X *
      (1 + PowerSeries.X + PowerSeries.X ^ 2) * (↑(oneSubXUnit R)⁻¹ : PowerSeries R)
  else
    PowerSeries.X ^ i.toNat * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
      (↑(oneSubXUnit R)⁻¹ : PowerSeries R) *
      (((oneAddXUnit R) ^ (-(i + 2)) : (PowerSeries R)ˣ) : PowerSeries R)

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschWalkSolUnits`. -/
theorem deutschWalkSolUnits_def (R : Type*) [CommRing R] (i : ℤ) :
    deutschWalkSolUnits R i =
      if i < 0 then
        (((oneAddXUnit R) ^ (-i - 2) : (PowerSeries R)ˣ) : PowerSeries R) * PowerSeries.X *
          (1 + PowerSeries.X + PowerSeries.X ^ 2) * (↑(oneSubXUnit R)⁻¹ : PowerSeries R)
      else
        PowerSeries.X ^ i.toNat * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
          (↑(oneSubXUnit R)⁻¹ : PowerSeries R) *
          (((oneAddXUnit R) ^ (-(i + 2)) : (PowerSeries R)ˣ) : PowerSeries R) := rfl

/-- Evaluation of `deutschWalkSolUnits R i` for `i < 0`. -/
theorem deutschWalkSolUnits_lt_zero {R : Type*} [CommRing R] {i : ℤ} (hi_neg : i < 0) :
    deutschWalkSolUnits R i =
      (((oneAddXUnit R) ^ (-i - 2) : (PowerSeries R)ˣ) : PowerSeries R) * PowerSeries.X *
        (1 + PowerSeries.X + PowerSeries.X ^ 2) * (↑(oneSubXUnit R)⁻¹ : PowerSeries R) := by
  rw [deutschWalkSolUnits_def, ite_eq_left hi_neg]

/-- Evaluation of `deutschWalkSolUnits R i` for `0 ≤ i`. -/
theorem deutschWalkSolUnits_ge_zero {R : Type*} [CommRing R] {i : ℤ} (hi_nonneg : 0 ≤ i) :
    deutschWalkSolUnits R i =
      PowerSeries.X ^ i.toNat * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
        (↑(oneSubXUnit R)⁻¹ : PowerSeries R) *
        (((oneAddXUnit R) ^ (-(i + 2)) : (PowerSeries R)ˣ) : PowerSeries R) := by
  rw [deutschWalkSolUnits_def, ite_eq_right (not_lt.mpr hi_nonneg)]

/-- Over any commutative ring `R`, substituting `deutschSubstSeries R` into the unconstrained
Deutsch walk generating function `deutschWalkGF R i` yields `deutschWalkSolUnits R i`. -/
theorem subst_deutschWalkGF_eq_deutschWalkSolUnits (R : Type*) [CommRing R] (i : ℤ) :
    (deutschWalkGF R i).subst (deutschSubstSeries R) = deutschWalkSolUnits R i := by
  ext d
  let m : ℕ := i.natAbs + d + 1
  rw [(coeff_subst_deutschSubstSeries_congr fun k hk ↦ by
    simp [deutschNegStripCount_eq_deutschWalkCount_of_le (by omega : (k : ℤ) - i ≤ (m : ℤ))
      (by omega : k ≤ m)] :
    PowerSeries.coeff d ((deutschNegStripGF R m m i).subst (deutschSubstSeries R)) =
      PowerSeries.coeff d ((deutschWalkGF R i).subst (deutschSubstSeries R))).symm]
  by_cases hi_neg : i < 0
  · rw [subst_deutschNegStripGF_lt_zero_units (by omega : -(m : ℤ) ≤ i) (by omega : i ≤ (m : ℤ))
        hi_neg,
      coeff_mul_inv_oneSubXPowUnit_of_lt (by omega : 1 ≤ m + m + 3) (by omega : d < m + m + 3),
      show (((oneAddXUnit R) ^ (-i - 2) : (PowerSeries R)ˣ) : PowerSeries R) *
          (1 - PowerSeries.X ^ (i + (m : ℤ) + 1).toNat) * PowerSeries.X *
          (1 - PowerSeries.X ^ (m + 1)) * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
          (↑(oneSubXUnit R)⁻¹ : PowerSeries R) =
        (deutschWalkSolUnits R i * (1 - PowerSeries.X ^ (i + (m : ℤ) + 1).toNat)) *
          (1 - PowerSeries.X ^ (m + 1)) by rw [deutschWalkSolUnits_lt_zero hi_neg]; ring,
      coeff_mul_one_sub_X_pow_of_lt (by omega : d < m + 1),
      coeff_mul_one_sub_X_pow_of_lt (by omega : d < (i + (m : ℤ) + 1).toNat)]
  · have hi_nonneg : 0 ≤ i := not_lt.mp hi_neg
    rw [subst_deutschNegStripGF_ge_zero_units (by omega : -(m : ℤ) ≤ i) (by omega : i ≤ (m : ℤ))
        hi_nonneg,
      coeff_mul_inv_oneSubXPowUnit_of_lt (by omega : 1 ≤ m + m + 3) (by omega : d < m + m + 3),
      show PowerSeries.X ^ i.toNat * (1 - PowerSeries.X ^ (m + 2)) *
          (1 - PowerSeries.X ^ (2 - i + (m : ℤ)).toNat) *
          (1 + PowerSeries.X + PowerSeries.X ^ 2) * (↑(oneSubXUnit R)⁻¹ : PowerSeries R) *
          (((oneAddXUnit R) ^ (-(i + 2)) : (PowerSeries R)ˣ) : PowerSeries R) =
        (deutschWalkSolUnits R i * (1 - PowerSeries.X ^ (m + 2))) *
          (1 - PowerSeries.X ^ (2 - i + (m : ℤ)).toNat) by
          rw [deutschWalkSolUnits_ge_zero hi_nonneg]; ring,
      coeff_mul_one_sub_X_pow_of_lt (by omega : d < (2 - i + (m : ℤ)).toNat),
      coeff_mul_one_sub_X_pow_of_lt (by omega : d < m + 2)]

open scoped PowerSeries.WithPiTopology in
/-- Removing both boundaries simultaneously (`(t, h) = (m, m) → ∞`):
`deutschNegStripGF R m m i` converges in `PowerSeries.WithPiTopology` to the unconstrained walk
generating function `deutschWalkGF R i`. -/
theorem tendsto_deutschNegStripGF_diag_atTop (R : Type*) [CommRing R] [TopologicalSpace R]
    (i : ℤ) :
    Filter.Tendsto (fun m ↦ deutschNegStripGF R m m i) Filter.atTop
      (nhds (deutschWalkGF R i)) := by
  refine tendsto_of_eventually_coeff_eq fun n ↦ ?_
  filter_upwards [Filter.eventually_ge_atTop (n + i.natAbs)] with m hm
  simp [deutschNegStripCount_eq_deutschWalkCount_of_le (by omega : (n : ℤ) - i ≤ (m : ℤ))
    (by omega : n ≤ m)]

open scoped PowerSeries.WithPiTopology in
/-- Removing both boundaries simultaneously after substituting `deutschSubstSeries R`:
`(deutschNegStripGF R m m i).subst (deutschSubstSeries R)` converges in
`PowerSeries.WithPiTopology` to `deutschWalkSolUnits R i`. -/
theorem tendsto_subst_deutschNegStripGF_diag_atTop (R : Type*) [CommRing R] [TopologicalSpace R]
    (i : ℤ) :
    Filter.Tendsto (fun m ↦ (deutschNegStripGF R m m i).subst (deutschSubstSeries R))
      Filter.atTop (nhds (deutschWalkSolUnits R i)) := by
  rw [← subst_deutschWalkGF_eq_deutschWalkSolUnits]
  refine tendsto_subst_deutschSubstSeries_of_eventually_coeff_eq fun n ↦ ?_
  filter_upwards [Filter.eventually_ge_atTop (n + i.natAbs)] with m hm
  simp [deutschNegStripCount_eq_deutschWalkCount_of_le (by omega : (n : ℤ) - i ≤ (m : ℤ))
    (by omega : n ≤ m)]

/-- Over any field `K`, coercing `(deutschWalkGF K i).subst (deutschSubstSeries K)` into
`LaurentSeries K` for `i < 0` yields `(1 + v) ^ (-i - 2) * v * (1 + v + v ^ 2) / (1 - v)`. -/
theorem coe_subst_deutschWalkGF_lt_zero {K : Type*} [Field K] {i : ℤ} (hi_neg : i < 0) :
    (((deutschWalkGF K i).subst (deutschSubstSeries K) : PowerSeries K) : LaurentSeries K) =
      let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
      (1 + v) ^ (-i - 2) * v * (1 + v + v ^ 2) / (1 - v) := by
  rw [subst_deutschWalkGF_eq_deutschWalkSolUnits, deutschWalkSolUnits_lt_zero hi_neg]
  dsimp only
  simp only [PowerSeries.coe_mul, coe_powerSeries_unit_zpow, coe_powerSeries_unit_inv,
    val_oneAddXUnit, val_oneSubXUnit, PowerSeries.coe_add, PowerSeries.coe_sub,
    PowerSeries.coe_one, PowerSeries.coe_pow, div_eq_mul_inv]

/-- Over any field `K`, coercing `(deutschWalkGF K i).subst (deutschSubstSeries K)` into
`LaurentSeries K` for `0 ≤ i` yields `v ^ i * (1 + v + v ^ 2) / ((1 - v) * (1 + v) ^ (i + 2))`. -/
theorem coe_subst_deutschWalkGF_ge_zero {K : Type*} [Field K] {i : ℤ} (hi_nonneg : 0 ≤ i) :
    (((deutschWalkGF K i).subst (deutschSubstSeries K) : PowerSeries K) : LaurentSeries K) =
      let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
      v ^ i * (1 + v + v ^ 2) / ((1 - v) * (1 + v) ^ (i + 2)) := by
  rw [subst_deutschWalkGF_eq_deutschWalkSolUnits, deutschWalkSolUnits_ge_zero hi_nonneg]
  dsimp only
  let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
  simp only [PowerSeries.coe_mul, coe_powerSeries_unit_zpow, coe_powerSeries_unit_inv,
    val_oneAddXUnit, val_oneSubXUnit, PowerSeries.coe_add, PowerSeries.coe_sub,
    PowerSeries.coe_one, PowerSeries.coe_pow]
  have hvi : v ^ i.toNat = v ^ i := by rw [← zpow_natCast, Int.toNat_of_nonneg hi_nonneg]
  change v ^ i.toNat * (1 + v + v ^ 2) * (1 - v)⁻¹ * (1 + v) ^ (-(i + 2)) =
    v ^ i * (1 + v + v ^ 2) / ((1 - v) * (1 + v) ^ (i + 2))
  rw [hvi, zpow_neg, div_eq_mul_inv, mul_inv]; ring

/-! ### 6. Concrete strip generating-function sanity check -/

/-- Concrete evaluation on the non-degenerate strip `[0, 3]` (`m = 4`, `t = 2`, `j = 1`):
`deutschStripCount 4 2 1 0 = 0`, `deutschStripCount 4 2 1 1 = 1` (step `-1`), and
`deutschStripCount 4 2 1 2 = 2` (steps `(-2, +1)` and `(+1, -2)`), so `[X ^ 2]` of the closed form
`deutschStripSolUnits 4 2 X (oneAddXUnit ℤ) (oneSubXUnit ℤ) (oneSubXPowUnit ℤ _) ⟨1, _⟩`
equals `1` (`1 * [X^2](z) + 2 * [X^2](z^2) = -1 + 2 = 1`). -/
theorem coeff_two_deutschStripSolUnits_four_two_one :
    deutschStripCount 4 2 1 2 = 2 ∧
      PowerSeries.coeff 2
        (deutschStripSolUnits 4 2 (PowerSeries.X : PowerSeries ℤ) (oneAddXUnit ℤ) (oneSubXUnit ℤ)
          (oneSubXPowUnit ℤ (by omega : 1 ≤ 4 + 2)) ⟨1, by omega⟩) = 1 := by
  have hc0 : deutschStripCount 4 2 1 0 = 0 := by simp [deutschStripCount_zero]
  have hc1 (j : ℕ) (hj : j < 4) :
      deutschStripCount 4 2 j 1 = if j = 2 then 0 else 1 := by
    rw [deutschStripCount_succ 4 2 j 0 hj]
    interval_cases j <;>
      simp [deutschStripCount_zero, show Finset.Ico 1 4 = {1, 2, 3} from by decide,
        show Finset.Ico 2 4 = {2, 3} from by decide, show Finset.Ico 3 4 = {3} from rfl]
  have hc2 : deutschStripCount 4 2 1 2 = 2 := by
    rw [deutschStripCount_succ 4 2 1 1 (by omega),
      show Finset.Ico (1 + 1) 4 = {2, 3} from by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton, hc1 0 (by omega), hc1 2 (by omega), hc1 3 (by omega)]; simp
  refine ⟨hc2, ?_⟩
  rw [← subst_deutschStripGF_eq_deutschStripSolUnits (R := ℤ) (by omega : 2 < 4) ⟨1, by omega⟩]
  let P : PowerSeries ℤ := PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 2
  have hcongr : PowerSeries.coeff 2 ((deutschStripGF ℤ 4 2 1).subst (deutschSubstSeries ℤ)) =
      PowerSeries.coeff 2 (P.subst (deutschSubstSeries ℤ)) := by
    refine coeff_subst_deutschSubstSeries_congr fun k hk ↦ ?_
    interval_cases k <;> simp [P, hc0, hc1 1 (by omega), hc2, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow]
  rw [hcongr, show P.subst (deutschSubstSeries ℤ) =
      deutschSubstSeries ℤ + (deutschSubstSeries ℤ) ^ 2 + (deutschSubstSeries ℤ) ^ 2 by
    simp only [P, PowerSeries.subst_add (hasSubst_deutschSubstSeries ℤ),
      PowerSeries.subst_pow (hasSubst_deutschSubstSeries ℤ),
      PowerSeries.subst_X (hasSubst_deutschSubstSeries ℤ)]]
  have hsq : PowerSeries.coeff 2 ((deutschSubstSeries ℤ) ^ 2) = 1 := by
    rw [deutschSubstSeries_def, mul_pow, show PowerSeries.coeff 2 _ = PowerSeries.coeff (0 + 2)
      (PowerSeries.X ^ 2 * (↑(trinomXUnit ℤ)⁻¹ : PowerSeries ℤ) ^ 2) from rfl,
      PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      constantCoeff_inv_trinomXUnit, one_pow]
  rw [map_add, map_add, coeff_two_deutschSubstSeries, hsq]; norm_num

end

end Papers.arxiv_2108_12797
