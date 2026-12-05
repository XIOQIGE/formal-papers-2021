module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candice Marshall, Asamoah Nkwanta,
   "Constructing Pseudo-involutions in the Riordan Group", arXiv:2105.12671,
   https://arxiv.org/abs/2105.12671. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Riordan.Basic
public import PaperLib.Combinatorics.Riordan.Sequence
public import Papers.arxiv_2105_12671.Defs

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Stochastic Lucas Riordan Array and Stochastic Lucas Matrix

This module formalizes Section 4 of Marshall and Nkwanta (`arXiv:2105.12671`), establishing the
characterization of stochastic Riordan arrays, constructing the improper stochastic Lucas array
from the modified Lucas numbers, passing to the proper stochastic Lucas matrix by removing the
leading `1`, verifying both displayed `10 × 10` lower-triangular prefixes, and deriving closed
forms, the first eight terms, and infinitude for both the `A`-sequence and the `Z`-sequence.
All proofs use standard Lean axioms.

## Main declarations

- **Lemma 20**: `lemma20_stochastic_f`, `lemma20_stochastic_constantCoeff_g`,
  `isStochastic_iff_f_eq`, `isStochasticRiordanMatrix_iff_f_eq`.
- **Example 21 (Stochastic Lucas array)**: `stochasticLucasArray`, `stochasticLucasArray_f_eq`,
  `stochasticLucasArray_isStochastic`, `stochasticLucasArray_not_proper`,
  `stochasticLucasArrayTable`, `stochasticLucasArray_leadPrincipal_9`.
- **Stochastic Lucas matrix**: `shift_modLucasSeries_sub_one`, `stochasticLucasMatrix`,
  `stochasticLucasMatrix_f_eq`, `stochasticLucasMatrix_isStochastic`,
  `stochasticLucasMatrix_isNormalized`, `stochasticLucasMatrixTable`,
  `stochasticLucasMatrix_leadPrincipal_9`.
- **`A`- and `Z`-sequences**: `stochasticLucasMatrix_aSeries_eq`,
  `stochasticLucasMatrix_aSeq_even`, `stochasticLucasMatrix_aSeq_odd`,
  `stochasticLucasMatrix_aSeq_first_eight`, `stochasticLucasMatrix_aSeq_infinite`,
  `stochasticLucasMatrix_zSeries_subst_f`, `stochasticLucasMatrix_aSeries_mul_zSeries`,
  `stochasticLucasMatrix_one_sub_X_mul_zSeries`, `stochasticLucasMatrix_zSeries_eq`,
  `stochasticLucasMatrix_zSeq_first_eight`, `stochasticLucasMatrix_zSeq_infinite`.
-/

public section

namespace Papers.arxiv_2105_12671

open Combinatorics PowerSeries
open scoped BigOperators

/-! ### 1. Characterization of Stochastic Riordan Arrays (Lemma 20) -/

section Lemma20

variable {R : Type*} [CommRing R]

private theorem invOneSubX_subst_mul_one_sub (P : RiordanPair R) :
    (invOneSubX R).subst P.f * (1 - P.f) = 1 := by
  have hsub : PowerSeries.HasSubst P.f := .of_constantCoeff_zero' P.constantCoeff_f
  have h1 : (1 - X : R⟦X⟧).subst P.f = 1 - P.f := by
    rw [← PowerSeries.coe_substAlgHom (R := R) hsub, map_sub, map_one, PowerSeries.substAlgHom_X]
  rw [← h1, ← PowerSeries.coe_substAlgHom (R := R) hsub, ← map_mul,
    invOneSubX_mul_one_sub_X, map_one]

private theorem isStochastic_iff_mul_subst_invOneSubX (P : RiordanPair R) :
    P.IsStochastic ↔ P.g * (invOneSubX R).subst P.f = invOneSubX R := by
  rw [RiordanPair.isStochastic_iff, PowerSeries.ext_iff]
  constructor <;> intro h n
  · have hft := P.ltMulVec_toMatrix_apply (invOneSubX R) n
    simp only [coeff_invOneSubX, mul_one] at hft
    rw [← hft, h n, coeff_invOneSubX]
  · have hft := P.ltMulVec_toMatrix_apply (invOneSubX R) n
    simp only [coeff_invOneSubX, mul_one] at hft
    rw [hft, h n, coeff_invOneSubX]

/-- Lemma 20: if a general Riordan pair `(g, f)` is stochastic, then
`f(z) = -g(z) + z * g(z) + 1`. -/
theorem lemma20_stochastic_f {P : RiordanPair R} (hP : P.IsStochastic) :
    P.f = -P.g + X * P.g + 1 := by
  have hmul : P.g * (invOneSubX R).subst P.f = invOneSubX R :=
    (isStochastic_iff_mul_subst_invOneSubX P).mp hP
  have h1 : P.g * (1 - X) = 1 - P.f := by
    calc
      P.g * (1 - X) = P.g * ((invOneSubX R).subst P.f * (1 - P.f)) * (1 - X) := by
            rw [invOneSubX_subst_mul_one_sub, mul_one]
      _ = (P.g * (invOneSubX R).subst P.f) * (1 - X) * (1 - P.f) := by ring
      _ = invOneSubX R * (1 - X) * (1 - P.f) := by rw [hmul]
      _ = 1 - P.f := by rw [invOneSubX_mul_one_sub_X, one_mul]
  linear_combination h1

/-- If a general Riordan pair `(g, f)` is stochastic, then `g(0) = 1`. -/
theorem lemma20_stochastic_constantCoeff_g {P : RiordanPair R} (hP : P.IsStochastic) :
    PowerSeries.constantCoeff P.g = 1 := by
  have hf := congrArg PowerSeries.constantCoeff (lemma20_stochastic_f hP)
  simp only [P.constantCoeff_f, map_add, map_neg, map_mul, PowerSeries.constantCoeff_X,
    zero_mul, add_zero, map_one] at hf
  linear_combination hf

/-- Characterization of stochastic general Riordan pairs: `P` is stochastic if and only if
`P.f = -P.g + X * P.g + 1`. -/
theorem isStochastic_iff_f_eq (P : RiordanPair R) :
    P.IsStochastic ↔ P.f = -P.g + X * P.g + 1 := by
  refine ⟨lemma20_stochastic_f, fun hf ↦ ?_⟩
  rw [isStochastic_iff_mul_subst_invOneSubX]
  have h1 : P.g * (1 - X) = 1 - P.f := by linear_combination hf
  calc
    P.g * (invOneSubX R).subst P.f
        = P.g * (1 - X) * invOneSubX R * (invOneSubX R).subst P.f := by
          rw [mul_assoc P.g, one_sub_X_mul_invOneSubX, mul_one]
    _ = (1 - P.f) * invOneSubX R * (invOneSubX R).subst P.f := by rw [h1]
    _ = ((invOneSubX R).subst P.f * (1 - P.f)) * invOneSubX R := by ring
    _ = invOneSubX R := by rw [invOneSubX_subst_mul_one_sub, one_mul]

/-- Characterization of proper stochastic Riordan matrices: `D` is stochastic if and only if
`D.f = -D.g + X * D.g + 1`. -/
theorem isStochasticRiordanMatrix_iff_f_eq (D : RiordanArray R) :
    IsStochasticRiordanMatrix D ↔ D.f = -D.g + X * D.g + 1 := by
  let P : RiordanPair R := ⟨D.g, D.f, D.constantCoeff_f⟩
  have hentry : ∀ n k : ℕ, P.entry n k = D.entry n k := fun n k ↦ by
    rw [RiordanPair.entry_def, RiordanArray.entry_def]
  have hiff : IsStochasticRiordanMatrix D ↔ P.IsStochastic := by
    simp only [isStochasticRiordanMatrix_iff, RiordanPair.isStochastic_iff, hentry]
  exact hiff.trans (isStochastic_iff_f_eq P)

end Lemma20

/-! ### 2. Coefficient Extraction Helpers for `(1 - z - z^2)`-Recurrences -/

private theorem coeff_fibDenom_mul_one (c : ℂ⟦X⟧) :
    PowerSeries.coeff 1 ((1 - X - X ^ 2) * c) =
      PowerSeries.coeff 1 c - PowerSeries.coeff 0 c := by
  rw [show (1 - X - X ^ 2) * c = c - X * c - X ^ 2 * c by ring,
    map_sub, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul']
  simp

private theorem coeff_fibDenom_mul_add_two (c : ℂ⟦X⟧) (m : ℕ) :
    PowerSeries.coeff (m + 2) ((1 - X - X ^ 2) * c) =
      PowerSeries.coeff (m + 2) c - PowerSeries.coeff (m + 1) c - PowerSeries.coeff m c := by
  rw [show (1 - X - X ^ 2) * c = c - X * c - X ^ 2 * c by ring,
    map_sub, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul']
  have h2 : (2 : ℕ) ≤ m + 2 := by omega
  have hs : m + 2 - 2 = m := by omega
  simp [h2, hs]

/-! ### 3. Example 21: The Stochastic Lucas Array -/

/-- Example 21: the (improper) stochastic Lucas array
`((1 + z^2)/(1 - z - z^2), (-2z^2 + z^3)/(1 - z - z^2))`. -/
noncomputable def stochasticLucasArray : RiordanPair ℂ where
  g := modLucasSeries ℂ
  f := (-2 * X ^ 2 + X ^ 3) * fibSeries ℂ
  constantCoeff_f := by simp

/-- First generating series of `stochasticLucasArray`. -/
@[simp]
theorem stochasticLucasArray_g : stochasticLucasArray.g = modLucasSeries ℂ := by rfl

/-- Second generating series of `stochasticLucasArray`. -/
@[simp]
theorem stochasticLucasArray_f :
    stochasticLucasArray.f = (-2 * X ^ 2 + X ^ 3) * fibSeries ℂ := by rfl

/-- `stochasticLucasArray` satisfies the Lemma 20 relation `f = -g + X * g + 1`. -/
theorem stochasticLucasArray_f_eq :
    stochasticLucasArray.f =
      -stochasticLucasArray.g + X * stochasticLucasArray.g + 1 := by
  rw [stochasticLucasArray_f, stochasticLucasArray_g, modLucasSeries_def]
  have h1 : (1 : ℂ⟦X⟧) = (1 - X - X ^ 2) * fibSeries ℂ := (denom_mul_fibSeries ℂ).symm
  calc
    (-2 * X ^ 2 + X ^ 3) * fibSeries ℂ
        = -((1 + X ^ 2) * fibSeries ℂ) + X * ((1 + X ^ 2) * fibSeries ℂ) +
            (1 - X - X ^ 2) * fibSeries ℂ := by ring
    _ = -((1 + X ^ 2) * fibSeries ℂ) + X * ((1 + X ^ 2) * fibSeries ℂ) + 1 := by rw [← h1]

/-- The stochastic Lucas array is stochastic. -/
theorem stochasticLucasArray_isStochastic : stochasticLucasArray.IsStochastic :=
  (isStochastic_iff_f_eq stochasticLucasArray).mpr stochasticLucasArray_f_eq

/-- The stochastic Lucas array is improper (vertically stretched), since `[z^1] f(z) = 0`. -/
theorem stochasticLucasArray_not_proper : PowerSeries.coeff 1 stochasticLucasArray.f = 0 := by
  rw [stochasticLucasArray_f,
    show (-2 * X ^ 2 + X ^ 3) * fibSeries ℂ = X ^ 2 * ((-2 + X) * fibSeries ℂ) by ring,
    PowerSeries.coeff_X_pow_mul']
  simp

private def slaEntryInt : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 1, 0 => 1
  | 2, 0 => 3
  | n + 3, 0 => slaEntryInt (n + 2) 0 + slaEntryInt (n + 1) 0
  | 0, _ + 1 => 0
  | 1, _ + 1 => 0
  | 2, k + 1 => -2 * slaEntryInt 0 k
  | n + 3, k + 1 =>
      slaEntryInt (n + 2) (k + 1) + slaEntryInt (n + 1) (k + 1) -
        2 * slaEntryInt (n + 1) k + slaEntryInt n k

private theorem slaEntryInt_col0 (n : ℕ) : slaEntryInt n 0 = (modLucasSeq n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => simp [slaEntryInt]
    | m + 3 =>
      rw [slaEntryInt, ih (m + 2) (by omega), ih (m + 1) (by omega),
        modLucasSeq_add_three, Nat.cast_add]

private theorem stochasticLucasArray_entry_eq_int (n k : ℕ) :
    stochasticLucasArray.entry n k = (slaEntryInt n k : ℂ) := by
  induction k generalizing n with
  | zero =>
    rw [RiordanPair.entry_def, stochasticLucasArray_g, pow_zero, mul_one,
      coeff_modLucasSeries, slaEntryInt_col0, Int.cast_natCast]
  | succ k ihk =>
    set c1 := stochasticLucasArray.g * stochasticLucasArray.f ^ (k + 1)
    set c0 := stochasticLucasArray.g * stochasticLucasArray.f ^ k
    have hcol : (1 - X - X ^ 2) * c1 = -(X ^ 2 * c0) - X ^ 2 * c0 + X ^ 3 * c0 := by
      calc
        (1 - X - X ^ 2) * c1
            = ((1 - X - X ^ 2) * fibSeries ℂ) * ((-2 * X ^ 2 + X ^ 3) * c0) := by
              simp only [c1, c0, pow_succ, stochasticLucasArray_f]; ring
        _ = -(X ^ 2 * c0) - X ^ 2 * c0 + X ^ 3 * c0 := by rw [denom_mul_fibSeries]; ring
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      have hc := congrArg (PowerSeries.coeff n) hcol
      match n with
      | 0 => simp [RiordanPair.entry_def, slaEntryInt]
      | 1 =>
        have h0 := ihn 0 (by omega)
        rw [coeff_fibDenom_mul_one] at hc
        simp only [map_add, map_sub, map_neg, PowerSeries.coeff_X_pow_mul'] at hc
        simp only [RiordanPair.entry_def, slaEntryInt, Int.cast_zero] at h0 ⊢
        have hc' : PowerSeries.coeff 1 c1 - PowerSeries.coeff 0 c1 = 0 := by simpa using hc
        linear_combination hc' + h0
      | 2 =>
        have h0 := ihn 0 (by omega); have h1 := ihn 1 (by omega); have hk0 := ihk 0
        rw [coeff_fibDenom_mul_add_two c1 0] at hc
        simp only [map_add, map_sub, map_neg, PowerSeries.coeff_X_pow_mul'] at hc
        simp only [RiordanPair.entry_def, slaEntryInt, Int.cast_zero, Int.cast_mul,
          Int.cast_neg, Int.cast_ofNat] at h0 h1 hk0 ⊢
        have hc' : PowerSeries.coeff 2 c1 - PowerSeries.coeff 1 c1 - PowerSeries.coeff 0 c1 =
            -PowerSeries.coeff 0 c0 - PowerSeries.coeff 0 c0 := by simpa using hc
        linear_combination hc' + h1 + h0 - 2 * hk0
      | m + 3 =>
        have hm2 := ihn (m + 2) (by omega); have hm1 := ihn (m + 1) (by omega)
        have hk1 := ihk (m + 1); have hk0 := ihk m
        rw [coeff_fibDenom_mul_add_two c1 (m + 1)] at hc
        simp only [map_add, map_sub, map_neg, PowerSeries.coeff_X_pow_mul'] at hc
        have h2 : (2 : ℕ) ≤ m + 3 := by omega
        have h3 : (3 : ℕ) ≤ m + 3 := by omega
        have hs2 : m + 3 - 2 = m + 1 := by omega
        have hs3 : m + 3 - 3 = m := by omega
        simp only [h2, h3, ↓reduceIte, hs2, hs3] at hc
        simp only [RiordanPair.entry_def] at hm2 hm1 hk1 hk0 ⊢
        simp only [slaEntryInt, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        linear_combination hc + hm2 + hm1 - 2 * hk1 + hk0

/-- The displayed `10 × 10` lower-triangular prefix of `stochasticLucasArray` in Example 21. -/
@[expose]
def stochasticLucasArrayTable : Matrix (Fin 10) (Fin 10) ℤ :=
  !![ 1,    0,   0,    0,  0, 0, 0, 0, 0, 0;
      1,    0,   0,    0,  0, 0, 0, 0, 0, 0;
      3,   -2,   0,    0,  0, 0, 0, 0, 0, 0;
      4,   -3,   0,    0,  0, 0, 0, 0, 0, 0;
      7,  -10,   4,    0,  0, 0, 0, 0, 0, 0;
     11,  -18,   8,    0,  0, 0, 0, 0, 0, 0;
     18,  -38,  29,   -8,  0, 0, 0, 0, 0, 0;
     29,  -71,  63,  -20,  0, 0, 0, 0, 0, 0;
     47, -134, 150,  -78, 16, 0, 0, 0, 0, 0;
     76, -245, 317, -195, 48, 0, 0, 0, 0, 0]

private theorem slaEntryInt_eq_table (i j : Fin 10) :
    slaEntryInt i.1 j.1 = stochasticLucasArrayTable i j := by
  have h :
      List.ofFn (fun a : Fin 10 ↦ List.ofFn (fun b : Fin 10 ↦ slaEntryInt a.1 b.1)) =
      List.ofFn (fun a : Fin 10 ↦
        List.ofFn (fun b : Fin 10 ↦ stochasticLucasArrayTable a b)) := by
    decide
  exact congrFun (List.ofFn_inj.mp (congrFun (List.ofFn_inj.mp h) i)) j

/-- Verification of all `100` entries of the displayed `10 × 10` stochastic Lucas array. -/
theorem stochasticLucasArray_leadPrincipal_9 :
    stochasticLucasArray.toMatrix.leadPrincipal 9 =
      stochasticLucasArrayTable.map (Int.castRingHom ℂ) := by
  ext i j
  simp only [Matrix.leadPrincipal_apply, RiordanPair.toMatrix_apply, Matrix.map_apply,
    Int.coe_castRingHom]
  rw [stochasticLucasArray_entry_eq_int, slaEntryInt_eq_table i j]

/-! ### 4. The Proper Stochastic Lucas Matrix -/

/-- Removing the leading `1` from `modLucasSeries ℂ` by subtracting `1` and shifting gives
`(1 + 2 * X) * fibSeries ℂ = (1 + 2z)/(1 - z - z^2)`. -/
theorem shift_modLucasSeries_sub_one :
    PowerSeries.shift (modLucasSeries ℂ - 1) = (1 + 2 * X) * fibSeries ℂ := by
  have hsub : modLucasSeries ℂ - 1 = X * ((1 + 2 * X) * fibSeries ℂ) := by
    rw [modLucasSeries_def]
    have h1 : (1 : ℂ⟦X⟧) = (1 - X - X ^ 2) * fibSeries ℂ := (denom_mul_fibSeries ℂ).symm
    calc
      (1 + X ^ 2) * fibSeries ℂ - 1
          = (1 + X ^ 2) * fibSeries ℂ - (1 - X - X ^ 2) * fibSeries ℂ := by rw [← h1]
      _ = X * ((1 + 2 * X) * fibSeries ℂ) := by ring
  rw [hsub, PowerSeries.shift_X_mul]

/-- The proper stochastic Lucas matrix
`((1 + 2z)/(1 - z - z^2), (-2z + z^2)/(1 - z - z^2))`. -/
noncomputable def stochasticLucasMatrix : RiordanArray ℂ where
  g := (1 + 2 * X) * fibSeries ℂ
  f := (-2 * X + X ^ 2) * fibSeries ℂ
  isUnit_constantCoeff_g := by simp
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by
    rw [show (-2 * X + X ^ 2) * fibSeries ℂ = X * ((-2 + X) * fibSeries ℂ) by ring,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [map_mul, map_add, map_neg, map_ofNat, PowerSeries.constantCoeff_X, add_zero,
      constantCoeff_fibSeries, mul_one]
    exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- First generating series of `stochasticLucasMatrix`. -/
@[simp]
theorem stochasticLucasMatrix_g :
    stochasticLucasMatrix.g = (1 + 2 * X) * fibSeries ℂ := by rfl

/-- Second generating series of `stochasticLucasMatrix`. -/
@[simp]
theorem stochasticLucasMatrix_f :
    stochasticLucasMatrix.f = (-2 * X + X ^ 2) * fibSeries ℂ := by rfl

/-- `stochasticLucasMatrix` satisfies the Lemma 20 relation `f = -g + X * g + 1`. -/
theorem stochasticLucasMatrix_f_eq :
    stochasticLucasMatrix.f =
      -stochasticLucasMatrix.g + X * stochasticLucasMatrix.g + 1 := by
  rw [stochasticLucasMatrix_f, stochasticLucasMatrix_g]
  have h1 : (1 : ℂ⟦X⟧) = (1 - X - X ^ 2) * fibSeries ℂ := (denom_mul_fibSeries ℂ).symm
  calc
    (-2 * X + X ^ 2) * fibSeries ℂ
        = -((1 + 2 * X) * fibSeries ℂ) + X * ((1 + 2 * X) * fibSeries ℂ) +
            (1 - X - X ^ 2) * fibSeries ℂ := by ring
    _ = -((1 + 2 * X) * fibSeries ℂ) + X * ((1 + 2 * X) * fibSeries ℂ) + 1 := by rw [← h1]

/-- The stochastic Lucas matrix is a stochastic Riordan matrix. -/
theorem stochasticLucasMatrix_isStochastic :
    IsStochasticRiordanMatrix stochasticLucasMatrix :=
  (isStochasticRiordanMatrix_iff_f_eq stochasticLucasMatrix).mpr stochasticLucasMatrix_f_eq

/-- The stochastic Lucas matrix is normalized (`g(0) = 1`). -/
theorem stochasticLucasMatrix_isNormalized : stochasticLucasMatrix.IsNormalized := by
  rw [RiordanArray.isNormalized_iff, stochasticLucasMatrix_g]
  simp

private def slmEntryInt : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 1, 0 => 3
  | n + 2, 0 => slmEntryInt (n + 1) 0 + slmEntryInt n 0
  | 0, _ + 1 => 0
  | 1, k + 1 => -2 * slmEntryInt 0 k
  | n + 2, k + 1 =>
      slmEntryInt (n + 1) (k + 1) + slmEntryInt n (k + 1) -
        2 * slmEntryInt (n + 1) k + slmEntryInt n k

private theorem slmEntryInt_col0 (n : ℕ) :
    PowerSeries.coeff n stochasticLucasMatrix.g = (slmEntryInt n 0 : ℂ) := by
  set g := stochasticLucasMatrix.g
  have hg : (1 - X - X ^ 2) * g = 1 + 2 * X := by
    calc
      (1 - X - X ^ 2) * g = (1 + 2 * X) * ((1 - X - X ^ 2) * fibSeries ℂ) := by
            simp only [g, stochasticLucasMatrix_g]; ring
      _ = 1 + 2 * X := by rw [denom_mul_fibSeries, mul_one]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hc := congrArg (PowerSeries.coeff n) hg
    match n with
    | 0 => simp [g, slmEntryInt]
    | 1 =>
      have h0 := ih 0 (by omega)
      rw [coeff_fibDenom_mul_one] at hc
      simp only [slmEntryInt, Int.cast_one, Int.cast_ofNat] at h0 ⊢
      have hc' : PowerSeries.coeff 1 g - PowerSeries.coeff 0 g = 1 + 1 := by
        simpa [two_mul] using hc
      linear_combination hc' + h0
    | m + 2 =>
      have hm1 := ih (m + 1) (by omega); have hm0 := ih m (by omega)
      rw [coeff_fibDenom_mul_add_two] at hc
      have hne0 : m + 2 ≠ 0 := by omega
      have hne1 : m + 2 ≠ 1 := by omega
      have hc' : PowerSeries.coeff (m + 2) g - PowerSeries.coeff (m + 1) g -
          PowerSeries.coeff m g = 0 := by
        simpa [two_mul, PowerSeries.coeff_one, PowerSeries.coeff_X, hne0, hne1] using hc
      simp only [slmEntryInt, Int.cast_add]
      linear_combination hc' + hm1 + hm0

private theorem stochasticLucasMatrix_entry_eq_int (n k : ℕ) :
    stochasticLucasMatrix.entry n k = (slmEntryInt n k : ℂ) := by
  induction k generalizing n with
  | zero => rw [RiordanArray.entry_def, pow_zero, mul_one, slmEntryInt_col0]
  | succ k ihk =>
    set c1 := stochasticLucasMatrix.g * stochasticLucasMatrix.f ^ (k + 1)
    set c0 := stochasticLucasMatrix.g * stochasticLucasMatrix.f ^ k
    have hcol : (1 - X - X ^ 2) * c1 = -(X * c0) - X * c0 + X ^ 2 * c0 := by
      calc
        (1 - X - X ^ 2) * c1
            = ((1 - X - X ^ 2) * fibSeries ℂ) * ((-2 * X + X ^ 2) * c0) := by
              simp only [c1, c0, pow_succ, stochasticLucasMatrix_f]; ring
        _ = -(X * c0) - X * c0 + X ^ 2 * c0 := by rw [denom_mul_fibSeries]; ring
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      have hc := congrArg (PowerSeries.coeff n) hcol
      match n with
      | 0 => simp [RiordanArray.entry_def, slmEntryInt]
      | 1 =>
        have h0 := ihn 0 (by omega); have hk0 := ihk 0
        rw [coeff_fibDenom_mul_one] at hc
        simp only [map_add, map_sub, map_neg, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_X_pow_mul'] at hc
        simp only [RiordanArray.entry_def, slmEntryInt, Int.cast_zero, Int.cast_mul,
          Int.cast_neg, Int.cast_ofNat] at h0 hk0 ⊢
        have hc' : PowerSeries.coeff 1 c1 - PowerSeries.coeff 0 c1 =
            -PowerSeries.coeff 0 c0 - PowerSeries.coeff 0 c0 := by simpa using hc
        linear_combination hc' + h0 - 2 * hk0
      | m + 2 =>
        have hm1 := ihn (m + 1) (by omega); have hm0 := ihn m (by omega)
        have hk1 := ihk (m + 1); have hk0 := ihk m
        rw [coeff_fibDenom_mul_add_two] at hc
        simp only [map_add, map_sub, map_neg, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_X_pow_mul'] at hc
        have h2 : (2 : ℕ) ≤ m + 2 := by omega
        have hs2 : m + 2 - 2 = m := by omega
        simp only [h2, ↓reduceIte, hs2] at hc
        simp only [RiordanArray.entry_def] at hm1 hm0 hk1 hk0 ⊢
        simp only [slmEntryInt, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        linear_combination hc + hm1 + hm0 - 2 * hk1 + hk0

/-- The displayed `10 × 10` lower-triangular prefix of `stochasticLucasMatrix`. -/
@[expose]
def stochasticLucasMatrixTable : Matrix (Fin 10) (Fin 10) ℤ :=
  !![  1,    0,    0,     0,    0,     0,    0,     0,    0,    0;
       3,   -2,    0,     0,    0,     0,    0,     0,    0,    0;
       4,   -7,    4,     0,    0,     0,    0,     0,    0,    0;
       7,  -14,   16,    -8,    0,     0,    0,     0,    0,    0;
      11,  -31,   41,   -36,   16,     0,    0,     0,    0,    0;
      18,  -60,  105,  -110,   80,   -32,    0,     0,    0,    0;
      29, -116,  235,  -315,  280,  -176,   64,     0,    0,    0;
      47, -216,  512,  -790,  880,  -688,  384,  -128,    0,    0;
      76, -397, 1063, -1894, 2425, -2344, 1648,  -832,  256,    0;
     123, -718, 2153, -4298, 6303, -7002, 6032, -3872, 1792, -512]

private theorem slmEntryInt_eq_table (i j : Fin 10) :
    slmEntryInt i.1 j.1 = stochasticLucasMatrixTable i j := by
  have h :
      List.ofFn (fun a : Fin 10 ↦ List.ofFn (fun b : Fin 10 ↦ slmEntryInt a.1 b.1)) =
      List.ofFn (fun a : Fin 10 ↦
        List.ofFn (fun b : Fin 10 ↦ stochasticLucasMatrixTable a b)) := by
    decide
  exact congrFun (List.ofFn_inj.mp (congrFun (List.ofFn_inj.mp h) i)) j

/-- Verification of all `100` entries of the displayed `10 × 10` stochastic Lucas matrix. -/
theorem stochasticLucasMatrix_leadPrincipal_9 :
    stochasticLucasMatrix.leadPrincipal 9 =
      stochasticLucasMatrixTable.map (Int.castRingHom ℂ) := by
  ext i j
  simp only [RiordanArray.leadPrincipal_apply, Matrix.map_apply, Int.coe_castRingHom]
  rw [stochasticLucasMatrix_entry_eq_int, slmEntryInt_eq_table i j]

/-! ### 5. Closed Forms, First Eight Terms, and Infinitude of the `A`- and `Z`-Sequences -/

private noncomputable def slmSqrt : ℂ⟦X⟧ :=
  sqrtSeries (1 + PowerSeries.C (5 / 4 : ℂ) * X ^ 2)

private theorem constantCoeff_radicand :
    PowerSeries.constantCoeff (1 + PowerSeries.C (5 / 4 : ℂ) * X ^ 2) = 1 := by simp

private theorem four_mul_slmSqrt_sq : 4 * slmSqrt ^ 2 = 4 + 5 * X ^ 2 := by
  rw [slmSqrt, sqrtSeries_sq constantCoeff_radicand, mul_add, mul_one, ← mul_assoc]
  have h45 : (4 : ℂ⟦X⟧) * PowerSeries.C (5 / 4 : ℂ) = 5 := by
    rw [← map_ofNat (PowerSeries.C (R := ℂ)) 4, ← map_mul,
      show (4 : ℂ) * (5 / 4 : ℂ) = 5 by norm_num, map_ofNat]
  rw [h45]

private theorem constantCoeff_slmSqrt : PowerSeries.constantCoeff slmSqrt = 1 :=
  constantCoeff_sqrtSeries constantCoeff_radicand

private theorem two_mul_C_half : (2 : ℂ⟦X⟧) * PowerSeries.C (1 / 2 : ℂ) = 1 := by
  rw [← map_ofNat (PowerSeries.C (R := ℂ)) 2, ← map_mul]; norm_num

private theorem isUnit_four_ps : IsUnit (4 : ℂ⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_ofNat]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

private theorem coeff_subst_C_mul_X_sq {R : Type*} [CommRing R] (φ : R⟦X⟧) (a : R) :
    (∀ m : ℕ, PowerSeries.coeff (2 * m) (φ.subst (PowerSeries.C a * X ^ 2)) =
      PowerSeries.coeff m φ * a ^ m) ∧
    (∀ m : ℕ, PowerSeries.coeff (2 * m + 1) (φ.subst (PowerSeries.C a * X ^ 2)) = 0) := by
  have h0 : PowerSeries.constantCoeff (PowerSeries.C a * X ^ 2) = 0 := by simp
  have hpow : ∀ k : ℕ, (PowerSeries.C a * X ^ 2) ^ k = PowerSeries.C (a ^ k) * X ^ (2 * k) :=
    fun k ↦ by rw [mul_pow, map_pow, ← pow_mul]
  constructor
  · intro m
    rw [PowerSeries.coeff_subst_eq_sum_range φ h0 (2 * m), Finset.sum_eq_single m]
    · rw [hpow, PowerSeries.coeff_C_mul_X_pow]; simp [smul_eq_mul]
    · intro k _ hkm
      rw [hpow, PowerSeries.coeff_C_mul_X_pow]
      have hne : 2 * m ≠ 2 * k := by omega
      simp [hne]
    · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
  · intro m
    rw [PowerSeries.coeff_subst_eq_sum_range φ h0 (2 * m + 1)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hpow, PowerSeries.coeff_C_mul_X_pow]
    have hne : 2 * m + 1 ≠ 2 * k := by omega
    simp [hne]

private theorem coeff_slmSqrt_even (m : ℕ) :
    PowerSeries.coeff (2 * m) slmSqrt =
      ((Ring.choose (1 / 2 : ℚ) m : ℚ) : ℂ) * (5 / 4 : ℂ) ^ m := by
  have hsub :
      (1 + PowerSeries.C (5 / 4 : ℂ) * X ^ 2) - 1 = PowerSeries.C (5 / 4 : ℂ) * X ^ 2 := by ring
  rw [slmSqrt, sqrtSeries_def, hsub, (coeff_subst_C_mul_X_sq _ _).1 m,
    PowerSeries.binomialSeries_coeff, Rat.smul_one_eq_cast]

private theorem coeff_slmSqrt_odd (m : ℕ) : PowerSeries.coeff (2 * m + 1) slmSqrt = 0 := by
  have hsub :
      (1 + PowerSeries.C (5 / 4 : ℂ) * X ^ 2) - 1 = PowerSeries.C (5 / 4 : ℂ) * X ^ 2 := by ring
  rw [slmSqrt, sqrtSeries_def, hsub, (coeff_subst_C_mul_X_sq _ _).2 m]

private theorem ringChoose_half_succ (m : ℕ) :
    ((m + 1 : ℕ) : ℚ) * Ring.choose (1 / 2 : ℚ) (m + 1) =
      Ring.choose (1 / 2 : ℚ) m * ((1 / 2 : ℚ) - m) := by
  simpa [Nat.choose_succ_self_right, Ring.choose_one_right] using
    Ring.choose_smul_choose (1 / 2 : ℚ) (Nat.le_succ m)

private theorem coeff_slmSqrt_even_ne_zero (m : ℕ) : PowerSeries.coeff (2 * m) slmSqrt ≠ 0 := by
  have hne : ∀ k : ℕ, Ring.choose (1 / 2 : ℚ) k ≠ 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have h1 : ((1 / 2 : ℚ) - k) ≠ 0 := fun h ↦ by
        have h2 : (1 : ℚ) = 2 * (k : ℚ) := by linarith
        have h3 : (1 : ℤ) = 2 * (k : ℤ) := by exact_mod_cast h2
        omega
      exact right_ne_zero_of_mul (by rw [ringChoose_half_succ]; exact mul_ne_zero ih h1)
  rw [coeff_slmSqrt_even]
  exact mul_ne_zero (Rat.cast_ne_zero.mpr (hne m)) (pow_ne_zero m (by norm_num))

private theorem coeff_slmSqrt_small :
    PowerSeries.coeff 2 slmSqrt = 5 / 8 ∧
    PowerSeries.coeff 4 slmSqrt = -25 / 128 ∧
    PowerSeries.coeff 6 slmSqrt = 125 / 1024 := by
  have hc1 : Ring.choose (1 / 2 : ℚ) 1 = 1 / 2 := Ring.choose_one_right _
  have hc2 : Ring.choose (1 / 2 : ℚ) 2 = -1 / 8 := by
    have h := ringChoose_half_succ 1; rw [hc1] at h; norm_num at h; linarith
  have hc3 : Ring.choose (1 / 2 : ℚ) 3 = 1 / 16 := by
    have h := ringChoose_half_succ 2; rw [hc2] at h; norm_num at h; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [show (2 : ℕ) = 2 * 1 from rfl, coeff_slmSqrt_even, hc1]; norm_num
  · rw [show (4 : ℕ) = 2 * 2 from rfl, coeff_slmSqrt_even, hc2]; norm_num
  · rw [show (6 : ℕ) = 2 * 3 from rfl, coeff_slmSqrt_even, hc3]; norm_num

/-- Closed form of the `A`-series of `stochasticLucasMatrix`:
`A(z) = (z - 2)/2 - \sqrt{1 + \frac{5}{4} z^2}`. -/
theorem stochasticLucasMatrix_aSeries_eq :
    stochasticLucasMatrix.aSeries =
      PowerSeries.C (1 / 2 : ℂ) * X - 1 -
        sqrtSeries (1 + PowerSeries.C (5 / 4 : ℂ) * X ^ 2) := by
  set A₀ : ℂ⟦X⟧ := PowerSeries.C (1 / 2 : ℂ) * X - 1 - slmSqrt
  have h2A : 2 * A₀ = X - 2 - 2 * slmSqrt := by
    calc
      2 * A₀ = (2 * PowerSeries.C (1 / 2 : ℂ)) * X - 2 - 2 * slmSqrt := by simp only [A₀]; ring
      _ = X - 2 - 2 * slmSqrt := by rw [two_mul_C_half, one_mul]
  have hquad : A₀ ^ 2 + (2 - X) * A₀ - X - X ^ 2 = 0 := by
    refine isUnit_four_ps.mul_right_eq_zero.mp ?_
    calc
      4 * (A₀ ^ 2 + (2 - X) * A₀ - X - X ^ 2)
          = (2 * A₀ - (X - 2)) ^ 2 - (4 + 5 * X ^ 2) := by ring
      _ = 4 * slmSqrt ^ 2 - (4 + 5 * X ^ 2) := by rw [h2A]; ring
      _ = 0 := by rw [four_mul_slmSqrt_sq, sub_self]
  have hsub : PowerSeries.HasSubst stochasticLucasMatrix.f := stochasticLucasMatrix.hasSubst_f
  have hqSub : (A₀.subst stochasticLucasMatrix.f) ^ 2 +
      (2 - stochasticLucasMatrix.f) * A₀.subst stochasticLucasMatrix.f -
      stochasticLucasMatrix.f - stochasticLucasMatrix.f ^ 2 = 0 := by
    have h0 := congrArg (PowerSeries.substAlgHom (R := ℂ) hsub) hquad
    simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero,
      PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom] using h0
  set fbar : ℂ⟦X⟧ := (-2 + X) * fibSeries ℂ
  have hf_eq : stochasticLucasMatrix.f = X * fbar := by
    rw [stochasticLucasMatrix_f]; simp only [fbar]; ring
  have hfbar_quad : fbar ^ 2 + (2 - stochasticLucasMatrix.f) * fbar -
      stochasticLucasMatrix.f - stochasticLucasMatrix.f ^ 2 = 0 := by
    have hfb : (1 - X - X ^ 2) * fbar = -2 + X := by
      calc
        (1 - X - X ^ 2) * fbar = (-2 + X) * ((1 - X - X ^ 2) * fibSeries ℂ) := by
          simp only [fbar]; ring
        _ = -2 + X := by rw [denom_mul_fibSeries, mul_one]
    calc
      fbar ^ 2 + (2 - stochasticLucasMatrix.f) * fbar -
          stochasticLucasMatrix.f - stochasticLucasMatrix.f ^ 2
          = fbar * ((1 - X - X ^ 2) * fbar - (-2 + X)) := by rw [hf_eq]; ring
      _ = 0 := by rw [hfb, sub_self, mul_zero]
  have hfact : (A₀.subst stochasticLucasMatrix.f + fbar + 2 - stochasticLucasMatrix.f) *
      (A₀.subst stochasticLucasMatrix.f - fbar) = 0 := by linear_combination hqSub - hfbar_quad
  have hunit :
      IsUnit (A₀.subst stochasticLucasMatrix.f + fbar + 2 - stochasticLucasMatrix.f) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hA0c : PowerSeries.constantCoeff A₀ = -2 := by
      simp only [A₀, map_sub, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
        mul_zero, zero_sub, map_one, constantCoeff_slmSqrt]; norm_num
    have hfc : PowerSeries.constantCoeff fbar = -2 := by
      simp only [fbar, map_mul, map_add, map_neg, map_ofNat, PowerSeries.constantCoeff_X,
        add_zero, constantCoeff_fibSeries, mul_one]
    simp only [map_sub, map_add, map_ofNat,
      constantCoeff_subst_eq stochasticLucasMatrix.constantCoeff_f,
      stochasticLucasMatrix.constantCoeff_f, hA0c, hfc]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hAf : A₀.subst stochasticLucasMatrix.f = fbar :=
    sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hfact)
  have hX : stochasticLucasMatrix.f = X * A₀.subst stochasticLucasMatrix.f := by
    rw [hAf, hf_eq]
  exact (RiordanArray.eq_aSeries_of_f_eq_X_mul_subst stochasticLucasMatrix hX).symm

/-- Explicit formula for even-indexed terms of `stochasticLucasMatrix.aSeq` for `m ≥ 1`. -/
theorem stochasticLucasMatrix_aSeq_even {m : ℕ} (hm : 1 ≤ m) :
    stochasticLucasMatrix.aSeq (2 * m) =
      -(((Ring.choose (1 / 2 : ℚ) m : ℚ) : ℂ) * (5 / 4 : ℂ) ^ m) := by
  rw [RiordanArray.aSeq_def, stochasticLucasMatrix_aSeries_eq]
  change PowerSeries.coeff (2 * m) (PowerSeries.C (1 / 2 : ℂ) * X - 1 - slmSqrt) = _
  rw [map_sub, map_sub, coeff_slmSqrt_even, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    PowerSeries.coeff_one]
  have hne0 : 2 * m ≠ 0 := by omega
  have hne1 : 2 * m ≠ 1 := by omega
  simp [hne0, hne1]

/-- All odd-indexed terms `a_{2m+1}` (`m ≥ 1`) of `stochasticLucasMatrix.aSeq` vanish. -/
theorem stochasticLucasMatrix_aSeq_odd {m : ℕ} (hm : 1 ≤ m) :
    stochasticLucasMatrix.aSeq (2 * m + 1) = 0 := by
  rw [RiordanArray.aSeq_def, stochasticLucasMatrix_aSeries_eq]
  change PowerSeries.coeff (2 * m + 1) (PowerSeries.C (1 / 2 : ℂ) * X - 1 - slmSqrt) = 0
  rw [map_sub, map_sub, coeff_slmSqrt_odd, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    PowerSeries.coeff_one]
  have hm0 : m ≠ 0 := by omega
  simp [hm0]

/-- First eight terms of the `A`-sequence of `stochasticLucasMatrix`:
`-2, 1/2, -5/8, 0, 25/128, 0, -125/1024, 0`. -/
theorem stochasticLucasMatrix_aSeq_first_eight :
    List.ofFn (fun i : Fin 8 ↦ stochasticLucasMatrix.aSeq i.1) =
      [-2, 1 / 2, -5 / 8, 0, 25 / 128, 0, -125 / 1024, 0] := by
  obtain ⟨hs2, hs4, hs6⟩ := coeff_slmSqrt_small
  have ha0 : stochasticLucasMatrix.aSeq 0 = -2 := by
    rw [RiordanArray.aSeq_def, stochasticLucasMatrix_aSeries_eq]
    change PowerSeries.coeff 0 (PowerSeries.C (1 / 2 : ℂ) * X - 1 - slmSqrt) = -2
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [map_sub, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      mul_zero, map_one, constantCoeff_slmSqrt]; norm_num
  have ha1 : stochasticLucasMatrix.aSeq 1 = 1 / 2 := by
    rw [RiordanArray.aSeq_def, stochasticLucasMatrix_aSeries_eq]
    change PowerSeries.coeff 1 (PowerSeries.C (1 / 2 : ℂ) * X - 1 - slmSqrt) = 1 / 2
    have h1 : PowerSeries.coeff 1 slmSqrt = 0 := coeff_slmSqrt_odd 0
    rw [map_sub, map_sub, h1, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_one]
    norm_num
  have ha2 : stochasticLucasMatrix.aSeq 2 = -5 / 8 := by
    rw [show (2 : ℕ) = 2 * 1 from rfl, stochasticLucasMatrix_aSeq_even (by omega),
      ← coeff_slmSqrt_even, hs2]; norm_num
  have ha3 : stochasticLucasMatrix.aSeq 3 = 0 :=
    stochasticLucasMatrix_aSeq_odd (m := 1) (by omega)
  have ha4 : stochasticLucasMatrix.aSeq 4 = 25 / 128 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, stochasticLucasMatrix_aSeq_even (by omega),
      ← coeff_slmSqrt_even, hs4]; norm_num
  have ha5 : stochasticLucasMatrix.aSeq 5 = 0 :=
    stochasticLucasMatrix_aSeq_odd (m := 2) (by omega)
  have ha6 : stochasticLucasMatrix.aSeq 6 = -125 / 1024 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, stochasticLucasMatrix_aSeq_even (by omega),
      ← coeff_slmSqrt_even, hs6]; norm_num
  have ha7 : stochasticLucasMatrix.aSeq 7 = 0 :=
    stochasticLucasMatrix_aSeq_odd (m := 3) (by omega)
  simp [List.ofFn_succ, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]

/-- The `A`-sequence of `stochasticLucasMatrix` has infinitely many nonzero terms. -/
theorem stochasticLucasMatrix_aSeq_infinite :
    Set.Infinite {j : ℕ | stochasticLucasMatrix.aSeq j ≠ 0} := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 2 * (m + 1)) ?_ ?_
  · intro a b hab; dsimp only at hab; omega
  · intro m
    change stochasticLucasMatrix.aSeq (2 * (m + 1)) ≠ 0
    rw [stochasticLucasMatrix_aSeq_even (by omega), ← coeff_slmSqrt_even, neg_ne_zero]
    exact coeff_slmSqrt_even_ne_zero (m + 1)

/-- Substitution identity for the `Z`-series of `stochasticLucasMatrix`:
`(1 + 2z) Z(f(z)) = 3 + z`. -/
theorem stochasticLucasMatrix_zSeries_subst_f :
    (1 + 2 * X) *
        (stochasticLucasMatrix.zSeries stochasticLucasMatrix_isNormalized).subst
          stochasticLucasMatrix.f =
      3 + X := by
  set Zf := (stochasticLucasMatrix.zSeries stochasticLucasMatrix_isNormalized).subst
    stochasticLucasMatrix.f
  have hz : (1 + 2 * X) * fibSeries ℂ * (1 - X * Zf) = 1 := by
    simpa only [stochasticLucasMatrix_g] using
      RiordanArray.g_mul_one_sub_X_mul_subst_zSeries stochasticLucasMatrix
        stochasticLucasMatrix_isNormalized
  have h1 : (1 + 2 * X) * (1 - X * Zf) = 1 - X - X ^ 2 := by
    calc
      (1 + 2 * X) * (1 - X * Zf)
          = (1 + 2 * X) * (fibSeries ℂ * (1 - X - X ^ 2)) * (1 - X * Zf) := by
            rw [fibSeries_mul_denom, mul_one]
      _ = ((1 + 2 * X) * fibSeries ℂ * (1 - X * Zf)) * (1 - X - X ^ 2) := by ring
      _ = 1 - X - X ^ 2 := by rw [hz, one_mul]
  have hX : X * ((1 + 2 * X) * Zf) = X * (3 + X) := by linear_combination -h1
  simpa only [PowerSeries.shift_X_mul] using congrArg PowerSeries.shift hX

/-- Algebraic relation `(A(z) + 2z) Z(z) = 3 A(z) + z` linking the `A`- and `Z`-series of
`stochasticLucasMatrix`. -/
theorem stochasticLucasMatrix_aSeries_mul_zSeries :
    (stochasticLucasMatrix.aSeries + 2 * X) *
        stochasticLucasMatrix.zSeries stochasticLucasMatrix_isNormalized =
      3 * stochasticLucasMatrix.aSeries + X := by
  set D := stochasticLucasMatrix
  have hsub : PowerSeries.HasSubst (D⁻¹).f := (D⁻¹).hasSubst_f
  have hfinv : D.f.subst (D⁻¹).f = X := by
    simpa only [RiordanArray.mul_f, RiordanArray.one_f] using
      congrArg RiordanArray.f (inv_mul_cancel D)
  have hZ :=
    congrArg (PowerSeries.substAlgHom (R := ℂ) hsub) stochasticLucasMatrix_zSeries_subst_f
  have hZ' : (1 + 2 * (D⁻¹).f) * D.zSeries stochasticLucasMatrix_isNormalized = 3 + (D⁻¹).f := by
    simp only [map_mul, map_add, map_one, map_ofNat, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] at hZ
    rw [PowerSeries.subst_comp_subst_apply D.hasSubst_f hsub, hfinv, PowerSeries.X_subst] at hZ
    exact hZ
  have hAX : (D⁻¹).f * D.aSeries = X := RiordanArray.inv_f_mul_aSeries_eq_X D
  calc
    (D.aSeries + 2 * X) * D.zSeries stochasticLucasMatrix_isNormalized
        = D.aSeries * ((1 + 2 * (D⁻¹).f) * D.zSeries stochasticLucasMatrix_isNormalized) := by
          rw [← hAX]; ring
    _ = D.aSeries * (3 + (D⁻¹).f) := by rw [hZ']
    _ = 3 * D.aSeries + (D⁻¹).f * D.aSeries := by ring
    _ = 3 * D.aSeries + X := by rw [hAX]

/-- First-difference generating relation for the `Z`-series of `stochasticLucasMatrix`:
`(1 - z) Z(z) = 2 - \frac{1}{2} z + \sqrt{1 + \frac{5}{4} z^2}`. -/
theorem stochasticLucasMatrix_one_sub_X_mul_zSeries :
    (1 - X) * stochasticLucasMatrix.zSeries stochasticLucasMatrix_isNormalized =
      2 - PowerSeries.C (1 / 2 : ℂ) * X +
        sqrtSeries (1 + PowerSeries.C (5 / 4 : ℂ) * X ^ 2) := by
  set A := stochasticLucasMatrix.aSeries
  set Z := stochasticLucasMatrix.zSeries stochasticLucasMatrix_isNormalized
  have hA : A = PowerSeries.C (1 / 2 : ℂ) * X - 1 - slmSqrt := stochasticLucasMatrix_aSeries_eq
  have h2A : 2 * A = X - 2 - 2 * slmSqrt := by
    calc
      2 * A = (2 * PowerSeries.C (1 / 2 : ℂ)) * X - 2 - 2 * slmSqrt := by rw [hA]; ring
      _ = X - 2 - 2 * slmSqrt := by rw [two_mul_C_half, one_mul]
  have h2R : 2 * (2 - PowerSeries.C (1 / 2 : ℂ) * X + slmSqrt) = 4 - X + 2 * slmSqrt := by
    calc
      2 * (2 - PowerSeries.C (1 / 2 : ℂ) * X + slmSqrt)
          = 4 - (2 * PowerSeries.C (1 / 2 : ℂ)) * X + 2 * slmSqrt := by ring
      _ = 4 - X + 2 * slmSqrt := by rw [two_mul_C_half, one_mul]
  have hunit : IsUnit (A + 2 * X) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hA]
    simp only [map_add, map_sub, map_mul, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, mul_zero, zero_sub, map_one, constantCoeff_slmSqrt, map_ofNat]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  refine hunit.mul_left_cancel (sub_eq_zero.mp (isUnit_four_ps.mul_right_eq_zero.mp ?_))
  have hAZ : (A + 2 * X) * Z = 3 * A + X := stochasticLucasMatrix_aSeries_mul_zSeries
  calc
    4 * ((A + 2 * X) * ((1 - X) * Z) -
          (A + 2 * X) * (2 - PowerSeries.C (1 / 2 : ℂ) * X + slmSqrt))
        = 2 * (1 - X) * (3 * (2 * A) + 2 * X) -
            (2 * A + 4 * X) * (2 * (2 - PowerSeries.C (1 / 2 : ℂ) * X + slmSqrt)) := by
          linear_combination 4 * (1 - X) * hAZ
    _ = 2 * (1 - X) * (3 * (X - 2 - 2 * slmSqrt) + 2 * X) -
          (X - 2 - 2 * slmSqrt + 4 * X) * (4 - X + 2 * slmSqrt) := by rw [h2A, h2R]
    _ = 4 * slmSqrt ^ 2 - (4 + 5 * X ^ 2) := by ring
    _ = 0 := by rw [four_mul_slmSqrt_sq, sub_self]

/-- Closed form of the `Z`-series of `stochasticLucasMatrix`:
`Z(z) = (1 - z)^{-1} (2 - \frac{1}{2} z + \sqrt{1 + \frac{5}{4} z^2})`. -/
theorem stochasticLucasMatrix_zSeries_eq :
    stochasticLucasMatrix.zSeries stochasticLucasMatrix_isNormalized =
      invOneSubX ℂ *
        (2 - PowerSeries.C (1 / 2 : ℂ) * X +
          sqrtSeries (1 + PowerSeries.C (5 / 4 : ℂ) * X ^ 2)) := by
  calc
    stochasticLucasMatrix.zSeries stochasticLucasMatrix_isNormalized
        = invOneSubX ℂ *
            ((1 - X) * stochasticLucasMatrix.zSeries stochasticLucasMatrix_isNormalized) := by
          rw [← mul_assoc, invOneSubX_mul_one_sub_X, one_mul]
    _ = invOneSubX ℂ *
          (2 - PowerSeries.C (1 / 2 : ℂ) * X +
            sqrtSeries (1 + PowerSeries.C (5 / 4 : ℂ) * X ^ 2)) := by
          rw [stochasticLucasMatrix_one_sub_X_mul_zSeries]

private theorem zSeq_succ_sub (n : ℕ) :
    stochasticLucasMatrix.zSeq stochasticLucasMatrix_isNormalized (n + 1) -
      stochasticLucasMatrix.zSeq stochasticLucasMatrix_isNormalized n =
      PowerSeries.coeff (n + 1) (2 - PowerSeries.C (1 / 2 : ℂ) * X + slmSqrt) := by
  have h := congrArg (PowerSeries.coeff (n + 1)) stochasticLucasMatrix_one_sub_X_mul_zSeries
  have hlhs : (1 - X) * stochasticLucasMatrix.zSeries stochasticLucasMatrix_isNormalized =
      stochasticLucasMatrix.zSeries stochasticLucasMatrix_isNormalized -
        X * stochasticLucasMatrix.zSeries stochasticLucasMatrix_isNormalized := by ring
  rw [hlhs, map_sub, PowerSeries.coeff_succ_X_mul, RiordanArray.coeff_zSeries,
    RiordanArray.coeff_zSeries] at h
  exact h

private theorem zSeq_succ_sub_of_pos {n : ℕ} (hn : 1 ≤ n) :
    stochasticLucasMatrix.zSeq stochasticLucasMatrix_isNormalized (n + 1) -
      stochasticLucasMatrix.zSeq stochasticLucasMatrix_isNormalized n =
      PowerSeries.coeff (n + 1) slmSqrt := by
  rw [zSeq_succ_sub, map_add, map_sub, ← map_ofNat (PowerSeries.C (R := ℂ)) 2,
    PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  have hn0 : n ≠ 0 := by omega
  simp [hn0]

/-- First eight terms of the `Z`-sequence of `stochasticLucasMatrix`:
`3, 5/2, 25/8, 25/8, 375/128, 375/128, 3125/1024, 3125/1024`. -/
theorem stochasticLucasMatrix_zSeq_first_eight :
    List.ofFn (fun i : Fin 8 ↦
      stochasticLucasMatrix.zSeq stochasticLucasMatrix_isNormalized i.1) =
      [3, 5 / 2, 25 / 8, 25 / 8, 375 / 128, 375 / 128, 3125 / 1024, 3125 / 1024] := by
  obtain ⟨hs2, hs4, hs6⟩ := coeff_slmSqrt_small
  have hz0 : stochasticLucasMatrix.zSeq stochasticLucasMatrix_isNormalized 0 = 3 := by
    have h := congrArg PowerSeries.constantCoeff stochasticLucasMatrix_one_sub_X_mul_zSeries
    simp only [map_mul, map_sub, map_add, map_one, map_ofNat, PowerSeries.constantCoeff_X,
      sub_zero, one_mul, PowerSeries.constantCoeff_C, mul_zero] at h
    rw [RiordanArray.zSeq_def, PowerSeries.coeff_zero_eq_constantCoeff_apply, h,
      show PowerSeries.constantCoeff (sqrtSeries (1 + PowerSeries.C (5 / 4 : ℂ) * X ^ 2)) = 1
        from constantCoeff_slmSqrt]
    norm_num
  have hz1 : stochasticLucasMatrix.zSeq stochasticLucasMatrix_isNormalized 1 = 5 / 2 := by
    have h := zSeq_succ_sub 0
    have h1 : PowerSeries.coeff 1 slmSqrt = 0 := coeff_slmSqrt_odd 0
    rw [map_add, map_sub, ← map_ofNat (PowerSeries.C (R := ℂ)) 2, PowerSeries.coeff_C,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, h1] at h
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_one, zero_sub,
      add_zero] at h
    linear_combination h + hz0
  have hz2 : stochasticLucasMatrix.zSeq stochasticLucasMatrix_isNormalized 2 = 25 / 8 := by
    have h := zSeq_succ_sub_of_pos (n := 1) (by omega); rw [hs2] at h; linear_combination h + hz1
  have hz3 : stochasticLucasMatrix.zSeq stochasticLucasMatrix_isNormalized 3 = 25 / 8 := by
    have h := zSeq_succ_sub_of_pos (n := 2) (by omega)
    rw [show PowerSeries.coeff 3 slmSqrt = 0 from coeff_slmSqrt_odd 1] at h
    linear_combination h + hz2
  have hz4 : stochasticLucasMatrix.zSeq stochasticLucasMatrix_isNormalized 4 = 375 / 128 := by
    have h := zSeq_succ_sub_of_pos (n := 3) (by omega); rw [hs4] at h; linear_combination h + hz3
  have hz5 : stochasticLucasMatrix.zSeq stochasticLucasMatrix_isNormalized 5 = 375 / 128 := by
    have h := zSeq_succ_sub_of_pos (n := 4) (by omega)
    rw [show PowerSeries.coeff 5 slmSqrt = 0 from coeff_slmSqrt_odd 2] at h
    linear_combination h + hz4
  have hz6 : stochasticLucasMatrix.zSeq stochasticLucasMatrix_isNormalized 6 = 3125 / 1024 := by
    have h := zSeq_succ_sub_of_pos (n := 5) (by omega); rw [hs6] at h; linear_combination h + hz5
  have hz7 : stochasticLucasMatrix.zSeq stochasticLucasMatrix_isNormalized 7 = 3125 / 1024 := by
    have h := zSeq_succ_sub_of_pos (n := 6) (by omega)
    rw [show PowerSeries.coeff 7 slmSqrt = 0 from coeff_slmSqrt_odd 3] at h
    linear_combination h + hz6
  simp [List.ofFn_succ, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7]

/-- The `Z`-sequence of `stochasticLucasMatrix` has infinitely many nonzero terms. -/
theorem stochasticLucasMatrix_zSeq_infinite :
    Set.Infinite
      {j : ℕ | stochasticLucasMatrix.zSeq stochasticLucasMatrix_isNormalized j ≠ 0} := by
  intro hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  set m := N + 1
  have h1 : stochasticLucasMatrix.zSeq stochasticLucasMatrix_isNormalized (2 * m) = 0 := by
    by_contra hne; have hle : 2 * m ≤ N := hN hne; omega
  have h2 : stochasticLucasMatrix.zSeq stochasticLucasMatrix_isNormalized (2 * m - 1) = 0 := by
    by_contra hne; have hle : 2 * m - 1 ≤ N := hN hne; omega
  have hdiff := zSeq_succ_sub_of_pos (n := 2 * m - 1) (by omega)
  have heq : 2 * m - 1 + 1 = 2 * m := by omega
  rw [heq, h1, h2, sub_zero] at hdiff
  exact coeff_slmSqrt_even_ne_zero m hdiff.symm

end Papers.arxiv_2105_12671
