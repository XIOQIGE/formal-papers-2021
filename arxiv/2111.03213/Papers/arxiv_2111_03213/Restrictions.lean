module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Shravas Rao, "The Fourier Transform of Restrictions of Functions on the Slice",
   arXiv:2111.03213 (v1), https://arxiv.org/abs/2111.03213. Original paper copyright (c) 2021
   Shravas Rao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_2111_03213.SliceFourier

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fourier Transform of Restrictions of Functions on the Slice

This module formalizes Section 4 and the main restriction identity of Section 1 for Shravas Rao,
*"The Fourier Transform of Restrictions of Functions on the Slice"* (`arXiv:2111.03213v1`):

1. **Boolean-slice restrictions**: string concatenation `appendBool`, guarded slice restriction
   `boolSliceRestrict` (returning `0` when `k < hammingWeight z`), single-bit restrictions
   `boolSliceRestrictZero` / `boolSliceRestrictOne`, and their bridges `toSliceSpace_restrictZero`
   / `toSliceSpace_restrictOne` to `projLastZero` and `projLastOne`.
2. **One-step Fourier relation for restrictions**:
   expressing $\widehat{f}(S)$ and $\widehat{f}(S \cup \{n\})$ as an orthogonal rotation of
   $\widehat{f_0}(S)$ and $\widehat{f_1}(S)$, together with the inverse relations for
   $\widehat{f_0}(S)$ and $\widehat{f_1}(S)$ (`boolSliceFourierCoeff_liftFinset`,
   `boolSliceFourierCoeff_insert_last_liftFinset`, `boolSliceFourierCoeff_restrictZero`,
   `boolSliceFourierCoeff_restrictOne`, and `restrict_fourier_identities`).
3. **Pythagorean restriction identity (`\label{cor:structure}` & `\label{thm:structure}`)**:
   one-step identity `sum_boolSliceFourierCoeff_one_step`
   ($\widehat{f_0}(S)^2 + \widehat{f_1}(S)^2 = \widehat{f}(S)^2 + \widehat{f}(S \cup \{n\})^2$)
   and multi-coordinate generalization `sum_boolSliceFourierCoeff_restrict_sq`
   ($\sum_{z \in \{0,1\}^t} \widehat{f_z}(S)^2 = \sum_{T \subseteq [n]\setminus [n-t]}
   \widehat{f}(S \cup T)^2$) together with its `i ≤ n` form used in Section 5.

## Main declarations

- `Papers.arxiv_2111_03213.appendBool`, `Papers.arxiv_2111_03213.boolSliceRestrict`,
  `Papers.arxiv_2111_03213.boolSliceRestrictZero`,
  `Papers.arxiv_2111_03213.boolSliceRestrictOne`: concatenation and slice restrictions.
- `Papers.arxiv_2111_03213.boolSliceFourierCoeff_liftFinset`,
  `Papers.arxiv_2111_03213.boolSliceFourierCoeff_insert_last_liftFinset`,
  `Papers.arxiv_2111_03213.boolSliceFourierCoeff_restrictZero`,
  `Papers.arxiv_2111_03213.boolSliceFourierCoeff_restrictOne`,
  `Papers.arxiv_2111_03213.restrict_fourier_identities`: one-coordinate restriction formulas.
- `Papers.arxiv_2111_03213.sum_boolSliceFourierCoeff_one_step`,
  `Papers.arxiv_2111_03213.prefixFinset`, `Papers.arxiv_2111_03213.suffixIndexSet`,
  `Papers.arxiv_2111_03213.sum_boolSliceFourierCoeff_restrict_sq`,
  `Papers.arxiv_2111_03213.sum_boolSliceFourierCoeff_restrict_sq_of_le`: Pythagorean identities
  relating Fourier coefficients of `f` and its restrictions.

## Source correspondence

From Shravas Rao, *"The Fourier Transform of Restrictions of Functions on the Slice"*,
`arXiv:2111.03213v1` (`slicenew.tex`):

- Section 1 & Section 4, Definition 4.1 (`slicenew.tex`, lines 140–141, 577–580):
  `appendBool`, `boolSliceRestrict`, `boolSliceRestrictZero`, `boolSliceRestrictOne`.
- Section 4, Theorem 4.2 (`\label{thm:restrict}`, `slicenew.tex`, lines 584–660; intermediate
  display line 648 prints `n - k - 1 + 1` before simplifying to `n - k - i + 1` on line 650):
  `boolSliceFourierCoeff_liftFinset`, `boolSliceFourierCoeff_insert_last_liftFinset`,
  `boolSliceFourierCoeff_restrictZero`, `boolSliceFourierCoeff_restrictOne`,
  `restrict_fourier_identities`.
- Section 1, Theorem 1.1 (`\label{thm:structure}`, lines 150–157) & Section 4, Corollary 4.3
  (`\label{cor:structure}`, lines 664–674; line 666 omits the ambient subscript `n - 1` on
  `\mathcal{H}_{\min\{k, n-k\}}`, and lines 151 and 665 include an unused binder `i ≤ k`, whereas
  the formal identity holds for all `S : Finset (Fin (n - t))`):
  `sum_boolSliceFourierCoeff_one_step`, `sum_boolSliceFourierCoeff_restrict_sq`,
  `sum_boolSliceFourierCoeff_restrict_sq_of_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_03213

open Finset Johnson
open scoped RealInnerProductSpace

/-! ### 1. Concatenation and Boolean-Slice Restrictions -/

/-- Concatenate `x : Fin (n - m) → Bool` and `z : Fin m → Bool` into `Fin n → Bool` when
`hm : m ≤ n`. -/
def appendBool {n m : ℕ} (hm : m ≤ n) (x : Fin (n - m) → Bool) (z : Fin m → Bool) :
    Fin n → Bool :=
  Fin.append x z ∘ Fin.cast (Nat.sub_add_cancel hm).symm

/-- Definitional unfolding of `appendBool`. -/
theorem appendBool_def {n m : ℕ} (hm : m ≤ n) (x : Fin (n - m) → Bool) (z : Fin m → Bool) :
    appendBool hm x z = Fin.append x z ∘ Fin.cast (Nat.sub_add_cancel hm).symm := by rfl

/-- Left-coordinate evaluation of `appendBool`. -/
@[simp]
theorem appendBool_castLE {n m : ℕ} (hm : m ≤ n) (x : Fin (n - m) → Bool) (z : Fin m → Bool)
    (i : Fin (n - m)) :
    appendBool hm x z (Fin.castLE (Nat.sub_le n m) i) = x i := by
  rw [appendBool_def, Function.comp_apply]
  have hcast : Fin.cast (Nat.sub_add_cancel hm).symm (Fin.castLE (Nat.sub_le n m) i) =
      Fin.castAdd m i := by ext; simp
  rw [hcast, Fin.append_left]

/-- Right-coordinate evaluation of `appendBool`. -/
@[simp]
theorem appendBool_natAdd {n m : ℕ} (hm : m ≤ n) (x : Fin (n - m) → Bool) (z : Fin m → Bool)
    (j : Fin m) :
    appendBool hm x z (Fin.cast (Nat.sub_add_cancel hm) (Fin.natAdd (n - m) j)) = z j := by
  rw [appendBool_def, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq, Fin.append_right]

/-- Appending `z` of length `0` leaves `x : Fin n → Bool` unchanged (up to `n - 0 = n`). -/
@[simp]
theorem appendBool_zero {n : ℕ} (x : Fin n → Bool) (z : Fin 0 → Bool) :
    appendBool (Nat.zero_le n) x z = x := by
  ext i
  have hi : i = Fin.castLE (Nat.sub_le n 0) i := by ext; rfl
  conv_lhs => rw [hi, appendBool_castLE]

/-- When `m = 1` and `n = r + 1`, `appendBool` coincides with `Fin.snoc x (z 0)`. -/
theorem appendBool_one {r : ℕ} (x : Fin r → Bool) (z : Fin 1 → Bool) :
    appendBool (Nat.le_add_left 1 r) x z = Fin.snoc x (z 0) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hlast : Fin.last r =
        Fin.cast (Nat.sub_add_cancel (Nat.le_add_left 1 r)) (Fin.natAdd (r + 1 - 1) 0) := by
      ext; simp
    conv_lhs => rw [hlast, appendBool_natAdd]
    rw [Fin.snoc_last]
  · have hj : j.castSucc = Fin.castLE (Nat.sub_le (r + 1) 1) j := by ext; rfl
    conv_lhs => rw [hj, appendBool_castLE]
    rw [Fin.snoc_castSucc]

/-- Hamming weight of `appendBool hm x z` is `hammingWeight x + hammingWeight z`. -/
@[simp]
theorem hammingWeight_appendBool {n m : ℕ} (hm : m ≤ n) (x : Fin (n - m) → Bool)
    (z : Fin m → Bool) :
    hammingWeight (appendBool hm x z) = hammingWeight x + hammingWeight z := by
  rw [hammingWeight_def, hammingWeight_def, hammingWeight_def, card_filter, card_filter,
    card_filter]
  have h1 : (∑ i : Fin n, if appendBool hm x z i = true then 1 else 0) =
      ∑ i : Fin ((n - m) + m),
        if appendBool hm x z (Fin.cast (Nat.sub_add_cancel hm) i) = true then 1 else 0 :=
    (Fintype.sum_equiv (Fin.castOrderIso (Nat.sub_add_cancel hm)).toEquiv _ _
      (fun _ ↦ rfl)).symm
  rw [h1, Fin.sum_univ_add]
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    have hi : Fin.cast (Nat.sub_add_cancel hm) (Fin.castAdd m i) =
        Fin.castLE (Nat.sub_le n m) i := by ext; rfl
    rw [hi, appendBool_castLE]
  · refine sum_congr rfl fun j _ ↦ ?_
    rw [appendBool_natAdd]

/-- The restriction $f_z : \binom{[n-m]}{k - |z|} \to \mathbb{R}$ of `f : BoolSlice n k → ℝ`
by fixing the last `m` coordinates (`hm : m ≤ n`) to `z : Fin m → Bool`, guarded by
`hammingWeight z ≤ k` so empty restrictions (`k < |z|`) evaluate to `0`. -/
def boolSliceRestrict {n k m : ℕ} (hm : m ≤ n) (f : BoolSlice n k → ℝ) (z : Fin m → Bool) :
    BoolSlice (n - m) (k - hammingWeight z) → ℝ :=
  fun x ↦
    if hz : hammingWeight z ≤ k then
      f ⟨appendBool hm x.1 z, by rw [hammingWeight_appendBool, x.2, Nat.sub_add_cancel hz]⟩
    else 0

/-- Definitional unfolding of `boolSliceRestrict`. -/
theorem boolSliceRestrict_def {n k m : ℕ} (hm : m ≤ n) (f : BoolSlice n k → ℝ) (z : Fin m → Bool)
    (x : BoolSlice (n - m) (k - hammingWeight z)) :
    boolSliceRestrict hm f z x =
      if hz : hammingWeight z ≤ k then
        f ⟨appendBool hm x.1 z, by rw [hammingWeight_appendBool, x.2, Nat.sub_add_cancel hz]⟩
      else 0 := by rfl

/-- When `k < hammingWeight z`, the restriction `boolSliceRestrict hm f z` vanishes identically. -/
@[simp]
theorem boolSliceRestrict_of_lt {n k m : ℕ} (hm : m ≤ n) (f : BoolSlice n k → ℝ)
    {z : Fin m → Bool} (hz : k < hammingWeight z) :
    boolSliceRestrict hm f z = 0 := by
  ext x; simp [boolSliceRestrict_def, show ¬ hammingWeight z ≤ k by omega]

/-- Restricting by the empty suffix `z : Fin 0 → Bool` recovers `f`. -/
@[simp]
theorem boolSliceRestrict_zero {n k : ℕ} (f : BoolSlice n k → ℝ) (z : Fin 0 → Bool)
    (x : BoolSlice (n - 0) (k - hammingWeight z)) :
    boolSliceRestrict (Nat.zero_le n) f z x = f ⟨x.1, by simpa using x.2⟩ := by
  simp [boolSliceRestrict_def]

/-- One-coordinate restriction $f_0$ fixing the last coordinate to `false`. -/
def boolSliceRestrictZero {n k : ℕ} (f : BoolSlice (n + 1) k → ℝ) : BoolSlice n k → ℝ :=
  fun x ↦ f ⟨Fin.snoc x.1 false, by rw [hammingWeight_snoc, x.2]; simp⟩

/-- One-coordinate restriction $f_1$ fixing the last coordinate to `true` (guarded by `1 ≤ k`). -/
def boolSliceRestrictOne {n k : ℕ} (f : BoolSlice (n + 1) k → ℝ) : BoolSlice n (k - 1) → ℝ :=
  fun x ↦
    if hk : 1 ≤ k then
      f ⟨Fin.snoc x.1 true, by rw [hammingWeight_snoc, x.2]; simp; omega⟩
    else 0

@[simp]
theorem boolSliceRestrictZero_apply {n k : ℕ} (f : BoolSlice (n + 1) k → ℝ) (x : BoolSlice n k) :
    boolSliceRestrictZero f x =
      f ⟨Fin.snoc x.1 false, by rw [hammingWeight_snoc, x.2]; simp⟩ := by rfl

@[simp]
theorem boolSliceRestrictOne_zero {n : ℕ} (f : BoolSlice (n + 1) 0 → ℝ) :
    boolSliceRestrictOne f = 0 := by
  ext x; simp [boolSliceRestrictOne]

@[simp]
theorem boolSliceRestrictOne_succ_apply {n k : ℕ} (f : BoolSlice (n + 1) (k + 1) → ℝ)
    (x : BoolSlice n k) :
    boolSliceRestrictOne f x =
      f ⟨Fin.snoc x.1 true, by rw [hammingWeight_snoc, x.2]; simp⟩ := by
  simp [boolSliceRestrictOne]

private lemma boolSupport_snoc_false {n : ℕ} (x : Fin n → Bool) :
    ProbabilityTheory.boolSupport (Fin.snoc x false) =
      (ProbabilityTheory.boolSupport x).map Fin.castSuccEmb := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [ProbabilityTheory.mem_boolSupport, Fin.ne_of_lt (Fin.castSucc_lt_last _)]
  · simp [ProbabilityTheory.mem_boolSupport, Fin.snoc_castSucc]

private lemma boolSupport_snoc_true {n : ℕ} (x : Fin n → Bool) :
    ProbabilityTheory.boolSupport (Fin.snoc x true) =
      insert (Fin.last n) ((ProbabilityTheory.boolSupport x).map Fin.castSuccEmb) := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [ProbabilityTheory.mem_boolSupport]
  · simp [ProbabilityTheory.mem_boolSupport, Fin.snoc_castSucc, Fin.castSucc_ne_last]

/-- Bridge between `toSliceSpace (boolSliceRestrictZero f)` and `projLastZero (toSliceSpace f)`. -/
theorem toSliceSpace_boolSliceRestrictZero {n k : ℕ} (f : BoolSlice (n + 1) k → ℝ) :
    toSliceSpace (boolSliceRestrictZero f) = projLastZero (toSliceSpace f) := by
  ext S
  rw [toSliceSpace_apply, projLastZero_apply, toSliceSpace_apply, boolSliceRestrictZero_apply]
  congr 1; ext i
  dsimp only
  rw [boolSliceEquivSlice_symm_apply]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.snoc_last, ProbabilityTheory.finsetToBool_apply, castSuccSlice_val,
      Fin.castSucc_ne_last]
  · simp [Fin.snoc_castSucc, boolSliceEquivSlice_symm_apply,
      ProbabilityTheory.finsetToBool_apply, castSuccSlice_val]

/-- Bridge between `toSliceSpace (boolSliceRestrictOne f)` and `projLastOne (toSliceSpace f)`
at weight `k + 1`. -/
theorem toSliceSpace_boolSliceRestrictOne_succ {n k : ℕ} (f : BoolSlice (n + 1) (k + 1) → ℝ) :
    toSliceSpace (boolSliceRestrictOne f) = projLastOne (toSliceSpace f) := by
  ext S
  rw [toSliceSpace_apply, projLastOne_apply, toSliceSpace_apply, boolSliceRestrictOne_succ_apply]
  congr 1; ext i
  dsimp only
  rw [boolSliceEquivSlice_symm_apply]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.snoc_last, ProbabilityTheory.finsetToBool_apply, insertLastSlice_val]
  · simp [Fin.snoc_castSucc, boolSliceEquivSlice_symm_apply,
      ProbabilityTheory.finsetToBool_apply, insertLastSlice_val, Fin.castSucc_ne_last]

/-- At weight `k = 0`, every Fourier coefficient of `boolSliceRestrictOne f` vanishes. -/
theorem boolSliceFourierCoeff_boolSliceRestrictOne_zero {n : ℕ} (f : BoolSlice (n + 1) 0 → ℝ)
    (S : Finset (Fin n)) :
    boolSliceFourierCoeff (boolSliceRestrictOne f) S = 0 := by
  rw [boolSliceRestrictOne_zero, boolSliceFourierCoeff_zero]

/-! ### 2. One-Coordinate Fourier Relation for Restrictions -/

private lemma unnormSliceBasisVec_insert_last_block {n m : ℕ} {S : Finset (Fin n)}
    (_hS : IsBallotSet S) (hSk : #S ≤ m) (hknS : m + 1 ≤ n - #S) :
    unnormSliceBasisVec (n + 1) (m + 1) (insert (Fin.last n) (liftFinset S)) =
      (-(((n : ℝ) - 2 * (#S : ℝ))⁻¹)) • embedLastZero (unnormSliceBasisVec n (m + 1) S) +
        ((((n : ℝ) + 1 - ((m + 1 : ℕ) : ℝ) - #S) / ((n : ℝ) - 2 * (#S : ℝ))) •
          embedLastOne (unnormSliceBasisVec n m S)) := by
  have h2S : 2 * (#S : ℝ) ≤ (n : ℝ) - 1 := by
    have h2 : ((2 * #S + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at h2; linarith
  have hden : (n : ℝ) - 2 * (#S : ℝ) ≠ 0 := by linarith
  rw [unnormSliceBasisVec_insert_last_liftFinset]
  rw [map_add, map_smul, iterUpOp_succ_embedLastZero, iterUpOp_succ_embedLastOne]
  have hcomp1 :
      iterUpOp (#S + 1) (m + 1) (upOp #S (chiVec S)) = unnormSliceBasisVec n (m + 1) S := by
    rcases eq_or_lt_of_le hSk with h_eq | h_lt
    · rw [← h_eq]; simp [unnormSliceBasisVec_def, iterUpOp_succ_of_le le_rfl]
    · obtain ⟨r, hr⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      subst hr
      rw [← LinearMap.comp_apply, ← iterUpOp_comp_upOp (by omega : #S ≤ r + 1),
        unnormSliceBasisVec_def]
  have hcomp2 :
      ((m + 1 - (#S + 1) : ℕ) : ℝ) •
          embedLastOne (iterUpOp (#S + 1) m (upOp #S (chiVec S))) =
        ((m - #S : ℕ) : ℝ) • embedLastOne (unnormSliceBasisVec n m S) := by
    rcases eq_or_lt_of_le hSk with h_eq | h_lt
    · have h0a : m + 1 - (#S + 1) = 0 := by omega
      have h0b : m - #S = 0 := by omega
      rw [h0a, h0b]; simp
    · obtain ⟨r, hr⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      subst hr
      have hsub : r + 1 + 1 - (#S + 1) = r + 1 - #S := by omega
      have hstep : iterUpOp (#S + 1) (r + 1) (upOp #S (chiVec S)) =
          unnormSliceBasisVec n (r + 1) S := by
        rw [← LinearMap.comp_apply, ← iterUpOp_comp_upOp (by omega : #S ≤ r),
          unnormSliceBasisVec_def]
      rw [hsub, hstep]
  rw [hcomp1, hcomp2, smul_add, smul_smul, ← unnormSliceBasisVec_def]
  have hcoeff : -(((n : ℝ) - 2 * (#S : ℝ))⁻¹) * ((m - #S : ℕ) : ℝ) + 1 =
      ((n : ℝ) + 1 - ((m + 1 : ℕ) : ℝ) - #S) / ((n : ℝ) - 2 * (#S : ℝ)) := by
    rw [Nat.cast_sub hSk]
    field_simp [hden]
    push_cast; ring
  rw [add_assoc, ← hcoeff]
  congr 1
  rw [add_smul, one_smul]

private lemma restrict_norm_identity_not_mem {n k : ℕ} {S : Finset (Fin n)}
    (hS : IsBallotSet S) (hSk : #S < k) (hknS : k < n + 1 - #S) :
    ‖unnormSliceBasisVec n k S‖ / ‖unnormSliceBasisVec (n + 1) k (liftFinset S)‖ =
        Real.sqrt (((n : ℝ) + 1 - k - #S) / ((n : ℝ) + 1 - 2 * (#S : ℝ))) ∧
      ((k - #S : ℕ) : ℝ) * ‖unnormSliceBasisVec n (k - 1) S‖ /
          ‖unnormSliceBasisVec (n + 1) k (liftFinset S)‖ =
        Real.sqrt (((k : ℝ) - #S) / ((n : ℝ) + 1 - 2 * (#S : ℝ))) := by
  have h2S : 2 * #S ≤ n := two_mul_card_le_of_isBallotSet hS
  have hS_lift : liftFinset S ∈ ballotSubsets (n + 1) (min k (n + 1 - k)) :=
    mem_ballotSubsets.mpr ⟨by simp; omega, isBallotSet_liftFinset_iff.mpr hS⟩
  have hS_0 : S ∈ ballotSubsets n (min k (n - k)) :=
    mem_ballotSubsets.mpr ⟨by omega, hS⟩
  have hS_1 : S ∈ ballotSubsets n (min (k - 1) (n - (k - 1))) :=
    mem_ballotSubsets.mpr ⟨by omega, hS⟩
  have hpos_L : 0 < ‖unnormSliceBasisVec (n + 1) k (liftFinset S)‖ :=
    norm_unnormSliceBasisVec_pos (by omega : k ≤ n + 1) hS_lift
  have hpos_0 : 0 < ‖unnormSliceBasisVec n k S‖ :=
    norm_unnormSliceBasisVec_pos (by omega : k ≤ n) hS_0
  have hpos_1 : 0 < ‖unnormSliceBasisVec n (k - 1) S‖ :=
    norm_unnormSliceBasisVec_pos (by omega : k - 1 ≤ n) hS_1
  have hsqL := norm_unnormSliceBasisVec_sq (by omega : k ≤ n + 1) hS_lift
  have hsq0 := norm_unnormSliceBasisVec_sq (by omega : k ≤ n) hS_0
  have hsq1 := norm_unnormSliceBasisVec_sq (by omega : k - 1 ≤ n) hS_1
  simp only [card_liftFinset, ballotNormSq_liftFinset] at hsqL
  have hbal_pos : 0 < ballotNormSq S := ballotNormSq_pos hS
  have hfac_n : (n + 1 - 2 * #S).factorial = (n + 1 - 2 * #S) * (n - 2 * #S).factorial := by
    rw [show n + 1 - 2 * #S = (n - 2 * #S) + 1 by omega, Nat.factorial_succ]
  have hfac_nk : (n + 1 - k - #S).factorial =
      (n + 1 - k - #S) * (n - k - #S).factorial := by
    rw [show n + 1 - k - #S = (n - k - #S) + 1 by omega, Nat.factorial_succ]
  have hfac_k : (k - #S).factorial = (k - #S) * (k - 1 - #S).factorial := by
    rw [show k - #S = (k - 1 - #S) + 1 by omega, Nat.factorial_succ]
  have hnn : (0 : ℝ) < ((n + 1 - 2 * #S : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < n + 1 - 2 * #S)
  have hnk : (0 : ℝ) < ((n + 1 - k - #S : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < n + 1 - k - #S)
  have hkS : (0 : ℝ) < ((k - #S : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - #S)
  have hden0 : ((n : ℝ) + 1 - 2 * (#S : ℝ)) = ((n + 1 - 2 * #S : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 * #S ≤ n + 1)]; push_cast; ring
  have hnum0 : ((n : ℝ) + 1 - k - #S) = ((n + 1 - k - #S : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : #S ≤ n + 1 - k), Nat.cast_sub (by omega : k ≤ n + 1)]
    push_cast; ring
  have hnum1 : ((k : ℝ) - #S) = ((k - #S : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : #S ≤ k)]
  constructor
  · have hsq_eq :
        (‖unnormSliceBasisVec n k S‖ / ‖unnormSliceBasisVec (n + 1) k (liftFinset S)‖) ^ 2 =
          ((n : ℝ) + 1 - k - #S) / ((n : ℝ) + 1 - 2 * (#S : ℝ)) := by
      rw [div_pow, hsq0, hsqL, hfac_n, hfac_nk, hden0, hnum0]
      have hf1 : (0 : ℝ) < ((n - 2 * #S).factorial : ℝ) := by positivity
      have hf2 : (0 : ℝ) < ((k - #S).factorial : ℝ) := by positivity
      have hf3 : (0 : ℝ) < ((n - k - #S).factorial : ℝ) := by positivity
      push_cast; field_simp [hf1.ne', hf2.ne', hf3.ne', hbal_pos.ne', hnn.ne', hnk.ne']
    rw [← hsq_eq, Real.sqrt_sq (div_nonneg hpos_0.le hpos_L.le)]
  · have hsq_eq : (((k - #S : ℕ) : ℝ) * ‖unnormSliceBasisVec n (k - 1) S‖ /
          ‖unnormSliceBasisVec (n + 1) k (liftFinset S)‖) ^ 2 =
        ((k : ℝ) - #S) / ((n : ℝ) + 1 - 2 * (#S : ℝ)) := by
      rw [div_pow, mul_pow, hsq1, hsqL, hfac_n, hfac_k, hden0, hnum1]
      have hf1 : (0 : ℝ) < ((n - 2 * #S).factorial : ℝ) := by positivity
      have hf2 : (0 : ℝ) < ((k - 1 - #S).factorial : ℝ) := by positivity
      have hf3 : (0 : ℝ) < ((n + 1 - k - #S).factorial : ℝ) := by positivity
      have hsub : n - (k - 1) - #S = n + 1 - k - #S := by omega
      rw [hsub]
      push_cast; field_simp [hf1.ne', hf2.ne', hf3.ne', hbal_pos.ne', hnn.ne', hkS.ne']
    rw [← hsq_eq, Real.sqrt_sq (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hpos_1.le) hpos_L.le)]

private lemma restrict_norm_identity_mem {n k : ℕ} {S : Finset (Fin n)}
    (hS : IsBallotSet S) (hSk : #S < k) (hknS : k < n + 1 - #S) :
    ‖unnormSliceBasisVec n k S‖ /
        (((n : ℝ) - 2 * (#S : ℝ)) *
          ‖unnormSliceBasisVec (n + 1) k (insert (Fin.last n) (liftFinset S))‖) =
        Real.sqrt (((k : ℝ) - #S) / ((n : ℝ) + 1 - 2 * (#S : ℝ))) ∧
      (((n : ℝ) + 1 - k - #S) / ((n : ℝ) - 2 * (#S : ℝ))) *
          ‖unnormSliceBasisVec n (k - 1) S‖ /
          ‖unnormSliceBasisVec (n + 1) k (insert (Fin.last n) (liftFinset S))‖ =
        Real.sqrt (((n : ℝ) + 1 - k - #S) / ((n : ℝ) + 1 - 2 * (#S : ℝ))) := by
  have h2S : 2 * #S + 1 ≤ n := by omega
  let S' := insert (Fin.last n) (liftFinset S)
  have hcardS' : #S' = #S + 1 := by
    rw [card_insert_of_notMem (last_notMem_liftFinset S), card_liftFinset]
  have hS' : S' ∈ ballotSubsets (n + 1) (min k (n + 1 - k)) :=
    mem_ballotSubsets.mpr ⟨by rw [hcardS']; omega,
      isBallotSet_insert_last_liftFinset_iff.mpr ⟨hS, h2S⟩⟩
  have hS_0 : S ∈ ballotSubsets n (min k (n - k)) := mem_ballotSubsets.mpr ⟨by omega, hS⟩
  have hS_1 : S ∈ ballotSubsets n (min (k - 1) (n - (k - 1))) :=
    mem_ballotSubsets.mpr ⟨by omega, hS⟩
  have hpos_R : 0 < ‖unnormSliceBasisVec (n + 1) k S'‖ :=
    norm_unnormSliceBasisVec_pos (by omega : k ≤ n + 1) hS'
  have hpos_0 : 0 < ‖unnormSliceBasisVec n k S‖ :=
    norm_unnormSliceBasisVec_pos (by omega : k ≤ n) hS_0
  have hpos_1 : 0 < ‖unnormSliceBasisVec n (k - 1) S‖ :=
    norm_unnormSliceBasisVec_pos (by omega : k - 1 ≤ n) hS_1
  have hsqR := norm_unnormSliceBasisVec_sq (by omega : k ≤ n + 1) hS'
  have hsq0 := norm_unnormSliceBasisVec_sq (by omega : k ≤ n) hS_0
  have hsq1 := norm_unnormSliceBasisVec_sq (by omega : k - 1 ≤ n) hS_1
  rw [hcardS', ballotNormSq_insert_last_liftFinset] at hsqR
  have hbal_pos : 0 < ballotNormSq S := ballotNormSq_pos hS
  have hden1 : (0 : ℝ) < (n : ℝ) - 2 * (#S : ℝ) := by
    have : 2 * (#S : ℝ) < n := by exact_mod_cast (by omega : 2 * #S < n)
    linarith
  have hden2 : (0 : ℝ) < (n : ℝ) + 1 - 2 * (#S : ℝ) := by linarith
  have hden3 : ((n : ℝ) - 2 * (#S : ℝ) + 1) ≠ 0 := by linarith
  have hnk_pos : (0 : ℝ) < (n : ℝ) + 1 - k - #S := by
    have : (k : ℝ) + #S < (n : ℝ) + 1 := by exact_mod_cast (by omega : k + #S < n + 1)
    linarith
  have hfac1 : (n - 2 * #S).factorial =
      (n - 2 * #S) * (n + 1 - 2 * (#S + 1)).factorial := by
    rw [show n - 2 * #S = (n + 1 - 2 * (#S + 1)) + 1 by omega, Nat.factorial_succ]
  have hfac_k : (k - #S).factorial = (k - #S) * (k - (#S + 1)).factorial := by
    rw [show k - #S = (k - (#S + 1)) + 1 by omega, Nat.factorial_succ]
  have hfac_nk : (n + 1 - k - #S).factorial =
      (n + 1 - k - #S) * (n - k - #S).factorial := by
    rw [show n + 1 - k - #S = (n - k - #S) + 1 by omega, Nat.factorial_succ]
  have hcast_n2 : ((n - 2 * #S : ℕ) : ℝ) = (n : ℝ) - 2 * (#S : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 * #S ≤ n)]; push_cast; ring
  have hcast_k : ((k - #S : ℕ) : ℝ) = (k : ℝ) - #S := by
    rw [Nat.cast_sub (by omega : #S ≤ k)]
  have hcast_nk : ((n + 1 - k - #S : ℕ) : ℝ) = (n : ℝ) + 1 - k - #S := by
    rw [Nat.cast_sub (by omega : #S ≤ n + 1 - k), Nat.cast_sub (by omega : k ≤ n + 1)]
    push_cast; ring
  have hsub1 : n + 1 - k - (#S + 1) = n - k - #S := by omega
  have hsub2 : k - 1 - #S = k - (#S + 1) := by omega
  have hsub3 : n - (k - 1) - #S = n + 1 - k - #S := by omega
  constructor
  · have hsq_eq : (‖unnormSliceBasisVec n k S‖ /
          (((n : ℝ) - 2 * (#S : ℝ)) * ‖unnormSliceBasisVec (n + 1) k S'‖)) ^ 2 =
        ((k : ℝ) - #S) / ((n : ℝ) + 1 - 2 * (#S : ℝ)) := by
      rw [div_pow, mul_pow, hsq0, hsqR, hfac1, hfac_k, hsub1]
      push_cast; rw [hcast_n2, hcast_k]
      have hf1 : (0 : ℝ) < ((n + 1 - 2 * (#S + 1)).factorial : ℝ) := by positivity
      have hf2 : (0 : ℝ) < ((k - (#S + 1)).factorial : ℝ) := by positivity
      have hf3 : (0 : ℝ) < ((n - k - #S).factorial : ℝ) := by positivity
      rw [show (n : ℝ) - 2 * (#S : ℝ) + 1 = (n : ℝ) + 1 - 2 * (#S : ℝ) by ring]
      field_simp [hf1.ne', hf2.ne', hf3.ne', hbal_pos.ne', hden1.ne', hden2.ne']
    rw [← hsq_eq, Real.sqrt_sq (div_nonneg hpos_0.le (mul_nonneg hden1.le hpos_R.le))]
  · have hsq_eq : ((((n : ℝ) + 1 - k - #S) / ((n : ℝ) - 2 * (#S : ℝ))) *
          ‖unnormSliceBasisVec n (k - 1) S‖ / ‖unnormSliceBasisVec (n + 1) k S'‖) ^ 2 =
        ((n : ℝ) + 1 - k - #S) / ((n : ℝ) + 1 - 2 * (#S : ℝ)) := by
      have hR2 : ‖unnormSliceBasisVec (n + 1) k S'‖ ^ 2 ≠ 0 := pow_ne_zero 2 hpos_R.ne'
      rw [div_pow, mul_pow, div_pow, div_eq_div_iff hR2 hden2.ne',
        hsq1, hsqR, hfac1, hsub1, hsub2, hsub3, hfac_nk]
      push_cast; rw [hcast_n2, hcast_nk]
      have hf1 : (0 : ℝ) < ((n + 1 - 2 * (#S + 1)).factorial : ℝ) := by positivity
      have hf2 : (0 : ℝ) < ((k - (#S + 1)).factorial : ℝ) := by positivity
      have hf3 : (0 : ℝ) < ((n - k - #S).factorial : ℝ) := by positivity
      rw [show (n : ℝ) - 2 * (#S : ℝ) + 1 = (n : ℝ) + 1 - 2 * (#S : ℝ) by ring]
      field_simp [hf1.ne', hf2.ne', hf3.ne', hbal_pos.ne', hden1.ne', hden2.ne', hnk_pos.ne']
    rw [← hsq_eq,
      Real.sqrt_sq (div_nonneg (mul_nonneg (div_nonneg hnk_pos.le hden1.le) hpos_1.le) hpos_R.le)]

/-- **One-coordinate Fourier restriction theorem (unshifted basis set)**:
for every `f : BoolSlice (n + 1) k → ℝ` and every `S ∈ ballotSubsets n (min k (n + 1 - k))`,
$\widehat{f}(\mathrm{liftFinset}\,S) =
\frac{1}{\sqrt{n + 1 - 2|S|}}\left(\sqrt{n + 1 - k - |S|}\,\widehat{f_0}(S) +
\sqrt{k - |S|}\,\widehat{f_1}(S)\right)$. -/
theorem boolSliceFourierCoeff_liftFinset {n k : ℕ} (f : BoolSlice (n + 1) k → ℝ)
    {S : Finset (Fin n)} (hS : S ∈ ballotSubsets n (min k (n + 1 - k))) :
    boolSliceFourierCoeff f (liftFinset S) =
      (1 / Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ))) *
        (Real.sqrt ((n : ℝ) + 1 - k - #S) *
            boolSliceFourierCoeff (boolSliceRestrictZero f) S +
          Real.sqrt ((k : ℝ) - #S) *
            boolSliceFourierCoeff (boolSliceRestrictOne f) S) := by
  obtain ⟨hcard, hbal⟩ := mem_ballotSubsets.mp hS
  have h2S : 2 * #S ≤ n := two_mul_card_le_of_isBallotSet hbal
  have hden_pos : (0 : ℝ) < (n : ℝ) + 1 - 2 * (#S : ℝ) := by
    have : 2 * (#S : ℝ) ≤ n := by exact_mod_cast h2S
    linarith
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ)) := Real.sqrt_pos.mpr hden_pos
  rcases lt_or_ge (n + 1) k with hlt | hkn
  · have hmin0 : min k (n + 1 - k) = 0 := by omega
    rw [hmin0] at hcard
    have hS0 : #S = 0 := Nat.le_zero.mp hcard
    have hlt1 : n < k := by omega
    have hlt2 : n < k - 1 := by omega
    have hzero_nk : (n : ℝ) + 1 - k - #S ≤ 0 := by
      have : (n : ℝ) + 1 < k := by exact_mod_cast hlt
      have : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
      linarith
    rw [boolSliceFourierCoeff_of_lt hlt, boolSliceFourierCoeff_of_lt hlt1,
      boolSliceFourierCoeff_of_lt hlt2, Real.sqrt_eq_zero_of_nonpos hzero_nk]
    simp
  · have hSk : #S ≤ k := hcard.trans (min_le_left _ _)
    have hSkn : #S ≤ n + 1 - k := hcard.trans (min_le_right _ _)
    have hS_lift : liftFinset S ∈ ballotSubsets (n + 1) (min k (n + 1 - k)) :=
      mem_ballotSubsets.mpr ⟨by simp [hcard], isBallotSet_liftFinset_iff.mpr hbal⟩
    rcases eq_or_lt_of_le hSk with heq_k | hlt_k
    · have h0_mem : S ∈ ballotSubsets n (min k (n - k)) := mem_ballotSubsets.mpr ⟨by omega, hbal⟩
      have h1_zero : boolSliceFourierCoeff (boolSliceRestrictOne f) S = 0 := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact boolSliceFourierCoeff_boolSliceRestrictOne_zero f S
        · exact boolSliceFourierCoeff_of_notMem _
            (fun hm ↦ by rw [mem_ballotSubsets] at hm; omega)
      have hvec : unnormSliceBasisVec (n + 1) k (liftFinset S) =
          embedLastZero (unnormSliceBasisVec n k S) := by
        rw [unnormSliceBasisVec_liftFinset, unnormSliceBasisVec_def]
        have hiter : ∀ {i} (u : Space (Fin n) i), i = k →
            iterUpOp i k (embedLastZero u) = embedLastZero (iterUpOp i k u) := by
          rintro i u rfl; simp
        exact hiter (chiVec S) heq_k
      rw [boolSliceFourierCoeff_of_mem hkn f hS_lift,
        boolSliceFourierCoeff_of_mem (by omega) _ h0_mem,
        h1_zero, hvec, norm_embedLastZero, toSliceSpace_boolSliceRestrictZero,
        ← inner_projLastZero_eq_inner_embedLastZero, heq_k, sub_self, Real.sqrt_zero,
        mul_zero, add_zero]
      have hnum : (n : ℝ) + 1 - k - k = (n : ℝ) + 1 - 2 * k := by ring
      have hsqrt_k : Real.sqrt ((n : ℝ) + 1 - 2 * (k : ℝ)) ≠ 0 := by
        rw [← heq_k]; exact hsqrt_pos.ne'
      rw [hnum, one_div, inv_mul_cancel_left₀ hsqrt_k]
    · rcases eq_or_lt_of_le hSkn with heq_nk | hlt_nk
      · have hk_pos : 1 ≤ k := by omega
        have h0_zero : boolSliceFourierCoeff (boolSliceRestrictZero f) S = 0 := by
          by_cases hkn' : k ≤ n
          · exact boolSliceFourierCoeff_of_notMem _
              (fun hm ↦ by rw [mem_ballotSubsets] at hm; omega)
          · exact boolSliceFourierCoeff_of_lt (by omega : n < k) _ _
        have h1_mem : S ∈ ballotSubsets n (min (k - 1) (n - (k - 1))) :=
          mem_ballotSubsets.mpr ⟨by omega, hbal⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
        simp only [Nat.add_sub_cancel] at h1_mem ⊢
        have hv0 : unnormSliceBasisVec n (m + 1) S = 0 := by
          rw [unnormSliceBasisVec_def]
          exact iterUpOp_eq_zero_of_card_sub_lt
            (by simpa [Fintype.card_fin] using two_mul_card_le_of_isBallotSet hbal)
            (by simp [Fintype.card_fin]; omega) (downOp_chiVec_eq_zero hbal)
        have hvec : unnormSliceBasisVec (n + 1) (m + 1) (liftFinset S) =
            ((m + 1 - #S : ℕ) : ℝ) • embedLastOne (unnormSliceBasisVec n m S) := by
          rw [eq_embedLastZero_add_embedLastOne
              (unnormSliceBasisVec (n + 1) (m + 1) (liftFinset S)),
            projLastZero_unnormSliceBasisVec_liftFinset, hv0, map_zero, zero_add,
            projLastOne_unnormSliceBasisVec_succ_liftFinset, map_smul]
        have hc_pos : (0 : ℝ) < ((m + 1 - #S : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < m + 1 - #S)
        rw [boolSliceFourierCoeff_of_mem hkn f hS_lift, h0_zero,
          boolSliceFourierCoeff_of_mem (by omega) _ h1_mem, hvec, norm_smul, Real.norm_eq_abs,
          abs_of_pos hc_pos, norm_embedLastOne, inner_smul_right, mul_div_mul_left _ _ hc_pos.ne',
          toSliceSpace_boolSliceRestrictOne_succ, ← inner_projLastOne_eq_inner_embedLastOne]
        have heq_sub : (n : ℝ) + 1 - ((m + 1 : ℕ) : ℝ) - #S = 0 := by
          have : (m : ℝ) + 1 + #S = (n : ℝ) + 1 := by exact_mod_cast (by omega : m + 1 + #S = n + 1)
          push_cast; linarith
        have heq_sub2 : ((m + 1 : ℕ) : ℝ) - #S = (n : ℝ) + 1 - 2 * (#S : ℝ) := by
          have : (m : ℝ) + 1 + #S = (n : ℝ) + 1 := by exact_mod_cast (by omega : m + 1 + #S = n + 1)
          push_cast; linarith
        rw [heq_sub, Real.sqrt_zero, mul_zero, zero_add, heq_sub2, one_div,
          inv_mul_cancel_left₀ hsqrt_pos.ne']
      · have hk_pos : 1 ≤ k := by omega
        have h0_mem : S ∈ ballotSubsets n (min k (n - k)) := mem_ballotSubsets.mpr ⟨by omega, hbal⟩
        have h1_mem : S ∈ ballotSubsets n (min (k - 1) (n - (k - 1))) :=
          mem_ballotSubsets.mpr ⟨by omega, hbal⟩
        obtain ⟨hr0, hr1⟩ := restrict_norm_identity_not_mem hbal hlt_k (by omega : k < n + 1 - #S)
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
        simp only [Nat.add_sub_cancel] at h1_mem hr0 hr1 ⊢
        have hr1' :
            ((m + 1 - #S : ℕ) : ℝ) * ‖unnormSliceBasisVec n m S‖ /
                ‖unnormSliceBasisVec (n + 1) (m + 1) (liftFinset S)‖ =
              Real.sqrt ((((m + 1 : ℕ) : ℝ) - #S) / ((n : ℝ) + 1 - 2 * (#S : ℝ))) := hr1
        have hvec : unnormSliceBasisVec (n + 1) (m + 1) (liftFinset S) =
            embedLastZero (unnormSliceBasisVec n (m + 1) S) +
              ((m + 1 - #S : ℕ) : ℝ) • embedLastOne (unnormSliceBasisVec n m S) := by
          rw [eq_embedLastZero_add_embedLastOne
              (unnormSliceBasisVec (n + 1) (m + 1) (liftFinset S)),
            projLastZero_unnormSliceBasisVec_liftFinset,
            projLastOne_unnormSliceBasisVec_succ_liftFinset, map_smul]
        have h0_split := boolSliceFourierCoeff_of_mem (by omega : m + 1 ≤ n)
          (boolSliceRestrictZero f) h0_mem
        have h1_split := boolSliceFourierCoeff_of_mem (by omega : m ≤ n)
          (boolSliceRestrictOne f) h1_mem
        have hinner : ⟪toSliceSpace f, unnormSliceBasisVec (n + 1) (m + 1) (liftFinset S)⟫ =
            ⟪projLastZero (toSliceSpace f), unnormSliceBasisVec n (m + 1) S⟫ +
              ((m + 1 - #S : ℕ) : ℝ) *
                ⟪projLastOne (toSliceSpace f), unnormSliceBasisVec n m S⟫ := by
          rw [hvec, inner_add_right, inner_smul_right,
            ← inner_projLastZero_eq_inner_embedLastZero,
            ← inner_projLastOne_eq_inner_embedLastOne]
        rw [boolSliceFourierCoeff_of_mem hkn f hS_lift, hinner, add_div, h0_split, h1_split,
          toSliceSpace_boolSliceRestrictZero, toSliceSpace_boolSliceRestrictOne_succ]
        have hdiv0 : ⟪projLastZero (toSliceSpace f), unnormSliceBasisVec n (m + 1) S⟫ /
              ‖unnormSliceBasisVec (n + 1) (m + 1) (liftFinset S)‖ =
            (‖unnormSliceBasisVec n (m + 1) S‖ /
                ‖unnormSliceBasisVec (n + 1) (m + 1) (liftFinset S)‖) *
              (⟪projLastZero (toSliceSpace f), unnormSliceBasisVec n (m + 1) S⟫ /
                ‖unnormSliceBasisVec n (m + 1) S‖) := by
          have hp := (norm_unnormSliceBasisVec_pos (by omega : m + 1 ≤ n) h0_mem).ne'
          field_simp [hp]
        have hdiv1 : ((m + 1 - #S : ℕ) : ℝ) *
                ⟪projLastOne (toSliceSpace f), unnormSliceBasisVec n m S⟫ /
              ‖unnormSliceBasisVec (n + 1) (m + 1) (liftFinset S)‖ =
            (((m + 1 - #S : ℕ) : ℝ) * ‖unnormSliceBasisVec n m S‖ /
                ‖unnormSliceBasisVec (n + 1) (m + 1) (liftFinset S)‖) *
              (⟪projLastOne (toSliceSpace f), unnormSliceBasisVec n m S⟫ /
                ‖unnormSliceBasisVec n m S‖) := by
          have hp := (norm_unnormSliceBasisVec_pos (by omega : m ≤ n) h1_mem).ne'
          field_simp [hp]
        have hnn1 : (0 : ℝ) ≤ (n : ℝ) + 1 - ((m + 1 : ℕ) : ℝ) - #S := by
          have h : ((m + 1 : ℕ) : ℝ) + (#S : ℝ) ≤ (n : ℝ) + 1 := by
            exact_mod_cast (by omega : m + 1 + #S ≤ n + 1)
          linarith
        have hnn2 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - #S :=
          sub_nonneg.mpr (by exact_mod_cast (by omega : #S ≤ m + 1))
        rw [hdiv0, hdiv1, hr0, hr1', Real.sqrt_div hnn1, Real.sqrt_div hnn2]
        ring

/-- **One-coordinate Fourier restriction theorem (shifted basis set $S \cup \{n\}$)**:
for every `f : BoolSlice (n + 1) k → ℝ`, `S ∈ ballotSubsets n (min k (n + 1 - k))`, and
`#S < min k (n + 1 - k)`,
$\widehat{f}(\mathrm{insert}\,(\mathrm{Fin.last}\,n)\,(\mathrm{liftFinset}\,S)) =
\frac{1}{\sqrt{n + 1 - 2|S|}}\left(-\sqrt{k - |S|}\,\widehat{f_0}(S) +
\sqrt{n + 1 - k - |S|}\,\widehat{f_1}(S)\right)$. -/
theorem boolSliceFourierCoeff_insert_last_liftFinset {n k : ℕ} (f : BoolSlice (n + 1) k → ℝ)
    {S : Finset (Fin n)} (hS : S ∈ ballotSubsets n (min k (n + 1 - k)))
    (hmin : #S < min k (n + 1 - k)) :
    boolSliceFourierCoeff f (insert (Fin.last n) (liftFinset S)) =
      (1 / Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ))) *
        (-Real.sqrt ((k : ℝ) - #S) *
            boolSliceFourierCoeff (boolSliceRestrictZero f) S +
          Real.sqrt ((n : ℝ) + 1 - k - #S) *
            boolSliceFourierCoeff (boolSliceRestrictOne f) S) := by
  obtain ⟨_, hbal⟩ := mem_ballotSubsets.mp hS
  have hSk : #S < k := lt_of_lt_of_le hmin (min_le_left _ _)
  have hSkn : #S < n + 1 - k := lt_of_lt_of_le hmin (min_le_right _ _)
  have h2S1 : 2 * #S + 1 ≤ n := by omega
  have hkn : k ≤ n + 1 := by omega
  have hk_pos : 1 ≤ k := by omega
  have hS' : insert (Fin.last n) (liftFinset S) ∈ ballotSubsets (n + 1) (min k (n + 1 - k)) := by
    rw [mem_ballotSubsets]
    refine ⟨?_, isBallotSet_insert_last_liftFinset_iff.mpr ⟨hbal, h2S1⟩⟩
    rw [card_insert_of_notMem (last_notMem_liftFinset S), card_liftFinset]
    omega
  have h0_mem : S ∈ ballotSubsets n (min k (n - k)) := mem_ballotSubsets.mpr ⟨by omega, hbal⟩
  have h1_mem : S ∈ ballotSubsets n (min (k - 1) (n - (k - 1))) :=
    mem_ballotSubsets.mpr ⟨by omega, hbal⟩
  obtain ⟨hr0, hr1⟩ := restrict_norm_identity_mem hbal hSk (by omega : k < n + 1 - #S)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
  simp only [Nat.add_sub_cancel] at h1_mem hr0 hr1 ⊢
  have hr1' :
      (((n : ℝ) + 1 - ((m + 1 : ℕ) : ℝ) - #S) / ((n : ℝ) - 2 * (#S : ℝ))) *
          ‖unnormSliceBasisVec n m S‖ /
            ‖unnormSliceBasisVec (n + 1) (m + 1) (insert (Fin.last n) (liftFinset S))‖ =
        Real.sqrt (((n : ℝ) + 1 - ((m + 1 : ℕ) : ℝ) - #S) / ((n : ℝ) + 1 - 2 * (#S : ℝ))) :=
    hr1
  have hblock := unnormSliceBasisVec_insert_last_block hbal (by omega : #S ≤ m)
    (by omega : m + 1 ≤ n - #S)
  have h0_split := boolSliceFourierCoeff_of_mem (by omega : m + 1 ≤ n)
    (boolSliceRestrictZero f) h0_mem
  have h1_split := boolSliceFourierCoeff_of_mem (by omega : m ≤ n)
    (boolSliceRestrictOne f) h1_mem
  have hinner :
      ⟪toSliceSpace f, unnormSliceBasisVec (n + 1) (m + 1) (insert (Fin.last n) (liftFinset S))⟫ =
        -(((n : ℝ) - 2 * (#S : ℝ))⁻¹) *
            ⟪projLastZero (toSliceSpace f), unnormSliceBasisVec n (m + 1) S⟫ +
          (((n : ℝ) + 1 - ((m + 1 : ℕ) : ℝ) - #S) / ((n : ℝ) - 2 * (#S : ℝ))) *
            ⟪projLastOne (toSliceSpace f), unnormSliceBasisVec n m S⟫ := by
    rw [hblock, inner_add_right, inner_smul_right, inner_smul_right,
      ← inner_projLastZero_eq_inner_embedLastZero,
      ← inner_projLastOne_eq_inner_embedLastOne]
  rw [boolSliceFourierCoeff_of_mem hkn f hS', hinner, add_div, h0_split, h1_split,
    toSliceSpace_boolSliceRestrictZero, toSliceSpace_boolSliceRestrictOne_succ]
  have hp0 := (norm_unnormSliceBasisVec_pos (by omega : m + 1 ≤ n) h0_mem).ne'
  have hp1 := (norm_unnormSliceBasisVec_pos (by omega : m ≤ n) h1_mem).ne'
  have hden1 : ((n : ℝ) - 2 * (#S : ℝ)) ≠ 0 := by
    have : (2 * #S + 1 : ℝ) ≤ n := by exact_mod_cast h2S1
    linarith
  have hposR := (norm_unnormSliceBasisVec_pos hkn hS').ne'
  have hdiv0 :
      -(((n : ℝ) - 2 * (#S : ℝ))⁻¹) *
            ⟪projLastZero (toSliceSpace f), unnormSliceBasisVec n (m + 1) S⟫ /
          ‖unnormSliceBasisVec (n + 1) (m + 1) (insert (Fin.last n) (liftFinset S))‖ =
        -(‖unnormSliceBasisVec n (m + 1) S‖ /
            (((n : ℝ) - 2 * (#S : ℝ)) *
              ‖unnormSliceBasisVec (n + 1) (m + 1) (insert (Fin.last n) (liftFinset S))‖)) *
          (⟪projLastZero (toSliceSpace f), unnormSliceBasisVec n (m + 1) S⟫ /
            ‖unnormSliceBasisVec n (m + 1) S‖) := by
    field_simp [hp0, hden1, hposR]
  have hdiv1 :
      (((n : ℝ) + 1 - ((m + 1 : ℕ) : ℝ) - #S) / ((n : ℝ) - 2 * (#S : ℝ))) *
            ⟪projLastOne (toSliceSpace f), unnormSliceBasisVec n m S⟫ /
          ‖unnormSliceBasisVec (n + 1) (m + 1) (insert (Fin.last n) (liftFinset S))‖ =
        ((((n : ℝ) + 1 - ((m + 1 : ℕ) : ℝ) - #S) / ((n : ℝ) - 2 * (#S : ℝ))) *
            ‖unnormSliceBasisVec n m S‖ /
              ‖unnormSliceBasisVec (n + 1) (m + 1) (insert (Fin.last n) (liftFinset S))‖) *
          (⟪projLastOne (toSliceSpace f), unnormSliceBasisVec n m S⟫ /
            ‖unnormSliceBasisVec n m S‖) := by
    field_simp [hp1, hden1, hposR]
  have hnn1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - #S :=
    sub_nonneg.mpr (by exact_mod_cast (by omega : #S ≤ m + 1))
  have hnn2 : (0 : ℝ) ≤ (n : ℝ) + 1 - ((m + 1 : ℕ) : ℝ) - #S := by
    have h : ((m + 1 : ℕ) : ℝ) + (#S : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast (by omega : m + 1 + #S ≤ n + 1)
    linarith
  rw [hdiv0, hdiv1, hr0, hr1', Real.sqrt_div hnn1, Real.sqrt_div hnn2]
  ring

private lemma restrict_rot_bounds {n k s : ℕ} (hmin : s < min k (n + 1 - k)) :
    (0 : ℝ) < (n : ℝ) + 1 - 2 * (s : ℝ) ∧
      (0 : ℝ) ≤ (n : ℝ) + 1 - k - s ∧ (0 : ℝ) ≤ (k : ℝ) - s := by
  have hSk : s < k := lt_of_lt_of_le hmin (min_le_left _ _)
  have hSkn : s < n + 1 - k := lt_of_lt_of_le hmin (min_le_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · have : 2 * (s : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * s < n + 1)
    linarith
  · have : (k : ℝ) + s ≤ n + 1 := by exact_mod_cast (by omega : k + s ≤ n + 1)
    linarith
  · have : (s : ℝ) ≤ k := by exact_mod_cast hSk.le
    linarith

/-- **Inverse Fourier restriction identity for `boolSliceRestrictZero`**: for `S ∈ ballotSubsets n
(min k (n + 1 - k))` with `#S < min k (n + 1 - k)`,
$\widehat{f_0}(S) = \frac{1}{\sqrt{n + 1 - 2|S|}}\left(\sqrt{n + 1 - k - |S|}\,\widehat{f}(S) -
\sqrt{k - |S|}\,\widehat{f}(S \cup \{n\})\right)$. -/
theorem boolSliceFourierCoeff_restrictZero {n k : ℕ} (f : BoolSlice (n + 1) k → ℝ)
    {S : Finset (Fin n)} (hS : S ∈ ballotSubsets n (min k (n + 1 - k)))
    (hmin : #S < min k (n + 1 - k)) :
    boolSliceFourierCoeff (boolSliceRestrictZero f) S =
      (1 / Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ))) *
        (Real.sqrt ((n : ℝ) + 1 - k - #S) * boolSliceFourierCoeff f (liftFinset S) -
          Real.sqrt ((k : ℝ) - #S) *
            boolSliceFourierCoeff f (insert (Fin.last n) (liftFinset S))) := by
  have h1 := boolSliceFourierCoeff_liftFinset f hS
  have h2 := boolSliceFourierCoeff_insert_last_liftFinset f hS hmin
  obtain ⟨hden, hnk, hk⟩ := restrict_rot_bounds hmin
  rw [h1, h2]
  have hr :
      (1 / Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ))) *
        (Real.sqrt ((n : ℝ) + 1 - k - #S) *
            ((1 / Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ))) *
              (Real.sqrt ((n : ℝ) + 1 - k - #S) *
                  boolSliceFourierCoeff (boolSliceRestrictZero f) S +
                Real.sqrt ((k : ℝ) - #S) *
                  boolSliceFourierCoeff (boolSliceRestrictOne f) S)) -
          Real.sqrt ((k : ℝ) - #S) *
            ((1 / Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ))) *
              (-Real.sqrt ((k : ℝ) - #S) * boolSliceFourierCoeff (boolSliceRestrictZero f) S +
                Real.sqrt ((n : ℝ) + 1 - k - #S) *
                  boolSliceFourierCoeff (boolSliceRestrictOne f) S))) =
      ((Real.sqrt ((n : ℝ) + 1 - k - #S) ^ 2 + Real.sqrt ((k : ℝ) - #S) ^ 2) /
        Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ)) ^ 2) *
          boolSliceFourierCoeff (boolSliceRestrictZero f) S := by ring
  rw [hr, Real.sq_sqrt hnk, Real.sq_sqrt hk, Real.sq_sqrt hden.le]
  have hsum : ((n : ℝ) + 1 - k - #S) + ((k : ℝ) - #S) = (n : ℝ) + 1 - 2 * (#S : ℝ) := by ring
  rw [hsum, div_self hden.ne', one_mul]

/-- **Inverse Fourier restriction identity for `boolSliceRestrictOne`**: for `S ∈ ballotSubsets n
(min k (n + 1 - k))` with `#S < min k (n + 1 - k)`,
$\widehat{f_1}(S) = \frac{1}{\sqrt{n + 1 - 2|S|}}
\left(\sqrt{n + 1 - k - |S|}\,\widehat{f}(S \cup \{n\}) + \sqrt{k - |S|}\,\widehat{f}(S)\right)$.
-/
theorem boolSliceFourierCoeff_restrictOne {n k : ℕ} (f : BoolSlice (n + 1) k → ℝ)
    {S : Finset (Fin n)} (hS : S ∈ ballotSubsets n (min k (n + 1 - k)))
    (hmin : #S < min k (n + 1 - k)) :
    boolSliceFourierCoeff (boolSliceRestrictOne f) S =
      (1 / Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ))) *
        (Real.sqrt ((n : ℝ) + 1 - k - #S) *
            boolSliceFourierCoeff f (insert (Fin.last n) (liftFinset S)) +
          Real.sqrt ((k : ℝ) - #S) * boolSliceFourierCoeff f (liftFinset S)) := by
  have h1 := boolSliceFourierCoeff_liftFinset f hS
  have h2 := boolSliceFourierCoeff_insert_last_liftFinset f hS hmin
  obtain ⟨hden, hnk, hk⟩ := restrict_rot_bounds hmin
  rw [h1, h2]
  have hr :
      (1 / Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ))) *
        (Real.sqrt ((n : ℝ) + 1 - k - #S) *
            ((1 / Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ))) *
              (-Real.sqrt ((k : ℝ) - #S) * boolSliceFourierCoeff (boolSliceRestrictZero f) S +
                Real.sqrt ((n : ℝ) + 1 - k - #S) *
                  boolSliceFourierCoeff (boolSliceRestrictOne f) S)) +
          Real.sqrt ((k : ℝ) - #S) *
            ((1 / Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ))) *
              (Real.sqrt ((n : ℝ) + 1 - k - #S) *
                  boolSliceFourierCoeff (boolSliceRestrictZero f) S +
                Real.sqrt ((k : ℝ) - #S) *
                  boolSliceFourierCoeff (boolSliceRestrictOne f) S))) =
      ((Real.sqrt ((n : ℝ) + 1 - k - #S) ^ 2 + Real.sqrt ((k : ℝ) - #S) ^ 2) /
        Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ)) ^ 2) *
          boolSliceFourierCoeff (boolSliceRestrictOne f) S := by ring
  rw [hr, Real.sq_sqrt hnk, Real.sq_sqrt hk, Real.sq_sqrt hden.le]
  have hsum : ((n : ℝ) + 1 - k - #S) + ((k : ℝ) - #S) = (n : ℝ) + 1 - 2 * (#S : ℝ) := by ring
  rw [hsum, div_self hden.ne', one_mul]

/-- Bundled four-equation orthogonal rotation relating the slice Fourier coefficients of `f` on
`BoolSlice (n + 1) k` to those of its one-coordinate restrictions `boolSliceRestrictZero f` and
`boolSliceRestrictOne f`. -/
theorem restrict_fourier_identities {n k : ℕ} (f : BoolSlice (n + 1) k → ℝ) :
    (∀ S ∈ ballotSubsets n (min k (n + 1 - k)),
      boolSliceFourierCoeff f (liftFinset S) =
        (1 / Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ))) *
          (Real.sqrt ((n : ℝ) + 1 - k - #S) *
              boolSliceFourierCoeff (boolSliceRestrictZero f) S +
            Real.sqrt ((k : ℝ) - #S) * boolSliceFourierCoeff (boolSliceRestrictOne f) S)) ∧
    (∀ S ∈ ballotSubsets n (min k (n + 1 - k)), #S < min k (n + 1 - k) →
      boolSliceFourierCoeff f (insert (Fin.last n) (liftFinset S)) =
        (1 / Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ))) *
          (-Real.sqrt ((k : ℝ) - #S) * boolSliceFourierCoeff (boolSliceRestrictZero f) S +
            Real.sqrt ((n : ℝ) + 1 - k - #S) *
              boolSliceFourierCoeff (boolSliceRestrictOne f) S) ∧
      boolSliceFourierCoeff (boolSliceRestrictZero f) S =
        (1 / Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ))) *
          (Real.sqrt ((n : ℝ) + 1 - k - #S) * boolSliceFourierCoeff f (liftFinset S) -
            Real.sqrt ((k : ℝ) - #S) *
              boolSliceFourierCoeff f (insert (Fin.last n) (liftFinset S))) ∧
      boolSliceFourierCoeff (boolSliceRestrictOne f) S =
        (1 / Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ))) *
          (Real.sqrt ((n : ℝ) + 1 - k - #S) *
              boolSliceFourierCoeff f (insert (Fin.last n) (liftFinset S)) +
            Real.sqrt ((k : ℝ) - #S) * boolSliceFourierCoeff f (liftFinset S))) :=
  ⟨fun _ hS ↦ boolSliceFourierCoeff_liftFinset f hS, fun _ hS hmin ↦
    ⟨boolSliceFourierCoeff_insert_last_liftFinset f hS hmin,
     boolSliceFourierCoeff_restrictZero f hS hmin,
     boolSliceFourierCoeff_restrictOne f hS hmin⟩⟩

/-! ### 3. One-Step and Multi-Coordinate Pythagorean Identities -/

/-- **One-step Pythagorean identity for slice restrictions**:
for every `f : BoolSlice (n + 1) k → ℝ` and every subset `S : Finset (Fin n)` (with no ballot or
cardinality restriction),
$\widehat{f_0}(S)^2 + \widehat{f_1}(S)^2 = \widehat{f}(S)^2 + \widehat{f}(S \cup \{n\})^2$. -/
theorem sum_boolSliceFourierCoeff_one_step {n k : ℕ} (f : BoolSlice (n + 1) k → ℝ)
    (S : Finset (Fin n)) :
    boolSliceFourierCoeff (boolSliceRestrictZero f) S ^ 2 +
        boolSliceFourierCoeff (boolSliceRestrictOne f) S ^ 2 =
      boolSliceFourierCoeff f (liftFinset S) ^ 2 +
        boolSliceFourierCoeff f (insert (Fin.last n) (liftFinset S)) ^ 2 := by
  by_cases hbal : IsBallotSet S
  · rcases lt_or_ge (n + 1) k with hlt | hkn
    · rw [boolSliceFourierCoeff_of_lt (by omega : n < k),
        boolSliceFourierCoeff_of_lt (by omega : n < k - 1),
        boolSliceFourierCoeff_of_lt hlt, boolSliceFourierCoeff_of_lt hlt]
    · rcases lt_trichotomy #S (min k (n + 1 - k)) with hlt | heq | hgt
      · have hS : S ∈ ballotSubsets n (min k (n + 1 - k)) :=
          mem_ballotSubsets.mpr ⟨hlt.le, hbal⟩
        have h1 := boolSliceFourierCoeff_liftFinset f hS
        have h2 := boolSliceFourierCoeff_insert_last_liftFinset f hS hlt
        obtain ⟨hden, hnk, hk⟩ := restrict_rot_bounds hlt
        rw [h1, h2]
        have hrhs :
            ((1 / Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ))) *
                (Real.sqrt ((n : ℝ) + 1 - k - #S) *
                    boolSliceFourierCoeff (boolSliceRestrictZero f) S +
                  Real.sqrt ((k : ℝ) - #S) *
                    boolSliceFourierCoeff (boolSliceRestrictOne f) S)) ^ 2 +
              ((1 / Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ))) *
                (-Real.sqrt ((k : ℝ) - #S) *
                    boolSliceFourierCoeff (boolSliceRestrictZero f) S +
                  Real.sqrt ((n : ℝ) + 1 - k - #S) *
                    boolSliceFourierCoeff (boolSliceRestrictOne f) S)) ^ 2 =
            ((Real.sqrt ((n : ℝ) + 1 - k - #S) ^ 2 + Real.sqrt ((k : ℝ) - #S) ^ 2) /
              Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ)) ^ 2) *
                (boolSliceFourierCoeff (boolSliceRestrictZero f) S ^ 2 +
                  boolSliceFourierCoeff (boolSliceRestrictOne f) S ^ 2) := by ring
        rw [hrhs, Real.sq_sqrt hnk, Real.sq_sqrt hk, Real.sq_sqrt hden.le]
        have hsum : ((n : ℝ) + 1 - k - #S) + ((k : ℝ) - #S) = (n : ℝ) + 1 - 2 * (#S : ℝ) := by ring
        rw [hsum, div_self hden.ne', one_mul]
      · have hS : S ∈ ballotSubsets n (min k (n + 1 - k)) :=
          mem_ballotSubsets.mpr ⟨heq.le, hbal⟩
        have hnot_ins : insert (Fin.last n) (liftFinset S) ∉
            ballotSubsets (n + 1) (min k (n + 1 - k)) := by
          rw [mem_ballotSubsets]; intro ⟨hc, _⟩
          rw [card_insert_of_notMem (last_notMem_liftFinset S), card_liftFinset] at hc
          omega
        have h1 := boolSliceFourierCoeff_liftFinset f hS
        rw [boolSliceFourierCoeff_of_notMem f hnot_ins]
        have h2S : 2 * #S ≤ n := two_mul_card_le_of_isBallotSet hbal
        have hden : (0 : ℝ) < (n : ℝ) + 1 - 2 * (#S : ℝ) := by
          have : (2 * #S : ℝ) ≤ n := by exact_mod_cast h2S
          linarith
        have hsqrt : Real.sqrt ((n : ℝ) + 1 - 2 * (#S : ℝ)) ≠ 0 :=
          (Real.sqrt_pos.mpr hden).ne'
        rcases le_total k (n + 1 - k) with hle | hge
        · rw [min_eq_left hle] at heq
          have h1_zero : boolSliceFourierCoeff (boolSliceRestrictOne f) S = 0 := by
            rcases Nat.eq_zero_or_pos k with rfl | hkpos
            · exact boolSliceFourierCoeff_boolSliceRestrictOne_zero f S
            · exact boolSliceFourierCoeff_of_notMem _
                (fun hm ↦ by rw [mem_ballotSubsets] at hm; omega)
          rw [h1_zero] at h1 ⊢
          have hsub1 : (n : ℝ) + 1 - k - #S = (n : ℝ) + 1 - 2 * (#S : ℝ) := by
            have : (#S : ℝ) = k := by exact_mod_cast heq
            linarith
          have hsub2 : (k : ℝ) - #S = 0 := by
            have : (#S : ℝ) = k := by exact_mod_cast heq
            linarith
          rw [h1, hsub1, hsub2]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
          field_simp [hsqrt]
        · rw [min_eq_right hge] at heq
          have h0_zero : boolSliceFourierCoeff (boolSliceRestrictZero f) S = 0 := by
            by_cases hkn' : k ≤ n
            · exact boolSliceFourierCoeff_of_notMem _
                (fun hm ↦ by rw [mem_ballotSubsets] at hm; omega)
            · exact boolSliceFourierCoeff_of_lt (by omega : n < k) _ _
          rw [h0_zero] at h1 ⊢
          have hsub1 : (n : ℝ) + 1 - k - #S = 0 := by
            have : (k : ℝ) + #S = n + 1 := by exact_mod_cast (by omega : k + #S = n + 1)
            linarith
          have hsub2 : (k : ℝ) - #S = (n : ℝ) + 1 - 2 * (#S : ℝ) := by
            have : (k : ℝ) + #S = n + 1 := by exact_mod_cast (by omega : k + #S = n + 1)
            linarith
          rw [h1, hsub1, hsub2]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add,
            mul_zero]
          field_simp [hsqrt]
      · have hnot0 : S ∉ ballotSubsets n (min k (n - k)) := by
          rw [mem_ballotSubsets]; intro ⟨hc, _⟩; omega
        have hnot1 : S ∉ ballotSubsets n (min (k - 1) (n - (k - 1))) := by
          rw [mem_ballotSubsets]; intro ⟨hc, _⟩; omega
        have hnotL : liftFinset S ∉ ballotSubsets (n + 1) (min k (n + 1 - k)) := by
          rw [mem_ballotSubsets]; intro ⟨hc, _⟩; simp at hc; omega
        have hnotR : insert (Fin.last n) (liftFinset S) ∉
            ballotSubsets (n + 1) (min k (n + 1 - k)) := by
          rw [mem_ballotSubsets]; intro ⟨hc, _⟩
          rw [card_insert_of_notMem (last_notMem_liftFinset S), card_liftFinset] at hc
          omega
        rw [boolSliceFourierCoeff_of_notMem _ hnot0, boolSliceFourierCoeff_of_notMem _ hnot1,
          boolSliceFourierCoeff_of_notMem f hnotL, boolSliceFourierCoeff_of_notMem f hnotR]
  · have hnot0 : S ∉ ballotSubsets n (min k (n - k)) := by
      rw [mem_ballotSubsets]; exact fun ⟨_, hb⟩ ↦ hbal hb
    have hnot1 : S ∉ ballotSubsets n (min (k - 1) (n - (k - 1))) := by
      rw [mem_ballotSubsets]; exact fun ⟨_, hb⟩ ↦ hbal hb
    have hnotL : liftFinset S ∉ ballotSubsets (n + 1) (min k (n + 1 - k)) := by
      rw [mem_ballotSubsets]; exact fun ⟨_, hb⟩ ↦ hbal (isBallotSet_liftFinset_iff.mp hb)
    have hnotR : insert (Fin.last n) (liftFinset S) ∉
        ballotSubsets (n + 1) (min k (n + 1 - k)) := by
      rw [mem_ballotSubsets]
      exact fun ⟨_, hb⟩ ↦ hbal (isBallotSet_insert_last_liftFinset_iff.mp hb).1
    rw [boolSliceFourierCoeff_of_notMem _ hnot0, boolSliceFourierCoeff_of_notMem _ hnot1,
      boolSliceFourierCoeff_of_notMem f hnotL, boolSliceFourierCoeff_of_notMem f hnotR]

/-- Embed a prefix subset `S : Finset (Fin (n - t))` into `Finset (Fin n)` along `Fin.castLE`. -/
def prefixFinset (n t : ℕ) (S : Finset (Fin (n - t))) : Finset (Fin n) :=
  S.map (Fin.castLEEmb (Nat.sub_le n t))

/-- Definitional unfolding of `prefixFinset`. -/
theorem prefixFinset_def (n t : ℕ) (S : Finset (Fin (n - t))) :
    prefixFinset n t S = S.map (Fin.castLEEmb (Nat.sub_le n t)) := by rfl

/-- Membership characterization for `prefixFinset`. -/
@[simp, grind =]
theorem mem_prefixFinset {n t : ℕ} {S : Finset (Fin (n - t))} {x : Fin n} :
    x ∈ prefixFinset n t S ↔ ∃ i ∈ S, Fin.castLE (Nat.sub_le n t) i = x := by
  simp [prefixFinset]

/-- At `t = 0`, `prefixFinset` is the identity on `Finset (Fin n)`. -/
@[simp]
theorem prefixFinset_zero {n : ℕ} (S : Finset (Fin n)) :
    prefixFinset n 0 S = S := by
  ext x; simp [prefixFinset]

/-- The suffix coordinate set `[n] \ [n - t] = {i : Fin n | n - t ≤ i.val}`. -/
def suffixIndexSet (n t : ℕ) : Finset (Fin n) :=
  univ.filter fun i : Fin n ↦ n - t ≤ i.val

/-- Definitional unfolding of `suffixIndexSet`. -/
theorem suffixIndexSet_def (n t : ℕ) :
    suffixIndexSet n t = univ.filter fun i : Fin n ↦ n - t ≤ i.val := by rfl

@[simp]
theorem mem_suffixIndexSet {n t : ℕ} {i : Fin n} :
    i ∈ suffixIndexSet n t ↔ n - t ≤ i.val := by simp [suffixIndexSet]

@[simp]
theorem suffixIndexSet_zero (n : ℕ) : suffixIndexSet n 0 = ∅ := by
  ext i; simp

private lemma castOrderIso_toEmbedding_apply {n m : ℕ} (h : n = m) (x : Fin n) :
    (Fin.castOrderIso h).toEmbedding x = Fin.cast h x := by rfl

private lemma boolSliceFourierCoeff_congr {n₁ n₂ k₁ k₂ : ℕ} (hn : n₁ = n₂) (hk : k₁ = k₂)
    (f₁ : BoolSlice n₁ k₁ → ℝ) (f₂ : BoolSlice n₂ k₂ → ℝ)
    (hf : ∀ (x₁ : BoolSlice n₁ k₁) (x₂ : BoolSlice n₂ k₂),
      (∀ i : Fin n₁, x₁.1 i = x₂.1 (Fin.cast hn i)) → f₁ x₁ = f₂ x₂)
    (S : Finset (Fin n₁)) :
    boolSliceFourierCoeff f₁ S =
      boolSliceFourierCoeff f₂ (S.map (Fin.castOrderIso hn).toEmbedding) := by
  subst hn; subst hk
  have hS : S.map (Fin.castOrderIso rfl).toEmbedding = S := by
    ext x; simp
  have hfun : f₁ = f₂ := funext fun x ↦ hf x x fun _ ↦ rfl
  rw [hS, hfun]

private lemma appendBool_snoc_eq {m t : ℕ} (ht1 : t + 1 ≤ m + (t + 1)) (ht : t ≤ m + t)
    {x₁ : Fin (m + (t + 1) - (t + 1)) → Bool} {x₂ : Fin (m + t - t) → Bool}
    (hx : ∀ i : Fin (m + (t + 1) - (t + 1)),
      x₁ i = x₂ (Fin.cast (by omega : m + (t + 1) - (t + 1) = m + t - t) i))
    (z' : Fin t → Bool) (b : Bool) :
    appendBool ht1 x₁ (Fin.snoc z' b) = Fin.snoc (appendBool ht x₂ z') b := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · have hlast : Fin.last (m.add t) =
        Fin.cast (Nat.sub_add_cancel ht1)
          (Fin.natAdd (m + (t + 1) - (t + 1)) (Fin.last t)) := by
      ext; simp
    conv_lhs => rw [hlast, appendBool_natAdd]
    rw [Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    have hi_lt : (i : ℕ) < m + t := i.isLt
    rcases lt_or_ge (i : ℕ) m with him | him
    · let i₁ : Fin (m + (t + 1) - (t + 1)) := ⟨i.val, by omega⟩
      let i₂ : Fin (m + t - t) := Fin.cast (by omega) i₁
      have hi1 : i.castSucc = Fin.castLE (Nat.sub_le (m + (t + 1)) (t + 1)) i₁ := by
        ext; rfl
      have hi2 : i = Fin.castLE (Nat.sub_le (m + t) t) i₂ := by ext; rfl
      have h1 : appendBool ht1 x₁ (Fin.snoc z' b) i.castSucc = x₁ i₁ := by
        conv_lhs => rw [hi1, appendBool_castLE]
      have h2 : appendBool ht x₂ z' i = x₂ i₂ := by
        conv_lhs => rw [hi2, appendBool_castLE]
      rw [h1, h2, hx i₁]
    · let jt : Fin t := ⟨(i : ℕ) - m, by omega⟩
      have hi1 : i.castSucc =
          Fin.cast (Nat.sub_add_cancel ht1)
            (Fin.natAdd (m + (t + 1) - (t + 1)) jt.castSucc) := by
        ext; dsimp [jt]; omega
      have hi2 : i = Fin.cast (Nat.sub_add_cancel ht) (Fin.natAdd (m + t - t) jt) := by
        ext; dsimp [jt]; omega
      have h1 : appendBool ht1 x₁ (Fin.snoc z' b) i.castSucc = z' jt := by
        conv_lhs => rw [hi1, appendBool_natAdd, Fin.snoc_castSucc]
      have h2 : appendBool ht x₂ z' i = z' jt := by
        conv_lhs => rw [hi2, appendBool_natAdd]
      rw [h1, h2]

private lemma boolSliceRestrict_snoc_false {m t k : ℕ}
    (ht1 : t + 1 ≤ m + (t + 1)) (ht : t ≤ m + t)
    (f : BoolSlice (m + (t + 1)) k → ℝ) (z' : Fin t → Bool)
    (x₁ : BoolSlice (m + (t + 1) - (t + 1)) (k - hammingWeight (Fin.snoc z' false)))
    (x₂ : BoolSlice (m + t - t) (k - hammingWeight z'))
    (hx : ∀ i : Fin (m + (t + 1) - (t + 1)),
      x₁.1 i = x₂.1 (Fin.cast (by omega : m + (t + 1) - (t + 1) = m + t - t) i)) :
    boolSliceRestrict ht1 f (Fin.snoc z' false) x₁ =
      boolSliceRestrict ht (boolSliceRestrictZero f) z' x₂ := by
  have hw : hammingWeight (Fin.snoc z' false) = hammingWeight z' := by simp
  by_cases hz : hammingWeight z' ≤ k
  · have hz1 : hammingWeight (Fin.snoc z' false) ≤ k := by rw [hw]; exact hz
    have hL : boolSliceRestrict ht1 f (Fin.snoc z' false) x₁ =
        f ⟨appendBool ht1 x₁.1 (Fin.snoc z' false),
          by rw [hammingWeight_appendBool, x₁.2, Nat.sub_add_cancel hz1]⟩ := by
      rw [boolSliceRestrict_def, dite_eq_left_of_eq_true (eq_true hz1)]
    let y₂ : BoolSlice (m + t) k :=
      ⟨appendBool ht x₂.1 z', by rw [hammingWeight_appendBool, x₂.2, Nat.sub_add_cancel hz]⟩
    have hR : boolSliceRestrict ht (boolSliceRestrictZero f) z' x₂ =
        f ⟨Fin.snoc (appendBool ht x₂.1 z') false, by
          rw [hammingWeight_snoc, hammingWeight_appendBool, x₂.2, Nat.sub_add_cancel hz]
          simp⟩ := by
      have hR1 : boolSliceRestrict ht (boolSliceRestrictZero f) z' x₂ =
          boolSliceRestrictZero f y₂ := by
        rw [boolSliceRestrict_def, dite_eq_left_of_eq_true (eq_true hz)]
      rw [hR1, boolSliceRestrictZero_apply]
    rw [hL, hR]
    exact congrArg f (BoolSlice.ext (appendBool_snoc_eq ht1 ht hx z' false))
  · have hz1 : ¬ hammingWeight (Fin.snoc z' false) ≤ k := by rw [hw]; exact hz
    rw [boolSliceRestrict_def, dite_eq_right_of_eq_false (eq_false hz1),
      boolSliceRestrict_def, dite_eq_right_of_eq_false (eq_false hz)]

private lemma boolSliceRestrict_snoc_true {m t k : ℕ}
    (ht1 : t + 1 ≤ m + (t + 1)) (ht : t ≤ m + t)
    (f : BoolSlice (m + (t + 1)) k → ℝ) (z' : Fin t → Bool)
    (x₁ : BoolSlice (m + (t + 1) - (t + 1)) (k - hammingWeight (Fin.snoc z' true)))
    (x₂ : BoolSlice (m + t - t) (k - 1 - hammingWeight z'))
    (hx : ∀ i : Fin (m + (t + 1) - (t + 1)),
      x₁.1 i = x₂.1 (Fin.cast (by omega : m + (t + 1) - (t + 1) = m + t - t) i)) :
    boolSliceRestrict ht1 f (Fin.snoc z' true) x₁ =
      boolSliceRestrict ht (boolSliceRestrictOne f) z' x₂ := by
  have hw : hammingWeight (Fin.snoc z' true) = hammingWeight z' + 1 := by simp
  by_cases hk : 1 ≤ k
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    by_cases hz : hammingWeight z' ≤ k'
    · have hz1 : hammingWeight (Fin.snoc z' true) ≤ k' + 1 := by rw [hw]; omega
      have hz2 : hammingWeight z' ≤ k' + 1 - 1 := by omega
      have hL : boolSliceRestrict ht1 f (Fin.snoc z' true) x₁ =
          f ⟨appendBool ht1 x₁.1 (Fin.snoc z' true),
            by rw [hammingWeight_appendBool, x₁.2, Nat.sub_add_cancel hz1]⟩ := by
        rw [boolSliceRestrict_def, dite_eq_left_of_eq_true (eq_true hz1)]
      let y₂ : BoolSlice (m + t) k' :=
        ⟨appendBool ht x₂.1 z', by rw [hammingWeight_appendBool, x₂.2]; omega⟩
      have hR : boolSliceRestrict ht (boolSliceRestrictOne f) z' x₂ =
          f ⟨Fin.snoc (appendBool ht x₂.1 z') true, by
            rw [hammingWeight_snoc, hammingWeight_appendBool, x₂.2, Nat.sub_add_cancel hz2]
            simp⟩ := by
        have hR1 : boolSliceRestrict ht (boolSliceRestrictOne f) z' x₂ =
            boolSliceRestrictOne f y₂ := by
          rw [boolSliceRestrict_def, dite_eq_left_of_eq_true (eq_true hz2)]
        rw [hR1, boolSliceRestrictOne_succ_apply]
      rw [hL, hR]
      exact congrArg f (BoolSlice.ext (appendBool_snoc_eq ht1 ht hx z' true))
    · have hz1 : ¬ hammingWeight (Fin.snoc z' true) ≤ k' + 1 := by rw [hw]; omega
      have hz2 : ¬ hammingWeight z' ≤ k' + 1 - 1 := by omega
      rw [boolSliceRestrict_def, dite_eq_right_of_eq_false (eq_false hz1),
        boolSliceRestrict_def, dite_eq_right_of_eq_false (eq_false hz2)]
  · obtain rfl : k = 0 := by omega
    rw [boolSliceRestrict_of_lt ht1 f (by rw [hw]; omega), boolSliceRestrict_def,
      boolSliceRestrictOne_zero]
    by_cases hz2 : hammingWeight z' ≤ 0 - 1
    · rw [dite_eq_left_of_eq_true (eq_true hz2)]; rfl
    · rw [dite_eq_right_of_eq_false (eq_false hz2)]; rfl

private lemma sum_boolSliceRestrict_aux :
    ∀ (t m k : ℕ) (f : BoolSlice (m + t) k → ℝ) (S : Finset (Fin m)),
      ∑ z : Fin t → Bool,
          boolSliceFourierCoeff (boolSliceRestrict (by omega : t ≤ m + t) f z)
            (S.map (Fin.castOrderIso (by omega : m = m + t - t)).toEmbedding) ^ 2 =
        ∑ T ∈ (suffixIndexSet (m + t) t).powerset,
          boolSliceFourierCoeff f (prefixFinset (m + t) t
            (S.map (Fin.castOrderIso (by omega : m = m + t - t)).toEmbedding) ∪ T) ^ 2
  | 0, m, k, f, S => by
    have hS_eq : S.map (Fin.castOrderIso (by omega : m = m + 0 - 0)).toEmbedding = S := by
      ext x; simp
    have hT_eq : (suffixIndexSet (m + 0) 0).powerset = {∅} := by
      simp [suffixIndexSet_zero, powerset_empty]
    rw [hT_eq, sum_singleton, union_empty, prefixFinset_zero, hS_eq]
    have hcast : ∀ z : Fin 0 → Bool,
        boolSliceFourierCoeff (boolSliceRestrict (by omega : 0 ≤ m + 0) f z) S =
          boolSliceFourierCoeff f S := fun z ↦ by
      have hcon := boolSliceFourierCoeff_congr (by omega : m + 0 - 0 = m + 0)
        (by rw [hammingWeight_zero, Nat.sub_zero] : k - hammingWeight z = k)
        (boolSliceRestrict (by omega : 0 ≤ m + 0) f z) f (fun x₁ x₂ h ↦ by
          rw [boolSliceRestrict_zero]
          congr 1; ext i; simpa using h i) S
      have hS : S.map (Fin.castOrderIso (by omega : m + 0 - 0 = m + 0)).toEmbedding = S := by
        ext x; simp
      rwa [hS] at hcon
    simp_rw [hcast, Fintype.sum_unique]
  | t + 1, m, k, f, S => by
    let eFin : (Fin t → Bool) × Bool ≃ (Fin (t + 1) → Bool) :=
      { toFun := fun ⟨z', b⟩ ↦ Fin.snoc z' b
        invFun := fun z ↦ (Fin.init z, z (Fin.last t))
        left_inv := fun ⟨z', b⟩ ↦ Prod.ext (by ext i; simp) (by simp)
        right_inv := fun z ↦ Fin.snoc_init_self z }
    have hsplit_z :
        (∑ z : Fin (t + 1) → Bool,
          boolSliceFourierCoeff (boolSliceRestrict (by omega : t + 1 ≤ m + (t + 1)) f z)
            (S.map (Fin.castOrderIso (by omega : m = m + (t + 1) - (t + 1))).toEmbedding) ^ 2) =
        ∑ p : (Fin t → Bool) × Bool,
          boolSliceFourierCoeff (boolSliceRestrict (by omega : t + 1 ≤ m + (t + 1)) f
              (Fin.snoc p.1 p.2))
            (S.map (Fin.castOrderIso (by omega : m = m + (t + 1) - (t + 1))).toEmbedding) ^ 2 :=
      (Fintype.sum_equiv eFin
        (fun p ↦ boolSliceFourierCoeff
          (boolSliceRestrict (by omega : t + 1 ≤ m + (t + 1)) f (Fin.snoc p.1 p.2))
          (S.map (Fin.castOrderIso (by omega : m = m + (t + 1) - (t + 1))).toEmbedding) ^ 2)
        (fun z ↦ boolSliceFourierCoeff
          (boolSliceRestrict (by omega : t + 1 ≤ m + (t + 1)) f z)
          (S.map (Fin.castOrderIso (by omega : m = m + (t + 1) - (t + 1))).toEmbedding) ^ 2)
        (fun ⟨_, _⟩ ↦ rfl)).symm
    rw [hsplit_z, Fintype.sum_prod_type, sum_comm]
    let fb : (b : Bool) → BoolSlice (m + t) (k - if b then 1 else 0) → ℝ := fun b ↦
      match b with | false => boolSliceRestrictZero f | true => boolSliceRestrictOne f
    have hbool : ∀ b : Bool,
        (∑ z' : Fin t → Bool,
          boolSliceFourierCoeff (boolSliceRestrict (by omega : t + 1 ≤ m + (t + 1)) f
              (Fin.snoc z' b))
            (S.map (Fin.castOrderIso (by omega : m = m + (t + 1) - (t + 1))).toEmbedding) ^ 2) =
        ∑ T ∈ (suffixIndexSet (m + t) t).powerset,
          boolSliceFourierCoeff (fb b)
              (prefixFinset (m + t) t
                (S.map (Fin.castOrderIso (by omega : m = m + t - t)).toEmbedding) ∪ T) ^ 2 := by
      intro b
      have hterm : ∀ z' : Fin t → Bool,
          boolSliceFourierCoeff (boolSliceRestrict (by omega : t + 1 ≤ m + (t + 1)) f
              (Fin.snoc z' b))
            (S.map (Fin.castOrderIso (by omega : m = m + (t + 1) - (t + 1))).toEmbedding) =
          boolSliceFourierCoeff (boolSliceRestrict (by omega : t ≤ m + t) (fb b) z')
            (S.map (Fin.castOrderIso (by omega : m = m + t - t)).toEmbedding) := fun z' ↦ by
        have hSmap :
            ((S.map (Fin.castOrderIso (by omega : m = m + (t + 1) - (t + 1))).toEmbedding).map
                (Fin.castOrderIso (by omega : m + (t + 1) - (t + 1) = m + t - t)).toEmbedding) =
              S.map (Fin.castOrderIso (by omega : m = m + t - t)).toEmbedding := by
          ext a
          simp only [mem_map, castOrderIso_toEmbedding_apply]
          constructor
          · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
            exact ⟨s, hs, by ext; rfl⟩
          · rintro ⟨s, hs, rfl⟩
            exact ⟨Fin.cast _ s, ⟨s, hs, rfl⟩, by ext; rfl⟩
        cases b
        · have hcon := boolSliceFourierCoeff_congr
            (by omega : m + (t + 1) - (t + 1) = m + t - t)
            (by rw [hammingWeight_snoc]; simp)
            (boolSliceRestrict (by omega : t + 1 ≤ m + (t + 1)) f (Fin.snoc z' false))
            (boolSliceRestrict (by omega : t ≤ m + t) (boolSliceRestrictZero f) z')
            (fun x₁ x₂ hx ↦ boolSliceRestrict_snoc_false _ _ f z' x₁ x₂ hx)
            (S.map (Fin.castOrderIso (by omega : m = m + (t + 1) - (t + 1))).toEmbedding)
          simpa [fb, hSmap] using hcon
        · have hcon := boolSliceFourierCoeff_congr
            (by omega : m + (t + 1) - (t + 1) = m + t - t)
            (by rw [hammingWeight_snoc]; simp; omega)
            (boolSliceRestrict (by omega : t + 1 ≤ m + (t + 1)) f (Fin.snoc z' true))
            (boolSliceRestrict (by omega : t ≤ m + t) (boolSliceRestrictOne f) z')
            (fun x₁ x₂ hx ↦ boolSliceRestrict_snoc_true _ _ f z' x₁ x₂ hx)
            (S.map (Fin.castOrderIso (by omega : m = m + (t + 1) - (t + 1))).toEmbedding)
          simpa [fb, hSmap] using hcon
      simp_rw [hterm]
      exact sum_boolSliceRestrict_aux t m (k - if b then 1 else 0) (fb b) S
    rw [Fintype.sum_bool, add_comm, hbool false, hbool true, ← sum_add_distrib]
    dsimp only [fb]
    have hstep : ∀ T ∈ (suffixIndexSet (m + t) t).powerset,
        boolSliceFourierCoeff (boolSliceRestrictZero f)
            (prefixFinset (m + t) t
              (S.map (Fin.castOrderIso (by omega : m = m + t - t)).toEmbedding) ∪ T) ^ 2 +
          boolSliceFourierCoeff (boolSliceRestrictOne f)
            (prefixFinset (m + t) t
              (S.map (Fin.castOrderIso (by omega : m = m + t - t)).toEmbedding) ∪ T) ^ 2 =
        boolSliceFourierCoeff f
            (liftFinset (prefixFinset (m + t) t
              (S.map (Fin.castOrderIso (by omega : m = m + t - t)).toEmbedding) ∪ T)) ^ 2 +
          boolSliceFourierCoeff f
            (insert (Fin.last (m + t)) (liftFinset (prefixFinset (m + t) t
              (S.map (Fin.castOrderIso (by omega : m = m + t - t)).toEmbedding) ∪ T))) ^ 2 :=
      fun T _ ↦ sum_boolSliceFourierCoeff_one_step f _
    rw [sum_congr rfl hstep, sum_add_distrib]
    let pfx : Finset (Fin (m + (t + 1))) := prefixFinset (m + (t + 1)) (t + 1)
      (S.map (Fin.castOrderIso (by omega : m = m + (t + 1) - (t + 1))).toEmbedding)
    let pfx0 : Finset (Fin (m + t)) := prefixFinset (m + t) t
      (S.map (Fin.castOrderIso (by omega : m = m + t - t)).toEmbedding)
    have hpfx : (liftFinset pfx0 : Finset (Fin (m + (t + 1)))) = pfx := by
      ext x
      simp only [mem_liftFinset, mem_prefixFinset, mem_map, castOrderIso_toEmbedding_apply,
        pfx0, pfx]
      constructor
      · rintro ⟨y, ⟨i, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
        exact ⟨⟨s.val, by omega⟩, ⟨s, hs, by ext; rfl⟩, by ext; rfl⟩
      · rintro ⟨i, ⟨s, hs, his⟩, rfl⟩
        refine ⟨Fin.castLE (Nat.sub_le (m + t) t) (Fin.cast (by omega) s),
          ⟨Fin.cast (by omega) s, ⟨s, hs, rfl⟩, rfl⟩, ?_⟩
        ext; have := congrArg Fin.val his; simp only [Fin.val_cast] at this; exact this
    let sufL : Finset (Fin (m + (t + 1))) := liftFinset (suffixIndexSet (m + t) t)
    let lst : Fin (m + (t + 1)) := Fin.last (m + t)
    have hsplit_suf : suffixIndexSet (m + (t + 1)) (t + 1) = insert lst sufL := by
      ext x
      refine Fin.lastCases ?_ (fun i ↦ ?_) x
      · simp [mem_suffixIndexSet, lst]
      · rw [mem_suffixIndexSet, mem_insert, mem_liftFinset]
        refine ⟨fun hi ↦ Or.inr ⟨i, ?_, rfl⟩, ?_⟩
        · rw [mem_suffixIndexSet]
          rw [Fin.val_castSucc] at hi
          omega
        · rintro (habs | ⟨j, hj, hij⟩)
          · exact absurd habs (Fin.castSucc_ne_last i)
          · rw [mem_suffixIndexSet] at hj
            have hval := congrArg Fin.val hij
            simp only [Fin.val_castSucc] at hval
            rw [Fin.val_castSucc]
            omega
    rw [hsplit_suf, powerset_insert]
    have hdisj : Disjoint sufL.powerset (sufL.powerset.image (insert lst)) := by
      rw [disjoint_left]
      intro A hA1 hA2
      rw [mem_powerset] at hA1
      rw [mem_image] at hA2
      rcases hA2 with ⟨B, _, rfl⟩
      exact last_notMem_liftFinset _ (hA1 (mem_insert_self _ _))
    conv_rhs => rw [sum_union hdisj]
    have hlift_inj :
        Function.Injective (liftFinset : Finset (Fin (m + t)) → Finset (Fin (m + t + 1))) :=
      fun A B h ↦ by rw [← eraseLast_liftFinset A, h, eraseLast_liftFinset B]
    have hlhs1 :
        (∑ T ∈ (suffixIndexSet (m + t) t).powerset,
          boolSliceFourierCoeff f (liftFinset (pfx0 ∪ T)) ^ 2) =
        ∑ T ∈ sufL.powerset, boolSliceFourierCoeff f (pfx ∪ T) ^ 2 := by
      refine sum_bij (fun T _ ↦ (liftFinset T : Finset (Fin (m + (t + 1)))))
        ?_ (fun _ _ _ _ h ↦ hlift_inj h) ?_ ?_
      · intro T hT
        rw [mem_powerset] at hT ⊢
        intro x hx; rw [mem_liftFinset] at hx ⊢
        rcases hx with ⟨y, hy, rfl⟩; exact ⟨y, hT hy, rfl⟩
      · intro U hU
        rw [mem_powerset] at hU
        refine ⟨eraseLast (U : Finset (Fin (m + t + 1))), mem_powerset.mpr ?_,
          (eq_liftFinset_eraseLast_of_last_notMem ?_).symm⟩
        · intro y hy; rw [mem_eraseLast] at hy
          have hyU := hU hy; rw [mem_liftFinset] at hyU
          rcases hyU with ⟨z, hz, hzy⟩
          exact (Fin.castSucc_inj.mp hzy) ▸ hz
        · intro hlast
          exact last_notMem_liftFinset _ (hU hlast)
      · intro T _; rw [← hpfx]
        congr 2; ext x
        simp only [mem_liftFinset, mem_union]
        refine ⟨by rintro ⟨y, hy | hy, rfl⟩; exacts [Or.inl ⟨y, hy, rfl⟩, Or.inr ⟨y, hy, rfl⟩], ?_⟩
        rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
        exacts [⟨y, Or.inl hy, rfl⟩, ⟨y, Or.inr hy, rfl⟩]
    have hlhs2 :
        (∑ T ∈ (suffixIndexSet (m + t) t).powerset,
          boolSliceFourierCoeff f (insert (Fin.last (m + t)) (liftFinset (pfx0 ∪ T))) ^ 2) =
        ∑ T ∈ sufL.powerset.image (insert lst), boolSliceFourierCoeff f (pfx ∪ T) ^ 2 := by
      refine sum_bij (fun T _ ↦ insert lst (liftFinset T)) ?_ ?_ ?_ ?_
      · intro T hT
        rw [mem_image]
        refine ⟨liftFinset T, mem_powerset.mpr ?_, rfl⟩
        rw [mem_powerset] at hT
        intro x hx; rw [mem_liftFinset] at hx ⊢
        rcases hx with ⟨y, hy, rfl⟩; exact ⟨y, hT hy, rfl⟩
      · intro T₁ _ T₂ _ heq
        have h1 := congrArg eraseLast heq
        simpa [lst] using h1
      · intro U hU
        rw [mem_image] at hU
        rcases hU with ⟨V, hV, rfl⟩
        rw [mem_powerset] at hV
        refine ⟨eraseLast V, mem_powerset.mpr ?_, ?_⟩
        · intro y hy; rw [mem_eraseLast] at hy
          have hyV := hV hy; rw [mem_liftFinset] at hyV
          rcases hyV with ⟨z, hz, hzy⟩
          exact (Fin.castSucc_inj.mp hzy) ▸ hz
        · congr 1
          exact (eq_liftFinset_eraseLast_of_last_notMem fun h ↦
            last_notMem_liftFinset _ (hV h)).symm
      · intro T _; rw [← hpfx]
        congr 2; ext x
        simp only [mem_insert, mem_liftFinset, mem_union, lst]
        constructor
        · rintro (rfl | ⟨y, hy | hy, rfl⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl ⟨y, hy, rfl⟩
          · exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
        · rintro (⟨y, hy, rfl⟩ | (rfl | ⟨y, hy, rfl⟩))
          · exact Or.inr ⟨y, Or.inl hy, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨y, Or.inr hy, rfl⟩
    rw [hlhs1, hlhs2]

/-- **Multi-coordinate Pythagorean restriction identity**:
for every `n k t : ℕ` (`ht : t ≤ n`), `f : BoolSlice n k → ℝ`, and `S : Finset (Fin (n - t))`,
$\sum_{z \in \{0, 1\}^t} \widehat{f_z}(S)^2 =
\sum_{T \subseteq [n] \setminus [n - t]} \widehat{f}(S \cup T)^2$. -/
theorem sum_boolSliceFourierCoeff_restrict_sq {n k t : ℕ} (ht : t ≤ n)
    (f : BoolSlice n k → ℝ) (S : Finset (Fin (n - t))) :
    ∑ z : Fin t → Bool, boolSliceFourierCoeff (boolSliceRestrict ht f z) S ^ 2 =
      ∑ T ∈ (suffixIndexSet n t).powerset,
        boolSliceFourierCoeff f (prefixFinset n t S ∪ T) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + t := ⟨n - t, (Nat.sub_add_cancel ht).symm⟩
  let S₀ : Finset (Fin m) := S.map (Fin.castOrderIso (by omega : m + t - t = m)).toEmbedding
  have hS : S₀.map (Fin.castOrderIso (by omega : m = m + t - t)).toEmbedding = S := by
    ext x; simp [S₀]
  have h := sum_boolSliceRestrict_aux t m k f S₀
  rwa [hS] at h

/-- **Fixed-prefix form (`i ≤ n`) of the multi-coordinate Pythagorean restriction identity**:
expresses the sum of squared Fourier coefficients over suffixes `T ⊆ [n] \ [i]` of a prefix
subset `U : Finset (Fin i)` as the sum of squared Fourier coefficients of restrictions over
`z : Fin (n - i) → Bool`. -/
theorem sum_boolSliceFourierCoeff_restrict_sq_of_le {n k i : ℕ} (hi : i ≤ n)
    (f : BoolSlice n k → ℝ) (U : Finset (Fin i)) :
    ∑ z : Fin (n - i) → Bool,
        boolSliceFourierCoeff (boolSliceRestrict (Nat.sub_le n i) f z)
          (U.map (Fin.castOrderIso (by omega : i = n - (n - i))).toEmbedding) ^ 2 =
      ∑ T ∈ (univ.filter fun a : Fin n ↦ i ≤ a.val).powerset,
        boolSliceFourierCoeff f (U.map (Fin.castLEEmb hi) ∪ T) ^ 2 := by
  have h := sum_boolSliceFourierCoeff_restrict_sq (Nat.sub_le n i) f
    (U.map (Fin.castOrderIso (by omega : i = n - (n - i))).toEmbedding)
  rw [h]
  have hsuf : suffixIndexSet n (n - i) = univ.filter fun a : Fin n ↦ i ≤ a.val := by
    ext a; simp [suffixIndexSet, show n - (n - i) = i by omega]
  have hpfx : prefixFinset n (n - i)
      (U.map (Fin.castOrderIso (by omega : i = n - (n - i))).toEmbedding) =
      U.map (Fin.castLEEmb hi) := by
    ext a
    simp only [mem_prefixFinset, mem_map, castOrderIso_toEmbedding_apply, Fin.coe_castLEEmb]
    constructor
    · rintro ⟨j, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, by ext; rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Fin.cast (by omega) u, ⟨u, hu, rfl⟩, by ext; rfl⟩
  rw [hsuf, hpfx]

end Papers.arxiv_2111_03213
