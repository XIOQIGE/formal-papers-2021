module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, Kenneth Edwards,
   "Connections between two classes of generalized Fibonacci numbers squared and permanents of
   (0,1) Toeplitz matrices", arXiv:2107.02589, https://arxiv.org/abs/2107.02589, DOI:
   https://doi.org/10.1080/03081087.2022.2107979. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Order.Partition.Finpartition

/-!
# Strongly Restricted Permutations, (0,1) Toeplitz Permanents, and Fence Tilings

This module formalizes strongly restricted permutations, their realization as permanents of
`(0, 1)` Toeplitz matrices, their bijection with `(1/2, g)`-fence tilings of an `n`-board, and
the general `-1` linear recurrence theorem used in Michael A. Allen and Kenneth Edwards,
*Connections between two classes of generalized Fibonacci numbers squared and permanents of (0,1)
Toeplitz matrices* (`arXiv:2107.02589`, `GenFibSqr_04.tex`).

## Main declarations

* `IsRestrictedBy`, `restrictedPerms`, `restrictedPermCount`: strongly restricted permutations of
  `Fin n` with displacements `(σ i : ℤ) - (i : ℤ) ∈ W`, their finite set, and their
  integer-indexed count `P_m^W` (extended by `0` for `m < 0`).
* `toeplitzIndicator`, `isToeplitz_toeplitzIndicator`, `toeplitzIndicator_transpose`,
  `nonzeroDiagSet_toeplitzIndicator_subset`, `permanent_toeplitzIndicator_eq_restrictedPermCount`:
  `(0, 1)` Toeplitz indicator matrix for `W` and `(toeplitzIndicator R W n).permanent = P_n^W`
  over any commutative semiring `R`.
* `restrictedPermCount_neg_eq`: negation symmetry `P_m^{W^{(-1)}} = P_m^W`.
* `restrictedPermCount_recurrence_neg_one`, `restrictedPermCount_recurrence_neg_one_of_strictMono`:
  linear recurrence for `P_n^W` when `-1` is the sole negative element of
  `W = {-1} ∪ {d_0, ..., d_{r-1}}`.
* `fenceCells`, `IsWFenceTiling`, `wFenceTilings`, `wFenceTilingsEquivRestrictedPerms`,
  `card_wFenceTilings_eq_restrictedPermCount`: `(1/2, g)`-fence tilings of the `2 * n` half-cell
  board and explicit equivalence with `W`-restricted permutations.

## Source correspondence

From `GenFibSqr_04.tex` (`arXiv:2107.02589`):
* Section 1 (strongly restricted permutations): `IsRestrictedBy`, `restrictedPerms`,
  `restrictedPermCount`.
* Section 1 (`(0, 1)` Toeplitz permanent representation): `toeplitzIndicator`,
  `isToeplitz_toeplitzIndicator`, `permanent_toeplitzIndicator_eq_restrictedPermCount`.
* Section 1 (negation symmetry `P_n^{W^{(-1)}} = P_n^W`): `restrictedPermCount_neg_eq`.
* `\label{T:-1}`: `restrictedPermCount_recurrence_neg_one` (generalizing to arbitrary `r : ℕ` and
  injective `d : Fin r → ℕ` without requiring `d_r > 0`),
  `restrictedPermCount_recurrence_neg_one_of_strictMono` (recovering the sorted case).
* Section 1 (fence-tiling bijection): `fenceCells`, `IsWFenceTiling`, `wFenceTilings`,
  `wFenceTilingsEquivRestrictedPerms`, `card_wFenceTilings_eq_restrictedPermCount`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_02589

open Finset
open Equiv
open scoped Matrix

/-! ### Strongly restricted permutations -/

/-- A permutation `σ` of `Fin n` is strongly restricted by `W : Set ℤ` if every displacement
`(σ i : ℤ) - (i : ℤ)` lies in `W`. -/
@[expose] def IsRestrictedBy (W : Set ℤ) {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  ∀ i : Fin n, (σ i : ℤ) - (i : ℤ) ∈ W

theorem isRestrictedBy_def (W : Set ℤ) {n : ℕ} (σ : Perm (Fin n)) :
    IsRestrictedBy W σ = ∀ i : Fin n, (σ i : ℤ) - (i : ℤ) ∈ W := rfl

@[simp, grind =]
theorem isRestrictedBy_iff {W : Set ℤ} {n : ℕ} {σ : Perm (Fin n)} :
    IsRestrictedBy W σ ↔ ∀ i : Fin n, (σ i : ℤ) - (i : ℤ) ∈ W := Iff.rfl

/-- Enlarging the permitted displacement set `W` preserves `IsRestrictedBy`. -/
theorem IsRestrictedBy.mono {W₁ W₂ : Set ℤ} (hW : W₁ ⊆ W₂) {n : ℕ} {σ : Perm (Fin n)}
    (hσ : IsRestrictedBy W₁ σ) : IsRestrictedBy W₂ σ := fun i ↦ hW (hσ i)

theorem isRestrictedBy_zero (W : Set ℤ) (σ : Perm (Fin 0)) : IsRestrictedBy W σ :=
  fun i ↦ Fin.elim0 i

theorem isRestrictedBy_one_iff {W : Set ℤ} {σ : Perm (Fin 1)} :
    IsRestrictedBy W σ ↔ (0 : ℤ) ∈ W := by
  simp only [isRestrictedBy_iff, Fin.forall_fin_one, Fin.val_eq_zero, sub_self]

/-- Inversion negates the permitted displacement set of a strongly restricted permutation. -/
theorem isRestrictedBy_inv_iff {W : Set ℤ} {n : ℕ} {σ : Perm (Fin n)} :
    IsRestrictedBy W σ⁻¹ ↔ IsRestrictedBy {x : ℤ | -x ∈ W} σ := by
  simp only [isRestrictedBy_iff, Set.mem_ofPred_eq]
  refine ⟨fun h i ↦ ?_, fun h j ↦ ?_⟩
  · have hi := h (σ i); rw [show σ⁻¹ (σ i) = i from σ.symm_apply_apply i] at hi
    rwa [show -((σ i : ℤ) - (i : ℤ)) = (i : ℤ) - (σ i : ℤ) by ring]
  · have hj := h (σ⁻¹ j); rw [show σ (σ⁻¹ j) = j from σ.apply_symm_apply j] at hj
    rwa [show (σ⁻¹ j : ℤ) - (j : ℤ) = -((j : ℤ) - (σ⁻¹ j : ℤ)) by ring]

/-- The finite set of all permutations of `Fin n` strongly restricted by `W : Set ℤ`. -/
@[expose] noncomputable def restrictedPerms (W : Set ℤ) (n : ℕ) : Finset (Perm (Fin n)) := by
  classical exact Finset.univ.filter fun σ ↦ IsRestrictedBy W σ

theorem restrictedPerms_def (W : Set ℤ) (n : ℕ)
    [DecidablePred fun σ : Perm (Fin n) ↦ IsRestrictedBy W σ] :
    restrictedPerms W n = Finset.univ.filter fun σ : Perm (Fin n) ↦ IsRestrictedBy W σ := by
  classical ext σ; simp [restrictedPerms]

@[simp, grind =]
theorem mem_restrictedPerms {W : Set ℤ} {n : ℕ} {σ : Perm (Fin n)} :
    σ ∈ restrictedPerms W n ↔ IsRestrictedBy W σ := by classical simp [restrictedPerms]

@[simp]
theorem restrictedPerms_zero (W : Set ℤ) : restrictedPerms W 0 = {1} := by
  ext σ; simp [Subsingleton.elim σ 1]

/-- Monotonicity of `restrictedPerms` under inclusion of displacement sets. -/
theorem restrictedPerms_mono {W₁ W₂ : Set ℤ} (hW : W₁ ⊆ W₂) (n : ℕ) :
    restrictedPerms W₁ n ⊆ restrictedPerms W₂ n := fun _ hσ ↦
  mem_restrictedPerms.mpr (IsRestrictedBy.mono hW (mem_restrictedPerms.mp hσ))

/-- The number `P_m^W` of strongly restricted permutations of `Fin m` with displacements in `W`,
extended to `m : ℤ` by `0` when `m < 0`. -/
@[expose] noncomputable def restrictedPermCount (W : Set ℤ) (m : ℤ) : ℕ :=
  match m with | Int.ofNat n => #(restrictedPerms W n) | Int.negSucc _ => 0

theorem restrictedPermCount_def (W : Set ℤ) (m : ℤ) :
    restrictedPermCount W m =
      match m with | Int.ofNat n => #(restrictedPerms W n) | Int.negSucc _ => 0 := rfl

@[simp, grind =]
theorem restrictedPermCount_ofNat (W : Set ℤ) (n : ℕ) :
    restrictedPermCount W (n : ℤ) = #(restrictedPerms W n) := rfl

@[simp]
theorem restrictedPermCount_of_neg (W : Set ℤ) {m : ℤ} (hm : m < 0) :
    restrictedPermCount W m = 0 := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast] at hm; omega
  | negSucc _ => rfl

@[simp, grind =]
theorem restrictedPermCount_zero (W : Set ℤ) : restrictedPermCount W 0 = 1 := by
  rw [← Nat.cast_zero, restrictedPermCount_ofNat, restrictedPerms_zero, Finset.card_singleton]

/-- Monotonicity of `restrictedPermCount` under inclusion of displacement sets. -/
theorem restrictedPermCount_mono {W₁ W₂ : Set ℤ} (hW : W₁ ⊆ W₂) (m : ℤ) :
    restrictedPermCount W₁ m ≤ restrictedPermCount W₂ m := by
  cases m with
  | ofNat n => exact Finset.card_le_card (restrictedPerms_mono hW n)
  | negSucc _ => exact le_rfl

/-- Negation symmetry `P_m^{W^{(-1)}} = P_m^W` for `W^{(-1)} = {x : ℤ | -x ∈ W}` and all
`m : ℤ`. -/
theorem restrictedPermCount_neg_eq (W : Set ℤ) (m : ℤ) :
    restrictedPermCount {x : ℤ | -x ∈ W} m = restrictedPermCount W m := by
  cases m with
  | negSucc n => simp only [restrictedPermCount_of_neg _ (Int.negSucc_lt_zero n)]
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, restrictedPermCount_ofNat]
    refine Finset.card_bij (fun σ _ ↦ σ⁻¹) ?_ (fun _ _ _ _ h ↦ inv_injective h) ?_
    · intro σ hσ; rw [mem_restrictedPerms] at hσ ⊢; rwa [isRestrictedBy_inv_iff]
    · intro τ hτ
      refine ⟨τ⁻¹, ?_, inv_inv τ⟩
      rw [mem_restrictedPerms] at hτ ⊢
      have hτ' : IsRestrictedBy W (τ⁻¹)⁻¹ := by simpa using hτ
      exact isRestrictedBy_inv_iff.mp hτ'

/-! ### `(0, 1)` Toeplitz indicator matrix and permanent equality -/

/-- The `n × n` `(0, 1)` Toeplitz matrix over `R` whose `(i, j)`-entry is `1` when
`(j : ℤ) - (i : ℤ) ∈ W` and `0` otherwise. -/
@[expose] noncomputable def toeplitzIndicator (R : Type*) [Zero R] [One R] (W : Set ℤ) (n : ℕ) :
    Matrix (Fin n) (Fin n) R := by
  classical exact Matrix.toeplitz n fun d ↦ if d ∈ W then 1 else 0

theorem toeplitzIndicator_def (R : Type*) [Zero R] [One R] (W : Set ℤ) (n : ℕ)
    [DecidablePred (· ∈ W)] :
    toeplitzIndicator R W n = Matrix.toeplitz n fun d ↦ if d ∈ W then 1 else 0 := by
  classical ext i j; simp [toeplitzIndicator]

@[simp, grind =]
theorem toeplitzIndicator_apply (R : Type*) [Zero R] [One R] (W : Set ℤ) (n : ℕ)
    (i j : Fin n) [Decidable ((j : ℤ) - (i : ℤ) ∈ W)] :
    toeplitzIndicator R W n i j = if (j : ℤ) - (i : ℤ) ∈ W then 1 else 0 := by
  classical simp [toeplitzIndicator]

theorem toeplitzIndicator_apply_of_mem {R : Type*} [Zero R] [One R] {W : Set ℤ} {n : ℕ}
    {i j : Fin n} (h : (j : ℤ) - (i : ℤ) ∈ W) : toeplitzIndicator R W n i j = 1 := by
  classical simp [toeplitzIndicator, h]

theorem toeplitzIndicator_apply_of_notMem {R : Type*} [Zero R] [One R] {W : Set ℤ} {n : ℕ}
    {i j : Fin n} (h : (j : ℤ) - (i : ℤ) ∉ W) : toeplitzIndicator R W n i j = 0 := by
  classical simp [toeplitzIndicator, h]

/-- Every `(0, 1)` indicator matrix `toeplitzIndicator R W n` is Toeplitz. -/
theorem isToeplitz_toeplitzIndicator (R : Type*) [Zero R] [One R] (W : Set ℤ) (n : ℕ) :
    (toeplitzIndicator R W n).IsToeplitz := by classical exact Matrix.isToeplitz_toeplitz n _

/-- Transposing `toeplitzIndicator R W n` negates the displacement set `W`. -/
@[simp]
theorem toeplitzIndicator_transpose (R : Type*) [Zero R] [One R] (W : Set ℤ) (n : ℕ) :
    (toeplitzIndicator R W n)ᵀ = toeplitzIndicator R {x : ℤ | -x ∈ W} n := by
  classical
  ext i j
  simp only [Matrix.transpose_apply]
  by_cases h : (i : ℤ) - (j : ℤ) ∈ W
  · have h' : (j : ℤ) - (i : ℤ) ∈ {x : ℤ | -x ∈ W} := by
      simpa [show -((j : ℤ) - (i : ℤ)) = (i : ℤ) - (j : ℤ) by ring] using h
    rw [toeplitzIndicator_apply_of_mem h, toeplitzIndicator_apply_of_mem h']
  · have h' : (j : ℤ) - (i : ℤ) ∉ {x : ℤ | -x ∈ W} := by
      simpa [show -((j : ℤ) - (i : ℤ)) = (i : ℤ) - (j : ℤ) by ring] using h
    rw [toeplitzIndicator_apply_of_notMem h, toeplitzIndicator_apply_of_notMem h']

/-- Every nonzero diagonal index of `toeplitzIndicator R W n` belongs to `W`. -/
theorem nonzeroDiagSet_toeplitzIndicator_subset (R : Type*) [Zero R] [One R] (W : Set ℤ)
    (n : ℕ) : ((toeplitzIndicator R W n).nonzeroDiagSet : Set ℤ) ⊆ W := by
  intro k hk
  rcases Matrix.mem_nonzeroDiagSet_iff.mp (Finset.mem_coe.mp hk) with ⟨i, j, rfl, hne⟩
  by_contra hnot; exact hne (toeplitzIndicator_apply_of_notMem hnot)

/-- Over any commutative semiring `R`, the permanent of the `(0, 1)` Toeplitz matrix
`toeplitzIndicator R W n` equals `(restrictedPermCount W n : R)`. -/
theorem permanent_toeplitzIndicator_eq_restrictedPermCount {R : Type*} [CommSemiring R]
    (W : Set ℤ) (n : ℕ) :
    (toeplitzIndicator R W n).permanent = (restrictedPermCount W n : R) := by
  classical
  rw [Matrix.permanent, restrictedPermCount_ofNat]
  trans ∑ σ : Perm (Fin n), ∏ i : Fin n, toeplitzIndicator R W n i (σ i)
  · refine Fintype.sum_bijective Inv.inv inv_involutive.bijective _ _ fun σ ↦ ?_
    exact Fintype.prod_equiv σ _ _ fun i ↦ by simp
  have hprod : ∀ σ : Perm (Fin n),
      (∏ i : Fin n, toeplitzIndicator R W n i (σ i)) =
        if IsRestrictedBy W σ then (1 : R) else 0 := fun σ ↦ by
    by_cases hσ : IsRestrictedBy W σ
    · simp only [hσ, ↓reduceIte]
      exact Finset.prod_eq_one fun i _ ↦ toeplitzIndicator_apply_of_mem (hσ i)
    · simp only [hσ, ↓reduceIte]
      rw [isRestrictedBy_iff] at hσ; push Not at hσ
      rcases hσ with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (toeplitzIndicator_apply_of_notMem hi)
  have hcard :
      (∑ σ : Perm (Fin n), if IsRestrictedBy W σ then (1 : R) else 0) =
        ((restrictedPerms W n).card : R) := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun σ : Perm (Fin n) ↦ IsRestrictedBy W σ) =
        restrictedPerms W n := by ext σ; simp
    rw [hfilt]; simp
  simp_rw [hprod]; exact hcard

/-! ### Linear recurrences when `-1` is the sole negative displacement -/

private noncomputable def insertNegOnePerm {m k : ℕ} (hk : k ≤ m) (τ : Perm (Fin (m - k))) :
    Perm (Fin (m + 1)) where
  toFun i :=
    if h0 : (i : ℕ) = 0 then ⟨k, by omega⟩
    else if hle : (i : ℕ) ≤ k then ⟨(i : ℕ) - 1, by omega⟩
    else ⟨k + 1 + (τ ⟨(i : ℕ) - (k + 1), by omega⟩ : ℕ), by
      have hlt := (τ ⟨(i : ℕ) - (k + 1), by omega⟩).isLt; omega⟩
  invFun y :=
    if hlt : (y : ℕ) < k then ⟨(y : ℕ) + 1, by omega⟩
    else if heq : (y : ℕ) = k then 0
    else ⟨k + 1 + (τ.symm ⟨(y : ℕ) - (k + 1), by omega⟩ : ℕ), by
      have hlt := (τ.symm ⟨(y : ℕ) - (k + 1), by omega⟩).isLt; omega⟩
  left_inv i := by
    ext; dsimp only
    by_cases h0 : (i : ℕ) = 0
    · simp [h0]
    · by_cases hle : (i : ℕ) ≤ k
      · have hlt' : (i : ℕ) - 1 < k := by omega
        simp [h0, hle, hlt']; omega
      · have hlt := (τ ⟨(i : ℕ) - (k + 1), by omega⟩).isLt
        have h1 : ¬ k + 1 + (τ ⟨(i : ℕ) - (k + 1), by omega⟩ : ℕ) < k := by omega
        have h2 : k + 1 + (τ ⟨(i : ℕ) - (k + 1), by omega⟩ : ℕ) ≠ k := by omega
        simp only [h0, ↓reduceDIte, hle, h1, h2]
        rw [show (⟨k + 1 + (τ ⟨(i : ℕ) - (k + 1), by omega⟩ : ℕ) - (k + 1), by omega⟩ :
            Fin (m - k)) = τ ⟨(i : ℕ) - (k + 1), by omega⟩ from Fin.ext (by simp),
          τ.symm_apply_apply]
        simp; omega
  right_inv y := by
    ext; dsimp only
    by_cases hlt : (y : ℕ) < k
    · have h2 : (y : ℕ) + 1 ≤ k := by omega
      simp [hlt, h2]
    · by_cases heq : (y : ℕ) = k
      · simp [heq]
      · have hlt' := (τ.symm ⟨(y : ℕ) - (k + 1), by omega⟩).isLt
        have h1 : k + 1 + (τ.symm ⟨(y : ℕ) - (k + 1), by omega⟩ : ℕ) ≠ 0 := by omega
        have h2 : ¬ k + 1 + (τ.symm ⟨(y : ℕ) - (k + 1), by omega⟩ : ℕ) ≤ k := by omega
        simp only [hlt, ↓reduceDIte, heq, h1, h2]
        rw [show (⟨k + 1 + (τ.symm ⟨(y : ℕ) - (k + 1), by omega⟩ : ℕ) - (k + 1), by omega⟩ :
            Fin (m - k)) = τ.symm ⟨(y : ℕ) - (k + 1), by omega⟩ from Fin.ext (by simp),
          τ.apply_symm_apply]
        simp; omega

private lemma insertNegOnePerm_isRestrictedBy {m k : ℕ} (hk : k ≤ m) (τ : Perm (Fin (m - k)))
    {W : Set ℤ} (hneg : (-1 : ℤ) ∈ W) (hkW : (k : ℤ) ∈ W) (hτ : IsRestrictedBy W τ) :
    IsRestrictedBy W (insertNegOnePerm hk τ) := by
  intro i; dsimp only [insertNegOnePerm, Equiv.coe_fn_mk]
  by_cases h0 : (i : ℕ) = 0
  · simp [h0, hkW]
  · by_cases hle : (i : ℕ) ≤ k
    · simp only [h0, ↓reduceDIte, hle, Fin.val_mk]
      rwa [show (((i : ℕ) - 1 : ℕ) : ℤ) - (i : ℤ) = -1 by omega]
    · simp only [h0, ↓reduceDIte, hle, Fin.val_mk]
      have hu := hτ ⟨(i : ℕ) - (k + 1), by omega⟩
      rwa [show ((k + 1 + (τ ⟨(i : ℕ) - (k + 1), by omega⟩ : ℕ) : ℕ) : ℤ) - (i : ℤ) =
          (τ ⟨(i : ℕ) - (k + 1), by omega⟩ : ℤ) - (⟨(i : ℕ) - (k + 1), by omega⟩ : Fin (m - k)) by
        simp; omega]

private lemma insertNegOnePerm_prefix {m : ℕ} {W : Set ℤ}
    (hW_neg : ∀ x ∈ W, x < 0 → x = -1) {σ : Perm (Fin (m + 1))} (hσ : IsRestrictedBy W σ)
    {k : ℕ} (hk0 : (σ 0 : ℕ) = k) :
    ∀ t : ℕ, (ht : t < k) → (σ ⟨t + 1, by have := (σ 0).isLt; omega⟩ : ℕ) = t := by
  have hk_lt : k < m + 1 := hk0 ▸ (σ 0).isLt
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    set i : Fin (m + 1) := σ.symm ⟨t, by omega⟩
    have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ by
      have hv := congrArg Fin.val (congrArg σ (Fin.ext h0 : i = 0))
      simp only [i, apply_symm_apply, Fin.val_mk] at hv; omega
    have hiprev : ∀ s < t, (i : ℕ) ≠ s + 1 := fun s hs hsi ↦ by
      have hv := congrArg Fin.val (congrArg σ (Fin.ext hsi : i = ⟨s + 1, by omega⟩))
      simp only [i, apply_symm_apply, Fin.val_mk] at hv
      have := ih s hs (lt_trans hs ht); omega
    have hit : t + 1 ≤ (i : ℕ) := by
      by_contra hlt
      rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | _
      · exact hi0 h0
      · exact hiprev ((i : ℕ) - 1) (by omega) (by omega)
    have hσi : (σ i : ℕ) = t := by simp [i]
    have hσiZ : (σ i : ℤ) = (t : ℤ) := by exact_mod_cast hσi
    have hneg1 := hW_neg _ (hσ i) (by omega)
    have heq' : (⟨t + 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by simp; omega)
    rw [heq', hσi]

private lemma insertNegOnePerm_surjective {m : ℕ} {W : Set ℤ}
    (hW_neg : ∀ x ∈ W, x < 0 → x = -1) {σ : Perm (Fin (m + 1))} (hσ : IsRestrictedBy W σ) :
    ∃ (k : ℕ) (hk : k ≤ m) (τ : Perm (Fin (m - k))),
      (σ 0 : ℕ) = k ∧ IsRestrictedBy W τ ∧ insertNegOnePerm hk τ = σ := by
  set k : ℕ := (σ 0 : ℕ)
  have hk : k ≤ m := Nat.lt_succ_iff.mp (σ 0).isLt
  have hpref := insertNegOnePerm_prefix hW_neg hσ rfl
  have htail_ge : ∀ i : Fin (m + 1), k + 1 ≤ (i : ℕ) → k + 1 ≤ (σ i : ℕ) := fun i hi ↦ by
    by_contra hlt
    rcases Nat.lt_trichotomy (σ i : ℕ) k with hlt' | heq' | hgt'
    · have h1 := hpref (σ i : ℕ) hlt'
      have hv := congrArg Fin.val (σ.injective (Fin.ext (by simp [h1]) :
        σ i = σ ⟨(σ i : ℕ) + 1, by omega⟩))
      simp at hv; omega
    · have hv := congrArg Fin.val (σ.injective (Fin.ext (by simpa [k] using heq') : σ i = σ 0))
      simp only [Fin.val_zero] at hv; omega
    · omega
  have hsymm_ge : ∀ y : Fin (m + 1), k + 1 ≤ (y : ℕ) → k + 1 ≤ (σ.symm y : ℕ) := fun y hy ↦ by
    by_contra hlt
    rcases Nat.eq_zero_or_pos (σ.symm y : ℕ) with h0 | _
    · have hv := congrArg Fin.val (congrArg σ (Fin.ext h0 : σ.symm y = 0))
      simp only [apply_symm_apply] at hv; omega
    · have h1 := hpref ((σ.symm y : ℕ) - 1) (by omega)
      have hv := congrArg Fin.val (congrArg σ
        (Fin.ext (by simp; omega) : ⟨(σ.symm y : ℕ) - 1 + 1, by omega⟩ = σ.symm y))
      simp only [apply_symm_apply] at hv; omega
  let τ : Perm (Fin (m - k)) :=
    { toFun := fun u ↦ ⟨(σ ⟨k + 1 + u, by omega⟩ : ℕ) - (k + 1), by
        have hlt := (σ ⟨k + 1 + u, by omega⟩).isLt
        have h1 := htail_ge ⟨k + 1 + u, by omega⟩ (by simp); omega⟩
      invFun := fun v ↦ ⟨(σ.symm ⟨k + 1 + v, by omega⟩ : ℕ) - (k + 1), by
        have hlt := (σ.symm ⟨k + 1 + v, by omega⟩).isLt
        have h1 := hsymm_ge ⟨k + 1 + v, by omega⟩ (by simp); omega⟩
      left_inv := fun u ↦ by
        ext; have h1 := htail_ge ⟨k + 1 + u, by omega⟩ (by simp)
        have heq : (⟨k + 1 + ((σ ⟨k + 1 + u, by omega⟩ : ℕ) - (k + 1)), by
            have hlt := (σ ⟨k + 1 + u, by omega⟩).isLt; omega⟩ : Fin (m + 1)) =
            σ ⟨k + 1 + u, by omega⟩ := Fin.ext (by simp; omega)
        simp [heq]
      right_inv := fun v ↦ by
        ext; have h1 := hsymm_ge ⟨k + 1 + v, by omega⟩ (by simp)
        have heq : (⟨k + 1 + ((σ.symm ⟨k + 1 + v, by omega⟩ : ℕ) - (k + 1)), by
            have hlt := (σ.symm ⟨k + 1 + v, by omega⟩).isLt; omega⟩ : Fin (m + 1)) =
            σ.symm ⟨k + 1 + v, by omega⟩ := Fin.ext (by simp; omega)
        simp [heq] }
  refine ⟨k, hk, τ, rfl, fun u ↦ ?_, ?_⟩
  · have hmem := hσ ⟨k + 1 + u, by omega⟩
    have h1 := htail_ge ⟨k + 1 + u, by omega⟩ (by simp)
    rwa [show (τ u : ℤ) - (u : ℤ) =
        (σ ⟨k + 1 + u, by omega⟩ : ℤ) - (⟨k + 1 + u, by omega⟩ : Fin (m + 1)) by
      simp [τ]; omega]
  · ext i; dsimp only [insertNegOnePerm, Equiv.coe_fn_mk, τ]
    by_cases h0 : (i : ℕ) = 0
    · rw [show i = 0 from Fin.ext h0]; simp [k]
    · by_cases hle : (i : ℕ) ≤ k
      · simp only [h0, ↓reduceDIte, hle, Fin.val_mk]
        have h1 := hpref ((i : ℕ) - 1) (by omega)
        have hi' : (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by simp; omega)
        rw [← hi']; exact h1.symm
      · simp only [h0, ↓reduceDIte, hle, Fin.val_mk]
        have h1 := htail_ge i (by omega)
        have hi' : (⟨k + 1 + ((i : ℕ) - (k + 1)), by omega⟩ : Fin (m + 1)) = i :=
          Fin.ext (by simp; omega)
        simp only [hi']; omega

/-- Linear recurrence for `restrictedPermCount W n` when `-1` is the sole negative
element of `W = insert (-1) (Set.range (d · : Fin r → ℤ))` with `d : Fin r → ℕ` injective. -/
theorem restrictedPermCount_recurrence_neg_one {r : ℕ} {d : Fin r → ℕ}
    (hd : Function.Injective d) {W : Set ℤ}
    (hW : W = insert (-1 : ℤ) (Set.range fun j : Fin r ↦ (d j : ℤ))) (n : ℕ) :
    restrictedPermCount W n =
      (∑ j : Fin r, restrictedPermCount W ((n : ℤ) - d j - 1)) + if n = 0 then 1 else 0 := by
  subst hW
  cases n with
  | zero =>
    have hsum : (∑ j : Fin r,
        restrictedPermCount (insert (-1 : ℤ) (Set.range fun j : Fin r ↦ (d j : ℤ)))
          ((0 : ℤ) - d j - 1)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ restrictedPermCount_of_neg _ (by omega)
    simp only [Nat.cast_zero, ↓reduceIte]
    rw [hsum, zero_add, restrictedPermCount_zero]
  | succ m =>
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, add_zero]
    let W0 : Set ℤ := insert (-1 : ℤ) (Set.range fun j : Fin r ↦ (d j : ℤ))
    let S : Finset (Fin r) := Finset.univ.filter fun j ↦ d j ≤ m
    have hsum_split :
        (∑ j : Fin r, restrictedPermCount W0 ((m : ℤ) + 1 - d j - 1)) =
          ∑ j ∈ S, #(restrictedPerms W0 (m - d j)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r)) (fun j ↦ d j ≤ m)]
      have hzero :
          (∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ ¬ d j ≤ m),
            restrictedPermCount W0 ((m : ℤ) + 1 - d j - 1)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦
          restrictedPermCount_of_neg W0 (by have := (Finset.mem_filter.mp hj).2; omega)
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hle : d j ≤ m := (Finset.mem_filter.mp hj).2
      rw [show (m : ℤ) + 1 - (d j : ℤ) - 1 = ((m - d j : ℕ) : ℤ) by omega,
        restrictedPermCount_ofNat]
    change #(restrictedPerms W0 (m + 1)) =
      ∑ j : Fin r, restrictedPermCount W0 ((m : ℤ) + 1 - d j - 1)
    rw [hsum_split, ← Finset.card_sigma]
    symm
    refine Finset.card_bij
      (fun (p : Σ j : Fin r, Perm (Fin (m - d j))) hp ↦
        insertNegOnePerm (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2 p.2)
      ?_ ?_ ?_
    · rintro ⟨j, τ⟩ hp
      have hmem : j ∈ S ∧ τ ∈ restrictedPerms W0 (m - d j) := Finset.mem_sigma.mp hp
      rw [mem_restrictedPerms]
      exact insertNegOnePerm_isRestrictedBy (Finset.mem_filter.mp hmem.1).2 τ (Or.inl rfl)
        (Or.inr (Set.mem_range.mpr ⟨j, rfl⟩)) (mem_restrictedPerms.mp hmem.2)
    · rintro ⟨j₁, τ₁⟩ hp₁ ⟨j₂, τ₂⟩ hp₂ hpeq
      have hle₁ : d j₁ ≤ m := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).1).2
      have h0 : d j₁ = d j₂ := by
        have hv := congrArg (fun σ : Perm (Fin (m + 1)) ↦ (σ 0 : ℕ)) hpeq
        simpa [insertNegOnePerm] using hv
      obtain rfl : j₁ = j₂ := hd h0
      refine Sigma.ext rfl (heq_of_eq ?_)
      ext u; dsimp only
      have hu := u.isLt; dsimp only at hu
      have hv := congrArg (fun σ : Perm (Fin (m + 1)) ↦
        (σ ⟨d j₁ + 1 + u, by omega⟩ : ℕ)) hpeq
      simp only [insertNegOnePerm, Equiv.coe_fn_mk] at hv
      have hne0 : d j₁ + 1 + (u : ℕ) ≠ 0 := by omega
      have hnotle : ¬ d j₁ + 1 + (u : ℕ) ≤ d j₁ := by omega
      simp only [Fin.val_mk, hne0, ↓reduceDIte, hnotle] at hv
      have hu' : (⟨d j₁ + 1 + (u : ℕ) - (d j₁ + 1), by omega⟩ : Fin (m - d j₁)) = u :=
        Fin.ext (by simp)
      simp_rw [hu'] at hv; omega
    · intro σ hσ
      rw [mem_restrictedPerms] at hσ
      have hW_neg : ∀ x ∈ W0, x < 0 → x = -1 := by
        rintro x (rfl | ⟨j, rfl⟩) hx
        · rfl
        · dsimp only at hx; omega
      obtain ⟨k, hk, τ, hk0, hτ, rfl⟩ := insertNegOnePerm_surjective hW_neg hσ
      have h0W : (k : ℤ) ∈ W0 := by simpa [hk0] using hσ 0
      rcases h0W with hneg | ⟨j, hj⟩
      · omega
      dsimp only at hj
      have hdk : d j = k := by omega
      subst hdk
      exact ⟨⟨j, τ⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, hk⟩,
        mem_restrictedPerms.mpr hτ⟩, rfl⟩

/-- Sorted-tuple form of `restrictedPermCount_recurrence_neg_one` for `StrictMono d`. -/
theorem restrictedPermCount_recurrence_neg_one_of_strictMono {r : ℕ} {d : Fin r → ℕ}
    (hd : StrictMono d) {W : Set ℤ}
    (hW : W = insert (-1 : ℤ) (Set.range fun j : Fin r ↦ (d j : ℤ))) (n : ℕ) :
    restrictedPermCount W n =
      (∑ j : Fin r, restrictedPermCount W ((n : ℤ) - d j - 1)) + if n = 0 then 1 else 0 :=
  restrictedPermCount_recurrence_neg_one hd.injective hW n

/-! ### `(1/2, g)`-fence tilings and bijection with restricted permutations -/

/-- The two half-cell slot indices `{a, a + 2 * g + 1}` occupied by a `(1/2, g)`-fence tile
starting at slot `a`. -/
@[expose] def fenceCells (g a : ℕ) : Finset ℕ := {a, a + 2 * g + 1}

theorem fenceCells_def (g a : ℕ) : fenceCells g a = {a, a + 2 * g + 1} := rfl

@[simp, grind =]
theorem mem_fenceCells_iff {g a x : ℕ} :
    x ∈ fenceCells g a ↔ x = a ∨ x = a + 2 * g + 1 := by simp [fenceCells]

@[simp]
theorem fenceCells_nonempty (g a : ℕ) : (fenceCells g a).Nonempty := ⟨a, by simp⟩

@[simp]
theorem card_fenceCells (g a : ℕ) : (fenceCells g a).card = 2 := Finset.card_pair (by omega)

theorem fenceCells_two_mul (i g : ℕ) :
    fenceCells g (2 * i) = {2 * i, 2 * (i + g) + 1} := by
  simp only [fenceCells, show 2 * i + 2 * g + 1 = 2 * (i + g) + 1 by omega]

theorem fenceCells_two_mul_add_one {j g : ℕ} (hg : 1 ≤ g) :
    fenceCells (g - 1) (2 * j + 1) = {2 * j + 1, 2 * (j + g)} := by
  simp only [fenceCells, show 2 * j + 1 + 2 * (g - 1) + 1 = 2 * (j + g) by omega]

/-- A finite partition `T` of the `2 * n` half-cell slots `Finset.range (2 * n)` is a `W`-fence
tiling if every part is either a `(1/2, g)`-fence starting at an even slot with `(g : ℤ) ∈ W`, or
a `(1/2, g - 1)`-fence starting at an odd slot with `1 ≤ g` and `-(g : ℤ) ∈ W`. -/
@[expose] def IsWFenceTiling (W : Set ℤ) {n : ℕ} (T : Finpartition (Finset.range (2 * n))) : Prop :=
  ∀ I ∈ T.parts,
    (∃ g a : ℕ, Even a ∧ (g : ℤ) ∈ W ∧ I = fenceCells g a) ∨
      (∃ g a : ℕ, Odd a ∧ 1 ≤ g ∧ -(g : ℤ) ∈ W ∧ I = fenceCells (g - 1) a)

theorem isWFenceTiling_def (W : Set ℤ) {n : ℕ} (T : Finpartition (Finset.range (2 * n))) :
    IsWFenceTiling W T = ∀ I ∈ T.parts,
      (∃ g a : ℕ, Even a ∧ (g : ℤ) ∈ W ∧ I = fenceCells g a) ∨
        (∃ g a : ℕ, Odd a ∧ 1 ≤ g ∧ -(g : ℤ) ∈ W ∧ I = fenceCells (g - 1) a) := rfl

@[simp, grind =]
theorem isWFenceTiling_iff {W : Set ℤ} {n : ℕ} {T : Finpartition (Finset.range (2 * n))} :
    IsWFenceTiling W T ↔ ∀ I ∈ T.parts,
      (∃ g a : ℕ, Even a ∧ (g : ℤ) ∈ W ∧ I = fenceCells g a) ∨
        (∃ g a : ℕ, Odd a ∧ 1 ≤ g ∧ -(g : ℤ) ∈ W ∧ I = fenceCells (g - 1) a) := Iff.rfl

/-- Enlarging `W` preserves `IsWFenceTiling`. -/
theorem IsWFenceTiling.mono {W₁ W₂ : Set ℤ} (hW : W₁ ⊆ W₂) {n : ℕ}
    {T : Finpartition (Finset.range (2 * n))} (hT : IsWFenceTiling W₁ T) :
    IsWFenceTiling W₂ T := fun I hI ↦ by
  rcases hT I hI with ⟨g, a, ha, hg, rfl⟩ | ⟨g, a, ha, hg1, hg, rfl⟩
  · exact Or.inl ⟨g, a, ha, hW hg, rfl⟩
  · exact Or.inr ⟨g, a, ha, hg1, hW hg, rfl⟩

theorem isWFenceTiling_zero (W : Set ℤ) (T : Finpartition (Finset.range (2 * 0))) :
    IsWFenceTiling W T := fun I hI ↦ by
  rw [T.parts_eq_empty_iff.mpr (by simp)] at hI; exact (Finset.notMem_empty I hI).elim

/-- The finite set of all `W`-fence tilings of the `n`-board `Finset.range (2 * n)`. -/
@[expose] noncomputable def wFenceTilings (W : Set ℤ) (n : ℕ) :
    Finset (Finpartition (Finset.range (2 * n))) := by
  classical exact Finset.univ.filter fun T ↦ IsWFenceTiling W T

theorem wFenceTilings_def (W : Set ℤ) (n : ℕ)
    [DecidablePred fun T : Finpartition (Finset.range (2 * n)) ↦ IsWFenceTiling W T] :
    wFenceTilings W n =
      Finset.univ.filter fun T : Finpartition (Finset.range (2 * n)) ↦ IsWFenceTiling W T := by
  classical ext T; simp [wFenceTilings]

@[simp, grind =]
theorem mem_wFenceTilings {W : Set ℤ} {n : ℕ} {T : Finpartition (Finset.range (2 * n))} :
    T ∈ wFenceTilings W n ↔ IsWFenceTiling W T := by classical simp [wFenceTilings]

/-- Monotonicity of `wFenceTilings` under inclusion of displacement sets. -/
theorem wFenceTilings_mono {W₁ W₂ : Set ℤ} (hW : W₁ ⊆ W₂) (n : ℕ) :
    wFenceTilings W₁ n ⊆ wFenceTilings W₂ n := fun _ hT ↦
  mem_wFenceTilings.mpr (IsWFenceTiling.mono hW (mem_wFenceTilings.mp hT))

@[simp]
theorem wFenceTilings_zero (W : Set ℤ) : wFenceTilings W 0 = {⊥} := by
  ext T; simp only [mem_wFenceTilings, Finset.mem_singleton]
  refine ⟨fun _ ↦ Finpartition.ext ?_, fun h ↦ h ▸ isWFenceTiling_zero W _⟩
  rw [T.parts_eq_empty_iff.mpr (by simp),
    (⊥ : Finpartition (Finset.range (2 * 0))).parts_eq_empty_iff.mpr (by simp)]

private lemma mem_parts_isWFenceTiling {W : Set ℤ} {n : ℕ}
    {T : Finpartition (Finset.range (2 * n))} (hT : IsWFenceTiling W T) {I : Finset ℕ}
    (hI : I ∈ T.parts) :
    ∃ u v : Fin n, I = {2 * (u : ℕ), 2 * (v : ℕ) + 1} ∧ (v : ℤ) - (u : ℤ) ∈ W := by
  rcases hT I hI with ⟨g, a, ⟨k, hk⟩, hgW, rfl⟩ | ⟨g, a, ⟨l, hl⟩, hg1, hgW, rfl⟩
  · have ha : a = 2 * k := by omega
    have hk_mem : 2 * k ∈ Finset.range (2 * n) :=
      T.subset hI (mem_fenceCells_iff.mpr (Or.inl ha.symm))
    have hkg_mem : 2 * (k + g) + 1 ∈ Finset.range (2 * n) :=
      T.subset hI (mem_fenceCells_iff.mpr (Or.inr (by omega)))
    rw [Finset.mem_range] at hk_mem hkg_mem
    refine ⟨⟨k, by omega⟩, ⟨k + g, by omega⟩, by rw [ha, fenceCells_two_mul], ?_⟩
    simpa [show ((k + g : ℕ) : ℤ) - (k : ℤ) = (g : ℤ) by omega] using hgW
  · have ha : a = 2 * l + 1 := hl
    have hl_mem : 2 * l + 1 ∈ Finset.range (2 * n) :=
      T.subset hI (mem_fenceCells_iff.mpr (Or.inl ha.symm))
    have hlg_mem : 2 * (l + g) ∈ Finset.range (2 * n) :=
      T.subset hI (mem_fenceCells_iff.mpr (Or.inr (by omega)))
    rw [Finset.mem_range] at hl_mem hlg_mem
    refine ⟨⟨l + g, by omega⟩, ⟨l, by omega⟩,
      by rw [ha, fenceCells_two_mul_add_one hg1, Finset.pair_comm], ?_⟩
    simpa [show (l : ℤ) - ((l + g : ℕ) : ℤ) = -(g : ℤ) by omega] using hgW

private def fenceTilingOfPerm {n : ℕ} (σ : Perm (Fin n)) :
    Finpartition (Finset.range (2 * n)) :=
  Finpartition.ofExistsUnique
    (Finset.univ.image fun i : Fin n ↦ {2 * (i : ℕ), 2 * (σ i : ℕ) + 1})
    (fun I hI x hx ↦ by
      rcases Finset.mem_image.mp hI with ⟨i, _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]; rcases hx with rfl | rfl <;> omega)
    (fun x hx ↦ by
      rw [Finset.mem_range] at hx
      rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
      · let i : Fin n := ⟨k, by omega⟩
        refine ⟨{2 * (i : ℕ), 2 * (σ i : ℕ) + 1},
          ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), by simp [i]⟩, ?_⟩
        rintro I ⟨hI, hxI⟩; rcases Finset.mem_image.mp hI with ⟨i', _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxI
        rcases hxI with heq | _
        · have hi' : i' = i := Fin.ext (show (i' : ℕ) = (i : ℕ) by dsimp [i]; omega)
          rw [hi']
        · omega
      · let l : Fin n := ⟨k, by omega⟩; let i : Fin n := σ.symm l
        refine ⟨{2 * (i : ℕ), 2 * (σ i : ℕ) + 1},
          ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), by simp [i, l]⟩, ?_⟩
        rintro I ⟨hI, hxI⟩; rcases Finset.mem_image.mp hI with ⟨i', _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxI
        rcases hxI with _ | heq
        · omega
        · have hσeq : σ i' = l := Fin.ext (show (σ i' : ℕ) = (l : ℕ) by dsimp [l]; omega)
          rw [σ.injective (hσeq.trans (σ.apply_symm_apply l).symm)])
    (fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
      exact Finset.notMem_empty (2 * (i : ℕ)) (by rw [← hi]; simp))

private lemma mem_parts_fenceTilingOfPerm {n : ℕ} (σ : Perm (Fin n)) (I : Finset ℕ) :
    I ∈ (fenceTilingOfPerm σ).parts ↔ ∃ i : Fin n, I = {2 * (i : ℕ), 2 * (σ i : ℕ) + 1} := by
  simp only [fenceTilingOfPerm, Finpartition.ofExistsUnique_parts, Finset.mem_image,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

private lemma isWFenceTiling_fenceTilingOfPerm {W : Set ℤ} {n : ℕ} {σ : Perm (Fin n)}
    (hσ : IsRestrictedBy W σ) : IsWFenceTiling W (fenceTilingOfPerm σ) := by
  intro I hI; rw [mem_parts_fenceTilingOfPerm] at hI; rcases hI with ⟨i, rfl⟩
  by_cases hle : (i : ℕ) ≤ (σ i : ℕ)
  · refine Or.inl ⟨(σ i : ℕ) - (i : ℕ), 2 * (i : ℕ), ⟨(i : ℕ), by omega⟩, ?_, ?_⟩
    · rw [Int.ofNat_sub hle]; exact hσ i
    · rw [fenceCells_two_mul, show (i : ℕ) + ((σ i : ℕ) - (i : ℕ)) = (σ i : ℕ) by omega]
  · refine Or.inr ⟨(i : ℕ) - (σ i : ℕ), 2 * (σ i : ℕ) + 1, ⟨(σ i : ℕ), rfl⟩, by omega, ?_, ?_⟩
    · rw [Int.ofNat_sub (by omega), neg_sub]; exact hσ i
    · rw [fenceCells_two_mul_add_one (by omega),
        show (σ i : ℕ) + ((i : ℕ) - (σ i : ℕ)) = (i : ℕ) by omega, Finset.pair_comm]

private lemma exists_odd_in_even_part {W : Set ℤ} {n : ℕ}
    {T : Finpartition (Finset.range (2 * n))} (hT : IsWFenceTiling W T) (i : Fin n) :
    ∃ v : Fin n, 2 * (v : ℕ) + 1 ∈ T.part (2 * (i : ℕ)) := by
  have hi := Finset.mem_range.mpr (show 2 * (i : ℕ) < 2 * n by omega)
  rcases mem_parts_isWFenceTiling hT (T.part_mem.mpr hi) with ⟨u, v, huv, _⟩
  have hmem : 2 * (i : ℕ) ∈ ({2 * (u : ℕ), 2 * (v : ℕ) + 1} : Finset ℕ) := huv ▸ T.mem_part hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hiu : i = u := by rcases hmem with h | h <;> [exact Fin.ext (by omega); omega]
  exact ⟨v, by rw [huv, ← hiu]; simp⟩

private lemma exists_even_in_odd_part {W : Set ℤ} {n : ℕ}
    {T : Finpartition (Finset.range (2 * n))} (hT : IsWFenceTiling W T) (l : Fin n) :
    ∃ u : Fin n, 2 * (u : ℕ) ∈ T.part (2 * (l : ℕ) + 1) := by
  have hl := Finset.mem_range.mpr (show 2 * (l : ℕ) + 1 < 2 * n by omega)
  rcases mem_parts_isWFenceTiling hT (T.part_mem.mpr hl) with ⟨u, v, huv, _⟩
  have hmem : 2 * (l : ℕ) + 1 ∈ ({2 * (u : ℕ), 2 * (v : ℕ) + 1} : Finset ℕ) := huv ▸ T.mem_part hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hlv : l = v := by rcases hmem with h | h <;> [omega; exact Fin.ext (by omega)]
  exact ⟨u, by rw [huv, ← hlv]; simp⟩

private noncomputable def permOfFenceTiling {W : Set ℤ} {n : ℕ}
    (T : Finpartition (Finset.range (2 * n))) (hT : IsWFenceTiling W T) :
    Perm (Fin n) where
  toFun i := (exists_odd_in_even_part hT i).choose
  invFun l := (exists_even_in_odd_part hT l).choose
  left_inv i := by
    let v := (exists_odd_in_even_part hT i).choose
    let u := (exists_even_in_odd_part hT v).choose
    have hi := Finset.mem_range.mpr (show 2 * (i : ℕ) < 2 * n by omega)
    have hv_mem := Finset.mem_range.mpr (show 2 * (v : ℕ) + 1 < 2 * n by omega)
    have hpeq : T.part (2 * (v : ℕ) + 1) = T.part (2 * (i : ℕ)) :=
      T.eq_of_mem_parts (T.part_mem.mpr hv_mem) (T.part_mem.mpr hi)
        (T.mem_part hv_mem) (exists_odd_in_even_part hT i).choose_spec
    have huI : 2 * (u : ℕ) ∈ T.part (2 * (i : ℕ)) :=
      hpeq ▸ (exists_even_in_odd_part hT v).choose_spec
    rcases mem_parts_isWFenceTiling hT (T.part_mem.mpr hi) with ⟨u', v', huv', _⟩
    have h1 : 2 * (i : ℕ) ∈ ({2 * (u' : ℕ), 2 * (v' : ℕ) + 1} : Finset ℕ) := huv' ▸ T.mem_part hi
    have h2 : 2 * (u : ℕ) ∈ ({2 * (u' : ℕ), 2 * (v' : ℕ) + 1} : Finset ℕ) := huv' ▸ huI
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2; change u = i
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      [exact Fin.ext (by omega); omega; omega; omega]
  right_inv l := by
    let u := (exists_even_in_odd_part hT l).choose
    let v := (exists_odd_in_even_part hT u).choose
    have hl := Finset.mem_range.mpr (show 2 * (l : ℕ) + 1 < 2 * n by omega)
    have hu_mem := Finset.mem_range.mpr (show 2 * (u : ℕ) < 2 * n by omega)
    have hpeq : T.part (2 * (u : ℕ)) = T.part (2 * (l : ℕ) + 1) :=
      T.eq_of_mem_parts (T.part_mem.mpr hu_mem) (T.part_mem.mpr hl)
        (T.mem_part hu_mem) (exists_even_in_odd_part hT l).choose_spec
    have hvJ : 2 * (v : ℕ) + 1 ∈ T.part (2 * (l : ℕ) + 1) :=
      hpeq ▸ (exists_odd_in_even_part hT u).choose_spec
    rcases mem_parts_isWFenceTiling hT (T.part_mem.mpr hl) with ⟨u', v', huv', _⟩
    have h1 : 2 * (l : ℕ) + 1 ∈ ({2 * (u' : ℕ), 2 * (v' : ℕ) + 1} : Finset ℕ) :=
      huv' ▸ T.mem_part hl
    have h2 : 2 * (v : ℕ) + 1 ∈ ({2 * (u' : ℕ), 2 * (v' : ℕ) + 1} : Finset ℕ) := huv' ▸ hvJ
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2; change v = l
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      [omega; omega; omega; exact Fin.ext (by omega)]

private lemma part_two_mul_permOfFenceTiling {W : Set ℤ} {n : ℕ}
    {T : Finpartition (Finset.range (2 * n))} (hT : IsWFenceTiling W T) (i : Fin n) :
    T.part (2 * (i : ℕ)) = {2 * (i : ℕ), 2 * (permOfFenceTiling T hT i : ℕ) + 1} ∧
      ((permOfFenceTiling T hT i : ℤ) - (i : ℤ) ∈ W) := by
  have hi := Finset.mem_range.mpr (show 2 * (i : ℕ) < 2 * n by omega)
  rcases mem_parts_isWFenceTiling hT (T.part_mem.mpr hi) with ⟨u, v, huv, hW⟩
  have hmem_i : 2 * (i : ℕ) ∈ ({2 * (u : ℕ), 2 * (v : ℕ) + 1} : Finset ℕ) := huv ▸ T.mem_part hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_i
  have hiu : i = u := by rcases hmem_i with h | h <;> [exact Fin.ext (by omega); omega]
  have hv_mem : 2 * (permOfFenceTiling T hT i : ℕ) + 1 ∈ T.part (2 * (i : ℕ)) :=
    (exists_odd_in_even_part hT i).choose_spec
  rw [huv] at hv_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
  have hσv : permOfFenceTiling T hT i = v := by
    rcases hv_mem with h | h <;> [omega; exact Fin.ext (by omega)]
  rw [huv, ← hiu, hσv]; exact ⟨rfl, hiu ▸ hW⟩

/-- Explicit equivalence between `W`-fence tilings of the `n`-board `Finset.range (2 * n)` and
strongly restricted permutations of `Fin n` with displacements in `W`. -/
noncomputable def wFenceTilingsEquivRestrictedPerms (W : Set ℤ) (n : ℕ) :
    {T : Finpartition (Finset.range (2 * n)) // IsWFenceTiling W T} ≃
      {σ : Perm (Fin n) // IsRestrictedBy W σ} where
  toFun T := ⟨permOfFenceTiling T.1 T.2, fun i ↦ (part_two_mul_permOfFenceTiling T.2 i).2⟩
  invFun σ := ⟨fenceTilingOfPerm σ.1, isWFenceTiling_fenceTilingOfPerm σ.2⟩
  left_inv T := by
    ext I; rw [mem_parts_fenceTilingOfPerm]
    refine ⟨?_, fun hI ↦ ?_⟩
    · rintro ⟨i, rfl⟩; rw [← (part_two_mul_permOfFenceTiling T.2 i).1]
      exact T.1.part_mem.mpr (Finset.mem_range.mpr (by omega))
    · rcases mem_parts_isWFenceTiling T.2 hI with ⟨u, v, huv, _⟩
      have hpart := T.1.part_eq_of_mem hI (show 2 * (u : ℕ) ∈ I by rw [huv]; simp)
      have heq := (part_two_mul_permOfFenceTiling T.2 u).1; rw [hpart] at heq; exact ⟨u, heq⟩
  right_inv σ := by
    ext i
    let j := permOfFenceTiling (fenceTilingOfPerm σ.1) (isWFenceTiling_fenceTilingOfPerm σ.2) i
    have hmem : 2 * (j : ℕ) + 1 ∈ (fenceTilingOfPerm σ.1).part (2 * (i : ℕ)) := by
      have hp := (part_two_mul_permOfFenceTiling (isWFenceTiling_fenceTilingOfPerm σ.2) i).1
      change (fenceTilingOfPerm σ.1).part (2 * (i : ℕ)) = {2 * (i : ℕ), 2 * (j : ℕ) + 1} at hp
      rw [hp]; simp
    have hpart_eq : (fenceTilingOfPerm σ.1).part (2 * (i : ℕ)) =
        {2 * (i : ℕ), 2 * (σ.1 i : ℕ) + 1} := (fenceTilingOfPerm σ.1).part_eq_of_mem
      ((mem_parts_fenceTilingOfPerm σ.1 _).mpr ⟨i, rfl⟩) (by simp)
    rw [hpart_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    change (j : ℕ) = (σ.1 i : ℕ); rcases hmem with h | h <;> omega

@[simp]
theorem wFenceTilingsEquivRestrictedPerms_symm_mem_parts {W : Set ℤ} {n : ℕ}
    (σ : {σ : Perm (Fin n) // IsRestrictedBy W σ}) (I : Finset ℕ) :
    I ∈ ((wFenceTilingsEquivRestrictedPerms W n).symm σ).1.parts ↔
      ∃ i : Fin n, I = {2 * (i : ℕ), 2 * (σ.1 i : ℕ) + 1} :=
  mem_parts_fenceTilingOfPerm σ.1 I

@[simp]
theorem wFenceTilingsEquivRestrictedPerms_apply_mem_part {W : Set ℤ} {n : ℕ}
    (T : {T : Finpartition (Finset.range (2 * n)) // IsWFenceTiling W T}) (i : Fin n) :
    2 * ((wFenceTilingsEquivRestrictedPerms W n T).1 i : ℕ) + 1 ∈ T.1.part (2 * (i : ℕ)) := by
  have hp := (part_two_mul_permOfFenceTiling T.2 i).1
  change T.1.part (2 * (i : ℕ)) =
    {2 * (i : ℕ), 2 * ((wFenceTilingsEquivRestrictedPerms W n T).1 i : ℕ) + 1} at hp
  rw [hp]; simp

/-- The number of `W`-fence tilings of the `n`-board `Finset.range (2 * n)` equals
`restrictedPermCount W n`. -/
theorem card_wFenceTilings_eq_restrictedPermCount (W : Set ℤ) (n : ℕ) :
    #(wFenceTilings W n) = restrictedPermCount W n := by
  rw [restrictedPermCount_ofNat, ← Fintype.card_coe (wFenceTilings W n),
    ← Fintype.card_coe (restrictedPerms W n)]
  exact Fintype.card_congr ((Equiv.subtypeEquivRight fun T ↦ mem_wFenceTilings).trans
    ((wFenceTilingsEquivRestrictedPerms W n).trans
      (Equiv.subtypeEquivRight fun σ ↦ mem_restrictedPerms.symm)))

end Papers.arxiv_2107_02589
