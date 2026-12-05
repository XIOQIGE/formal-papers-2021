module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Teja Somu, Vidyanshu Mishra, "On a
   Generalization of Tupper's Formula for $m$ Colours and $n$ Dimensions", arXiv:2109.11013,
   https://arxiv.org/abs/2109.11013. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for Multi-Colour Multi-Dimensional Tupper Formulae

This module defines the real modulo operation, parameter base `R`, integer hypervoxel box `S`,
shifted real hyperrectangle, base-`R` exponent encoding constant `k`, and the family of `m`
generalized Tupper functions `f_1, ..., f_m` on `Fin n → ℝ`.

## Main declarations

* `Papers.arxiv_2109_11013.realMod`: real modulo operation `x - m * ⌊x / m⌋`.
* `Papers.arxiv_2109_11013.baseParam`: base parameter `R = A₁ + ⋯ + Aₙ + m`.
* `Papers.arxiv_2109_11013.voxelBox`: integer hypervoxel grid `[0, A₁) × ⋯ × [0, Aₙ) ∩ ℤⁿ`.
* `Papers.arxiv_2109_11013.shiftedRealBox`: real hyperrectangle shifted by `k` in the last
  coordinate.
* `Papers.arxiv_2109_11013.shiftedFloorTuple`: floor tuple `(⌊x₁⌋, ..., ⌊xₙ₋₁⌋, ⌊xₙ - k⌋)`.
* `Papers.arxiv_2109_11013.voxelExponent`: base-`R` exponent `Rⁿ m₁ + ⋯ + R mₙ + j`.
* `Papers.arxiv_2109_11013.encodeConstant`: encoding constant `k` for disjoint voxel subsets.
* `Papers.arxiv_2109_11013.tupperFormula`: generalized Tupper formula `fᵢ(x₁, ..., xₙ)`.

## Source correspondence

* Definitions from `Tuppersformulageneralizationformcoloursandndimensions_arxiv.tex`
  (`arXiv:2109.11013v1`), Section 1, Theorem 1 (`\begin{Main}`, lines 67–76), and Section 2
  (lines 78–94).
-/

public section

namespace Papers.arxiv_2109_11013

/-- Real modulo operation `bmod(x, m) = x - m * ⌊x / m⌋`. -/
noncomputable def realMod (x m : ℝ) : ℝ :=
  x - m * (⌊x / m⌋ : ℝ)

lemma realMod_def (x m : ℝ) : realMod x m = x - m * (⌊x / m⌋ : ℝ) := by
  unfold realMod
  rfl

@[simp]
lemma floor_realMod_two_eq_emod (x : ℝ) : ⌊realMod x 2⌋ = ⌊x⌋ % 2 := by
  rw [realMod_def, show (2 : ℝ) * (⌊x / 2⌋ : ℝ) = (((2 : ℤ) * ⌊x / (2 : ℕ)⌋ : ℤ) : ℝ) by norm_num,
    Int.floor_sub_intCast, Int.floor_div_natCast]
  omega

/-- Base parameter `R = A₁ + ⋯ + Aₙ + m` used for base-`R` digit encoding. -/
def baseParam {n : ℕ} (m : ℕ) (A : Fin n → ℕ) : ℕ :=
  (∑ r, A r) + m

lemma baseParam_def {n : ℕ} (m : ℕ) (A : Fin n → ℕ) :
    baseParam m A = (∑ r, A r) + m := by
  unfold baseParam
  rfl

/-- Strict upper bound `A r < baseParam m A` when `0 < m`. -/
lemma apply_lt_baseParam {n : ℕ} {m : ℕ} (hm : 0 < m) (A : Fin n → ℕ) (r : Fin n) :
    A r < baseParam m A := by
  rw [baseParam_def]
  have hle : A r ≤ ∑ s, A s := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
  omega

/-- Strict upper bound `m < baseParam m A` when `2 ≤ n` and every `A r` is positive. -/
lemma lt_baseParam_of_pos {n : ℕ} (hn : 2 ≤ n) (m : ℕ) {A : Fin n → ℕ} (hA : ∀ r, 0 < A r) :
    m < baseParam m A := by
  rw [baseParam_def]
  have hsum : n ≤ ∑ r : Fin n, A r := by
    calc n = ∑ _r : Fin n, 1 := by simp
      _ ≤ ∑ r : Fin n, A r := Finset.sum_le_sum fun r _ ↦ hA r
  omega

/-- Strict lower bound `2 < baseParam m A` for positive `m`, `n ≥ 2`, and positive dimensions
`A`. -/
lemma two_lt_baseParam {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : 0 < m) {A : Fin n → ℕ}
    (hA : ∀ r, 0 < A r) : 2 < baseParam m A := by
  rw [baseParam_def]
  have hsum : n ≤ ∑ r : Fin n, A r := by
    calc n = ∑ _r : Fin n, 1 := by simp
      _ ≤ ∑ r : Fin n, A r := Finset.sum_le_sum fun r _ ↦ hA r
  omega

/-- The integer hypervoxel box `S = [0, A₁) × ⋯ × [0, Aₙ) ∩ ℤⁿ`. -/
def voxelBox {n : ℕ} (A : Fin n → ℕ) : Set (Fin n → ℤ) :=
  {v | ∀ r, 0 ≤ v r ∧ v r < (A r : ℤ)}

@[simp]
lemma mem_voxelBox_iff {n : ℕ} (A : Fin n → ℕ) (v : Fin n → ℤ) :
    v ∈ voxelBox A ↔ ∀ r, 0 ≤ v r ∧ v r < (A r : ℤ) := by
  unfold voxelBox
  rfl

/-- Finiteness of the integer hypervoxel box `voxelBox A`. -/
lemma finite_voxelBox {n : ℕ} (A : Fin n → ℕ) : (voxelBox A).Finite := by
  have hsub : voxelBox A ⊆
      (fun (w : Fin n → ℕ) (r : Fin n) ↦ (w r : ℤ)) ''
        (Set.univ.pi fun r ↦ Set.Iio (A r)) := by
    intro v hv
    have hv' := (mem_voxelBox_iff A v).mp hv
    refine ⟨fun r ↦ (v r).toNat, fun r _ ↦ ?_, ?_⟩
    · have hlt : ((v r).toNat : ℤ) < (A r : ℤ) := by
        rw [Int.toNat_of_nonneg (hv' r).1]
        exact (hv' r).2
      exact Int.ofNat_lt.mp hlt
    · ext r
      exact Int.toNat_of_nonneg (hv' r).1
  exact Set.Finite.subset
    ((Set.Finite.pi fun r ↦ Set.finite_lt_nat (A r)).image _) hsub

/-- Real hyperrectangle `[0, A₁) × ⋯ × [0, Aₙ)` shifted by `k` in the last coordinate:
`0 ≤ x r < A r` for `r.val + 1 < n`, and `0 ≤ x r - k < A r` for `r.val + 1 = n`. -/
def shiftedRealBox {n : ℕ} (A : Fin n → ℕ) (k : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ r : Fin n,
    if r.val + 1 = n then 0 ≤ x r - (k : ℝ) ∧ x r - (k : ℝ) < (A r : ℝ)
    else 0 ≤ x r ∧ x r < (A r : ℝ)}

@[simp]
lemma mem_shiftedRealBox_iff {n : ℕ} (A : Fin n → ℕ) (k : ℕ) (x : Fin n → ℝ) :
    x ∈ shiftedRealBox A k ↔
      ∀ r : Fin n,
        if r.val + 1 = n then 0 ≤ x r - (k : ℝ) ∧ x r - (k : ℝ) < (A r : ℝ)
        else 0 ≤ x r ∧ x r < (A r : ℝ) := by
  unfold shiftedRealBox
  rfl

/-- Floor tuple `(⌊x₁⌋, ..., ⌊xₙ₋₁⌋, ⌊xₙ - k⌋)` associated to a point `x : Fin n → ℝ` and shift
`k : ℕ`. -/
noncomputable def shiftedFloorTuple {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Fin n → ℤ :=
  fun r ↦ if r.val + 1 = n then ⌊x r - (k : ℝ)⌋ else ⌊x r⌋

@[simp]
lemma shiftedFloorTuple_apply {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (r : Fin n) :
    shiftedFloorTuple k x r = if r.val + 1 = n then ⌊x r - (k : ℝ)⌋ else ⌊x r⌋ := by
  unfold shiftedFloorTuple
  rfl

/-- Membership of `shiftedFloorTuple k x` in `voxelBox A` is equivalent to
`x ∈ shiftedRealBox A k`. -/
lemma shiftedFloorTuple_mem_voxelBox_iff {n : ℕ} (A : Fin n → ℕ) (k : ℕ) (x : Fin n → ℝ) :
    shiftedFloorTuple k x ∈ voxelBox A ↔ x ∈ shiftedRealBox A k := by
  simp only [mem_voxelBox_iff, mem_shiftedRealBox_iff]
  refine forall_congr' fun r ↦ ?_
  split_ifs with hlast
  · simp only [shiftedFloorTuple_apply, hlast, ↓reduceIte, Int.floor_nonneg, Int.floor_lt,
      Int.cast_natCast]
  · simp only [shiftedFloorTuple_apply, hlast, ↓reduceIte, Int.floor_nonneg, Int.floor_lt,
      Int.cast_natCast]

/-- Base-`R` exponent `Rⁿ m₁ + Rⁿ⁻¹ m₂ + ⋯ + R mₙ + c` for an integer tuple `v : Fin n → ℤ`
and colour offset `c : ℤ`. -/
def voxelExponent {n : ℕ} (R : ℕ) (v : Fin n → ℤ) (c : ℤ) : ℤ :=
  (∑ r : Fin n, v r * (R : ℤ) ^ (n - r.val)) + c

lemma voxelExponent_def {n : ℕ} (R : ℕ) (v : Fin n → ℤ) (c : ℤ) :
    voxelExponent R v c = (∑ r : Fin n, v r * (R : ℤ) ^ (n - r.val)) + c := by
  unfold voxelExponent
  rfl

/-- For `v ∈ voxelBox A` and `0 < c`, `voxelExponent R v c` is positive. -/
lemma voxelExponent_pos {n : ℕ} {R : ℕ} {A : Fin n → ℕ} {v : Fin n → ℤ}
    (hv : v ∈ voxelBox A) {c : ℤ} (hc : 0 < c) :
    0 < voxelExponent R v c := by
  rw [voxelExponent_def]
  have hv' := (mem_voxelBox_iff A v).mp hv
  have hsum : 0 ≤ ∑ r : Fin n, v r * (R : ℤ) ^ (n - r.val) := by
    refine Finset.sum_nonneg fun r _ ↦ ?_
    have hvr : 0 ≤ v r := (hv' r).1
    have hpow : (0 : ℤ) ≤ (R : ℤ) ^ (n - r.val) := pow_nonneg (Int.natCast_nonneg R) _
    exact mul_nonneg hvr hpow
  linarith

/-- Nonnegative natural-number exponent `(voxelExponent R v (j.val + 1)).toNat` for
`v ∈ voxelBox A`. -/
def natVoxelExponent {n : ℕ} (R : ℕ) (v : Fin n → ℤ) (j : ℕ) : ℕ :=
  (voxelExponent R v (j : ℤ)).toNat

lemma natVoxelExponent_cast {n : ℕ} {R : ℕ} {A : Fin n → ℕ} {v : Fin n → ℤ}
    (hv : v ∈ voxelBox A) {j : ℕ} (hj : 0 < j) :
    (natVoxelExponent R v j : ℤ) = voxelExponent R v (j : ℤ) := by
  unfold natVoxelExponent
  have hpos := voxelExponent_pos (R := R) hv (Int.natCast_pos.mpr hj)
  exact Int.toNat_of_nonneg hpos.le

/-- Encoding constant `k = R * ∑_{j=1}^m ∑_{v ∈ S_j} 2^{Rⁿ v₁ + ⋯ + R vₙ + j}` for a family
of voxel subsets `S : Fin m → Set (Fin n → ℤ)` contained in `voxelBox A`. -/
noncomputable def encodeConstant {n m : ℕ} (A : Fin n → ℕ)
    (S : Fin m → Set (Fin n → ℤ)) (hS : ∀ j, S j ⊆ voxelBox A) : ℕ :=
  let R := baseParam m A
  R * ∑ j : Fin m, ∑ v ∈ ((finite_voxelBox A).subset (hS j)).toFinset,
    2 ^ natVoxelExponent R v (j.val + 1)

lemma encodeConstant_def {n m : ℕ} (A : Fin n → ℕ)
    (S : Fin m → Set (Fin n → ℤ)) (hS : ∀ j, S j ⊆ voxelBox A) :
    encodeConstant A S hS =
      baseParam m A * ∑ j : Fin m, ∑ v ∈ ((finite_voxelBox A).subset (hS j)).toFinset,
        2 ^ natVoxelExponent (baseParam m A) v (j.val + 1) := by
  unfold encodeConstant
  rfl

/-- Generalized `i`-th Tupper formula (`i : Fin m`, representing colour `i + 1`) on `Fin n → ℝ`
for dimension bounds `A : Fin n → ℕ` and base `R = baseParam m A`. -/
noncomputable def tupperFormula {n m : ℕ} (hn : 0 < n) (A : Fin n → ℕ) (i : Fin m)
    (x : Fin n → ℝ) : ℤ :=
  let R := baseParam m A
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  let exp : ℤ :=
    -(∑ r : Fin n,
        if r.val + 1 = n then (R : ℤ) * (⌊x r⌋ % (R : ℤ))
        else (R : ℤ) ^ (n - r.val) * ⌊x r⌋) - ((i.val + 1 : ℕ) : ℤ)
  ⌊realMod ((⌊x last / (R : ℝ)⌋ : ℝ) * (2 : ℝ) ^ exp) 2⌋

lemma tupperFormula_def {n m : ℕ} (hn : 0 < n) (A : Fin n → ℕ) (i : Fin m) (x : Fin n → ℝ) :
    tupperFormula hn A i x =
      ⌊realMod
        ((⌊x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ / (baseParam m A : ℝ)⌋ : ℝ) *
          (2 : ℝ) ^
            (-(∑ r : Fin n,
              if r.val + 1 = n then (baseParam m A : ℤ) * (⌊x r⌋ % (baseParam m A : ℤ))
              else (baseParam m A : ℤ) ^ (n - r.val) * ⌊x r⌋) - ((i.val + 1 : ℕ) : ℤ)))
        2⌋ := by
  unfold tupperFormula
  rfl

end Papers.arxiv_2109_11013
