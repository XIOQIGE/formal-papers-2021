module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Balaji, Andrew Lott, Alex Rice,
   "Schur's theorem in integer lattices", arXiv:2112.03127, https://arxiv.org/abs/2112.03127,
   DOI: https://doi.org/10.2140/involve.2022.15.857. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Lattice.Nat
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Tactic.Linarith

/-!
# Lattice Schur Configurations and Modified Schur Numbers

This module formalizes the lattice-box carriers, nondegenerate Schur configurations, and
modified Schur numbers from Sections 1, 2, and 4 of Vishal Balaji, Andrew Lott, and Alex Rice,
*Schur's Theorem in Integer Lattices* (`SchurLatticeREVISED2.tex`):

1. **Integer lattice boxes `[N]^d ⊆ ℤ^d`**: `latticeBox d N` models `{1, ..., N}^d ⊆ ℤ^d`, with
   membership, cardinality, positivity, monotonicity, and coordinate-permutation symmetries
   `latticeBoxCoordEquiv`.
2. **Schur equations and `j`-nondegenerate Schur configurations**: `IsSchurSolution` models
   `x_1 + ⋯ + x_{k-1} = x_k`, `IsNondegenSchur d j k x` models `j`-nondegenerate Schur
   `k`-configurations over `ℤ` (equivalently `ℚ` or `ℝ`, with planar `2 × 2` determinant criterion
   `isNondegenSchur_two_two_three_iff`), and `HasMonoNondegenSchur` models monochromatic
   configurations with palette, coordinate, and ambient-coloring symmetries.
3. **Modified Schur numbers `S_{d,j}(r,k)` and `S^*_d(r,k)`**: `IsLatticeSchurRamsey`,
   `modifiedSchurNumber`, and `maxModifiedSchurNumber`, together with monotonicity in `N` and
   conditional least-witness and threshold characterizations.

## Main declarations

- `latticeBox`, `latticeBox_def`, `mem_latticeBox_iff`, `card_latticeBox`,
  `latticeBox_nonempty_of_pos`, `latticeBox_mono`, `latticeBoxCoordEquiv`: canonical integer
  lattice box `[N]^d ⊆ ℤ^d` and coordinate permutations.
- `IsSchurSolution`, `isSchurSolution_one_iff`, `isSchurSolution_two_iff`,
  `isSchurSolution_three_iff`, `isSchurSolution_comp_equiv_iff`: `k`-variable Schur equation and
  coordinate invariance.
- `IsNondegenSchur`, `linearIndependent_int_iff_rat`, `linearIndependent_int_iff_real`,
  `isNondegenSchur_iff_rat`, `isNondegenSchur_iff_real`, `isNondegenSchur_two_two_three_iff`,
  `isNondegenSchur_comp_equiv_iff`: `j`-nondegenerate Schur `k`-configurations, scalar-extension
  invariance, and planar determinant criterion.
- `HasMonoNondegenSchur`, `hasMonoNondegenSchur_comp_equiv_iff`,
  `hasMonoNondegenSchur_comp_coordEquiv_iff`, `forall_hasMonoNondegenSchur_iff_ambient`,
  `forall_hasMonoNondegenSchur_iff_ambient_of_pos`: monochromatic configurations and symmetry
  equivalences.
- `IsLatticeSchurRamsey`, `IsLatticeSchurRamsey.mono_N`, `modifiedSchurNumber`,
  `isLatticeSchurRamsey_modifiedSchurNumber_of_exists`, `modifiedSchurNumber_pos_of_exists`,
  `isLeast_modifiedSchurNumber_of_exists`, `modifiedSchurNumber_le_iff_of_exists`,
  `lt_modifiedSchurNumber_iff_of_exists`, `maxModifiedSchurNumber`: modified and maximal-rank
  Schur numbers.

## Source correspondence

Corresponds to `SchurLatticeREVISED2.tex`:
- Section 1, notation `[N]` and `r`-colorings (line 80): `latticeBox`.
- Section 2, Definition 2.1 (`S_{d,j}(r,k)` and `S^*_d(r,k)`, line 123) and Section 4 terminology
  (`j`-nondegenerate Schur `k`-tuple, line 167): `latticeBox`, `IsSchurSolution`,
  `IsNondegenSchur`, `HasMonoNondegenSchur`, `IsLatticeSchurRamsey`, `modifiedSchurNumber`,
  `maxModifiedSchurNumber`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_03127

/-! ### 1. Canonical Lattice Box `[N]^d ⊆ ℤ^d` and Schur Configurations -/

section LatticeBoxAndConfigs

/-- The `d`-dimensional positive integer lattice box `[N]^d = {1, ..., N}^d ⊆ ℤ^d`, represented as
`Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (1 : ℤ) (N : ℤ))`. -/
def latticeBox (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (1 : ℤ) (N : ℤ))

/-- Definitional unfolding of `latticeBox`. -/
lemma latticeBox_def (d N : ℕ) :
    latticeBox d N = Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (1 : ℤ) (N : ℤ)) := by rfl

@[simp, grind =]
lemma mem_latticeBox_iff {d N : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeBox d N ↔ ∀ m : Fin d, 1 ≤ x m ∧ x m ≤ (N : ℤ) := by
  simp only [latticeBox_def, Fintype.mem_piFinset, Finset.mem_Icc]

/-- The lattice box `[N]^d` has cardinality `N ^ d`. -/
@[simp]
theorem card_latticeBox (d N : ℕ) : (latticeBox d N).card = N ^ d := by
  rw [latticeBox_def, Fintype.card_piFinset]
  have hcard : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by rw [Int.card_Icc]; omega
  simp only [hcard, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For every positive side length `0 < N`, the lattice box `[N]^d` is nonempty. -/
theorem latticeBox_nonempty_of_pos {d N : ℕ} (hN : 0 < N) : (latticeBox d N).Nonempty :=
  ⟨fun _ ↦ 1, mem_latticeBox_iff.mpr fun _ ↦ ⟨le_rfl, by exact_mod_cast hN⟩⟩

/-- Monotonicity of `latticeBox` in the side length `N`. -/
theorem latticeBox_mono {d N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) : latticeBox d N₁ ⊆ latticeBox d N₂ := by
  intro x hx; rw [mem_latticeBox_iff] at hx ⊢
  exact fun m ↦ ⟨(hx m).1, (hx m).2.trans (by exact_mod_cast hN)⟩

/-- Coordinate-permutation self-equivalence on `latticeBox d N` induced by a permutation
`σ : Fin d ≃ Fin d`. -/
def latticeBoxCoordEquiv (d N : ℕ) (σ : Fin d ≃ Fin d) :
    latticeBox d N ≃ latticeBox d N where
  toFun p := ⟨p.1 ∘ σ, mem_latticeBox_iff.mpr fun m ↦ (mem_latticeBox_iff.mp p.2) (σ m)⟩
  invFun p :=
    ⟨p.1 ∘ σ.symm, mem_latticeBox_iff.mpr fun m ↦ (mem_latticeBox_iff.mp p.2) (σ.symm m)⟩
  left_inv p := by ext m; simp
  right_inv p := by ext m; simp

@[simp, grind =]
lemma latticeBoxCoordEquiv_apply_coe {d N : ℕ} (σ : Fin d ≃ Fin d) (p : latticeBox d N) :
    (latticeBoxCoordEquiv d N σ p : Fin d → ℤ) = p.1 ∘ σ := by rfl

@[simp]
lemma latticeBoxCoordEquiv_symm (d N : ℕ) (σ : Fin d ≃ Fin d) :
    (latticeBoxCoordEquiv d N σ).symm = latticeBoxCoordEquiv d N σ.symm := by rfl

@[simp]
lemma latticeBoxCoordEquiv_refl (d N : ℕ) :
    latticeBoxCoordEquiv d N (Equiv.refl (Fin d)) = Equiv.refl (latticeBox d N) := by ext p m; rfl

@[simp]
lemma latticeBoxCoordEquiv_trans (d N : ℕ) (σ τ : Fin d ≃ Fin d) :
    (latticeBoxCoordEquiv d N σ).trans (latticeBoxCoordEquiv d N τ) =
      latticeBoxCoordEquiv d N (τ.trans σ) := by ext p m; rfl

/-- `IsSchurSolution x` asserts that `k ≥ 1` and the `k` vectors `x : Fin k → Fin d → ℤ` satisfy
the `k`-variable Schur equation `x_0 + ⋯ + x_{k-2} = x_{k-1}`. -/
def IsSchurSolution {d k : ℕ} (x : Fin k → Fin d → ℤ) : Prop :=
  ∃ hk : 1 ≤ k, (∑ i : Fin (k - 1), x ⟨i.val, by omega⟩) = x ⟨k - 1, by omega⟩

/-- Definitional unfolding of `IsSchurSolution`. -/
lemma isSchurSolution_def {d k : ℕ} (x : Fin k → Fin d → ℤ) :
    IsSchurSolution x =
      (∃ hk : 1 ≤ k, (∑ i : Fin (k - 1), x ⟨i.val, by omega⟩) = x ⟨k - 1, by omega⟩) := by rfl

@[simp, grind =]
lemma isSchurSolution_iff {d k : ℕ} {x : Fin k → Fin d → ℤ} :
    IsSchurSolution x ↔
      ∃ hk : 1 ≤ k, (∑ i : Fin (k - 1), x ⟨i.val, by omega⟩) = x ⟨k - 1, by omega⟩ := by rfl

/-- At `k = 1`, `IsSchurSolution x` holds if and only if `x 0 = 0`. -/
theorem isSchurSolution_one_iff {d : ℕ} {x : Fin 1 → Fin d → ℤ} :
    IsSchurSolution x ↔ x 0 = 0 := by
  rw [isSchurSolution_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by simpa using h.symm, fun h ↦ ⟨le_rfl, by simp [h]⟩⟩

/-- At `k = 2`, `IsSchurSolution x` holds if and only if `x 0 = x 1`. -/
theorem isSchurSolution_two_iff {d : ℕ} {x : Fin 2 → Fin d → ℤ} :
    IsSchurSolution x ↔ x 0 = x 1 := by
  rw [isSchurSolution_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by simpa [Fin.sum_univ_one] using h,
    fun h ↦ ⟨by decide, by simpa [Fin.sum_univ_one] using h⟩⟩

/-- At `k = 3`, `IsSchurSolution x` holds if and only if `x 0 + x 1 = x 2`. -/
theorem isSchurSolution_three_iff {d : ℕ} {x : Fin 3 → Fin d → ℤ} :
    IsSchurSolution x ↔ x 0 + x 1 = x 2 := by
  rw [isSchurSolution_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by simpa [Fin.sum_univ_two] using h,
    fun h ↦ ⟨by decide, by simpa [Fin.sum_univ_two] using h⟩⟩

/-- Coordinate-permutation invariance of `IsSchurSolution`. -/
theorem isSchurSolution_comp_equiv_iff {d k : ℕ} {x : Fin k → Fin d → ℤ} (σ : Fin d ≃ Fin d) :
    IsSchurSolution (fun i ↦ x i ∘ σ) ↔ IsSchurSolution x := by
  simp only [isSchurSolution_iff]
  refine exists_congr fun hk ↦ ⟨fun h ↦ funext fun m ↦ ?_, fun h ↦ funext fun m ↦ ?_⟩
  · simpa [Finset.sum_apply] using congrFun h (σ.symm m)
  · simpa [Finset.sum_apply] using congrFun h (σ m)

/-- `IsNondegenSchur d j k x` asserts that `x : Fin k → Fin d → ℤ` satisfies the `k`-variable
Schur equation `x_0 + ⋯ + x_{k-2} = x_{k-1}` with `j ≤ k` and its first `j` vectors linearly
independent over `ℤ`. -/
def IsNondegenSchur (d j k : ℕ) (x : Fin k → Fin d → ℤ) : Prop :=
  IsSchurSolution x ∧ ∃ hj : j ≤ k, LinearIndependent ℤ (fun i : Fin j ↦ x (Fin.castLE hj i))

/-- Definitional unfolding of `IsNondegenSchur`. -/
lemma isNondegenSchur_def (d j k : ℕ) (x : Fin k → Fin d → ℤ) :
    IsNondegenSchur d j k x =
      (IsSchurSolution x ∧
        ∃ hj : j ≤ k, LinearIndependent ℤ (fun i : Fin j ↦ x (Fin.castLE hj i))) := by rfl

@[simp, grind =]
lemma isNondegenSchur_iff {d j k : ℕ} {x : Fin k → Fin d → ℤ} :
    IsNondegenSchur d j k x ↔
      IsSchurSolution x ∧
        ∃ hj : j ≤ k, LinearIndependent ℤ (fun i : Fin j ↦ x (Fin.castLE hj i)) := by rfl

/-- Scalar-extension equivalence between `ℤ`-linear independence and `ℚ`-linear independence for
finite families of integer lattice vectors `v : Fin j → Fin d → ℤ`. -/
theorem linearIndependent_int_iff_rat {d j : ℕ} {v : Fin j → Fin d → ℤ} :
    LinearIndependent ℤ v ↔ LinearIndependent ℚ (fun i m ↦ (v i m : ℚ)) :=
  (linearIndependent_algebraMap_comp_iff (R := ℤ) (S := ℚ) (v := v)).symm

/-- Scalar-extension equivalence between `ℤ`-linear independence and `ℝ`-linear independence for
finite families of integer lattice vectors `v : Fin j → Fin d → ℤ`. -/
theorem linearIndependent_int_iff_real {d j : ℕ} {v : Fin j → Fin d → ℤ} :
    LinearIndependent ℤ v ↔ LinearIndependent ℝ (fun i m ↦ (v i m : ℝ)) :=
  (linearIndependent_algebraMap_comp_iff (R := ℤ) (S := ℝ) (v := v)).symm

/-- Characterization of `IsNondegenSchur` via `ℚ`-linear independence of the first `j` vectors. -/
theorem isNondegenSchur_iff_rat {d j k : ℕ} {x : Fin k → Fin d → ℤ} :
    IsNondegenSchur d j k x ↔
      IsSchurSolution x ∧
        ∃ hj : j ≤ k, LinearIndependent ℚ (fun i m ↦ (x (Fin.castLE hj i) m : ℚ)) := by
  rw [isNondegenSchur_iff]
  exact and_congr_right' (exists_congr fun _ ↦ linearIndependent_int_iff_rat)

/-- Characterization of `IsNondegenSchur` via `ℝ`-linear independence of the first `j` vectors. -/
theorem isNondegenSchur_iff_real {d j k : ℕ} {x : Fin k → Fin d → ℤ} :
    IsNondegenSchur d j k x ↔
      IsSchurSolution x ∧
        ∃ hj : j ≤ k, LinearIndependent ℝ (fun i m ↦ (x (Fin.castLE hj i) m : ℝ)) := by
  rw [isNondegenSchur_iff]
  exact and_congr_right' (exists_congr fun _ ↦ linearIndependent_int_iff_real)

private lemma linearIndependent_fin_two_int_iff {v : Fin 2 → Fin 2 → ℤ} :
    LinearIndependent ℤ v ↔ v 0 0 * v 1 1 ≠ v 0 1 * v 1 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli hdet
    by_cases hv00 : v 0 0 = 0
    · by_cases hv01 : v 0 1 = 0
      · have hrel : ∑ i : Fin 2, (![1, 0] : Fin 2 → ℤ) i • v i = 0 := by
          ext m; fin_cases m <;> simp [Fin.sum_univ_two, hv00, hv01]
        exact one_ne_zero (hli ![1, 0] hrel 0)
      · have hv10 : v 1 0 = 0 :=
          (mul_eq_zero.mp (by rw [← hdet, hv00, zero_mul] : v 0 1 * v 1 0 = 0)).resolve_left hv01
        have hrel : ∑ i : Fin 2, (![v 1 1, -v 0 1] : Fin 2 → ℤ) i • v i = 0 := by
          ext m; fin_cases m <;> simp [Fin.sum_univ_two, hv00, hv10]; ring
        exact hv01 (neg_eq_zero.mp (hli ![v 1 1, -v 0 1] hrel 1))
    · have hrel : ∑ i : Fin 2, (![v 1 0, -v 0 0] : Fin 2 → ℤ) i • v i = 0 := by
        ext m; fin_cases m
        · simp [Fin.sum_univ_two]; ring
        · simp [Fin.sum_univ_two]; linarith [hdet]
      exact hv00 (neg_eq_zero.mp (hli ![v 1 0, -v 0 0] hrel 1))
  · intro hdet g hg i
    have hg0 : g 0 * v 0 0 + g 1 * v 1 0 = 0 := by simpa [Fin.sum_univ_two] using congrFun hg 0
    have hg1 : g 0 * v 0 1 + g 1 * v 1 1 = 0 := by simpa [Fin.sum_univ_two] using congrFun hg 1
    have hsub : v 0 0 * v 1 1 - v 0 1 * v 1 0 ≠ 0 := sub_ne_zero.mpr hdet
    fin_cases i <;> dsimp
    · refine (mul_eq_zero.mp (?_ : g 0 * (v 0 0 * v 1 1 - v 0 1 * v 1 0) = 0)).resolve_right hsub
      calc g 0 * (v 0 0 * v 1 1 - v 0 1 * v 1 0)
          = v 1 1 * (g 0 * v 0 0 + g 1 * v 1 0) - v 1 0 * (g 0 * v 0 1 + g 1 * v 1 1) := by ring
        _ = 0 := by rw [hg0, hg1, mul_zero, mul_zero, sub_self]
    · refine (mul_eq_zero.mp (?_ : g 1 * (v 0 0 * v 1 1 - v 0 1 * v 1 0) = 0)).resolve_right hsub
      calc g 1 * (v 0 0 * v 1 1 - v 0 1 * v 1 0)
          = v 0 0 * (g 0 * v 0 1 + g 1 * v 1 1) - v 0 1 * (g 0 * v 0 0 + g 1 * v 1 0) := by ring
        _ = 0 := by rw [hg0, hg1, mul_zero, mul_zero, sub_self]

/-- Planar `2 × 2` determinant criterion for nondegenerate Schur triples (`d = 2, j = 2, k = 3`):
`IsNondegenSchur 2 2 3 x` holds if and only if `x 0 + x 1 = x 2` and
`x 0 0 * x 1 1 ≠ x 0 1 * x 1 0`. -/
theorem isNondegenSchur_two_two_three_iff {x : Fin 3 → Fin 2 → ℤ} :
    IsNondegenSchur 2 2 3 x ↔ x 0 + x 1 = x 2 ∧ x 0 0 * x 1 1 ≠ x 0 1 * x 1 0 := by
  rw [isNondegenSchur_iff, isSchurSolution_three_iff]
  exact and_congr_right' ⟨fun ⟨_, hli⟩ ↦ linearIndependent_fin_two_int_iff.mp hli,
    fun hdet ↦ ⟨by decide, linearIndependent_fin_two_int_iff.mpr hdet⟩⟩

/-- Coordinate-permutation invariance of `IsNondegenSchur`. -/
theorem isNondegenSchur_comp_equiv_iff {d j k : ℕ} {x : Fin k → Fin d → ℤ} (σ : Fin d ≃ Fin d) :
    IsNondegenSchur d j k (fun i ↦ x i ∘ σ) ↔ IsNondegenSchur d j k x := by
  rw [isNondegenSchur_iff, isNondegenSchur_iff, isSchurSolution_comp_equiv_iff]
  refine and_congr_right' (exists_congr fun hj ↦ ?_)
  let e : (Fin d → ℤ) ≃ₗ[ℤ] (Fin d → ℤ) := LinearEquiv.funCongrLeft ℤ ℤ σ
  exact e.toLinearMap.linearIndependent_iff_of_injOn e.injective.injOn

/-- `HasMonoNondegenSchur j k Δ` asserts that the `r`-coloring `Δ : latticeBox d N → Fin r` admits
a monochromatic `j`-nondegenerate Schur `k`-configuration in `[N]^d`. -/
def HasMonoNondegenSchur {d N r : ℕ} (j k : ℕ) (Δ : latticeBox d N → Fin r) : Prop :=
  ∃ x : Fin k → Fin d → ℤ, ∃ hx : (∀ i : Fin k, x i ∈ latticeBox d N),
    IsNondegenSchur d j k x ∧ ∃ c : Fin r, ∀ i : Fin k, Δ ⟨x i, hx i⟩ = c

/-- Definitional unfolding of `HasMonoNondegenSchur`. -/
lemma hasMonoNondegenSchur_def {d N r : ℕ} (j k : ℕ) (Δ : latticeBox d N → Fin r) :
    HasMonoNondegenSchur j k Δ =
      (∃ x : Fin k → Fin d → ℤ, ∃ hx : (∀ i : Fin k, x i ∈ latticeBox d N),
        IsNondegenSchur d j k x ∧ ∃ c : Fin r, ∀ i : Fin k, Δ ⟨x i, hx i⟩ = c) := by rfl

@[simp, grind =]
lemma hasMonoNondegenSchur_iff {d N r : ℕ} {j k : ℕ} {Δ : latticeBox d N → Fin r} :
    HasMonoNondegenSchur j k Δ ↔
      ∃ x : Fin k → Fin d → ℤ, ∃ hx : (∀ i : Fin k, x i ∈ latticeBox d N),
        IsNondegenSchur d j k x ∧ ∃ c : Fin r, ∀ i : Fin k, Δ ⟨x i, hx i⟩ = c := by rfl

/-- Palette-permutation invariance of `HasMonoNondegenSchur` along any color equivalence
`e : Fin r ≃ Fin r`. -/
theorem hasMonoNondegenSchur_comp_equiv_iff {d N r : ℕ} {j k : ℕ}
    {Δ : latticeBox d N → Fin r} (e : Fin r ≃ Fin r) :
    HasMonoNondegenSchur j k (e ∘ Δ) ↔ HasMonoNondegenSchur j k Δ := by
  simp only [hasMonoNondegenSchur_iff, Function.comp_apply]
  refine exists_congr fun x ↦ exists_congr fun hx ↦ and_congr_right'
    ⟨fun ⟨c, hc⟩ ↦ ⟨e.symm c, fun i ↦ e.injective (by simpa using hc i)⟩,
     fun ⟨c, hc⟩ ↦ ⟨e c, fun i ↦ congrArg e (hc i)⟩⟩

/-- Coordinate-permutation invariance of `HasMonoNondegenSchur` along any coordinate equivalence
`σ : Fin d ≃ Fin d` (such as transpose symmetry `Equiv.swap 0 1` on `[N]^2`). -/
theorem hasMonoNondegenSchur_comp_coordEquiv_iff {d N r : ℕ} {j k : ℕ}
    {Δ : latticeBox d N → Fin r} (σ : Fin d ≃ Fin d) :
    HasMonoNondegenSchur j k (Δ ∘ latticeBoxCoordEquiv d N σ) ↔ HasMonoNondegenSchur j k Δ := by
  refine ⟨fun ⟨x, hx, hnd, c, hc⟩ ↦
    ⟨fun i ↦ x i ∘ σ, fun i ↦ (latticeBoxCoordEquiv d N σ ⟨x i, hx i⟩).2,
      (isNondegenSchur_comp_equiv_iff σ).mpr hnd, c, hc⟩, fun ⟨x, hx, hnd, c, hc⟩ ↦ ?_⟩
  have hx' : ∀ i : Fin k, x i ∘ σ.symm ∈ latticeBox d N :=
    fun i ↦ (latticeBoxCoordEquiv d N σ.symm ⟨x i, hx i⟩).2
  refine ⟨fun i ↦ x i ∘ σ.symm, hx', (isNondegenSchur_comp_equiv_iff σ.symm).mpr hnd, c,
    fun i ↦ ?_⟩
  have hpt : latticeBoxCoordEquiv d N σ ⟨x i ∘ σ.symm, hx' i⟩ = ⟨x i, hx i⟩ := by ext m; simp
  simpa [Function.comp_apply, hpt] using hc i

/-- Equivalence between universal monochromatic forcing on colorings of `latticeBox d N` and on
ambient colorings `(Fin d → ℤ) → Fin r` whenever `1 ≤ r`. -/
theorem forall_hasMonoNondegenSchur_iff_ambient {d N r j k : ℕ} (hr : 1 ≤ r) :
    (∀ Δ : latticeBox d N → Fin r, HasMonoNondegenSchur j k Δ) ↔
      (∀ c : (Fin d → ℤ) → Fin r, ∃ x : Fin k → Fin d → ℤ,
        (∀ i, x i ∈ latticeBox d N) ∧ IsNondegenSchur d j k x ∧
        ∃ col, ∀ i, c (x i) = col) := by
  classical
  refine ⟨fun h c ↦ let ⟨x, hx, hnd, col, hcol⟩ := h (fun p ↦ c p.1); ⟨x, hx, hnd, col, hcol⟩,
    fun h Δ ↦ ?_⟩
  let c : (Fin d → ℤ) → Fin r := fun p ↦ if hp : p ∈ latticeBox d N then Δ ⟨p, hp⟩ else ⟨0, hr⟩
  obtain ⟨x, hx, hnd, col, hcol⟩ := h c
  exact ⟨x, hx, hnd, col, fun i ↦ (dite_eq_left (hx i) : c (x i) = _).symm.trans (hcol i)⟩

/-- Equivalence between universal monochromatic forcing on colorings of `latticeBox d N` and on
ambient colorings `(Fin d → ℤ) → Fin r` whenever `0 < N` (for all `r : ℕ`, including `r = 0`). -/
theorem forall_hasMonoNondegenSchur_iff_ambient_of_pos {d N r j k : ℕ} (hN : 0 < N) :
    (∀ Δ : latticeBox d N → Fin r, HasMonoNondegenSchur j k Δ) ↔
      (∀ c : (Fin d → ℤ) → Fin r, ∃ x : Fin k → Fin d → ℤ,
        (∀ i, x i ∈ latticeBox d N) ∧ IsNondegenSchur d j k x ∧
        ∃ col, ∀ i, c (x i) = col) := by
  rcases eq_or_ne r 0 with rfl | hr
  · obtain ⟨p₀, hp₀⟩ := latticeBox_nonempty_of_pos (d := d) hN
    exact ⟨fun _ c ↦ Fin.elim0 (c p₀), fun _ Δ ↦ Fin.elim0 (Δ ⟨p₀, hp₀⟩)⟩
  · exact forall_hasMonoNondegenSchur_iff_ambient (Nat.pos_of_ne_zero hr)

end LatticeBoxAndConfigs

/-! ### 2. Modified Schur Numbers `S_{d,j}(r,k)` and `S^*_d(r,k)` -/

section ModifiedSchurNumbers

/-- `IsLatticeSchurRamsey d j r k N` states that `0 < N` and every `r`-coloring of `[N]^d` admits
a monochromatic `j`-nondegenerate Schur `k`-configuration. -/
def IsLatticeSchurRamsey (d j r k N : ℕ) : Prop :=
  0 < N ∧ ∀ Δ : latticeBox d N → Fin r, HasMonoNondegenSchur j k Δ

/-- Definitional unfolding of `IsLatticeSchurRamsey`. -/
lemma isLatticeSchurRamsey_def (d j r k N : ℕ) :
    IsLatticeSchurRamsey d j r k N =
      (0 < N ∧ ∀ Δ : latticeBox d N → Fin r, HasMonoNondegenSchur j k Δ) := by rfl

@[simp, grind =]
lemma isLatticeSchurRamsey_iff {d j r k N : ℕ} :
    IsLatticeSchurRamsey d j r k N ↔
      0 < N ∧ ∀ Δ : latticeBox d N → Fin r, HasMonoNondegenSchur j k Δ := by rfl

/-- Monotonicity of `IsLatticeSchurRamsey` in the box side length `N`. -/
theorem IsLatticeSchurRamsey.mono_N {d j r k N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (h : IsLatticeSchurRamsey d j r k N₁) : IsLatticeSchurRamsey d j r k N₂ := by
  refine ⟨lt_of_lt_of_le h.1 hN, fun Δ ↦ ?_⟩
  obtain ⟨x, hx, hnd, c, hc⟩ := h.2 (fun p ↦ Δ ⟨p.1, latticeBox_mono hN p.2⟩)
  exact ⟨x, fun i ↦ latticeBox_mono hN (hx i), hnd, c, hc⟩

/-- The modified Schur number `S_{d,j}(r,k)`: the least positive integer `N` such that every
`r`-coloring of `[N]^d` yields a monochromatic `j`-nondegenerate Schur `k`-configuration. -/
noncomputable def modifiedSchurNumber (d j r k : ℕ) : ℕ :=
  sInf {N : ℕ | IsLatticeSchurRamsey d j r k N}

/-- Definitional unfolding of `modifiedSchurNumber`. -/
lemma modifiedSchurNumber_def (d j r k : ℕ) :
    modifiedSchurNumber d j r k = sInf {N : ℕ | IsLatticeSchurRamsey d j r k N} := by rfl

/-- Conditional attainment of `modifiedSchurNumber` whenever at least one valid box size `N`
exists. -/
theorem isLatticeSchurRamsey_modifiedSchurNumber_of_exists {d j r k : ℕ}
    (h : ∃ N, IsLatticeSchurRamsey d j r k N) :
    IsLatticeSchurRamsey d j r k (modifiedSchurNumber d j r k) :=
  Nat.sInf_mem (show {N : ℕ | IsLatticeSchurRamsey d j r k N}.Nonempty from h)

/-- Positivity of `modifiedSchurNumber` whenever a valid box size exists. -/
theorem modifiedSchurNumber_pos_of_exists {d j r k : ℕ}
    (h : ∃ N, IsLatticeSchurRamsey d j r k N) :
    0 < modifiedSchurNumber d j r k :=
  (isLatticeSchurRamsey_modifiedSchurNumber_of_exists h).1

/-- Whenever a valid box size exists, `modifiedSchurNumber d j r k` is the least element of
`{N : ℕ | IsLatticeSchurRamsey d j r k N}`. -/
theorem isLeast_modifiedSchurNumber_of_exists {d j r k : ℕ}
    (h : ∃ N, IsLatticeSchurRamsey d j r k N) :
    IsLeast {N : ℕ | IsLatticeSchurRamsey d j r k N} (modifiedSchurNumber d j r k) :=
  ⟨isLatticeSchurRamsey_modifiedSchurNumber_of_exists h, fun _ hN ↦ Nat.sInf_le hN⟩

/-- Conditional threshold characterization of `modifiedSchurNumber`. -/
theorem modifiedSchurNumber_le_iff_of_exists {d j r k N : ℕ}
    (h : ∃ M, IsLatticeSchurRamsey d j r k M) :
    modifiedSchurNumber d j r k ≤ N ↔ IsLatticeSchurRamsey d j r k N :=
  ⟨fun hle ↦ (isLatticeSchurRamsey_modifiedSchurNumber_of_exists h).mono_N hle,
    fun hN ↦ Nat.sInf_le hN⟩

/-- Conditional strict lower-bound characterization of `modifiedSchurNumber`. -/
theorem lt_modifiedSchurNumber_iff_of_exists {d j r k N : ℕ}
    (h : ∃ M, IsLatticeSchurRamsey d j r k M) :
    N < modifiedSchurNumber d j r k ↔ ¬ IsLatticeSchurRamsey d j r k N := by
  rw [← not_le, modifiedSchurNumber_le_iff_of_exists h]

/-- The maximal-rank modified Schur number `S^*_d(r,k) = S_{d,d}(r,k)`. -/
noncomputable def maxModifiedSchurNumber (d r k : ℕ) : ℕ :=
  modifiedSchurNumber d d r k

/-- Definitional unfolding of `maxModifiedSchurNumber`. -/
lemma maxModifiedSchurNumber_def (d r k : ℕ) :
    maxModifiedSchurNumber d r k = modifiedSchurNumber d d r k := by rfl

end ModifiedSchurNumbers

end Papers.arxiv_2112_03127
