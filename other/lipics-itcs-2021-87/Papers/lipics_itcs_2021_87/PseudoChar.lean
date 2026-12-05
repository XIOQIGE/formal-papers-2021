module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neta Dafni, Yuval Filmus, Noam Lifshitz,
   Nathan Lindzey, and Marc Vinyals, "Complexity Measures on the Symmetric Group and Beyond",
   lipics-itcs-2021-87, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.87. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Papers.lipics_itcs_2021_87.ClassicalMeasures

import CslibFrontier.Foundations.BooleanAnalysis.Degree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pseudo-Characters on `S_n`

This file defines degree-`m` pseudo-characters on `S_n = Equiv.Perm (Fin n)` and proves the
two structural building blocks used in the sensitivity theorem on `S_n`:

* **Step A** (`permInner_eq_zero_of_mem_permLowDegree`): every function of degree at most
  `m - 1` (`m ≥ 1`) is orthogonal to every degree-`m` pseudo-character;
* **Step B** (`permLowDegree_le_sup_pseudoCharSpan`): whenever `1 ≤ m` and `2 * m ≤ n`,
  `permLowDegree ℝ n m ≤ permLowDegree ℝ n (m - 1) ⊔ pseudoCharSpan n m`.
-/

public section

namespace Papers.lipics_itcs_2021_87

open Finset

/-- Unnormalized inner product on real-valued functions on `Equiv.Perm (Fin n)`. -/
@[expose] def permInner {n : ℕ} (f g : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  ∑ π : Equiv.Perm (Fin n), f π * g π

/-- Sum formula for `permInner`. -/
theorem permInner_eq {n : ℕ} (f g : Equiv.Perm (Fin n) → ℝ) :
    permInner f g = ∑ π : Equiv.Perm (Fin n), f π * g π := rfl

/-- A family of `m` pairwise disjoint transpositions `(a r, b r)` in `Fin n`. -/
@[expose] def IsDisjointSwaps {n m : ℕ} (a b : Fin m → Fin n) : Prop :=
  (∀ r, a r ≠ b r) ∧
    Pairwise fun r s ↦ Disjoint ({a r, b r} : Finset (Fin n)) {a s, b s}

/-- The family of permutations `r ↦ Equiv.swap (a r) (b r)`. -/
@[expose] def swapFamily {n m : ℕ} (a b : Fin m → Fin n) : Fin m → Equiv.Perm (Fin n) :=
  fun r ↦ Equiv.swap (a r) (b r)

/-- Evaluation formula for `swapFamily`. -/
theorem swapFamily_apply {n m : ℕ} (a b : Fin m → Fin n) (r : Fin m) :
    swapFamily a b r = Equiv.swap (a r) (b r) := rfl

/-- Disjoint transposition pairs yield permutations with pairwise disjoint supports. -/
theorem IsDisjointSwaps.pairwise_disjoint_support {n m : ℕ} {a b : Fin m → Fin n}
    (h : IsDisjointSwaps a b) :
    Pairwise fun r s ↦ Disjoint (swapFamily a b r).support (swapFamily a b s).support := by
  intro r s hrs
  refine (h.2 hrs).mono ?_ ?_
  · intro x hx
    simp only [swapFamily, Equiv.Perm.mem_support, Equiv.swap_apply_def] at hx
    by_cases h1 : x = a r
    · simp [h1]
    · by_cases h2 : x = b r
      · simp [h2]
      · simp [h1, h2] at hx
  · intro x hx
    simp only [swapFamily, Equiv.Perm.mem_support, Equiv.swap_apply_def] at hx
    by_cases h1 : x = a s
    · simp [h1]
    · by_cases h2 : x = b s
      · simp [h2]
      · simp [h1, h2] at hx

/-- The degree-`m` pseudo-character associated to base permutation `π` and `m` disjoint
transpositions `(a r, b r)`. -/
@[expose] def pseudoChar {n m : ℕ} (π : Equiv.Perm (Fin n))
    (a b : Fin m → Fin n) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ y : Cslib.BitString m,
    if cubeEmbed π (swapFamily a b) y = σ then Cslib.BitString.chi ℝ Finset.univ y else 0

/-- The linear span `W_m` of all degree-`m` pseudo-characters on `S_n`. -/
@[expose] def pseudoCharSpan (n m : ℕ) : Submodule ℝ (Equiv.Perm (Fin n) → ℝ) :=
  Submodule.span ℝ {g | ∃ (π : Equiv.Perm (Fin n)) (a b : Fin m → Fin n),
    IsDisjointSwaps a b ∧ g = pseudoChar π a b}

/-- Inner product of any function `f` with a pseudo-character equals the unnormalized top
Fourier coefficient of `f` restricted to the embedded `m`-cube. -/
theorem permInner_pseudoChar {n m : ℕ} (f : Equiv.Perm (Fin n) → ℝ)
    (π : Equiv.Perm (Fin n)) (a b : Fin m → Fin n) :
    permInner f (pseudoChar π a b) =
      ∑ y : Cslib.BitString m,
        f (cubeEmbed π (swapFamily a b) y) * Cslib.BitString.chi ℝ Finset.univ y := by
  simp only [permInner, pseudoChar, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single (cubeEmbed π (swapFamily a b) y)]
  · simp
  · intro σ _ hσ
    simp [Ne.symm hσ]
  · intro h; exact absurd (mem_univ _) h

/-- Inner product with a pseudo-character expressed via `Cslib.BitString.fourierCoeff`. -/
theorem permInner_pseudoChar_eq_fourierCoeff {n m : ℕ} (f : Equiv.Perm (Fin n) → ℝ)
    (π : Equiv.Perm (Fin n)) (a b : Fin m → Fin n) :
    permInner f (pseudoChar π a b) =
      (2 ^ m : ℝ) * Cslib.BitString.fourierCoeff
        (fun y ↦ f (cubeEmbed π (swapFamily a b) y)) Finset.univ := by
  rw [permInner_pseudoChar, Cslib.BitString.fourierCoeff, Finset.expect_eq_sum_div_card]
  have hcard : (Finset.univ : Finset (Cslib.BitString m)).card = 2 ^ m := by
    simp [Cslib.BitString]
  rw [hcard]
  have hpos : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hpos]

/-- Linearity of `permInner f ·` on a span. -/
theorem permInner_eq_zero_of_mem_span {n : ℕ} {S : Set (Equiv.Perm (Fin n) → ℝ)}
    {f g : Equiv.Perm (Fin n) → ℝ} (hS : ∀ h ∈ S, permInner f h = 0)
    (hg : g ∈ Submodule.span ℝ S) : permInner f g = 0 := by
  induction hg using Submodule.span_induction with
  | mem h hh => exact hS h hh
  | zero => simp [permInner]
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    simp only [permInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact by rw [show ∑ π, f π * g₁ π = 0 from ih₁, show ∑ π, f π * g₂ π = 0 from ih₂, add_zero]
  | smul c g₁ _ ih =>
    simp only [permInner, Pi.smul_apply, smul_eq_mul]
    have hmul : ∑ π, f π * (c * g₁ π) = c * ∑ π, f π * g₁ π := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ ↦ by ring
    rw [hmul, show ∑ π, f π * g₁ π = 0 from ih, mul_zero]

/-- **Step A (Orthogonality)**: Every function of degree at most `m - 1` (`m ≥ 1`) is
orthogonal to every degree-`m` pseudo-character. -/
theorem permInner_eq_zero_of_mem_permLowDegree {n m : ℕ} (hm : 1 ≤ m)
    {g h : Equiv.Perm (Fin n) → ℝ} (hg : g ∈ permLowDegree ℝ n (m - 1))
    (hh : h ∈ pseudoCharSpan n m) : permInner g h = 0 := by
  refine permInner_eq_zero_of_mem_span (fun p hp ↦ ?_) hh
  obtain ⟨π, a, b, hdisj, rfl⟩ := hp
  rw [permInner_pseudoChar_eq_fourierCoeff]
  have hlow : (fun y : Cslib.BitString m ↦ g (cubeEmbed π (swapFamily a b) y)) ∈
      Cslib.BitString.lowDegree ℝ (Fin m) (m - 1) :=
    comp_cubeEmbed_mem_lowDegree π hdisj.pairwise_disjoint_support hg
  have hzero : Cslib.BitString.fourierCoeff
      (fun y : Cslib.BitString m ↦ g (cubeEmbed π (swapFamily a b) y)) Finset.univ = 0 := by
    rw [Cslib.BitString.mem_lowDegree_iff_fourierCoeff_eq_zero] at hlow
    exact hlow Finset.univ (by simp; omega)
  rw [hzero, mul_zero]

/-! ## Step B helpers -/

/-- The alternating matrix product `∏ r, (X_{row r, col (α r)} - X_{row' r, col (α r)})`
equals the sum of pseudo-characters over permutations mapping `row r ↦ col (α r)`. -/
private theorem alternating_prod_eq_sum_pseudoChar {n m : ℕ}
    {row col row' : Fin m → Fin n}
    (hrow : Function.Injective row) (hrow' : Function.Injective row')
    (hdisj : ∀ r s, row' r ≠ row s) (α : Equiv.Perm (Fin m)) :
    (fun σ : Equiv.Perm (Fin n) ↦
      ∏ r : Fin m, (permMatrix ℝ σ (row r, col (α r)) - permMatrix ℝ σ (row' r, col (α r)))) =
    ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ ∀ r : Fin m, π (row r) = col (α r)),
      pseudoChar π row row' := by
  classical
  have hswaps : IsDisjointSwaps row row' := by
    refine ⟨fun r ↦ (hdisj r r).symm, fun r s hrs ↦ ?_⟩
    dsimp only
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_insert, mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact hrs (hrow h)
    · exact hdisj s r h.symm
    · exact hdisj r s h
    · exact hrs (hrow' h)
  have hsupp := hswaps.pairwise_disjoint_support
  have hrow_mem : ∀ r : Fin m, row r ∈ (swapFamily row row' r).support := fun r ↦ by
    simp only [swapFamily, Equiv.Perm.mem_support, Equiv.swap_apply_left]
    exact hdisj r r
  have hrow'_mem : ∀ r : Fin m, row' r ∈ (swapFamily row row' r).support := fun r ↦ by
    simp only [swapFamily, Equiv.Perm.mem_support, Equiv.swap_apply_right]
    exact (hdisj r r).symm
  funext σ
  rw [Finset.sum_apply]
  by_cases hmatch : ∀ r : Fin m, σ (row r) = col (α r) ∨ σ (row' r) = col (α r)
  · let y₀ : Cslib.BitString m := fun r ↦ decide (σ (row' r) = col (α r))
    let π₀ : Equiv.Perm (Fin n) := σ * (disjointProd (swapFamily row row') y₀)⁻¹
    have hπ₀_eval : ∀ r : Fin m, π₀ (row r) = col (α r) := by
      intro r
      have hdisj_r : disjointProd (swapFamily row row') y₀ (if y₀ r then row' r else row r) =
          row r := by
        cases hy : y₀ r
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [disjointProd_apply_of_mem hsupp y₀ (hrow_mem r), hy]
          rfl
        · simp only [↓reduceIte]
          rw [disjointProd_apply_of_mem hsupp y₀ (hrow'_mem r), hy]
          simp [swapFamily]
      have hinv_r : (disjointProd (swapFamily row row') y₀)⁻¹ (row r) =
          if y₀ r then row' r else row r := by
        conv_lhs => rw [← hdisj_r]
        exact Equiv.symm_apply_apply _ _
      simp only [π₀, Equiv.Perm.mul_apply, hinv_r]
      cases hy : y₀ r
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hnot' : σ (row' r) ≠ col (α r) := by simpa [y₀] using hy
        exact (hmatch r).resolve_right hnot'
      · simp only [↓reduceIte]
        simpa [y₀] using hy
    have hLHS : ∏ r : Fin m,
        (permMatrix ℝ σ (row r, col (α r)) - permMatrix ℝ σ (row' r, col (α r))) =
        Cslib.BitString.chi ℝ Finset.univ y₀ := by
      simp only [Cslib.BitString.chi]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      cases hy : y₀ r
      · have hnot' : σ (row' r) ≠ col (α r) := by simpa [y₀] using hy
        have hyes : σ (row r) = col (α r) := (hmatch r).resolve_right hnot'
        simp [permMatrix_apply, hyes, hnot']
      · have hyes' : σ (row' r) = col (α r) := by simpa [y₀] using hy
        have hnot : σ (row r) ≠ col (α r) := fun h ↦
          hdisj r r (σ.injective (hyes'.trans h.symm))
        simp [permMatrix_apply, hyes', hnot]
    rw [hLHS]
    have hπ₀_mem : π₀ ∈ Finset.univ.filter
        (fun π : Equiv.Perm (Fin n) ↦ ∀ r : Fin m, π (row r) = col (α r)) :=
      mem_filter.mpr ⟨mem_univ _, hπ₀_eval⟩
    have hy_uniq : ∀ (π : Equiv.Perm (Fin n)) (y : Cslib.BitString m),
        (∀ r : Fin m, π (row r) = col (α r)) →
        cubeEmbed π (swapFamily row row') y = σ → y = y₀ := by
      intro π y hπ_eval hcube
      funext r
      have h1 : σ (row' r) = π (disjointProd (swapFamily row row') y (row' r)) := by
        rw [← hcube, cubeEmbed_apply, Equiv.Perm.mul_apply]
      rw [disjointProd_apply_of_mem hsupp y (hrow'_mem r)] at h1
      cases hyr : y r
      · rw [hyr] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        have hne' : σ (row' r) ≠ col (α r) := by
          rw [h1, ← hπ_eval r]
          exact fun h ↦ hdisj r r (π.injective h)
        simp [y₀, hne']
      · rw [hyr] at h1
        simp only [↓reduceIte, swapFamily, Equiv.swap_apply_right, hπ_eval r] at h1
        simp [y₀, h1]
    rw [Finset.sum_eq_single π₀]
    · simp only [pseudoChar]
      rw [Finset.sum_eq_single y₀]
      · have heq : cubeEmbed π₀ (swapFamily row row') y₀ = σ := by simp [cubeEmbed_apply, π₀]
        simp [heq]
      · intro y _ hy
        have hne : cubeEmbed π₀ (swapFamily row row') y ≠ σ :=
          fun hcube ↦ hy (hy_uniq π₀ y hπ₀_eval hcube)
        simp [hne]
      · intro h; exact absurd (mem_univ _) h
    · intro π hπ hπne
      simp only [pseudoChar]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hne : cubeEmbed π (swapFamily row row') y ≠ σ := by
        intro hcube
        have hy_eq : y = y₀ := hy_uniq π y (mem_filter.mp hπ).2 hcube
        rw [hy_eq] at hcube
        apply hπne
        have hπ_eq : π = σ * (disjointProd (swapFamily row row') y₀)⁻¹ := by
          rw [← hcube, cubeEmbed_apply, mul_inv_cancel_right]
        exact hπ_eq
      simp [hne]
    · intro h; exact absurd hπ₀_mem h
  · push Not at hmatch
    obtain ⟨r₀, hr1, hr2⟩ := hmatch
    have hLHS : ∏ r : Fin m,
        (permMatrix ℝ σ (row r, col (α r)) - permMatrix ℝ σ (row' r, col (α r))) = 0 :=
      Finset.prod_eq_zero (mem_univ r₀) (by simp [permMatrix_apply, hr1, hr2])
    rw [hLHS]
    symm
    refine Finset.sum_eq_zero fun π hπ ↦ ?_
    have hπ_eval : ∀ r : Fin m, π (row r) = col (α r) := (mem_filter.mp hπ).2
    simp only [pseudoChar]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hne : cubeEmbed π (swapFamily row row') y ≠ σ := by
      intro hcube
      cases hy : y r₀
      · have h1 : σ (row r₀) = π (disjointProd (swapFamily row row') y (row r₀)) := by
          rw [← hcube, cubeEmbed_apply, Equiv.Perm.mul_apply]
        rw [disjointProd_apply_of_mem hsupp y (hrow_mem r₀), hy] at h1
        simp only [Bool.false_eq_true, ↓reduceIte, hπ_eval r₀] at h1
        exact hr1 h1
      · have h1 : σ (row' r₀) = π (disjointProd (swapFamily row row') y (row' r₀)) := by
          rw [← hcube, cubeEmbed_apply, Equiv.Perm.mul_apply]
        rw [disjointProd_apply_of_mem hsupp y (hrow'_mem r₀), hy] at h1
        simp only [↓reduceIte, swapFamily, Equiv.swap_apply_right, hπ_eval r₀] at h1
        exact hr2 h1
    simp [hne]

/-- Number of injective functions from `Fin k` to `Fin (n - 2 * m + k)` as a real number. -/
private noncomputable def injCount (n m k : ℕ) : ℝ :=
  (Fintype.card {f : Fin k → Fin (n - 2 * m + k) // Function.Injective f} : ℝ)

private theorem injCount_pos (n m k : ℕ) : 0 < injCount n m k := by
  have hne : Nonempty {f : Fin k → Fin (n - 2 * m + k) // Function.Injective f} :=
    ⟨⟨Fin.castLE (Nat.le_add_left k (n - 2 * m)), Fin.castLE_injective _⟩⟩
  have hpos : 0 < Fintype.card {f : Fin k → Fin (n - 2 * m + k) // Function.Injective f} :=
    Fintype.card_pos
  exact Nat.cast_pos.mpr hpos

/-- Positive-definite kernel matrix `K(α, β) = ∑_{A : α|_A = β|_A} injCount n m |A|` on `S_m`. -/
private noncomputable def permKernel (n m : ℕ) :
    Matrix (Equiv.Perm (Fin m)) (Equiv.Perm (Fin m)) ℝ :=
  fun α β ↦ ∑ A : Finset (Fin m), if ∀ r ∈ A, α r = β r then injCount n m A.card else 0

private theorem permKernel_symm (n m : ℕ) (α β : Equiv.Perm (Fin m)) :
    permKernel n m α β = permKernel n m β α := by
  simp only [permKernel]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  refine if_congr ?_ rfl rfl
  exact forall₂_congr fun r _ ↦ eq_comm

/-- For `2 * m ≤ n`, `permKernel n m` is positive definite, hence `mulVecLin` is surjective. -/
private theorem permKernel_surjective (n m : ℕ) :
    Function.Surjective (Matrix.mulVecLin (permKernel n m)) := by
  classical
  refine LinearMap.injective_iff_surjective.mp ?_
  rw [injective_iff_map_eq_zero]
  intro v hv
  let term (A : Finset (Fin m)) (α β : Equiv.Perm (Fin m)) : ℝ :=
    if ∀ r ∈ A, α r = β r then v α * v β else 0
  have hquad0 : ∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m),
      v α * permKernel n m α β * v β = 0 := by
    have h1 : ∀ α, ∑ β, v α * permKernel n m α β * v β =
        v α * (Matrix.mulVecLin (permKernel n m) v α) := fun α ↦ by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ by ring
    simp_rw [h1, hv]
    simp
  have hA_nonneg : ∀ A : Finset (Fin m),
      0 ≤ ∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m), term A α β := by
    intro A
    have hsq : (∑ ρ : A → Fin m,
        (∑ α ∈ Finset.univ.filter (fun α : Equiv.Perm (Fin m) ↦ ∀ r : A, α r.1 = ρ r),
          v α) ^ 2) =
      ∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m), term A α β := by
      have hpow : ∀ ρ : A → Fin m,
          (∑ α ∈ Finset.univ.filter (fun α : Equiv.Perm (Fin m) ↦ ∀ r : A, α r.1 = ρ r),
            v α) ^ 2 =
          ∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m),
            if (∀ r : A, α r.1 = ρ r) ∧ (∀ r : A, β r.1 = ρ r) then v α * v β else 0 := by
        intro ρ
        rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        by_cases hα : ∀ r : A, α r.1 = ρ r
        · simp only [eq_true hα, ↓reduceIte, true_and, Finset.sum_filter]
        · simp only [eq_false hα, ↓reduceIte, false_and, Finset.sum_const_zero]
      simp_rw [hpow]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [term]
      by_cases hαβ : ∀ r ∈ A, α r = β r
      · simp only [eq_true hαβ, ↓reduceIte]
        let ρ₀ : A → Fin m := fun r ↦ α r.1
        rw [Finset.sum_eq_single ρ₀]
        · have hcond : (∀ r : A, α r.1 = ρ₀ r) ∧ (∀ r : A, β r.1 = ρ₀ r) :=
            ⟨fun _ ↦ rfl, fun r ↦ (hαβ r.1 r.2).symm⟩
          simp only [eq_true hcond, ↓reduceIte]
        · intro ρ _ hρne
          have hnot : ¬((∀ r : A, α r.1 = ρ r) ∧ (∀ r : A, β r.1 = ρ r)) := fun h ↦
            hρne (funext fun r ↦ (h.1 r).symm)
          simp only [eq_false hnot, ↓reduceIte]
        · intro h; exact absurd (mem_univ ρ₀) h
      · simp only [eq_false hαβ, ↓reduceIte]
        refine Finset.sum_eq_zero fun ρ _ ↦ ?_
        have hnot : ¬((∀ r : A, α r.1 = ρ r) ∧ (∀ r : A, β r.1 = ρ r)) := fun h ↦
          hαβ fun r hr ↦ (h.1 ⟨r, hr⟩).trans (h.2 ⟨r, hr⟩).symm
        simp only [eq_false hnot, ↓reduceIte]
    rw [← hsq]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrearr : (∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m),
        v α * permKernel n m α β * v β) =
      ∑ A : Finset (Fin m), injCount n m A.card *
        (∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m), term A α β) := by
    have hstep : ∀ α β : Equiv.Perm (Fin m), v α * permKernel n m α β * v β =
        ∑ A : Finset (Fin m), injCount n m A.card * term A α β := fun α β ↦ by
      simp only [permKernel, term, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      split_ifs <;> ring
    simp_rw [hstep]
    have h1 : (∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m),
        ∑ A : Finset (Fin m), injCount n m A.card * term A α β) =
        ∑ α : Equiv.Perm (Fin m), ∑ A : Finset (Fin m),
          ∑ β : Equiv.Perm (Fin m), injCount n m A.card * term A α β :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
  have huniv_term : injCount n m m * ∑ α : Equiv.Perm (Fin m), v α ^ 2 =
      injCount n m (Finset.univ : Finset (Fin m)).card *
        (∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m), term Finset.univ α β) := by
    have hcu : (Finset.univ : Finset (Fin m)).card = m := by simp
    rw [hcu]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_eq_single α]
    · simp [term, sq]
    · intro β _ hβ
      have hnot : ¬∀ r ∈ (Finset.univ : Finset (Fin m)), α r = β r := fun h ↦
        hβ (Equiv.ext fun r ↦ (h r (mem_univ r)).symm)
      simp only [term, eq_false hnot, ↓reduceIte]
    · intro h; exact absurd (mem_univ α) h
  have hle : injCount n m m * ∑ α : Equiv.Perm (Fin m), v α ^ 2 ≤ 0 := by
    rw [← hquad0, hrearr, huniv_term]
    exact Finset.single_le_sum
      (f := fun A : Finset (Fin m) ↦ injCount n m A.card *
        (∑ α : Equiv.Perm (Fin m), ∑ β : Equiv.Perm (Fin m), term A α β))
      (fun A _ ↦ mul_nonneg (injCount_pos n m A.card).le (hA_nonneg A))
      (mem_univ Finset.univ)
  have hsum_le : ∑ α : Equiv.Perm (Fin m), v α ^ 2 ≤ 0 := by
    have hc : 0 < injCount n m m := injCount_pos n m m
    nlinarith
  funext α
  have hsq0 : v α ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun β ↦ v β ^ 2) (fun β _ ↦ sq_nonneg (v β))
      (mem_univ α)).trans hsum_le
  have h0 : v α = 0 := by nlinarith [sq_nonneg (v α)]
  exact h0

/-- The finite set of injective maps `row' : Fin m → Fin n` disjoint from `range row`. -/
private noncomputable def disjointInjs {n m : ℕ} (row : Fin m → Fin n) :
    Finset (Fin m → Fin n) :=
  @Finset.filter _ (fun row' : Fin m → Fin n ↦ Function.Injective row' ∧ ∀ r s, row' r ≠ row s)
    (Classical.decPred _) Finset.univ

private theorem mem_disjointInjs {n m : ℕ} {row row' : Fin m → Fin n} :
    row' ∈ disjointInjs row ↔ Function.Injective row' ∧ ∀ r s, row' r ≠ row s := by
  simp [disjointInjs]

/-- Counting sum over injective `row'` avoiding `range row` for a fixed subset `A ⊆ Fin m`. -/
private theorem sum_injs_prod_compl {n m : ℕ} (h2m : 2 * m ≤ n)
    {row col : Fin m → Fin n} (hrow : Function.Injective row) (hcol : Function.Injective col)
    (α : Equiv.Perm (Fin m)) (A : Finset (Fin m)) :
    (∑ row' ∈ disjointInjs row, fun σ : Equiv.Perm (Fin n) ↦
      ∏ r ∈ Aᶜ, permMatrix ℝ σ (row' r, col (α r))) =
    injCount n m A.card •
      (fun σ : Equiv.Perm (Fin n) ↦
        ∏ r ∈ Aᶜ, (1 - ∑ s : Fin m, permMatrix ℝ σ (row s, col (α r)))) := by
  classical
  funext σ
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ row' : Fin m → Fin n,
      (∏ r ∈ Aᶜ, permMatrix ℝ σ (row' r, col (α r))) =
        if ∀ r ∈ Aᶜ, row' r = σ.symm (col (α r)) then (1 : ℝ) else 0 := by
    intro row'
    by_cases h : ∀ r ∈ Aᶜ, row' r = σ.symm (col (α r))
    · simp only [eq_true h, ↓reduceIte]
      refine Finset.prod_eq_one fun r hr ↦ ?_
      have heq : σ (row' r) = col (α r) := by rw [h r hr, Equiv.apply_symm_apply]
      simp [permMatrix_apply, heq]
    · simp only [eq_false h, ↓reduceIte]
      push Not at h
      obtain ⟨r, hr, hne⟩ := h
      refine Finset.prod_eq_zero hr ?_
      have hne' : σ (row' r) ≠ col (α r) := fun heq ↦
        hne (by rw [← heq, Equiv.symm_apply_apply])
      simp [permMatrix_apply, hne']
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have hRHS_ind : (∏ r ∈ Aᶜ, (1 - ∑ s : Fin m, permMatrix ℝ σ (row s, col (α r)))) =
      if ∀ r ∈ Aᶜ, ∀ s : Fin m, σ (row s) ≠ col (α r) then (1 : ℝ) else 0 := by
    by_cases havoid : ∀ r ∈ Aᶜ, ∀ s : Fin m, σ (row s) ≠ col (α r)
    · simp only [eq_true havoid, ↓reduceIte]
      refine Finset.prod_eq_one fun r hr ↦ ?_
      have h0 : ∑ s : Fin m, permMatrix ℝ σ (row s, col (α r)) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by simp [permMatrix_apply, havoid r hr s]
      simp [h0]
    · simp only [eq_false havoid, ↓reduceIte]
      push Not at havoid
      obtain ⟨r, hr, s₀, hs₀⟩ := havoid
      refine Finset.prod_eq_zero hr ?_
      have h1 : ∑ s : Fin m, permMatrix ℝ σ (row s, col (α r)) = 1 := by
        rw [Finset.sum_eq_single s₀]
        · simp [permMatrix_apply, hs₀]
        · intro s _ hs
          have hne : σ (row s) ≠ col (α r) := fun h ↦
            hs (hrow (σ.injective (h.trans hs₀.symm)))
          simp [permMatrix_apply, hne]
        · intro h; exact absurd (mem_univ s₀) h
      simp [h1]
  rw [hRHS_ind]
  by_cases havoid : ∀ r ∈ Aᶜ, ∀ s : Fin m, σ (row s) ≠ col (α r)
  · simp only [eq_true havoid, ↓reduceIte, mul_one]
    let target : Finset (Fin n) :=
      Finset.univ \ (Finset.univ.image row ∪ Aᶜ.image fun r ↦ σ.symm (col (α r)))
    have hdisj_union : Disjoint (Finset.univ.image row)
        (Aᶜ.image fun r ↦ σ.symm (col (α r))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨s, -, rfl⟩ := mem_image.mp hx1
      obtain ⟨r, hr, heq⟩ := mem_image.mp hx2
      exact havoid r hr s (by rw [← heq, Equiv.apply_symm_apply])
    have htarget_card : target.card = n - 2 * m + A.card := by
      have h1 : (Finset.univ.image row).card = m := by
        rw [Finset.card_image_of_injective _ hrow, Finset.card_univ, Fintype.card_fin]
      have h2 : (Aᶜ.image fun r ↦ σ.symm (col (α r))).card = Aᶜ.card :=
        Finset.card_image_of_injective _ (σ.symm.injective.comp (hcol.comp α.injective))
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hdisj_union, h1, h2, Finset.card_compl, Fintype.card_fin]
      have hAle : A.card ≤ m := (Finset.card_le_univ A).trans_eq (Fintype.card_fin m)
      omega
    let goodInjs := (disjointInjs row).filter fun row' ↦ ∀ r ∈ Aᶜ, row' r = σ.symm (col (α r))
    let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (by simp)).symm
    let eT : target ≃ Fin (n - 2 * m + A.card) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, htarget_card])
    let bij : goodInjs ≃
        {f : Fin A.card → Fin (n - 2 * m + A.card) // Function.Injective f} := {
      toFun := fun ⟨row', hrow'⟩ ↦ by
        obtain ⟨hInjs, hfix⟩ := mem_filter.mp hrow'
        obtain ⟨hrow'inj, hdisj'⟩ := mem_disjointInjs.mp hInjs
        refine ⟨fun j ↦ eT ⟨row' (eA j).1, ?_⟩, fun j₁ j₂ hj ↦ ?_⟩
        · refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
          simp only [mem_union, mem_image, mem_univ, true_and, not_or, not_exists]
          refine ⟨fun s hs ↦ hdisj' (eA j).1 s hs.symm, fun r ⟨hr, heq⟩ ↦ ?_⟩
          have hnotA : r ∉ A := mem_compl.mp hr
          have heq' : row' r = row' (eA j).1 := (hfix r hr).trans heq
          exact hnotA (hrow'inj heq' ▸ (eA j).2)
        · exact eA.injective
            (Subtype.ext (hrow'inj (congrArg (fun x : target ↦ x.1) (eT.injective hj))))
      invFun := fun ⟨f, hf⟩ ↦ by
        let row' : Fin m → Fin n := fun r ↦
          if hr : r ∈ A then (eT.symm (f (eA.symm ⟨r, hr⟩))).1
          else σ.symm (col (α r))
        have hrow'mem : row' ∈ goodInjs := by
          refine mem_filter.mpr ⟨mem_disjointInjs.mpr ⟨?_, ?_⟩, ?_⟩
          · intro r₁ r₂ hr12
            simp only [row'] at hr12
            by_cases h1 : r₁ ∈ A <;> by_cases h2 : r₂ ∈ A
            · simp only [h1, h2, ↓reduceDIte] at hr12
              have h3 := hf (eT.symm.injective (Subtype.ext hr12))
              exact congrArg (fun x : A ↦ x.1) (eA.symm.injective h3)
            · simp only [h1, h2, ↓reduceDIte] at hr12
              have ht := (mem_sdiff.mp (eT.symm (f (eA.symm ⟨r₁, h1⟩))).2).2
              exact absurd (mem_union_right _
                (mem_image.mpr ⟨r₂, mem_compl.mpr h2, hr12.symm⟩)) ht
            · simp only [h1, h2, ↓reduceDIte] at hr12
              have ht := (mem_sdiff.mp (eT.symm (f (eA.symm ⟨r₂, h2⟩))).2).2
              exact absurd (mem_union_right _
                (mem_image.mpr ⟨r₁, mem_compl.mpr h1, hr12⟩)) ht
            · simp only [h1, h2, ↓reduceDIte] at hr12
              exact α.injective (hcol (σ.symm.injective hr12))
          · intro r s hrs
            simp only [row'] at hrs
            by_cases hr : r ∈ A
            · simp only [hr, ↓reduceDIte] at hrs
              have ht := (mem_sdiff.mp (eT.symm (f (eA.symm ⟨r, hr⟩))).2).2
              exact absurd (mem_union_left _ (mem_image_of_mem row (mem_univ s))) (hrs ▸ ht)
            · simp only [hr, ↓reduceDIte] at hrs
              exact havoid r (mem_compl.mpr hr) s (by rw [← hrs, Equiv.apply_symm_apply])
          · intro r hr
            have hnotA : r ∉ A := mem_compl.mp hr
            simp [row', hnotA]
        exact ⟨row', hrow'mem⟩
      left_inv := fun ⟨row', hrow'⟩ ↦ by
        obtain ⟨_, hfix⟩ := mem_filter.mp hrow'
        refine Subtype.ext (funext fun r ↦ ?_)
        by_cases hr : r ∈ A
        · simp [hr]
        · simp [hr, hfix r (mem_compl.mpr hr)]
      right_inv := fun ⟨f, hf⟩ ↦ by
        refine Subtype.ext (funext fun j ↦ ?_)
        simp [(eA j).2]
    }
    have hcard_eq : goodInjs.card =
        Fintype.card {f : Fin A.card → Fin (n - 2 * m + A.card) // Function.Injective f} := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr bij
    have heq_filter : ((disjointInjs row).filter
        fun row' ↦ ∀ r ∈ Aᶜ, row' r = σ.symm (col (α r))).card = goodInjs.card := by
      congr 1
    rw [heq_filter, hcard_eq, injCount]
  · simp only [eq_false havoid, ↓reduceIte, mul_zero]
    have hemp : (disjointInjs row).filter
        (fun row' ↦ ∀ r ∈ Aᶜ, row' r = σ.symm (col (α r))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro row' hrow' hfix
      obtain ⟨_, hdisj'⟩ := mem_disjointInjs.mp hrow'
      push Not at havoid
      obtain ⟨r, hr, s, hrs⟩ := havoid
      exact hdisj' r s (by rw [hfix r hr, ← hrs, Equiv.symm_apply_apply])
    rw [hemp, Finset.card_empty, Nat.cast_zero]

/-- **Step B**: Whenever `1 ≤ m` and `2 * m ≤ n`, `permLowDegree ℝ n m` is contained in
`permLowDegree ℝ n (m - 1) ⊔ pseudoCharSpan n m`. -/
theorem permLowDegree_le_sup_pseudoCharSpan {n m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ n) :
    permLowDegree ℝ n m ≤ permLowDegree ℝ n (m - 1) ⊔ pseudoCharSpan n m := by
  classical
  rw [permLowDegree_eq_span, Submodule.span_le]
  rintro _ ⟨S, hS, rfl⟩
  have hS_le : S.card ≤ m := hS
  by_cases hlt : S.card ≤ m - 1
  · exact Submodule.mem_sup_left (permMonomial_mem_permLowDegree hlt)
  have hScard : S.card = m := by omega
  by_cases hvalid :
      (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q) ∧ (∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p = q)
  · let eS : Fin m ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
    let row : Fin m → Fin n := fun r ↦ (eS r).1.1
    let col : Fin m → Fin n := fun r ↦ (eS r).1.2
    have hrow : Function.Injective row := fun r s hrs ↦
      eS.injective (Subtype.ext (hvalid.1 _ (eS r).2 _ (eS s).2 hrs))
    have hcol : Function.Injective col := fun r s hcs ↦
      eS.injective (Subtype.ext (hvalid.2 _ (eS r).2 _ (eS s).2 hcs))
    let M (β : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) → ℝ :=
      permMonomial ℝ (Finset.univ.image fun r : Fin m ↦ (row r, col (β r)))
    have hM1 : M 1 = permMonomial ℝ S := by
      simp only [M]
      congr 1
      ext p
      simp only [mem_image, mem_univ, true_and, Equiv.Perm.one_apply]
      constructor
      · rintro ⟨r, rfl⟩; exact (eS r).2
      · intro hp
        refine ⟨eS.symm ⟨p, hp⟩, ?_⟩
        simp only [row, col, Equiv.apply_symm_apply]
    let G (α : Equiv.Perm (Fin m)) (row' : Fin m → Fin n) : Equiv.Perm (Fin n) → ℝ :=
      fun σ ↦ ∏ r : Fin m,
        (permMatrix ℝ σ (row r, col (α r)) - permMatrix ℝ σ (row' r, col (α r)))
    let sumG (α : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) → ℝ :=
      ∑ row' ∈ disjointInjs row, G α row'
    have hsumG_mem : ∀ α, sumG α ∈ pseudoCharSpan n m := by
      intro α
      refine Submodule.sum_mem _ fun row' hrow' ↦ ?_
      obtain ⟨hrow'inj, hdisj⟩ := mem_disjointInjs.mp hrow'
      have heq := alternating_prod_eq_sum_pseudoChar (col := col) hrow hrow'inj hdisj α
      change (fun σ ↦ _) ∈ pseudoCharSpan n m
      rw [heq]
      refine Submodule.sum_mem _ fun π _ ↦ Submodule.subset_span ?_
      refine ⟨π, row, row', ⟨fun r ↦ (hdisj r r).symm, fun r s hrs ↦ ?_⟩, rfl⟩
      dsimp only
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_insert, mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact hrs (hrow h)
      · exact hdisj s r h.symm
      · exact hdisj r s h
      · exact hrs (hrow'inj h)
    -- Congruence modulo `permLowDegree ℝ n (m - 1)`
    have hcong : ∀ α : Equiv.Perm (Fin m),
        sumG α - ∑ β : Equiv.Perm (Fin m), permKernel n m α β • M β ∈
          permLowDegree ℝ n (m - 1) := by
      intro α
      have hexpandG : ∀ row' : Fin m → Fin n,
          G α row' = ∑ A : Finset (Fin m), (-1 : ℝ) ^ (Aᶜ.card) •
            ((fun σ ↦ ∏ r ∈ A, permMatrix ℝ σ (row r, col (α r))) *
             (fun σ ↦ ∏ r ∈ Aᶜ, permMatrix ℝ σ (row' r, col (α r)))) := by
        intro row'
        funext σ
        simp only [G, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
        have hsub_add : ∀ r : Fin m,
            permMatrix ℝ σ (row r, col (α r)) - permMatrix ℝ σ (row' r, col (α r)) =
              permMatrix ℝ σ (row r, col (α r)) + (-permMatrix ℝ σ (row' r, col (α r))) :=
          fun r ↦ sub_eq_add_neg _ _
        simp_rw [hsub_add]
        rw [Finset.prod_add]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        have hcompl : Finset.univ \ A = Aᶜ := by ext r; simp
        rw [hcompl, Finset.prod_neg]
        ring
      have hsumG_eq : sumG α = ∑ A : Finset (Fin m),
          ((-1 : ℝ) ^ (Aᶜ.card) * injCount n m A.card) •
            ((fun σ ↦ ∏ r ∈ A, permMatrix ℝ σ (row r, col (α r))) *
             (fun σ ↦ ∏ r ∈ Aᶜ, (1 - ∑ s : Fin m, permMatrix ℝ σ (row s, col (α r))))) := by
        simp only [sumG]
        simp_rw [hexpandG]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        have hpull : (∑ row' ∈ disjointInjs row, (-1 : ℝ) ^ Aᶜ.card •
            ((fun σ ↦ ∏ r ∈ A, permMatrix ℝ σ (row r, col (α r))) *
             (fun σ ↦ ∏ r ∈ Aᶜ, permMatrix ℝ σ (row' r, col (α r))))) =
          (-1 : ℝ) ^ Aᶜ.card • ((fun σ ↦ ∏ r ∈ A, permMatrix ℝ σ (row r, col (α r))) *
            (∑ row' ∈ disjointInjs row, fun σ ↦ ∏ r ∈ Aᶜ, permMatrix ℝ σ (row' r, col (α r)))) := by
          rw [← Finset.smul_sum, ← Finset.mul_sum]
        rw [hpull, sum_injs_prod_compl h2m hrow hcol α A, mul_smul_comm, smul_smul]
      have hK_eq : (∑ β : Equiv.Perm (Fin m), permKernel n m α β • M β) =
          ∑ A : Finset (Fin m), injCount n m A.card •
            (∑ β ∈ Finset.univ.filter (fun β : Equiv.Perm (Fin m) ↦ ∀ r ∈ A, α r = β r),
              M β) := by
        simp only [permKernel]
        have h1 : ∀ β : Equiv.Perm (Fin m),
            (∑ A : Finset (Fin m), if ∀ r ∈ A, α r = β r then injCount n m A.card else 0) • M β =
            ∑ A : Finset (Fin m),
              (if ∀ r ∈ A, α r = β r then injCount n m A.card else 0) • M β :=
          fun β ↦ Finset.sum_smul ..
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        rw [Finset.smul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        split_ifs <;> simp
      rw [hsumG_eq, hK_eq, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun A _ ↦ ?_
      have htop_eq :
          (fun σ ↦ ∏ r ∈ A, permMatrix ℝ σ (row r, col (α r))) *
            (fun σ ↦ ∏ r ∈ Aᶜ, ∑ s : Fin m, permMatrix ℝ σ (row s, col (α r))) =
          ∑ β ∈ Finset.univ.filter (fun β : Equiv.Perm (Fin m) ↦ ∀ r ∈ A, α r = β r), M β := by
        funext σ
        simp only [Pi.mul_apply, Finset.sum_apply, M, permMonomial_apply]
        have hLHS_ind : (∏ r ∈ A, permMatrix ℝ σ (row r, col (α r))) *
            (∏ r ∈ Aᶜ, ∑ s : Fin m, permMatrix ℝ σ (row s, col (α r))) =
            if (∀ r ∈ A, σ (row r) = col (α r)) ∧
                (∀ r ∈ Aᶜ, ∃ s : Fin m, σ (row s) = col (α r)) then (1 : ℝ) else 0 := by
          have hfac1 : (∏ r ∈ A, permMatrix ℝ σ (row r, col (α r))) =
              if ∀ r ∈ A, σ (row r) = col (α r) then (1 : ℝ) else 0 := by
            simp only [permMatrix_apply]; rw [Finset.prod_boole]; convert rfl
          have hfac2 : (∏ r ∈ Aᶜ, ∑ s : Fin m, permMatrix ℝ σ (row s, col (α r))) =
              if ∀ r ∈ Aᶜ, ∃ s : Fin m, σ (row s) = col (α r) then (1 : ℝ) else 0 := by
            have hterm2 : ∀ r ∈ Aᶜ, (∑ s : Fin m, permMatrix ℝ σ (row s, col (α r))) =
                if ∃ s : Fin m, σ (row s) = col (α r) then (1 : ℝ) else 0 := by
              intro r _
              by_cases hex : ∃ s : Fin m, σ (row s) = col (α r)
              · obtain ⟨s₀, hs₀⟩ := hex
                simp only [eq_true (⟨s₀, hs₀⟩ : ∃ s, σ (row s) = col (α r)), ↓reduceIte]
                rw [Finset.sum_eq_single s₀]
                · simp [permMatrix_apply, hs₀]
                · intro s _ hs
                  have hne : σ (row s) ≠ col (α r) := fun h ↦
                    hs (hrow (σ.injective (h.trans hs₀.symm)))
                  simp [permMatrix_apply, hne]
                · intro h; exact absurd (mem_univ s₀) h
              · simp only [eq_false hex, ↓reduceIte]
                refine Finset.sum_eq_zero fun s _ ↦ ?_
                have hne : σ (row s) ≠ col (α r) := fun h ↦ hex ⟨s, h⟩
                simp [permMatrix_apply, hne]
            rw [Finset.prod_congr rfl hterm2, Finset.prod_boole]
            convert rfl
          rw [hfac1, hfac2]
          by_cases h1 : ∀ r ∈ A, σ (row r) = col (α r)
          · by_cases h2 : ∀ r ∈ Aᶜ, ∃ s : Fin m, σ (row s) = col (α r)
            · simp only [eq_true h1, eq_true h2, and_self, ↓reduceIte, mul_one]
            · simp only [eq_true h1, eq_false h2, and_false, ↓reduceIte, mul_zero]
          · simp only [eq_false h1, false_and, ↓reduceIte, zero_mul]
        rw [hLHS_ind]
        by_cases hcond : (∀ r ∈ A, σ (row r) = col (α r)) ∧
            (∀ r ∈ Aᶜ, ∃ s : Fin m, σ (row s) = col (α r))
        · simp only [eq_true hcond, ↓reduceIte]
          have hall_ex : ∀ r : Fin m, ∃ s : Fin m, σ (row s) = col (α r) := fun r ↦ by
            by_cases hr : r ∈ A
            · exact ⟨r, hcond.1 r hr⟩
            · exact hcond.2 r (mem_compl.mpr hr)
          choose γ hγ using hall_ex
          have hγinj : Function.Injective γ := fun r₁ r₂ hr ↦
            α.injective (hcol ((hγ r₁).symm.trans ((congrArg (σ ∘ row) hr).trans (hγ r₂))))
          let γPerm : Equiv.Perm (Fin m) :=
            Equiv.ofBijective γ ((Finite.injective_iff_bijective).mp hγinj)
          let β₀ : Equiv.Perm (Fin m) := α * γPerm⁻¹
          have hγ_onA : ∀ r ∈ A, γPerm r = r := fun r hr ↦
            hrow (σ.injective ((hγ r).trans (hcond.1 r hr).symm))
          have hβ₀_onA : ∀ r ∈ A, α r = β₀ r := fun r hr ↦ by
            have hinv : γPerm⁻¹ r = r := by
              conv_lhs => rw [← hγ_onA r hr]
              exact Equiv.symm_apply_apply γPerm r
            simp [β₀, Equiv.Perm.mul_apply, hinv]
          have hβ₀_match : ∀ p ∈ Finset.univ.image (fun r : Fin m ↦ (row r, col (β₀ r))),
              σ p.1 = p.2 := by
            intro p hp
            obtain ⟨s, -, rfl⟩ := mem_image.mp hp
            have h1 := hγ (γPerm⁻¹ s)
            have h2 : γ (γPerm⁻¹ s) = s := Equiv.apply_symm_apply γPerm s
            rw [h2] at h1
            exact h1
          symm
          rw [Finset.sum_eq_single β₀]
          · simp only [eq_true hβ₀_match, ↓reduceIte]
          · intro β _ hβne
            have hnot : ¬∀ p ∈ Finset.univ.image (fun r : Fin m ↦ (row r, col (β r))),
                σ p.1 = p.2 := by
              intro hmatchβ
              apply hβne
              refine Equiv.ext fun s ↦ ?_
              have h1 : σ (row s) = col (β s) :=
                hmatchβ (row s, col (β s)) (mem_image_of_mem _ (mem_univ s))
              have h2 : σ (row s) = col (β₀ s) :=
                hβ₀_match (row s, col (β₀ s)) (mem_image_of_mem _ (mem_univ s))
              exact hcol (h1.symm.trans h2)
            simp only [eq_false hnot, ↓reduceIte]
          · intro hnot
            exact absurd (mem_filter.mpr ⟨mem_univ _, hβ₀_onA⟩) hnot
        · simp only [eq_false hcond, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun β hβ ↦ ?_
          have hβA : ∀ r ∈ A, α r = β r := (mem_filter.mp hβ).2
          have hnot : ¬∀ p ∈ Finset.univ.image (fun r : Fin m ↦ (row r, col (β r))),
              σ p.1 = p.2 := by
            intro hmatchβ
            apply hcond
            refine ⟨fun r hr ↦ ?_, fun r _ ↦ ?_⟩
            · rw [hβA r hr]
              exact hmatchβ (row r, col (β r)) (mem_image_of_mem _ (mem_univ r))
            · refine ⟨β⁻¹ (α r), ?_⟩
              have := hmatchβ (row (β⁻¹ (α r)), col (β (β⁻¹ (α r))))
                (mem_image_of_mem _ (mem_univ _))
              simpa using this
          simp only [eq_false hnot, ↓reduceIte]
      have hprod_split :
          (fun σ ↦ ∏ r ∈ Aᶜ, (1 - ∑ s : Fin m, permMatrix ℝ σ (row s, col (α r)))) =
          (-1 : ℝ) ^ Aᶜ.card • (fun σ ↦ ∏ r ∈ Aᶜ, ∑ s : Fin m, permMatrix ℝ σ (row s, col (α r))) +
          ∑ B ∈ Aᶜ.powerset.erase Aᶜ,
            (-1 : ℝ) ^ B.card •
              (fun σ ↦ ∏ r ∈ B, ∑ s : Fin m, permMatrix ℝ σ (row s, col (α r))) := by
        funext σ
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        have h1 : ∀ r ∈ Aᶜ, 1 - ∑ s : Fin m, permMatrix ℝ σ (row s, col (α r)) =
            (- ∑ s : Fin m, permMatrix ℝ σ (row s, col (α r))) + 1 := fun r _ ↦ by ring
        rw [Finset.prod_congr rfl h1, Finset.prod_add]
        simp_rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr Subset.rfl)]
      have hdiff_eq :
          ((-1 : ℝ) ^ Aᶜ.card * injCount n m A.card) •
            ((fun σ ↦ ∏ r ∈ A, permMatrix ℝ σ (row r, col (α r))) *
             (fun σ ↦ ∏ r ∈ Aᶜ, (1 - ∑ s : Fin m, permMatrix ℝ σ (row s, col (α r))))) -
          injCount n m A.card •
            (∑ β ∈ Finset.univ.filter (fun β : Equiv.Perm (Fin m) ↦ ∀ r ∈ A, α r = β r), M β) =
          ((-1 : ℝ) ^ Aᶜ.card * injCount n m A.card) •
            ∑ B ∈ Aᶜ.powerset.erase Aᶜ, (-1 : ℝ) ^ B.card •
              ((fun σ ↦ ∏ r ∈ A, permMatrix ℝ σ (row r, col (α r))) *
               (fun σ ↦ ∏ r ∈ B, ∑ s : Fin m, permMatrix ℝ σ (row s, col (α r)))) := by
        rw [hprod_split, mul_add, mul_smul_comm, smul_add, smul_smul, htop_eq]
        have hsign : (-1 : ℝ) ^ Aᶜ.card * injCount n m A.card * (-1 : ℝ) ^ Aᶜ.card =
            injCount n m A.card := by
          calc (-1 : ℝ) ^ Aᶜ.card * injCount n m A.card * (-1 : ℝ) ^ Aᶜ.card
              = ((-1 : ℝ) * (-1 : ℝ)) ^ Aᶜ.card * injCount n m A.card := by
                rw [mul_pow]; ring
            _ = injCount n m A.card := by norm_num
        rw [hsign, add_sub_cancel_left, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        rw [mul_smul_comm]
      rw [hdiff_eq]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun B hB ↦ Submodule.smul_mem _ _ ?_)
      have hBsub : B ⊆ Aᶜ := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hB)
      have hBne : B ≠ Aᶜ := Finset.ne_of_mem_erase hB
      have hBlt : B.card < Aᶜ.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBsub, hBne⟩)
      have hdeg_le : A.card + B.card ≤ m - 1 := by
        have hcomp : A.card + Aᶜ.card = m := by
          rw [Finset.card_compl, Fintype.card_fin]
          have : A.card ≤ m := (Finset.card_le_univ A).trans_eq (Fintype.card_fin m)
          omega
        omega
      refine permLowDegree_mono hdeg_le (mul_mem_permLowDegree ?_ ?_)
      · have hprodA : (fun σ ↦ ∏ r ∈ A, permMatrix ℝ σ (row r, col (α r))) =
            ∏ r ∈ A, (fun σ ↦ permMatrix ℝ σ (row r, col (α r))) := by
          funext σ; simp [Finset.prod_apply]
        rw [hprodA]
        exact prod_mem_permLowDegree A fun r _ ↦ permMatrix_mem_permLowDegree _
      · have hprodB : (fun σ ↦ ∏ r ∈ B, ∑ s : Fin m, permMatrix ℝ σ (row s, col (α r))) =
            ∏ r ∈ B, (∑ s : Fin m, fun σ ↦ permMatrix ℝ σ (row s, col (α r))) := by
          funext σ; simp [Finset.prod_apply, Finset.sum_apply]
        rw [hprodB]
        exact prod_mem_permLowDegree B fun r _ ↦
          Submodule.sum_mem _ fun s _ ↦ permMatrix_mem_permLowDegree _
    -- Invert `permKernel n m`
    obtain ⟨v, hv⟩ := permKernel_surjective n m (Pi.single (1 : Equiv.Perm (Fin m)) (1 : ℝ))
    have hlin_comb : M 1 = (∑ α : Equiv.Perm (Fin m), v α • sumG α) -
        ∑ α : Equiv.Perm (Fin m),
          v α • (sumG α - ∑ β : Equiv.Perm (Fin m), permKernel n m α β • M β) := by
      have hM1_eq : M 1 = ∑ α : Equiv.Perm (Fin m), v α •
          ∑ β : Equiv.Perm (Fin m), permKernel n m α β • M β := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have hcol_sum : ∀ β : Equiv.Perm (Fin m),
            (∑ α : Equiv.Perm (Fin m), (v α * permKernel n m α β) • M β) =
            (Matrix.mulVecLin (permKernel n m) v β) • M β := fun β ↦ by
          rw [← Finset.sum_smul]
          congr 1
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [permKernel_symm n m α β, mul_comm]
        simp_rw [hcol_sum, hv]
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
        · simp
        · intro β _ hβ; simp [Pi.single_eq_of_ne hβ]
        · intro h; exact absurd (mem_univ _) h
      rw [hM1_eq]
      simp_rw [smul_sub, Finset.sum_sub_distrib, sub_sub_cancel]
    rw [← hM1, hlin_comb, sub_eq_add_neg]
    exact Submodule.add_mem _
      (Submodule.mem_sup_right (Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (hsumG_mem α)))
      (Submodule.mem_sup_left (Submodule.neg_mem _ (Submodule.sum_mem _ fun α _ ↦
        Submodule.smul_mem _ _ (hcong α))))
  · have hzero : permMonomial ℝ S = 0 := by
      funext π
      simp only [permMonomial_apply, Pi.zero_apply]
      have hnot : ¬∀ p ∈ S, π p.1 = p.2 := by
        intro hall
        apply hvalid
        refine ⟨fun p hp q hq h1 ↦ Prod.ext h1 ?_, fun p hp q hq h2 ↦ Prod.ext ?_ h2⟩
        · rw [← hall p hp, ← hall q hq, h1]
        · exact π.injective ((hall p hp).trans (h2.trans (hall q hq).symm))
      simp only [eq_false hnot, ↓reduceIte]
    rw [hzero]
    exact Submodule.zero_mem _

end Papers.lipics_itcs_2021_87
