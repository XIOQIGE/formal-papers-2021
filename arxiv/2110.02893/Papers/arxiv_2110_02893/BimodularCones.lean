module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Henk, Stefan Kuhlmann, Robert
   Weismantel, "On Lattice Width of Lattice-Free Polyhedra and Height of Hilbert Bases",
   arXiv:2110.02893, https://arxiv.org/abs/2110.02893, DOI: https://doi.org/10.1137/21m145416x.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.NormalizedHilbertHeight
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2110_02893.Defs

import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.Optimization.IntegerProgramming.BimodularVertexCone
import PaperLib.Optimization.IntegerProgramming.IntegerHull.ConeDuality
import PaperLib.Optimization.IntegerProgramming.IntegerHull.Meyer
import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import PaperLib.Optimization.IntegerProgramming.VertexCone
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2110_02893.BimodularLemmas
import Papers.arxiv_2110_02893.FullDimReduction
import Papers.arxiv_2110_02893.SpindleAndAdjugate
import Papers.arxiv_2110_02893.UnimodularRayInvariance
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Bimodular Cones and the Strong Hilbert Basis Conjecture

Formalization of Theorem 1.4 (`\label{bimodtheorem}`, Section 3.2) and its Strong Hilbert Basis
Conjecture (`SHC`) corollaries from Henk–Kuhlmann–Weismantel (`arXiv:2110.02893`,
*SIAM J. Discrete Math.* 2022) under standard Lean axioms.

## Main declarations

- `bimodular_spindle_vertex_adjacent_zero_and_hilbert`: for an interior nontrivial Hilbert basis
  element `h` of a bimodular cone `C(A)`, every vertex `v ∉ {0, h}` of the spindle `S(h)` is
  adjacent to both `0` and `h`.
- `bimodular_nontrivial_hilbert_eq_half_add_half`: Theorem 1.4,
  characterizing every nontrivial Hilbert basis element of a bimodular cone `C(A)` as
  `(1 / 2) • u₁ + (1 / 2) • u₂` for two distinct normalized extreme-ray generators `u₁ ≠ u₂`.
- `coneSatisfiesSHC_of_maxFullColMinor_eq_two`, `coneSatisfiesSHC_of_maxFullColMinor_le_two`:
  validity of the Strong Hilbert Basis Conjecture for bimodular cones (`Δ(A) = 2`) and all cones
  with `Δ(A) ≤ 2`.
-/

public section

namespace Papers.arxiv_2110_02893

open scoped Matrix Pointwise

/-! ### Step 1: Two-ray reduction and elementary geometric helpers -/

section Helpers

private lemma mulVec_intCast_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (v : Fin n → ℤ) (i : Fin m) :
    ((A.map (Int.cast : ℤ → ℝ)) *ᵥ Pi.intCastAddMonoidHom (Fin n) v) i = ((A *ᵥ v) i : ℝ) := by
  simp [Matrix.mulVec, dotProduct]

private lemma mulVecLin_injective_of_rank {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) :
    Function.Injective (A.map (Int.cast : ℤ → ℝ)).mulVecLin :=
  (Matrix.rank_eq_card_iff_mulVec_injective (A.map (Int.cast : ℤ → ℝ))).mp
    (hr.trans (Fintype.card_fin n).symm)

/-- In a bimodular cone, any representation of a nontrivial Hilbert basis element as a strictly
positive combination of two distinct normalized generators has both coefficients equal to `1 / 2`.
-/
private lemma bimodular_two_ray_coeffs_eq_half {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hbimod : A.maxFullColMinor = 2)
    {h : Fin n → ℝ}
    (hh : IsNontrivialHilbertElem A (Optimization.intLatticeReal (Fin n)) h)
    {u₁ u₂ : Fin n → ℤ}
    (hu₁ : u₁ ∈ A.normalizedRayGens)
    (hu₂ : u₂ ∈ A.normalizedRayGens)
    (hu_ne : u₁ ≠ u₂)
    {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hsum : h = w₁ • (fun j ↦ (u₁ j : ℝ)) + w₂ • (fun j ↦ (u₂ j : ℝ))) :
    w₁ = 1 / 2 ∧ w₂ = 1 / 2 := by
  obtain ⟨hh_hb, _⟩ := (isNontrivialHilbertElem_def A _ h).mp hh
  let u : Fin 2 → Fin n → ℤ := ![u₁, u₂]
  let w : Fin 2 → ℝ := ![w₁, w₂]
  have hu : ∀ i : Fin 2, u i ∈ A.normalizedRayGens := fun i ↦ by
    fin_cases i
    · exact hu₁
    · exact hu₂
  have hw_nn : ∀ i : Fin 2, 0 ≤ w i := fun i ↦ by
    fin_cases i
    · exact hw₁.le
    · exact hw₂.le
  have hsum_fin : ∑ i : Fin 2, w i • (fun j ↦ (u i j : ℝ)) = h := by
    rw [Fin.sum_univ_two]
    simpa [u, w] using hsum.symm
  have hh' : IsNontrivialHilbertElem A (intLattice n) h := (intLattice_def n).symm ▸ hh
  have hgcd₁ : Matrix.intVecGcd u₁ = 1 :=
    (intVecGcd_eq_one_of_pos_coeff_maxFullColMinor_le_three hr (Or.inl hbimod) hh' hu hw_nn
      hsum_fin (i := 0) (by simpa [w] using hw₁)).1
  have hgcd₂ : Matrix.intVecGcd u₂ = 1 :=
    (intVecGcd_eq_one_of_pos_coeff_maxFullColMinor_le_three hr (Or.inl hbimod) hh' hu hw_nn
      hsum_fin (i := 1) (by simpa [w] using hw₂)).1
  have hle₁ := (hilbert_coeff_le_inv_gcd_sub_inv_norm hr hh' hu hw_nn hsum_fin 0).2.2
  have hle₂ := (hilbert_coeff_le_inv_gcd_sub_inv_norm hr hh' hu hw_nn hsum_fin 1).2.2
  simp only [w, u, Matrix.cons_val_zero, Matrix.cons_val_one, hgcd₁, hgcd₂,
    hbimod, Nat.cast_one, Int.cast_ofNat, inv_one] at hle₁ hle₂
  have hge := two_ray_coeff_ge_inv_norm hr (Optimization.mem_coneHilbertBasis_iff.mpr hh_hb)
    hu₁ hu₂ hu_ne hw₁ hw₂ hsum
  have hge₁ := hge.1.2
  have hge₂ := hge.2.2
  rw [hbimod] at hge₁ hge₂
  norm_num at hge₁ hge₂ hle₁ hle₂
  exact ⟨by linarith, by linarith⟩

/-- A full-column-rank cone admitting a nontrivial Hilbert basis element has dimension `n ≥ 2`. -/
private lemma two_le_dim_of_isNontrivialHilbertElem {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    {h : Fin n → ℝ}
    (hh : IsNontrivialHilbertElem A (Optimization.intLatticeReal (Fin n)) h) :
    2 ≤ n := by
  obtain ⟨hh_hb, hh_not_triv⟩ := (isNontrivialHilbertElem_def A _ h).mp hh
  obtain ⟨hh0, hhC, _, _⟩ := Optimization.isHilbertBasisElem_iff.mp hh_hb
  by_contra hlt
  have h01 : n = 0 ∨ n = 1 := by omega
  rcases h01 with rfl | rfl
  · exact hh0 (Subsingleton.elim h 0)
  · apply hh_not_triv
    rw [isTrivialHilbertElem_def, PointedCone.isExtremalRayGen_iff]
    let A_R : Matrix (Fin m) (Fin 1) ℝ := A.map (Int.cast : ℤ → ℝ)
    have hinj := mulVecLin_injective_of_rank hr
    have hAh_ne : A_R *ᵥ h ≠ 0 := fun h0 ↦ hh0 (hinj (by simpa [Matrix.mulVecLin_apply] using h0))
    obtain ⟨i₀, hi₀_ne⟩ := Function.ne_iff.mp hAh_ne
    have hi₀_pos : 0 < (A_R *ᵥ h) i₀ :=
      lt_of_le_of_ne (Matrix.mem_nonnegCone_iff.mp hhC i₀) hi₀_ne.symm
    have hh0_ne : h 0 ≠ 0 := fun h0 ↦ hh0 (funext fun j ↦ by fin_cases j; exact h0)
    have hi₀_eq : (A_R *ᵥ h) i₀ = A_R i₀ 0 * h 0 := by simp [Matrix.mulVec, dotProduct]
    have hh_cone : h ∈ A_R.nonnegPointedCone :=
      Matrix.mem_nonnegPointedCone_iff.mpr (Matrix.mem_nonnegCone_iff.mp hhC)
    refine ⟨hh0, (Submodule.span_singleton_le_iff_mem _ _).mpr hh_cone, ?_⟩
    intro x _ _ hx _ _ _
    have hx_nn : 0 ≤ (A_R *ᵥ x) i₀ := (Matrix.mem_nonnegPointedCone_iff.mp hx) i₀
    have hxi₀_eq : (A_R *ᵥ x) i₀ = A_R i₀ 0 * x 0 := by simp [Matrix.mulVec, dotProduct]
    have ht_nn : 0 ≤ x 0 / h 0 := by
      have hprod : (x 0 / h 0) * (A_R i₀ 0 * h 0) = A_R i₀ 0 * x 0 := by
        field_simp [hh0_ne]
      have h1 : 0 ≤ (x 0 / h 0) * (A_R *ᵥ h) i₀ := by rw [hi₀_eq, hprod, ← hxi₀_eq]; exact hx_nn
      exact nonneg_of_mul_nonneg_left h1 hi₀_pos
    refine PointedCone.mem_hull_singleton.mpr ⟨x 0 / h 0, ht_nn, ?_⟩
    ext j
    fin_cases j
    simp [div_mul_cancel₀ _ hh0_ne]

/-- The stacked matrix `[-A; A]` and right-hand side `[0; A *ᵥ h_int]` defining `spindle A h`. -/
private def spindleMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Sum (Fin m) (Fin m)) (Fin n) ℤ :=
  Matrix.of (Sum.elim (-A) A)

private lemma spindleMatrix_inl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin m) (j : Fin n) :
    spindleMatrix A (Sum.inl i) j = -A i j := rfl

private lemma spindleMatrix_inr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin m) (j : Fin n) :
    spindleMatrix A (Sum.inr i) j = A i j := rfl

private def spindleRhs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (h_int : Fin n → ℤ) :
    Sum (Fin m) (Fin m) → ℤ :=
  Sum.elim 0 (A *ᵥ h_int)

private lemma spindleRhs_inl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (h_int : Fin n → ℤ)
    (i : Fin m) :
    spindleRhs A h_int (Sum.inl i) = 0 := rfl

private lemma spindleRhs_inr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (h_int : Fin n → ℤ)
    (i : Fin m) :
    spindleRhs A h_int (Sum.inr i) = (A *ᵥ h_int) i := rfl

private lemma spindle_eq_halfspacePolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (h_int : Fin n → ℤ) :
    spindle A (Pi.intCastAddMonoidHom (Fin n) h_int) =
      ((spindleMatrix A).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun s ↦ (spindleRhs A h_int s : ℝ)) := by
  ext x
  rw [mem_spindle_iff, Matrix.mem_halfspacePolyhedron_iff]
  constructor
  · rintro ⟨h0, hle⟩ (i | i)
    · have hi : 0 ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i := h0 i
      simp only [spindleRhs_inl, Int.cast_zero, Matrix.mulVec, dotProduct, Matrix.map_apply,
        spindleMatrix_inl, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hi
      linarith
    · have hi : ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i ≤
          ((A.map (Int.cast : ℤ → ℝ)) *ᵥ Pi.intCastAddMonoidHom (Fin n) h_int) i := hle i
      rw [mulVec_intCast_apply] at hi
      simpa [spindleRhs_inr, Matrix.mulVec, dotProduct, spindleMatrix_inr] using hi
  · intro hx
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi := hx (Sum.inl i)
      simp only [spindleRhs_inl, Int.cast_zero, Matrix.mulVec, dotProduct, Matrix.map_apply,
        spindleMatrix_inl, Int.cast_neg, neg_mul, Finset.sum_neg_distrib] at hi
      change 0 ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      linarith
    · have hi := hx (Sum.inr i)
      rw [mulVec_intCast_apply]
      simpa [spindleRhs_inr, Matrix.mulVec, dotProduct, spindleMatrix_inr] using hi

/-- The spindle constraint matrix `[-A; A]` inherits subdeterminant bound `2` from `Δ(A) = 2`. -/
private lemma isSubdetBounded_spindleMatrix {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hbimod : A.maxFullColMinor = 2) :
    (spindleMatrix A).IsSubdetBounded 2 := by
  rw [Matrix.isSubdetBounded_iff_abs_le]
  intro e
  let proj : Fin n → Fin m := fun i ↦ (e i).elim id id
  by_cases hinj : Function.Injective proj
  · let e' : Fin n ↪ Fin m := ⟨proj, hinj⟩
    let sgn : Fin n → ℤ := fun i ↦ (e i).elim (fun _ ↦ -1) (fun _ ↦ 1)
    have hsub : (spindleMatrix A).submatrix e id = Matrix.diagonal sgn * A.submatrix e' id := by
      ext i j
      simp only [Matrix.submatrix_apply, id_eq, Matrix.diagonal_mul]
      cases he : e i with
      | inl k => simp [spindleMatrix_inl, sgn, e', proj, he]
      | inr k => simp [spindleMatrix_inr, sgn, e', proj, he]
    have hprod_abs : |∏ i : Fin n, sgn i| = 1 := by
      rw [Finset.abs_prod]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      cases he : e i <;> simp [sgn, he]
    rw [hsub, Matrix.det_mul, Matrix.det_diagonal, abs_mul, hprod_abs, one_mul,
      Nat.cast_ofNat, ← hbimod]
    exact A.abs_det_submatrix_le_maxFullColMinor e'
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨i₁, i₂, hproj_eq, hne⟩ := hinj
    have hrow_neg : ∀ j : Fin n,
        ((spindleMatrix A).submatrix e id) i₁ j = -((spindleMatrix A).submatrix e id) i₂ j := by
      intro j
      simp only [Matrix.submatrix_apply, id_eq]
      cases he₁ : e i₁ with
      | inl k₁ =>
        cases he₂ : e i₂ with
        | inl k₂ =>
          have hk : k₁ = k₂ := by simpa [proj, he₁, he₂] using hproj_eq
          exact absurd (e.injective (by rw [he₁, he₂, hk])) hne
        | inr k₂ =>
          have hk : k₁ = k₂ := by simpa [proj, he₁, he₂] using hproj_eq
          simp [spindleMatrix_inl, spindleMatrix_inr, hk]
      | inr k₁ =>
        cases he₂ : e i₂ with
        | inl k₂ =>
          have hk : k₁ = k₂ := by simpa [proj, he₁, he₂] using hproj_eq
          simp [spindleMatrix_inl, spindleMatrix_inr, hk]
        | inr k₂ =>
          have hk : k₁ = k₂ := by simpa [proj, he₁, he₂] using hproj_eq
          exact absurd (e.injective (by rw [he₁, he₂, hk])) hne
    have hdet0 : ((spindleMatrix A).submatrix e id).det = 0 := by
      rw [← Matrix.det_updateRow_add_smul_self ((spindleMatrix A).submatrix e id) hne (1 : ℤ)]
      refine Matrix.det_eq_zero_of_row_eq_zero i₁ fun j ↦ ?_
      have hj := hrow_neg j
      simp only [Matrix.submatrix_apply, id_eq] at hj
      simp [Matrix.updateRow_self, hj]
    rw [hdet0, abs_zero]
    norm_num

/-- Under full column rank, every spindle `spindle A h` is bounded. -/
private lemma isBounded_spindle {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) (h : Fin n → ℝ) :
    Bornology.IsBounded (spindle A h) := by
  let A_R : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  have hker : LinearMap.ker A_R.mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot.mpr (mulVecLin_injective_of_rank hr)
  obtain ⟨K, _, hK⟩ := LinearMap.exists_antilipschitzWith A_R.mulVecLin hker
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨(K : ℝ) * ‖A_R *ᵥ h‖, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [mem_spindle_iff] at hx
  have hAx_le : ‖A_R *ᵥ x‖ ≤ ‖A_R *ᵥ h‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]
    have hhi_nn : 0 ≤ (A_R *ᵥ h) i := (hx.1 i).trans (hx.2 i)
    have hhi_le := norm_le_pi_norm (A_R *ᵥ h) i
    rw [Real.norm_eq_abs, abs_of_nonneg hhi_nn] at hhi_le
    exact (hx.2 i).trans hhi_le
  have hdist := hK.le_mul_dist x 0
  simp only [dist_zero_right, map_zero, Matrix.mulVecLin_apply] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_left hAx_le K.2)

/-- If `h ∈ interior C(A)`, then `(1 / 2) • h` lies in `interior (spindle A h)`. -/
private lemma half_mem_interior_spindle {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {h : Fin n → ℝ} (hint : h ∈ interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone) :
    (1 / 2 : ℝ) • h ∈ interior (spindle A h) := by
  let A_R : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  have hhalf : (1 / 2 : ℝ) • h ∈ interior A_R.nonnegCone := by
    rw [Matrix.mem_interior_nonnegCone_iff] at hint ⊢
    intro i hi
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_pos one_half_pos (hint i hi)
  have hsub_eq : h - (1 / 2 : ℝ) • h = (1 / 2 : ℝ) • h := by module
  let U : Set (Fin n → ℝ) :=
    interior A_R.nonnegCone ∩ (fun y ↦ h - y) ⁻¹' interior A_R.nonnegCone
  have hU_open : IsOpen U :=
    isOpen_interior.inter (isOpen_interior.preimage (continuous_const.sub continuous_id))
  have hU_sub : U ⊆ spindle A h := fun y hy ↦ by
    rw [mem_spindle_iff]
    have hy1 : 0 ≤ A_R *ᵥ y := Matrix.mem_nonnegCone_iff.mp (interior_subset hy.1)
    have hy2 : 0 ≤ A_R *ᵥ (h - y) := Matrix.mem_nonnegCone_iff.mp (interior_subset hy.2)
    rw [Matrix.mulVec_sub, sub_nonneg] at hy2
    exact ⟨hy1, hy2⟩
  exact interior_maximal hU_sub hU_open ⟨hhalf, by rw [Set.mem_preimage, hsub_eq]; exact hhalf⟩

/-- Under full column rank, `0` and `h` are extreme points of `spindle A h` for `h ∈ C(A)`. -/
private lemma zero_and_self_mem_extremePoints_spindle {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    {h : Fin n → ℝ} (hhC : h ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone) :
    (0 : Fin n → ℝ) ∈ Set.extremePoints ℝ (spindle A h) ∧
      h ∈ Set.extremePoints ℝ (spindle A h) := by
  let A_R : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  have hinj := mulVecLin_injective_of_rank hr
  have hhC' : 0 ≤ A_R *ᵥ h := Matrix.mem_nonnegCone_iff.mp hhC
  have h0_ext : (0 : Fin n → ℝ) ∈ Set.extremePoints ℝ (spindle A h) := by
    refine ⟨mem_spindle_iff.mpr ⟨by simp [Matrix.mulVec_zero],
      by simpa [Matrix.mulVec_zero] using hhC'⟩, ?_⟩
    rintro x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩
    rw [mem_spindle_iff] at hx hy
    have hAx0 : A_R *ᵥ x = 0 := by
      ext i
      simp only [Pi.zero_apply]
      have h1 := congrFun (congrArg (A_R *ᵥ ·) hcomb) i
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_zero,
        Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Pi.zero_apply] at h1
      have hx_nn : 0 ≤ (A_R *ᵥ x) i := hx.1 i
      have hy_nn : 0 ≤ (A_R *ᵥ y) i := hy.1 i
      nlinarith
    exact hinj (by simpa [Matrix.mulVecLin_apply] using hAx0)
  have hh_ext : h ∈ Set.extremePoints ℝ (spindle A h) := by
    refine ⟨mem_spindle_iff.mpr ⟨hhC', le_rfl⟩, ?_⟩
    rintro x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩
    have hsub_comb : a • (h - x) + b • (h - y) = 0 := by
      calc a • (h - x) + b • (h - y)
          = (a + b) • h - (a • x + b • y) := by module
        _ = 0 := by rw [hab, one_smul, hcomb, sub_self]
    have hsub_ext := h0_ext.2 (sub_mem_spindle_iff.mpr hx) (sub_mem_spindle_iff.mpr hy)
      ⟨a, b, ha, hb, hab, hsub_comb⟩
    exact (sub_eq_zero.mp hsub_ext).symm
  exact ⟨h0_ext, hh_ext⟩

/-- If `segment ℝ 0 v` is an extreme subset of `spindle A h` for `v ≠ 0`, then `v` lies on an
extremal ray of `C(A)`. -/
private lemma isExtremalRayGen_of_isExtreme_segment_zero {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    {h v : Fin n → ℝ}
    (hv0 : v ≠ 0)
    (hext : IsExtreme ℝ (spindle A h) (segment ℝ 0 v)) :
    (A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone.IsExtremalRayGen v := by
  let A_R : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  have hinj := mulVecLin_injective_of_rank hr
  have hv_sp := mem_spindle_iff.mp (hext.1 (right_mem_segment ℝ 0 v))
  rw [PointedCone.isExtremalRayGen_iff]
  refine ⟨hv0, (Submodule.span_singleton_le_iff_mem _ _).mpr
    (Matrix.mem_nonnegPointedCone_iff.mpr hv_sp.1), ?_⟩
  intro x y a hx hy ha hcomb
  obtain ⟨t, ht_nn, htv⟩ := PointedCone.mem_hull_singleton.mp hcomb
  rcases ht_nn.eq_or_lt with rfl | ht_pos
  · rw [zero_smul] at htv
    have hAx0 : A_R *ᵥ x = 0 := by
      ext i
      simp only [Pi.zero_apply]
      have h1 := congrFun (congrArg (A_R *ᵥ ·) htv.symm) i
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] at h1
      have hx_nn : 0 ≤ (A_R *ᵥ x) i := (Matrix.mem_nonnegPointedCone_iff.mp hx) i
      have hy_nn : 0 ≤ (A_R *ᵥ y) i := (Matrix.mem_nonnegPointedCone_iff.mp hy) i
      nlinarith
    have hx0 : x = 0 := hinj (by simpa [Matrix.mulVecLin_apply] using hAx0)
    exact hx0 ▸ (PointedCone.hull ℝ {v}).zero_mem
  · let x' : Fin n → ℝ := (a / t) • x
    let y' : Fin n → ℝ := t⁻¹ • y
    have hxy' : x' + y' = v := by
      calc x' + y' = t⁻¹ • (a • x + y) := by
            simp only [x', y', smul_add, smul_smul, div_eq_inv_mul]
        _ = t⁻¹ • (t • v) := by rw [← htv]
        _ = v := by rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    have hx'_nn : 0 ≤ A_R *ᵥ x' := by
      rw [Matrix.mulVec_smul]
      exact smul_nonneg (div_nonneg ha.le ht_pos.le) (Matrix.mem_nonnegPointedCone_iff.mp hx)
    have hy'_nn : 0 ≤ A_R *ᵥ y' := by
      rw [Matrix.mulVec_smul]
      exact smul_nonneg (inv_nonneg.mpr ht_pos.le) (Matrix.mem_nonnegPointedCone_iff.mp hy)
    have hx'_sp : x' ∈ spindle A h := by
      refine mem_spindle_iff.mpr ⟨hx'_nn, fun i ↦ ?_⟩
      have hsum_i : (A_R *ᵥ x') i + (A_R *ᵥ y') i = (A_R *ᵥ v) i := by
        rw [← Pi.add_apply, ← Matrix.mulVec_add, hxy']
      have hyi : 0 ≤ (A_R *ᵥ y') i := hy'_nn i
      have hvi : (A_R *ᵥ v) i ≤ (A_R *ᵥ h) i := hv_sp.2 i
      linarith
    have hy'_sp : y' ∈ spindle A h := by
      refine mem_spindle_iff.mpr ⟨hy'_nn, fun i ↦ ?_⟩
      have hsum_i : (A_R *ᵥ x') i + (A_R *ᵥ y') i = (A_R *ᵥ v) i := by
        rw [← Pi.add_apply, ← Matrix.mulVec_add, hxy']
      have hxi : 0 ≤ (A_R *ᵥ x') i := hx'_nn i
      have hvi : (A_R *ᵥ v) i ≤ (A_R *ᵥ h) i := hv_sp.2 i
      linarith
    have hhalf_seg : (1 / 2 : ℝ) • v ∈ segment ℝ 0 v :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩
    have hhalf_open : (1 / 2 : ℝ) • v ∈ openSegment ℝ x' y' :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [← smul_add, hxy']⟩
    have hx'_seg : x' ∈ segment ℝ 0 v := hext.2 hx'_sp hy'_sp hhalf_seg hhalf_open
    rcases hx'_seg with ⟨c₁, c₂, _, hc₂, _, hc_eq⟩
    rw [smul_zero, zero_add] at hc_eq
    refine PointedCone.mem_hull_singleton.mpr ⟨(t / a) * c₂,
      mul_nonneg (div_nonneg ht_pos.le ha.le) hc₂, ?_⟩
    rw [mul_smul, hc_eq]
    simp only [x', smul_smul]
    have hta : (t / a) * (a / t) = 1 := by field_simp [ha.ne', ht_pos.ne']
    rw [hta, one_smul]

/-- Reflection `x ↦ h - x` transfers an extreme segment `segment ℝ v h` of `spindle A h` to
`segment ℝ 0 (h - v)`. -/
private lemma isExtreme_segment_zero_sub_of_segment_self {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {h v : Fin n → ℝ}
    (hext : IsExtreme ℝ (spindle A h) (segment ℝ v h)) :
    IsExtreme ℝ (spindle A h) (segment ℝ 0 (h - v)) := by
  have hmem_iff (z : Fin n → ℝ) : z ∈ segment ℝ 0 (h - v) ↔ h - z ∈ segment ℝ v h := by
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨b, a, hb, ha, by linarith, ?_⟩
      calc b • v + a • h = (a + b) • h - b • (h - v) := by module
        _ = h - (a • 0 + b • (h - v)) := by rw [hab, one_smul, smul_zero, zero_add]
    · rintro ⟨a, b, ha, hb, hab, hcomb⟩
      refine ⟨b, a, hb, ha, by linarith, ?_⟩
      have hz : z = h - (a • v + b • h) := by rw [hcomb, sub_sub_cancel]
      rw [hz]
      calc b • 0 + a • (h - v) = (a + b) • h - (a • v + b • h) := by module
        _ = h - (a • v + b • h) := by rw [hab, one_smul]
  refine ⟨fun z hz ↦ sub_mem_spindle_iff.mp (hext.1 ((hmem_iff z).mp hz)), ?_⟩
  rintro x hx y hy z hz ⟨a, b, ha, hb, hab, hcomb⟩
  have hopen' : h - z ∈ openSegment ℝ (h - x) (h - y) := by
    refine ⟨a, b, ha, hb, hab, ?_⟩
    calc a • (h - x) + b • (h - y) = (a + b) • h - (a • x + b • y) := by module
      _ = h - z := by rw [hab, one_smul, hcomb]
  have hres := hext.2 (sub_mem_spindle_iff.mpr hx) (sub_mem_spindle_iff.mpr hy)
    ((hmem_iff z).mp hz) hopen'
  exact (hmem_iff x).mpr hres

end Helpers

/-! ### Step 2: Interior case and spindle vertex adjacency -/

section InteriorBimodular

/-- **Spindle vertex adjacency remark** (Section 3.2, L920–932): for a full-column-rank bimodular
cone `C(A)` and an interior nontrivial Hilbert basis element `h ∈ interior C(A)`, every vertex
`v ∉ {0, h}` of the spindle `spindle A h` is adjacent to both `0` and `h` (both `segment ℝ 0 v`
and `segment ℝ v h` are extreme edges of `spindle A h`). -/
theorem bimodular_spindle_vertex_adjacent_zero_and_hilbert {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hbimod : A.maxFullColMinor = 2)
    {h : Fin n → ℝ}
    (hh : IsNontrivialHilbertElem A (Optimization.intLatticeReal (Fin n)) h)
    (hint : h ∈ interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone)
    {v : Fin n → ℝ}
    (hv : v ∈ Set.extremePoints ℝ (spindle A h))
    (hv0 : v ≠ 0) (hvh : v ≠ h) :
    IsExtreme ℝ (spindle A h) (segment ℝ 0 v) ∧
      IsExtreme ℝ (spindle A h) (segment ℝ v h) := by
  have hn2 : 2 ≤ n := two_le_dim_of_isNontrivialHilbertElem hr hh
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hh_hb, _⟩ := (isNontrivialHilbertElem_def A _ h).mp hh
  obtain ⟨hh_ne, hhC, hh_lat, hsp_inter⟩ := isHilbertBasisElem_iff_spindle_inter_eq.mp hh_hb
  obtain ⟨h_int, rfl⟩ := Optimization.mem_intLatticeReal_iff.mp hh_lat
  set hR : Fin n → ℝ := Pi.intCastAddMonoidHom (Fin n) h_int
  let A_R : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let M : Matrix (Sum (Fin m) (Fin m)) (Fin n) ℤ := spindleMatrix A
  let b_S : Sum (Fin m) (Fin m) → ℤ := spindleRhs A h_int
  let M_R : Matrix (Sum (Fin m) (Fin m)) (Fin n) ℝ := M.map (Int.cast : ℤ → ℝ)
  let b_S_R : Sum (Fin m) (Fin m) → ℝ := fun s ↦ (b_S s : ℝ)
  have hsp_eq : spindle A hR = M_R.halfspacePolyhedron b_S_R :=
    spindle_eq_halfspacePolyhedron A h_int
  have hbdd : Bornology.IsBounded (M_R.halfspacePolyhedron b_S_R) :=
    hsp_eq ▸ isBounded_spindle hr hR
  have hfull : (interior (M_R.halfspacePolyhedron b_S_R)).Nonempty :=
    hsp_eq ▸ ⟨(1 / 2 : ℝ) • hR, half_mem_interior_spindle hint⟩
  have hM_bimod : M.IsSubdetBounded 2 := isSubdetBounded_spindleMatrix hbimod
  have hv_half : v ∈ Set.extremePoints ℝ (M_R.halfspacePolyhedron b_S_R) := hsp_eq ▸ hv
  obtain ⟨h0_ext, hh_ext⟩ := zero_and_self_mem_extremePoints_spindle hr hhC
  let C_v : Set (Fin n → ℝ) := M_R.vertexCone b_S_R v
  have h0_Cv : (0 : Fin n → ℝ) ∈ C_v :=
    M_R.halfspacePolyhedron_subset_vertexCone b_S_R v (hsp_eq ▸ h0_ext.1)
  have hh_Cv : hR ∈ C_v :=
    M_R.halfspacePolyhedron_subset_vertexCone b_S_R v (hsp_eq ▸ hh_ext.1)
  have h0_hull : (0 : Fin n → ℝ) ∈ integerHull C_v :=
    inter_intPoints_subset_integerHull C_v ⟨h0_Cv, mem_intPoints_iff.mpr fun _ ↦ ⟨0, by simp⟩⟩
  have hh_hull : hR ∈ integerHull C_v :=
    inter_intPoints_subset_integerHull C_v ⟨hh_Cv, mem_intPoints_iff.mpr fun j ↦ ⟨h_int j, rfl⟩⟩
  have hz_prop : ∀ z ∈ Set.extremePoints ℝ (integerHull C_v),
      (z = 0 ∨ z = hR) ∧ IsExtreme ℝ (spindle A hR) (segment ℝ v z) := by
    intro z hz
    obtain ⟨u, hu_ext, _, hseg_ext, hz_seg⟩ :=
      Optimization.exists_segment_of_mem_extremePoints_integerHull hbdd hfull hM_bimod hv_half hz
    rw [← hsp_eq] at hu_ext hseg_ext
    have hz_sp : z ∈ spindle A hR := hseg_ext.1 hz_seg
    have hz_mem : z ∈ C_v ∩ intPoints (Fin n) := by
      rw [integerHull_def] at hz
      exact extremePoints_convexHull_subset hz
    have hz_int : z ∈ intPoints (Fin n) := hz_mem.2
    choose z_int hz_int_eq using mem_intPoints_iff.mp hz_int
    have hz_lat : z ∈ (Optimization.intLatticeReal (Fin n) : Set (Fin n → ℝ)) :=
      Optimization.mem_intLatticeReal_iff.mpr ⟨z_int, funext hz_int_eq⟩
    have hz_pair : z ∈ ({0, hR} : Set (Fin n → ℝ)) := hsp_inter ▸ ⟨hz_sp, hz_lat⟩
    rcases Set.mem_insert_iff.mp hz_pair with rfl | hz_h
    · have hz_eq_u : (0 : Fin n → ℝ) = u := by
        rcases hz_seg with ⟨a, b, ha, hb, hab, hcomb⟩
        rcases ha.eq_or_lt with rfl | ha_pos
        · rw [zero_add] at hab; rw [hab, zero_smul, zero_add, one_smul] at hcomb; exact hcomb.symm
        · rcases hb.eq_or_lt with rfl | hb_pos
          · rw [add_zero] at hab; rw [hab, one_smul, zero_smul, add_zero] at hcomb
            exact absurd hcomb hv0
          · have h0_v := h0_ext.2 hv.1 hu_ext.1 ⟨a, b, ha_pos, hb_pos, hab, hcomb⟩
            exact absurd h0_v hv0
      exact ⟨Or.inl rfl, hz_eq_u ▸ hseg_ext⟩
    · obtain rfl : z = hR := Set.mem_singleton_iff.mp hz_h
      have hz_eq_u : hR = u := by
        rcases hz_seg with ⟨a, b, ha, hb, hab, hcomb⟩
        rcases ha.eq_or_lt with rfl | ha_pos
        · rw [zero_add] at hab; rw [hab, zero_smul, zero_add, one_smul] at hcomb; exact hcomb.symm
        · rcases hb.eq_or_lt with rfl | hb_pos
          · rw [add_zero] at hab; rw [hab, one_smul, zero_smul, add_zero] at hcomb
            exact absurd hcomb hvh
          · have hh_v := hh_ext.2 hv.1 hu_ext.1 ⟨a, b, ha_pos, hb_pos, hab, hcomb⟩
            exact absurd hh_v hvh
      exact ⟨Or.inr rfl, hz_eq_u ▸ hseg_ext⟩
  -- Express `C_v = v +ᵥ (-M_act_R).nonnegCone` using the active constraints at `v`.
  classical
  let I_act : Finset (Sum (Fin m) (Fin m)) :=
    Finset.univ.filter fun s ↦ (M_R *ᵥ v) s = b_S_R s
  let p : ℕ := I_act.card
  let eqv : Fin p ≃ I_act := I_act.equivFin.symm
  let M_act : Matrix (Fin p) (Fin n) ℤ := M.submatrix (fun t ↦ (eqv t).1) id
  let M_act_R : Matrix (Fin p) (Fin n) ℝ := M_act.map (Int.cast : ℤ → ℝ)
  let b_act_R : Fin p → ℝ := fun t ↦ b_S_R (eqv t).1
  have hM_act_v : M_act_R *ᵥ v = b_act_R := by
    ext t
    have ht : (eqv t).1 ∈ I_act := (eqv t).2
    have h1 := (Finset.mem_filter.mp ht).2
    simpa [M_act_R, M_act, M_R, b_act_R, Matrix.mulVec, dotProduct] using h1
  have hM_act_inj : Function.Injective M_act_R.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hw_act := (Matrix.mem_extremePoints_halfspacePolyhedron_iff.mp hv_half).2 w
    apply hw_act
    intro s hs
    have hs_mem : s ∈ I_act := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
    have ht := congrFun hw (eqv.symm ⟨s, hs_mem⟩)
    simpa [M_act_R, M_act, M_R, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using ht
  have hneg_rank : ((-M_act).map (Int.cast : ℤ → ℝ)).rank = n := by
    have hinj_neg : Function.Injective ((-M_act).map (Int.cast : ℤ → ℝ)).mulVecLin := by
      intro x y hxy
      apply hM_act_inj
      have hmap : (-M_act).map (Int.cast : ℤ → ℝ) = -M_act_R := by ext i j; simp [M_act_R]
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hmap, Matrix.neg_mulVec,
        Matrix.neg_mulVec, neg_inj] at hxy
      exact hxy
    exact ((Matrix.rank_eq_card_iff_mulVec_injective _).mpr hinj_neg).trans (Fintype.card_fin n)
  have hCv_eq : C_v = v +ᵥ ((-M_act).map (Int.cast : ℤ → ℝ)).nonnegCone := by
    have hmap : (-M_act).map (Int.cast : ℤ → ℝ) = -M_act_R := by ext i j; simp [M_act_R]
    ext x
    rw [Matrix.mem_vertexCone_iff, Set.mem_vadd_set]
    constructor
    · intro hx
      refine ⟨x - v, ?_, add_sub_cancel v x⟩
      rw [Matrix.mem_nonnegCone_iff, hmap]
      intro t
      have ht := (Finset.mem_filter.mp (eqv t).2).2
      have hxt : (M_R *ᵥ x) (eqv t).1 ≤ b_S_R (eqv t).1 := hx (eqv t).1 ht
      have hmul : (M_act_R *ᵥ (x - v)) t = (M_R *ᵥ x) (eqv t).1 - b_S_R (eqv t).1 := by
        rw [Matrix.mulVec_sub, Pi.sub_apply, hM_act_v]
        simp [M_act_R, M_act, M_R, b_act_R, Matrix.mulVec, dotProduct]
      change 0 ≤ ((-M_act_R) *ᵥ (x - v)) t
      rw [Matrix.neg_mulVec, Pi.neg_apply, hmul]
      linarith
    · rintro ⟨c, hc, rfl⟩ s hs
      rw [Matrix.mem_nonnegCone_iff, hmap] at hc
      have hs_mem : s ∈ I_act := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
      let t : Fin p := eqv.symm ⟨s, hs_mem⟩
      have hct := hc t
      change 0 ≤ ((-M_act_R) *ᵥ c) t at hct
      rw [Matrix.neg_mulVec, Pi.neg_apply, neg_nonneg] at hct
      have hcs : (M_R *ᵥ c) s ≤ 0 := by
        simpa [t, M_act_R, M_act, M_R, Matrix.mulVec, dotProduct] using hct
      rw [vadd_eq_add, Matrix.mulVec_add, Pi.add_apply, hs]
      linarith
  have hv_rat : v ∈ ratPoints (Fin n) :=
    extremePoints_subset_ratPoints_of_isRationalPolyhedron
      (isRationalPolyhedron_int_halfspacePolyhedron M b_S) hv_half
  choose vQ hvQ using mem_ratPoints_iff.mp hv_rat
  have hvQ_eq : v = fun j ↦ (vQ j : ℝ) := funext fun j ↦ (hvQ j).symm
  have hQ_closed : IsClosed (integerHull C_v) := by
    have hQ_rat := isRationalPolyhedron_integerHull (Matrix.isRationalPolyhedron_vertexCone M b_S v)
    obtain ⟨k, B, d, hQ_eq⟩ := isRationalPolyhedron_iff_exists_int_matrix.mp hQ_rat
    rw [hQ_eq]
    exact (B.map (Int.cast : ℤ → ℝ)).isClosed_halfspacePolyhedron _
  have hQ_le : ∀ y ∈ integerHull C_v, M_act_R.mulVecLin y ≤ b_act_R := by
    intro y hy t
    have hy_Cv : y ∈ C_v := integerHull_subset_of_convex (M_R.convex_vertexCone b_S_R v) hy
    have ht := (Finset.mem_filter.mp (eqv t).2).2
    have hyt := (Matrix.mem_vertexCone_iff.mp hy_Cv) (eqv t).1 ht
    simpa [M_act_R, M_act, M_R, b_act_R, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using
      hyt
  have hQ_ext_ne : (Set.extremePoints ℝ (integerHull C_v)).Nonempty :=
    exists_extremePoint_of_injective_le hQ_closed hM_act_inj hQ_le h0_hull
  have h0_mem_ext : (0 : Fin n → ℝ) ∈ Set.extremePoints ℝ (integerHull C_v) := by
    by_contra h0_not
    have hext_eq : Set.extremePoints ℝ (integerHull C_v) = {hR} := by
      apply Set.Subset.antisymm
      · intro z hz
        rcases (hz_prop z hz).1 with rfl | rfl
        · exact absurd hz h0_not
        · rfl
      · obtain ⟨z, hz⟩ := hQ_ext_ne
        rcases (hz_prop z hz).1 with rfl | rfl
        · exact absurd hz h0_not
        · exact Set.singleton_subset_iff.mpr hz
    have hstruct := integerHull_eq_vadd_of_extremePoints_eq_singleton hneg_rank vQ
      (hvQ_eq ▸ hCv_eq ▸ hext_eq)
    rw [← hvQ_eq, ← hCv_eq] at hstruct
    have hMv_ne : M_act_R *ᵥ v ≠ M_act_R *ᵥ hR := fun heq ↦ hvh (hM_act_inj heq)
    obtain ⟨t, ht_ne⟩ := Function.ne_iff.mp hMv_ne
    have hMv_t : (M_act_R *ᵥ v) t = b_S_R (eqv t).1 := congrFun hM_act_v t
    have hMh_t : (M_act_R *ᵥ hR) t = (M_R *ᵥ hR) (eqv t).1 := by
      simp [M_act_R, M_act, M_R, Matrix.mulVec, dotProduct]
    cases hs : (eqv t).1 with
    | inr k =>
      have h1 : b_S_R (Sum.inr k) = (A_R *ᵥ hR) k := by
        simp [b_S_R, b_S, spindleRhs_inr, A_R, hR, mulVec_intCast_apply]
      have h2 : (M_R *ᵥ hR) (Sum.inr k) = (A_R *ᵥ hR) k := by
        simp [M_R, M, A_R, Matrix.mulVec, dotProduct, spindleMatrix_inr]
      exact ht_ne (by rw [hMv_t, hMh_t, hs, h1, h2])
    | inl k =>
      have h1 : b_S_R (Sum.inl k) = 0 := by simp [b_S_R, b_S, spindleRhs_inl]
      have h2 : (M_R *ᵥ hR) (Sum.inl k) = -(A_R *ᵥ hR) k := by
        simp [M_R, M, A_R, Matrix.mulVec, dotProduct, spindleMatrix_inl, Finset.sum_neg_distrib]
      have hAhk_ne : (A_R *ᵥ hR) k ≠ 0 := by
        intro h0
        exact ht_ne (by rw [hMv_t, hMh_t, hs, h1, h2, h0, neg_zero])
      have hAhk_pos : 0 < (A_R *ᵥ hR) k :=
        lt_of_le_of_ne (Matrix.mem_nonnegCone_iff.mp hhC k) hAhk_ne.symm
      rw [hstruct] at h0_hull
      rcases Set.mem_vadd_set.mp h0_hull with ⟨c, hc, hc_add⟩
      have hc_eq : c = -hR := by
        rw [vadd_eq_add] at hc_add
        exact eq_neg_of_add_eq_zero_right hc_add
      have hct := (Matrix.mem_nonnegCone_iff.mp hc) t
      have hmap : (-M_act).map (Int.cast : ℤ → ℝ) = -M_act_R := by ext i j; simp [M_act_R]
      rw [Pi.zero_apply, hmap, hc_eq, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, hMh_t, hs,
        h2] at hct
      linarith
  have hh_mem_ext : hR ∈ Set.extremePoints ℝ (integerHull C_v) := by
    by_contra hh_not
    have hext_eq : Set.extremePoints ℝ (integerHull C_v) = {0} := by
      apply Set.Subset.antisymm
      · intro z hz
        rcases (hz_prop z hz).1 with rfl | rfl
        · rfl
        · exact absurd hz hh_not
      · obtain ⟨z, hz⟩ := hQ_ext_ne
        rcases (hz_prop z hz).1 with rfl | rfl
        · exact Set.singleton_subset_iff.mpr hz
        · exact absurd hz hh_not
    have hstruct := integerHull_eq_vadd_of_extremePoints_eq_singleton hneg_rank vQ
      (hvQ_eq ▸ hCv_eq ▸ hext_eq)
    rw [← hvQ_eq, ← hCv_eq] at hstruct
    have hMv_ne : M_act_R *ᵥ v ≠ 0 := fun heq ↦
      hv0 (hM_act_inj (by simpa [Matrix.mulVecLin_apply] using heq))
    obtain ⟨t, ht_ne⟩ := Function.ne_iff.mp hMv_ne
    have hMv_t : (M_act_R *ᵥ v) t = b_S_R (eqv t).1 := congrFun hM_act_v t
    cases hs : (eqv t).1 with
    | inl k =>
      have h1 : b_S_R (Sum.inl k) = 0 := by simp [b_S_R, b_S, spindleRhs_inl]
      exact ht_ne (by rw [hMv_t, hs, h1]; rfl)
    | inr k =>
      have h1 : b_S_R (Sum.inr k) = (A_R *ᵥ hR) k := by
        simp [b_S_R, b_S, spindleRhs_inr, A_R, hR, mulVec_intCast_apply]
      have hAhk_ne : (A_R *ᵥ hR) k ≠ 0 := by
        intro h0
        exact ht_ne (by rw [hMv_t, hs, h1, h0]; rfl)
      have hAhk_pos : 0 < (A_R *ᵥ hR) k :=
        lt_of_le_of_ne (Matrix.mem_nonnegCone_iff.mp hhC k) hAhk_ne.symm
      rw [hstruct] at hh_hull
      rcases Set.mem_vadd_set.mp hh_hull with ⟨c, hc, hc_add⟩
      have hc_eq : c = hR := by simpa [vadd_eq_add] using hc_add
      have hct := (Matrix.mem_nonnegCone_iff.mp hc) t
      have hmap : (-M_act).map (Int.cast : ℤ → ℝ) = -M_act_R := by ext i j; simp [M_act_R]
      have hMh_t : (M_act_R *ᵥ hR) t = (A_R *ᵥ hR) k := by
        simp [M_act_R, M_act, M, A_R, hs, Matrix.mulVec, dotProduct, spindleMatrix_inr]
      rw [Pi.zero_apply, hmap, hc_eq, Matrix.neg_mulVec, Pi.neg_apply, hMh_t] at hct
      linarith
  have hseg0 : IsExtreme ℝ (spindle A hR) (segment ℝ 0 v) := by
    rw [segment_symm]
    exact (hz_prop 0 h0_mem_ext).2
  have hsegh : IsExtreme ℝ (spindle A hR) (segment ℝ v hR) := (hz_prop hR hh_mem_ext).2
  exact ⟨hseg0, hsegh⟩

/-- Interior case of Theorem 1.4: when `h ∈ interior C(A)`. -/
private lemma bimodular_nontrivial_hilbert_eq_half_add_half_of_mem_interior {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hbimod : A.maxFullColMinor = 2)
    {h : Fin n → ℝ}
    (hh : IsNontrivialHilbertElem A (Optimization.intLatticeReal (Fin n)) h)
    (hint : h ∈ interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone) :
    ∃ u₁ ∈ A.normalizedRayGens, ∃ u₂ ∈ A.normalizedRayGens, u₁ ≠ u₂ ∧
      h = (1 / 2 : ℝ) • (fun j ↦ (u₁ j : ℝ)) + (1 / 2 : ℝ) • (fun j ↦ (u₂ j : ℝ)) := by
  have hn2 : 2 ≤ n := two_le_dim_of_isNontrivialHilbertElem hr hh
  obtain ⟨hh_hb, hh_not_triv⟩ := (isNontrivialHilbertElem_def A _ h).mp hh
  obtain ⟨hh_ne, hhC, hh_lat, _⟩ := Optimization.isHilbertBasisElem_iff.mp hh_hb
  obtain ⟨h_int, rfl⟩ := Optimization.mem_intLatticeReal_iff.mp hh_lat
  set hR : Fin n → ℝ := Pi.intCastAddMonoidHom (Fin n) h_int
  have hsp_eq : spindle A hR =
      ((spindleMatrix A).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun s ↦ (spindleRhs A h_int s : ℝ)) :=
    spindle_eq_halfspacePolyhedron A h_int
  have hsp_rat : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin n)) (spindle A hR) := by
    rw [hsp_eq]
    exact isRationalPolyhedron_int_halfspacePolyhedron (spindleMatrix A) (spindleRhs A h_int)
  have hsp_ne : (spindle A hR).Nonempty :=
    ⟨0, (zero_and_self_mem_extremePoints_spindle hr hhC).1.1⟩
  have hsp_conv_ext :=
    (convexHull_extremePoints_of_isRationalPolyhedron_of_isBounded
      hsp_rat (isBounded_spindle hr hR) hsp_ne).2
  have hex_v : ∃ v ∈ Set.extremePoints ℝ (spindle A hR), v ≠ 0 ∧ v ≠ hR := by
    by_contra! hall
    have hsub_ext :
        Set.extremePoints ℝ (spindle A hR) ⊆ (Submodule.span ℝ ({hR} : Set _) : Set _) :=
      fun v hv ↦ by
        rcases eq_or_ne v 0 with rfl | hv0
        · exact (Submodule.span ℝ {hR}).zero_mem
        · rw [hall v hv hv0]; exact Submodule.subset_span (Set.mem_singleton hR)
    have hsp_sub : spindle A hR ⊆ (Submodule.span ℝ ({hR} : Set _) : Set _) := by
      rw [← hsp_conv_ext]
      exact convexHull_min hsub_ext (Submodule.span ℝ {hR}).convex
    have hspan_le : Submodule.span ℝ (spindle A hR) ≤ Submodule.span ℝ ({hR} : Set _) :=
      Submodule.span_le.mpr hsp_sub
    have hdim_le : Module.finrank ℝ (Submodule.span ℝ (spindle A hR)) ≤ 1 :=
      (Submodule.finrank_mono hspan_le).trans (finrank_span_singleton hh_ne).le
    have hdim_eq : Module.finrank ℝ (Submodule.span ℝ (spindle A hR)) = n :=
      (finrank_span_spindle_eq_iff_mem_interior hr hhC).mpr hint
    omega
  obtain ⟨v, hv_ext, hv0, hvh⟩ := hex_v
  obtain ⟨hseg0, hsegh⟩ :=
    bimodular_spindle_vertex_adjacent_zero_and_hilbert hr hbimod hh hint hv_ext hv0 hvh
  have hv_ray : (A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone.IsExtremalRayGen v :=
    isExtremalRayGen_of_isExtreme_segment_zero hr hv0 hseg0
  have hw_ray : (A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone.IsExtremalRayGen (hR - v) :=
    isExtremalRayGen_of_isExtreme_segment_zero hr (sub_ne_zero.mpr hvh.symm)
      (isExtreme_segment_zero_sub_of_segment_self hsegh)
  obtain ⟨r₁, hr₁_prim, c₁, hc₁_pos, hcr₁⟩ := Matrix.exists_mem_primitiveRayGens_smul_eq hv_ray
  obtain ⟨r₂, hr₂_prim, c₂, hc₂_pos, hcr₂⟩ := Matrix.exists_mem_primitiveRayGens_smul_eq hw_ray
  let s₁ : ℕ := A.rayScaleFactor r₁
  let s₂ : ℕ := A.rayScaleFactor r₂
  have hs₁_pos : (0 : ℝ) < (s₁ : ℝ) :=
    Nat.cast_pos.mpr (Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens hr₁_prim)
  have hs₂_pos : (0 : ℝ) < (s₂ : ℝ) :=
    Nat.cast_pos.mpr (Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens hr₂_prim)
  let u₁ : Fin n → ℤ := (s₁ : ℤ) • r₁
  let u₂ : Fin n → ℤ := (s₂ : ℤ) • r₂
  have hu₁ : u₁ ∈ A.normalizedRayGens := Matrix.mem_normalizedRayGens_iff.mpr ⟨r₁, hr₁_prim, rfl⟩
  have hu₂ : u₂ ∈ A.normalizedRayGens := Matrix.mem_normalizedRayGens_iff.mpr ⟨r₂, hr₂_prim, rfl⟩
  let w₁ : ℝ := c₁ / (s₁ : ℝ)
  let w₂ : ℝ := c₂ / (s₂ : ℝ)
  have hw₁_pos : 0 < w₁ := div_pos hc₁_pos hs₁_pos
  have hw₂_pos : 0 < w₂ := div_pos hc₂_pos hs₂_pos
  have hv_eq : w₁ • (fun j ↦ (u₁ j : ℝ)) = v := by
    rw [← hcr₁]
    ext j
    simp only [w₁, u₁, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    have hs₁_ne : (s₁ : ℝ) ≠ 0 := hs₁_pos.ne'
    field_simp [hs₁_ne]
  have hsub_eq : w₂ • (fun j ↦ (u₂ j : ℝ)) = hR - v := by
    rw [← hcr₂]
    ext j
    simp only [w₂, u₂, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    have hs₂_ne : (s₂ : ℝ) ≠ 0 := hs₂_pos.ne'
    field_simp [hs₂_ne]
  have hsum : hR = w₁ • (fun j ↦ (u₁ j : ℝ)) + w₂ • (fun j ↦ (u₂ j : ℝ)) := by
    rw [hv_eq, hsub_eq, add_sub_cancel]
  have hu_ne : u₁ ≠ u₂ := by
    intro heq
    apply hh_not_triv
    rw [isTrivialHilbertElem_def]
    have hsmul : hR = ((w₁ + w₂) * (s₁ : ℝ)) • fun j ↦ (r₁ j : ℝ) := by
      rw [hsum, ← heq, ← add_smul]
      ext j
      simp [u₁, mul_assoc]
    rw [hsmul]
    exact (PointedCone.isExtremalRayGen_smul_iff (mul_pos (add_pos hw₁_pos hw₂_pos) hs₁_pos)).mpr
      (Matrix.mem_primitiveRayGens_iff.mp hr₁_prim).2
  obtain ⟨hw₁_half, hw₂_half⟩ :=
    bimodular_two_ray_coeffs_eq_half hr hbimod hh hu₁ hu₂ hu_ne hw₁_pos hw₂_pos hsum
  exact ⟨u₁, hu₁, u₂, hu₂, hu_ne, by rw [hsum, hw₁_half, hw₂_half]⟩

end InteriorBimodular

/-! ### Step 3: General Theorem 1.4 and SHC corollaries -/

section MainResults

/-- Under full column rank, the maximal full-column minor satisfies `1 ≤ A.maxFullColMinor`. -/
private lemma one_le_maxFullColMinor_of_rank {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) :
    1 ≤ A.maxFullColMinor := by
  obtain ⟨hmin_pos, e, he_eq⟩ := Matrix.minInvColMinor_pos_of_rank_eq hr
  have habs_pos : (1 : ℤ) ≤ |(A.submatrix e id).det| := by
    have hnat : (1 : ℕ) ≤ (A.submatrix e id).det.natAbs := by omega
    rw [← Int.natCast_natAbs]
    exact_mod_cast hnat
  exact habs_pos.trans (A.abs_det_submatrix_le_maxFullColMinor e)

/-- **Theorem 1.4** (`\label{bimodtheorem}`, L246–252 & L913–932): every nontrivial Hilbert basis
element `h` of a full-column-rank bimodular cone `C(A)` (`A.maxFullColMinor = 2`) with respect to
`ℤ^n` equals `(1 / 2) • u₁ + (1 / 2) • u₂` for two distinct normalized extreme-ray generators
`u₁ ≠ u₂` in `A.normalizedRayGens`. -/
theorem bimodular_nontrivial_hilbert_eq_half_add_half {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hbimod : A.maxFullColMinor = 2)
    {h : Fin n → ℝ}
    (hh : IsNontrivialHilbertElem A (Optimization.intLatticeReal (Fin n)) h) :
    ∃ u₁ ∈ A.normalizedRayGens, ∃ u₂ ∈ A.normalizedRayGens, u₁ ≠ u₂ ∧
      h = (1 / 2 : ℝ) • (fun j ↦ (u₁ j : ℝ)) + (1 / 2 : ℝ) • (fun j ↦ (u₂ j : ℝ)) := by
  by_cases hint : h ∈ interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone
  · exact bimodular_nontrivial_hilbert_eq_half_add_half_of_mem_interior hr hbimod hh hint
  · obtain ⟨hh_hb, hh_not_triv⟩ := (isNontrivialHilbertElem_def A _ h).mp hh
    obtain ⟨r, k, hrk, _, _, _, V, H, hTail, hH_det, hrank_tail, hhTail_hb, hhTail_int, hlift_eq,
      _, hmax_minor, hray_prop, htriv⟩ :=
      exists_fullDim_face_projection hr (Optimization.mem_coneHilbertBasis_iff.mpr hh_hb) hint
    let A' : Matrix (Fin m) (Fin n) ℤ := A * (V : Matrix (Fin n) (Fin n) ℤ)
    let A'_tail : Matrix (Fin m) (Fin k) ℤ :=
      A'.submatrix id fun j : Fin k ↦ ⟨r + j.1, by omega⟩
    let V_R : Matrix (Fin n) (Fin n) ℝ := (V : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)
    let V_inv_R : Matrix (Fin n) (Fin n) ℝ :=
      (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)
    let h' : Fin n → ℝ := V_inv_R *ᵥ h
    have hhTail_not_triv : ¬ IsTrivialHilbertElem A'_tail hTail := fun hT ↦ hh_not_triv (htriv hT)
    have hhTail_nontriv :
        IsNontrivialHilbertElem A'_tail (Optimization.intLatticeReal (Fin k)) hTail :=
      (isNontrivialHilbertElem_def A'_tail _ hTail).mpr
        ⟨Optimization.mem_coneHilbertBasis_iff.mp hhTail_hb, hhTail_not_triv⟩
    have htail_ge1 : 1 ≤ A'_tail.maxFullColMinor := one_le_maxFullColMinor_of_rank hrank_tail
    have hH_ge1 : (1 : ℤ) ≤ (H.det.natAbs : ℤ) := by
      exact_mod_cast Int.natAbs_pos.mpr hH_det
    have htail_le2 : A'_tail.maxFullColMinor ≤ 2 := by
      have h1 : A'_tail.maxFullColMinor ≤ (H.det.natAbs : ℤ) * A'_tail.maxFullColMinor :=
        le_mul_of_one_le_left (by omega) hH_ge1
      have h2 : (H.det.natAbs : ℤ) * A'_tail.maxFullColMinor ≤ A.maxFullColMinor := hmax_minor
      omega
    have htail_bimod : A'_tail.maxFullColMinor = 2 := by
      by_contra hne2
      have htail_one : A'_tail.maxFullColMinor = 1 := by omega
      exact hhTail_not_triv
        (isTrivialHilbertElem_of_maxFullColMinor_eq_one hrank_tail htail_one hhTail_hb)
    obtain ⟨u₁, hu₁, u₂, hu₂, hu_ne, hhTail_eq⟩ :=
      bimodular_nontrivial_hilbert_eq_half_add_half_of_mem_interior hrank_tail htail_bimod
        hhTail_nontriv hhTail_int
    let u_fin : Fin 2 → Fin k → ℤ := ![u₁, u₂]
    let w_fin : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    have hu_fin : ∀ i : Fin 2, u_fin i ∈ A'_tail.normalizedRayGens := fun i ↦ by
      fin_cases i
      · exact hu₁
      · exact hu₂
    have hw_fin : ∀ i : Fin 2, 0 ≤ w_fin i := fun i ↦ by
      fin_cases i <;> norm_num [w_fin]
    have hsum_tail : ∑ i : Fin 2, w_fin i • (fun j ↦ (u_fin i j : ℝ)) = hTail := by
      rw [Fin.sum_univ_two]
      simpa [u_fin, w_fin] using hhTail_eq.symm
    have hhTail_nontriv' : IsNontrivialHilbertElem A'_tail (intLattice k) hTail :=
      (intLattice_def k).symm ▸ hhTail_nontriv
    have hu₁_prim : u₁ ∈ A'_tail.primitiveRayGens :=
      (intVecGcd_eq_one_of_pos_coeff_maxFullColMinor_le_three hrank_tail (Or.inl htail_bimod)
        hhTail_nontriv' hu_fin hw_fin hsum_tail (i := 0) (by norm_num [w_fin])).2
    have hu₂_prim : u₂ ∈ A'_tail.primitiveRayGens :=
      (intVecGcd_eq_one_of_pos_coeff_maxFullColMinor_le_three hrank_tail (Or.inl htail_bimod)
        hhTail_nontriv' hu_fin hw_fin hsum_tail (i := 1) (by norm_num [w_fin])).2
    let r₁ : Fin n → ℤ := liftVec r k n hrk u₁
    let r₂ : Fin n → ℤ := liftVec r k n hrk u₂
    have hr₁_prim : r₁ ∈ A'.primitiveRayGens := (hray_prop u₁ hu₁_prim).1
    have hr₂_prim : r₂ ∈ A'.primitiveRayGens := (hray_prop u₂ hu₂_prim).1
    have hr_ne : r₁ ≠ r₂ := fun h12 ↦ hu_ne (liftVec_inj hrk h12)
    let s₁ : ℕ := A'.rayScaleFactor r₁
    let s₂ : ℕ := A'.rayScaleFactor r₂
    have hs₁_pos : (0 : ℝ) < (s₁ : ℝ) :=
      Nat.cast_pos.mpr (Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens hr₁_prim)
    have hs₂_pos : (0 : ℝ) < (s₂ : ℝ) :=
      Nat.cast_pos.mpr (Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens hr₂_prim)
    let v₁ : Fin n → ℤ := (s₁ : ℤ) • r₁
    let v₂ : Fin n → ℤ := (s₂ : ℤ) • r₂
    have hv₁ : v₁ ∈ A'.normalizedRayGens := Matrix.mem_normalizedRayGens_iff.mpr ⟨r₁, hr₁_prim, rfl⟩
    have hv₂ : v₂ ∈ A'.normalizedRayGens := Matrix.mem_normalizedRayGens_iff.mpr ⟨r₂, hr₂_prim, rfl⟩
    have hv_ne : v₁ ≠ v₂ := fun h12 ↦ hr_ne ((Matrix.rayScaleFactor_smul_bijOn A').injOn
      hr₁_prim hr₂_prim h12)
    have hV_inv_mul : V_inv_R * V_R = 1 := by
      ext i j
      have h1 := congrFun (congrFun (Units.inv_mul V) i) j
      simpa [V_inv_R, V_R, Matrix.mul_apply, Matrix.one_apply] using congrArg (Int.cast : ℤ → ℝ) h1
    have hV_mul_inv : V_R * V_inv_R = 1 := by
      ext i j
      have h1 := congrFun (congrFun (Units.mul_inv V) i) j
      simpa [V_inv_R, V_R, Matrix.mul_apply, Matrix.one_apply] using congrArg (Int.cast : ℤ → ℝ) h1
    have hA'_rank : (A'.map (Int.cast : ℤ → ℝ)).rank = n := by
      have hA'_map : A'.map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * V_R := by
        ext i j; simp [A', V_R, Matrix.mul_apply]
      have hinj : Function.Injective (A'.map (Int.cast : ℤ → ℝ)).mulVecLin := fun x y hxy ↦ by
        simp only [Matrix.mulVecLin_apply, hA'_map, ← Matrix.mulVec_mulVec] at hxy
        have hVx := mulVecLin_injective_of_rank hr hxy
        have hback := congrArg (V_inv_R *ᵥ ·) hVx
        simpa [Matrix.mulVec_mulVec, hV_inv_mul] using hback
      exact ((Matrix.rank_eq_card_iff_mulVec_injective _).mpr hinj).trans (Fintype.card_fin n)
    have hV_det_abs : |(V : Matrix (Fin n) (Fin n) ℤ).det| = 1 := by
      have hmul :
          (V : Matrix (Fin n) (Fin n) ℤ).det * (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ).det = 1 := by
        rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
    have hA'_bimod : A'.maxFullColMinor = 2 := by
      dsimp only [A']
      rw [Matrix.maxFullColMinor_mul_right, hV_det_abs, one_mul, hbimod]
    have hh'_nontriv : IsNontrivialHilbertElem A' (Optimization.intLatticeReal (Fin n)) h' := by
      have h1 := (isNontrivialHilbertElem_intLattice_mul_unit_iff A V h).mp
        ((intLattice_def n).symm ▸ hh)
      exact (intLattice_def n) ▸ h1
    let w₁' : ℝ := (1 / 2 : ℝ) / (s₁ : ℝ)
    let w₂' : ℝ := (1 / 2 : ℝ) / (s₂ : ℝ)
    have hh'_eq : h' = w₁' • (fun j ↦ (v₁ j : ℝ)) + w₂' • (fun j ↦ (v₂ j : ℝ)) := by
      have hstep :
          h' = (1 / 2 : ℝ) • (fun j ↦ (r₁ j : ℝ)) + (1 / 2 : ℝ) • (fun j ↦ (r₂ j : ℝ)) := by
        calc h' = liftVec r k n hrk hTail := hlift_eq.symm
          _ = liftVecLinearMap r k n hrk ((1 / 2 : ℝ) • (fun j ↦ (u₁ j : ℝ)) +
                (1 / 2 : ℝ) • (fun j ↦ (u₂ j : ℝ))) := by
                  rw [hhTail_eq, ← liftVecLinearMap_apply]
          _ = (1 / 2 : ℝ) • liftVec r k n hrk (fun j ↦ (u₁ j : ℝ)) +
                (1 / 2 : ℝ) • liftVec r k n hrk (fun j ↦ (u₂ j : ℝ)) := by
                  rw [map_add, map_smul, map_smul, liftVecLinearMap_apply, liftVecLinearMap_apply]
          _ = (1 / 2 : ℝ) • (fun j ↦ (r₁ j : ℝ)) + (1 / 2 : ℝ) • (fun j ↦ (r₂ j : ℝ)) := by
                rw [← liftVec_intCast hrk u₁, ← liftVec_intCast hrk u₂]
      rw [hstep]
      ext j
      simp only [w₁', w₂', v₁, v₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
        Int.cast_natCast]
      have hs₁_ne : (s₁ : ℝ) ≠ 0 := hs₁_pos.ne'
      have hs₂_ne : (s₂ : ℝ) ≠ 0 := hs₂_pos.ne'
      field_simp [hs₁_ne, hs₂_ne]
    obtain ⟨hw₁'_half, hw₂'_half⟩ := bimodular_two_ray_coeffs_eq_half hA'_rank hA'_bimod
      hh'_nontriv hv₁ hv₂ hv_ne (div_pos one_half_pos hs₁_pos) (div_pos one_half_pos hs₂_pos) hh'_eq
    let u₁' : Fin n → ℤ := (V : Matrix (Fin n) (Fin n) ℤ) *ᵥ v₁
    let u₂' : Fin n → ℤ := (V : Matrix (Fin n) (Fin n) ℤ) *ᵥ v₂
    have hu₁' : u₁' ∈ A.normalizedRayGens := (mem_normalizedRayGens_mul_unit_iff A V v₁).mp hv₁
    have hu₂' : u₂' ∈ A.normalizedRayGens := (mem_normalizedRayGens_mul_unit_iff A V v₂).mp hv₂
    have hu'_ne : u₁' ≠ u₂' := fun h12 ↦ hv_ne <| by
      have hback := congrArg ((↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ) *ᵥ ·) h12
      simpa [u₁', u₂', Matrix.mulVec_mulVec] using hback
    have hh_final : h = (1 / 2 : ℝ) • (fun j ↦ (u₁' j : ℝ)) +
        (1 / 2 : ℝ) • (fun j ↦ (u₂' j : ℝ)) := by
      have hVh' : V_R *ᵥ h' = h := by
        dsimp only [h']; rw [Matrix.mulVec_mulVec, hV_mul_inv, Matrix.one_mulVec]
      rw [← hVh', hh'_eq]
      dsimp only [w₁', w₂']
      rw [hw₁'_half, hw₂'_half, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      congr 1 <;> (ext j; simp [V_R, u₁', u₂', Matrix.mulVec, dotProduct])
    exact ⟨u₁', hu₁', u₂', hu₂', hu'_ne, hh_final⟩

/-- **Bimodular SHC corollary** (L253): every full-column-rank bimodular cone (`Δ(A) = 2`)
satisfies the Strong Hilbert Basis Conjecture. -/
theorem coneSatisfiesSHC_of_maxFullColMinor_eq_two {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hbimod : A.maxFullColMinor = 2) :
    Optimization.ConeSatisfiesSHC A := by
  rw [Optimization.coneSatisfiesSHC_iff]
  intro h hh
  by_cases htriv : IsTrivialHilbertElem A h
  · exact mem_convexHull_insert_zero_of_isTrivialHilbertElem hh htriv
  · have hnontriv : IsNontrivialHilbertElem A (Optimization.intLatticeReal (Fin n)) h :=
      (isNontrivialHilbertElem_def A _ h).mpr ⟨Optimization.mem_coneHilbertBasis_iff.mp hh, htriv⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, _, hh_eq⟩ :=
      bimodular_nontrivial_hilbert_eq_half_add_half hr hbimod hnontriv
    have hu₁_mem : (fun j ↦ (u₁ j : ℝ)) ∈
        convexHull ℝ (insert (0 : Fin n → ℝ) A.normalizedRayGensReal) :=
      subset_convexHull ℝ _ (Set.mem_insert_of_mem 0
        (Matrix.mem_normalizedRayGensReal_iff.mpr ⟨u₁, hu₁, rfl⟩))
    have hu₂_mem : (fun j ↦ (u₂ j : ℝ)) ∈
        convexHull ℝ (insert (0 : Fin n → ℝ) A.normalizedRayGensReal) :=
      subset_convexHull ℝ _ (Set.mem_insert_of_mem 0
        (Matrix.mem_normalizedRayGensReal_iff.mpr ⟨u₂, hu₂, rfl⟩))
    rw [hh_eq]
    exact (convex_convexHull ℝ _) hu₁_mem hu₂_mem (by norm_num) (by norm_num) (by norm_num)

/-- **Combined unimodular/bimodular SHC corollary** (L253): every full-column-rank cone with
`A.maxFullColMinor ≤ 2` satisfies the Strong Hilbert Basis Conjecture. -/
theorem coneSatisfiesSHC_of_maxFullColMinor_le_two {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hle : A.maxFullColMinor ≤ 2) :
    Optimization.ConeSatisfiesSHC A := by
  have hge1 : 1 ≤ A.maxFullColMinor := one_le_maxFullColMinor_of_rank hr
  rcases (by omega : A.maxFullColMinor = 1 ∨ A.maxFullColMinor = 2) with h1 | h2
  · exact coneSatisfiesSHC_of_maxFullColMinor_eq_one hr h1
  · exact coneSatisfiesSHC_of_maxFullColMinor_eq_two hr h2

end MainResults

end Papers.arxiv_2110_02893
