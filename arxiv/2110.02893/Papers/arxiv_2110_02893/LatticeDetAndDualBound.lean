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

public import PaperLib.LinearAlgebra.Matrix.IntegerLattice
public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import PaperLib.Optimization.IntegerProgramming.NormalizedHilbertHeight
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2110_02893.Defs

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.MaximalMinor
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Lattice Determinant and Dual Hilbert-Basis Bounds (Lemmas 2.2 and 2.3)

Formalization of Lemma 2.2, the quotient isomorphism and index for
`Λ / ℤ^n`, Lemma 2.3, and the rational Weak Hilbert Basis Conjecture
reduction from Henk–Kuhlmann–Weismantel (`arXiv:2110.02893`, *SIAM J. Discrete Math.* 2022) under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2110_02893

open scoped Matrix

/-! ### Private matrix cast, Smith normal form, and minor helpers -/

section Helpers

private lemma map_intCast_mul {S : Type*} [CommRing S] {k l p : ℕ}
    (A : Matrix (Fin k) (Fin l) ℤ) (B : Matrix (Fin l) (Fin p) ℤ) :
    (A * B).map (Int.cast : ℤ → S) = A.map (Int.cast : ℤ → S) * B.map (Int.cast : ℤ → S) := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ratCast_mul {k l p : ℕ}
    (A : Matrix (Fin k) (Fin l) ℚ) (B : Matrix (Fin l) (Fin p) ℚ) :
    (A * B).map (Rat.cast : ℚ → ℝ) = A.map (Rat.cast : ℚ → ℝ) * B.map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_intCast_ratCast {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℤ) :
    (A.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) = A.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp

private lemma mulVec_intCast {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) (v : Fin l → ℤ) :
    (M.map (Int.cast : ℤ → ℝ)) *ᵥ (fun j ↦ (v j : ℝ)) = fun i ↦ ((M *ᵥ v) i : ℝ) := by
  ext i; simp [Matrix.mulVec, dotProduct]

private lemma map_one_cast {R S : Type*} [Zero R] [One R] [Zero S] [One S]
    (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1) (r : ℕ) :
    (1 : Matrix (Fin r) (Fin r) R).map f = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h, hf0, hf1]

private lemma snoc_last_apply {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (v : Fin n → R) (j : Fin n) :
    Fin.snoc (α := fun _ ↦ Fin n → R) M v (Fin.last m) j = v j := by
  change Fin.snoc (α := fun _ ↦ Fin n → R) (fun i ↦ M i) v (Fin.last m) j = v j
  rw [Fin.snoc_last]

private lemma snoc_castSucc_apply {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (v : Fin n → R) (k : Fin m) (j : Fin n) :
    Fin.snoc (α := fun _ ↦ Fin n → R) M v k.castSucc j = M k j := by
  change Fin.snoc (α := fun _ ↦ Fin n → R) (fun i ↦ M i) v k.castSucc j = M k j
  rw [Fin.snoc_castSucc]

private lemma coe_colMinorGcd_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (A.colMinorGcd : ℤ) = Aᵀ.minorGcd := by
  classical rw [Matrix.colMinorGcd_def]; convert Int.natAbs_of_nonneg (Matrix.minorGcd_nonneg Aᵀ)

private lemma isUnit_det_gl_inv {r : ℕ} (U : GL (Fin r) ℤ) :
    IsUnit (↑U⁻¹ : Matrix (Fin r) (Fin r) ℤ).det := by
  have h1 := congrArg Matrix.det (Units.inv_mul U)
  rw [Matrix.det_mul, Matrix.det_one] at h1; exact IsUnit.of_mul_eq_one _ h1

private lemma rank_intCast_eq_of_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hdet : A.det ≠ 0) : (A.map (Int.cast : ℤ → ℝ)).rank = n := by
  have h := RingHom.map_det (Int.castRingHom ℝ) A
  rw [RingHom.mapMatrix_apply] at h
  have hunit : IsUnit (A.map (Int.cast : ℤ → ℝ)).det :=
    h.symm ▸ Ne.isUnit (Int.cast_ne_zero.mpr hdet)
  rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hunit), Fintype.card_fin]

private lemma mulVecLin_injective_of_rank_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) :
    Function.Injective (A.map (Int.cast : ℤ → ℝ)).mulVecLin :=
  (Matrix.rank_eq_card_iff_mulVec_injective _).mp (by simpa using hr)

private lemma rowIntLattice_eq_range_transpose_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (rowIntLattice A : Set (Fin n → ℝ)) =
      Set.range fun y : Fin m → ℤ ↦ (Aᵀ.map (Int.cast : ℤ → ℝ)) *ᵥ fun i ↦ (y i : ℝ) := by
  ext x; refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · rw [SetLike.mem_coe, rowIntLattice_def] at hx
    induction hx using AddSubgroup.closure_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      exact ⟨Pi.single i 1, by ext j; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
    | zero => exact ⟨0, by ext j; simp [Matrix.mulVec, dotProduct]⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨y₁, rfl⟩ := ih₁; obtain ⟨y₂, rfl⟩ := ih₂; refine ⟨y₁ + y₂, ?_⟩
      dsimp only; rw [mulVec_intCast, mulVec_intCast, mulVec_intCast, Matrix.mulVec_add]
      ext j; simp
    | neg _ _ ih =>
      obtain ⟨y, rfl⟩ := ih; refine ⟨-y, ?_⟩
      dsimp only; rw [mulVec_intCast, mulVec_intCast, Matrix.mulVec_neg]; ext j; simp
  · rw [← hy, SetLike.mem_coe]
    have hsum : (Aᵀ.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (y i : ℝ)) =
        ∑ i : Fin m, y i • (fun j : Fin n ↦ (A i j : ℝ)) := by
      ext j; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
        Finset.sum_apply, zsmul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    dsimp only; rw [hsum]
    refine AddSubgroup.sum_mem _ fun i _ ↦ AddSubgroup.zsmul_mem _ ?_ (y i)
    rw [rowIntLattice_def]; exact AddSubgroup.subset_closure ⟨i, rfl⟩

private lemma snf_rank_eq_of_rank_eq {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) (hrn : r ≤ n)
    {U : GL (Fin n) ℤ} {V : GL (Fin m) ℤ} {d : Fin r → ℤ}
    (hSNF : (U : Matrix (Fin n) (Fin n) ℤ) * Aᵀ * (V : Matrix (Fin m) (Fin m) ℤ) =
      Matrix.rectDiagonal n m d) : r = n := by
  by_contra hne
  have hzero : Aᵀ.minorGcd = 0 := by
    rw [← Matrix.minorGcd_unit_mul_unit U Aᵀ V, hSNF,
      Matrix.minorGcd_rectDiagonal_of_lt (lt_of_le_of_ne hrn hne) d]
  have hpos : 0 < A.colMinorGcd := Matrix.colMinorGcd_pos_of_rank_eq hr
  have hcoe : (A.colMinorGcd : ℤ) = Aᵀ.minorGcd := coe_colMinorGcd_eq A
  omega

private lemma real_dual_of_rat_dual {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (N : Matrix (Fin r) (Fin r) ℚ)
    (h1 : Mᵀ.map (Int.cast : ℤ → ℚ) * N = 1) (h2 : N * Mᵀ.map (Int.cast : ℤ → ℚ) = 1) :
    (M.map (Int.cast : ℤ → ℝ))ᵀ * N.map (Rat.cast : ℚ → ℝ) = 1 ∧
      N.map (Rat.cast : ℚ → ℝ) * (M.map (Int.cast : ℤ → ℝ))ᵀ = 1 := by
  have hT : (M.map (Int.cast : ℤ → ℝ))ᵀ = (Mᵀ.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) := by
    ext i j; simp
  refine ⟨?_, ?_⟩
  · rw [hT, ← map_ratCast_mul, h1, map_one_cast Rat.cast Rat.cast_zero Rat.cast_one r]
  · rw [hT, ← map_ratCast_mul, h2, map_one_cast Rat.cast Rat.cast_zero Rat.cast_one r]

end Helpers

/-! ### Lemma 2.2: Lattice bases and determinants of `rowIntLattice` and `rhsLattice` -/

section LatticeDeterminant

/-- Any two lattice bases `B₁` and `B₂` of the same subgroup `Γ ≤ ℝ^n` satisfy
`latticeDet B₁ = latticeDet B₂`. -/
theorem latticeDet_eq_of_isLatticeBasis {n : ℕ} {Γ : AddSubgroup (Fin n → ℝ)}
    {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} (hB₁ : IsLatticeBasis Γ B₁) (hB₂ : IsLatticeBasis Γ B₂) :
    latticeDet B₁ = latticeDet B₂ := by
  rw [isLatticeBasis_def] at hB₁ hB₂
  have hcol (A B : Matrix (Fin n) (Fin n) ℝ)
      (hA : (Γ : Set (Fin n → ℝ)) = Set.range fun z : Fin n → ℤ ↦ A *ᵥ fun k ↦ (z k : ℝ))
      (hB : (Γ : Set (Fin n → ℝ)) = Set.range fun z : Fin n → ℤ ↦ B *ᵥ fun k ↦ (z k : ℝ)) :
      ∃ M : Matrix (Fin n) (Fin n) ℤ, A = B * M.map (Int.cast : ℤ → ℝ) := by
    have hmem : ∀ j : Fin n, ∃ z : Fin n → ℤ, A.col j = B *ᵥ fun k ↦ (z k : ℝ) := fun j ↦ by
      have hj : A.col j ∈ (Γ : Set (Fin n → ℝ)) := hA ▸ ⟨Pi.single j 1, by
        ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
      obtain ⟨z, hz⟩ := hB ▸ hj; exact ⟨z, hz.symm⟩
    choose z hz using hmem
    exact ⟨Matrix.of fun i j ↦ z j i, by
      ext i j; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (hz j) i⟩
  obtain ⟨M₁, hB₁_eq⟩ := hcol B₁ B₂ hB₁.2 hB₂.2
  obtain ⟨M₂, hB₂_eq⟩ := hcol B₂ B₁ hB₂.2 hB₁.2
  have hdet (A B : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
      (h : A = B * M.map (Int.cast : ℤ → ℝ)) : A.det = B.det * (M.det : ℝ) := by
    rw [h, Matrix.det_mul, show (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) from
      (RingHom.map_det (Int.castRingHom ℝ) M).symm]
  have hdet₁ := hdet B₁ B₂ M₁ hB₁_eq; have hdet₂ := hdet B₂ B₁ M₂ hB₂_eq
  have hprod_R : ((M₂.det * M₁.det : ℤ) : ℝ) = 1 := mul_left_cancel₀ hB₁.1 <| by
    calc B₁.det * ((M₂.det * M₁.det : ℤ) : ℝ)
        = (B₁.det * (M₂.det : ℝ)) * (M₁.det : ℝ) := by push_cast; ring
      _ = B₁.det * 1 := by rw [← hdet₂, ← hdet₁, mul_one]
  have hprod_Z : M₁.det * M₂.det = 1 :=
    mul_comm M₂.det M₁.det ▸ Int.cast_injective (α := ℝ) (by simpa using hprod_R)
  have habs : |(M₁.det : ℝ)| = 1 := by
    rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one M₂.det hprod_Z) with h | h <;> simp [h]
  rw [latticeDet_def, latticeDet_def, hdet₁, abs_mul, habs, mul_one]

/-- For a square integer matrix `A : Matrix (Fin n) (Fin n) ℤ`, `A.colMinorGcd = A.det.natAbs`. -/
theorem colMinorGcd_eq_natAbs_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    A.colMinorGcd = A.det.natAbs := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← Int.natCast_dvd_natCast, coe_colMinorGcd_eq, Int.natCast_natAbs, dvd_abs,
      ← Matrix.det_transpose A]
    have hdvd := Matrix.minorGcd_dvd Aᵀ (Function.Embedding.refl (Fin n))
    rwa [show Aᵀ.submatrix id (Function.Embedding.refl (Fin n)) = Aᵀ by ext; rfl] at hdvd
  · rw [Matrix.dvd_colMinorGcd_iff]; intro e
    let π : Equiv.Perm (Fin n) :=
      Equiv.ofBijective e ⟨e.injective, Finite.surjective_of_injective e.injective⟩
    rw [show A.submatrix e id = A.submatrix π id from rfl, Matrix.det_permute,
      Int.natCast_natAbs, abs_dvd]; exact dvd_mul_left A.det _

/-- Explicit Smith-normal-form dual lattice bases for `rowIntLattice A` and `rhsLattice A`:
constructs `U : GL (Fin n) ℤ`, `V : GL (Fin m) ℤ`, and `d : Fin n → ℤ` satisfying the SNF of
`Aᵀ`, dual lattice bases of determinants `A.colMinorGcd` and `A.colMinorGcd⁻¹`, and an integer
factorization of `A * B_Q`. -/
theorem exists_snf_latticeBasis_row_and_rhs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hm : m ≥ n) (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) :
    ∃ (U : GL (Fin n) ℤ) (V : GL (Fin m) ℤ) (d : Fin n → ℤ),
      (∀ i, 0 < d i) ∧ (∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j) ∧
      (∏ i : Fin n, d i = (A.colMinorGcd : ℤ)) ∧
      (U : Matrix (Fin n) (Fin n) ℤ) * Aᵀ * (V : Matrix (Fin m) (Fin m) ℤ) =
        Matrix.rectDiagonal n m d ∧
      IsLatticeBasis (rowIntLattice A)
        (((↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) * Matrix.diagonal d).map (Int.cast : ℤ → ℝ)) ∧
      latticeDet
        (((↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) * Matrix.diagonal d).map (Int.cast : ℤ → ℝ)) =
          (A.colMinorGcd : ℝ) ∧
      IsLatticeBasis (rhsLattice A)
        ((((U : Matrix (Fin n) (Fin n) ℤ)ᵀ).map (Int.cast : ℤ → ℚ) *
          Matrix.diagonal fun i ↦ (d i : ℚ)⁻¹).map (Rat.cast : ℚ → ℝ)) ∧
      latticeDet
        ((((U : Matrix (Fin n) (Fin n) ℤ)ᵀ).map (Int.cast : ℤ → ℚ) *
          Matrix.diagonal fun i ↦ (d i : ℚ)⁻¹).map (Rat.cast : ℚ → ℝ)) =
          (A.colMinorGcd : ℝ)⁻¹ ∧
      (((↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) * Matrix.diagonal d)ᵀ.map (Int.cast : ℤ → ℚ) *
        (((U : Matrix (Fin n) (Fin n) ℤ)ᵀ).map (Int.cast : ℤ → ℚ) *
          Matrix.diagonal fun i ↦ (d i : ℚ)⁻¹) = 1) ∧
      ((((U : Matrix (Fin n) (Fin n) ℤ)ᵀ).map (Int.cast : ℤ → ℚ) *
          Matrix.diagonal fun i ↦ (d i : ℚ)⁻¹) *
        ((↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) * Matrix.diagonal d)ᵀ.map (Int.cast : ℤ → ℚ) = 1) ∧
      (∃ AB_Z : Matrix (Fin m) (Fin n) ℤ,
        AB_Z.map (Int.cast : ℤ → ℚ) =
          A.map (Int.cast : ℤ → ℚ) *
            (((U : Matrix (Fin n) (Fin n) ℤ)ᵀ).map (Int.cast : ℤ → ℚ) *
              Matrix.diagonal fun i ↦ (d i : ℚ)⁻¹)) := by
  obtain ⟨r, hrn, _, U, V, d, hd_pos, hd_dvd, hSNF⟩ := Matrix.exists_rect_smith_normal_form Aᵀ
  have hr_eq : r = n := snf_rank_eq_of_rank_eq hr hrn hSNF
  subst hr_eq
  have hprod_gcd : ∏ i : Fin r, d i = (A.colMinorGcd : ℤ) := by
    rw [coe_colMinorGcd_eq,
      Matrix.minorGcd_eq_prod_of_rect_smith_normal_form hm (fun i ↦ (hd_pos i).le) hSNF]
  let B_row : Matrix (Fin r) (Fin r) ℤ := (↑U⁻¹ : Matrix (Fin r) (Fin r) ℤ) * Matrix.diagonal d
  let B_row_R : Matrix (Fin r) (Fin r) ℝ := B_row.map (Int.cast : ℤ → ℝ)
  let B_Q : Matrix (Fin r) (Fin r) ℚ :=
    ((U : Matrix (Fin r) (Fin r) ℤ)ᵀ).map (Int.cast : ℤ → ℚ) * Matrix.diagonal fun i ↦ (d i : ℚ)⁻¹
  let B_R : Matrix (Fin r) (Fin r) ℝ := B_Q.map (Rat.cast : ℚ → ℝ)
  have hU_inv_abs : |(↑U⁻¹ : Matrix (Fin r) (Fin r) ℤ).det| = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_det_gl_inv U) with h | h <;> [rw [h]; rw [h]] <;> rfl
  have hB_row_R_det_ne : B_row_R.det ≠ 0 := by
    have hdet : B_row.det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_diagonal]
      exact mul_ne_zero (fun h0 ↦ by rw [h0] at hU_inv_abs; simp at hU_inv_abs)
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd_pos i).ne')
    exact (RingHom.map_det (Int.castRingHom ℝ) B_row).symm ▸ Int.cast_ne_zero.mpr hdet
  have hAT : Aᵀ = (↑U⁻¹ : Matrix (Fin r) (Fin r) ℤ) * Matrix.rectDiagonal r m d *
      (↑V⁻¹ : Matrix (Fin m) (Fin m) ℤ) := by
    calc Aᵀ = ((↑U⁻¹ : Matrix (Fin r) (Fin r) ℤ) * (U : Matrix (Fin r) (Fin r) ℤ)) * Aᵀ *
          ((V : Matrix (Fin m) (Fin m) ℤ) * (↑V⁻¹ : Matrix (Fin m) (Fin m) ℤ)) := by simp
      _ = (↑U⁻¹ : Matrix (Fin r) (Fin r) ℤ) * Matrix.rectDiagonal r m d *
            (↑V⁻¹ : Matrix (Fin m) (Fin m) ℤ) := by rw [← hSNF]; simp only [Matrix.mul_assoc]
  have hrange_row : (rowIntLattice A : Set (Fin r → ℝ)) =
      Set.range fun z : Fin r → ℤ ↦ B_row_R *ᵥ fun j ↦ (z j : ℝ) := by
    rw [rowIntLattice_eq_range_transpose_mulVec A]; ext x
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · refine ⟨fun j ↦ ((↑V⁻¹ : Matrix (Fin m) (Fin m) ℤ) *ᵥ y) (Fin.castLE hm j), ?_⟩
      dsimp only [B_row_R] at *; rw [← hy, mulVec_intCast, mulVec_intCast]
      refine congrArg (fun (u : Fin r → ℤ) i ↦ (u i : ℝ)) ?_
      rw [hAT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      congr 1; ext i; rw [Matrix.rectDiagonal_mulVec_apply,
        dite_eq_left ⟨i.isLt, lt_of_lt_of_le i.isLt hm⟩, Matrix.mulVec_diagonal]; rfl
    · let w : Fin m → ℤ := fun j ↦ if hj : (j : ℕ) < r then z ⟨j, hj⟩ else 0
      refine ⟨(V : Matrix (Fin m) (Fin m) ℤ) *ᵥ w, ?_⟩
      dsimp only [B_row_R] at *; rw [← hz, mulVec_intCast, mulVec_intCast]
      refine congrArg (fun (u : Fin r → ℤ) i ↦ (u i : ℝ)) ?_
      rw [hAT, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc]
      simp only [Units.inv_mul, Matrix.mul_one]
      rw [← Matrix.mulVec_mulVec]; dsimp only [B_row]; rw [← Matrix.mulVec_mulVec]
      congr 1; ext i; rw [Matrix.rectDiagonal_mulVec_apply,
        dite_eq_left ⟨i.isLt, lt_of_lt_of_le i.isLt hm⟩, Matrix.mulVec_diagonal]; simp [w, i.isLt]
  have hB_row_basis : IsLatticeBasis (rowIntLattice A) B_row_R :=
    (isLatticeBasis_def _ _).mpr ⟨hB_row_R_det_ne, hrange_row⟩
  have hB_row_det : latticeDet B_row_R = (A.colMinorGcd : ℝ) := by
    have hdet : B_row_R.det = (B_row.det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) B_row).symm
    rw [latticeDet_def, hdet, ← Int.cast_abs]; dsimp only [B_row]
    rw [Matrix.det_mul, abs_mul, hU_inv_abs, one_mul, Matrix.det_diagonal, hprod_gcd,
      abs_of_nonneg (Int.natCast_nonneg _), Int.cast_natCast]
  have hUU₁ : ((↑U⁻¹ : Matrix (Fin r) (Fin r) ℤ)ᵀ).map (Int.cast : ℤ → ℚ) *
      ((U : Matrix (Fin r) (Fin r) ℤ)ᵀ).map (Int.cast : ℤ → ℚ) = 1 := by
    rw [← map_intCast_mul, ← Matrix.transpose_mul, Units.mul_inv U, Matrix.transpose_one,
      map_one_cast Int.cast Int.cast_zero Int.cast_one r]
  have hUU₂ : ((U : Matrix (Fin r) (Fin r) ℤ)ᵀ).map (Int.cast : ℤ → ℚ) *
      ((↑U⁻¹ : Matrix (Fin r) (Fin r) ℤ)ᵀ).map (Int.cast : ℤ → ℚ) = 1 := by
    rw [← map_intCast_mul, ← Matrix.transpose_mul, Units.inv_mul U, Matrix.transpose_one,
      map_one_cast Int.cast Int.cast_zero Int.cast_one r]
  have hT_row : B_rowᵀ.map (Int.cast : ℤ → ℚ) = (Matrix.diagonal d).map (Int.cast : ℤ → ℚ) *
      ((↑U⁻¹ : Matrix (Fin r) (Fin r) ℤ)ᵀ).map (Int.cast : ℤ → ℚ) := by
    dsimp only [B_row]; rw [Matrix.transpose_mul, Matrix.diagonal_transpose, map_intCast_mul]
  have hdd₁ : (Matrix.diagonal d).map (Int.cast : ℤ → ℚ) *
      Matrix.diagonal (fun i ↦ (d i : ℚ)⁻¹) = 1 := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h, (hd_pos _).ne']
  have hdd₂ : Matrix.diagonal (fun i ↦ (d i : ℚ)⁻¹) *
      (Matrix.diagonal d).map (Int.cast : ℤ → ℚ) = 1 := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h, (hd_pos _).ne']
  have hdual₁ : B_rowᵀ.map (Int.cast : ℤ → ℚ) * B_Q = 1 := by
    rw [hT_row]; dsimp only [B_Q]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (((↑U⁻¹ : Matrix (Fin r) (Fin r) ℤ)ᵀ).map (Int.cast : ℤ → ℚ)),
      hUU₁, Matrix.one_mul, hdd₁]
  have hdual₂ : B_Q * B_rowᵀ.map (Int.cast : ℤ → ℚ) = 1 := by
    rw [hT_row]; dsimp only [B_Q]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal fun i ↦ (d i : ℚ)⁻¹), hdd₂, Matrix.one_mul, hUU₂]
  let AB_Z : Matrix (Fin m) (Fin r) ℤ :=
    (↑V⁻¹ : Matrix (Fin m) (Fin m) ℤ)ᵀ * Matrix.rectDiagonal m r (fun _ : Fin r ↦ (1 : ℤ))
  have hAB : AB_Z.map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B_Q := by
    have hA_fac : A = (↑V⁻¹ : Matrix (Fin m) (Fin m) ℤ)ᵀ * Matrix.rectDiagonal m r d *
        (↑U⁻¹ : Matrix (Fin r) (Fin r) ℤ)ᵀ := by
      simpa [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose hAT
    have hrect : (Matrix.rectDiagonal m r d).map (Int.cast : ℤ → ℚ) *
        Matrix.diagonal (fun i ↦ (d i : ℚ)⁻¹) =
        (Matrix.rectDiagonal m r (fun _ : Fin r ↦ (1 : ℤ))).map (Int.cast : ℤ → ℚ) := by
      ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.of_apply,
        Matrix.rectDiagonal_def]
      split_ifs with h
      · have hj : (⟨i, h.2⟩ : Fin r) = j := Fin.ext h.1
        rw [hj]; simpa using mul_inv_cancel₀ (Int.cast_ne_zero.mpr (hd_pos j).ne')
      · simp
    calc AB_Z.map (Int.cast : ℤ → ℚ)
        = ((↑V⁻¹ : Matrix (Fin m) (Fin m) ℤ)ᵀ).map (Int.cast : ℤ → ℚ) *
            ((Matrix.rectDiagonal m r d).map (Int.cast : ℤ → ℚ) *
              Matrix.diagonal (fun i ↦ (d i : ℚ)⁻¹)) := by rw [map_intCast_mul, hrect]
      _ = ((↑V⁻¹ : Matrix (Fin m) (Fin m) ℤ)ᵀ).map (Int.cast : ℤ → ℚ) *
            (Matrix.rectDiagonal m r d).map (Int.cast : ℤ → ℚ) *
            (((↑U⁻¹ : Matrix (Fin r) (Fin r) ℤ)ᵀ).map (Int.cast : ℤ → ℚ) *
              ((U : Matrix (Fin r) (Fin r) ℤ)ᵀ).map (Int.cast : ℤ → ℚ)) *
            Matrix.diagonal (fun i ↦ (d i : ℚ)⁻¹) := by
          rw [hUU₁, Matrix.mul_one, Matrix.mul_assoc]
      _ = A.map (Int.cast : ℤ → ℚ) * B_Q := by
          rw [hA_fac, map_intCast_mul, map_intCast_mul]; dsimp only [B_Q]; simp [Matrix.mul_assoc]
  obtain ⟨hdual₁_R, hdual₂_R⟩ := real_dual_of_rat_dual B_row B_Q hdual₁ hdual₂
  have hB_R_det_ne : B_R.det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Matrix.det hdual₁_R
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1; exact one_ne_zero h1.symm
  have hB_R_range : (rhsLattice A : Set (Fin r → ℝ)) =
      Set.range fun z : Fin r → ℤ ↦ B_R *ᵥ fun j ↦ (z j : ℝ) := by
    ext x; refine ⟨fun hx ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · rw [SetLike.mem_coe, rhsLattice_eq_dualLattice_rowIntLattice, mem_dualLattice_iff] at hx
      have hcol : ∀ j : Fin r, ∃ z : ℤ, (z : ℝ) = (B_row_Rᵀ *ᵥ x) j := fun j ↦ by
        have hmem : B_row_R.col j ∈ rowIntLattice A := by
          rw [← SetLike.mem_coe, hrange_row]
          exact ⟨Pi.single j 1, by ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
        obtain ⟨z, hz⟩ := hx (B_row_R.col j) hmem
        exact ⟨z, by simpa [Matrix.mulVec, dotProduct] using hz⟩
      choose z hz using hcol
      exact ⟨z, by dsimp only; rw [show (fun j ↦ (z j : ℝ)) = B_row_Rᵀ *ᵥ x from funext hz,
        Matrix.mulVec_mulVec, hdual₂_R, Matrix.one_mulVec]⟩
    · rw [SetLike.mem_coe, mem_rhsLattice_iff, ← hz]
      have hAB_R : A.map (Int.cast : ℤ → ℝ) * B_R = AB_Z.map (Int.cast : ℤ → ℝ) := by
        have h1 := congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) hAB
        rwa [map_ratCast_mul, map_intCast_ratCast, map_intCast_ratCast, eq_comm] at h1
      rw [Matrix.mulVec_mulVec, hAB_R, mulVec_intCast]
      exact mem_intPoints_iff.mpr fun i ↦ ⟨(AB_Z *ᵥ z) i, rfl⟩
  have hB_R_det : latticeDet B_R = (A.colMinorGcd : ℝ)⁻¹ := by
    have hdet_prod : B_row_R.det * B_R.det = 1 := by
      have h1 := congrArg Matrix.det hdual₁_R
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    have habs_prod : latticeDet B_row_R * latticeDet B_R = 1 := by
      rw [latticeDet_def, latticeDet_def, ← abs_mul, hdet_prod, abs_one]
    rw [hB_row_det] at habs_prod; exact eq_inv_of_mul_eq_one_right habs_prod
  exact ⟨U, V, d, hd_pos, hd_dvd, hprod_gcd, hSNF, hB_row_basis, hB_row_det,
    (isLatticeBasis_def _ _).mpr ⟨hB_R_det_ne, hB_R_range⟩, hB_R_det, hdual₁, hdual₂, ⟨AB_Z, hAB⟩⟩

/-- **Lemma 2.2, constructive rational basis**: produces
`B_Q : Matrix (Fin n) (Fin n) ℚ` and `d : Fin n → ℤ` with `IsLatticeBasis (rhsLattice A) B_Q`,
`latticeDet B_Q = A.colMinorGcd⁻¹`, and `A * B_Q` integral. -/
theorem exists_rat_latticeBasis_rhsLattice {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hm : m ≥ n) (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) :
    ∃ (B_Q : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℤ),
      (∀ i, 0 < d i) ∧ (∏ i : Fin n, d i = (A.colMinorGcd : ℤ)) ∧
      IsLatticeBasis (rhsLattice A) (B_Q.map (Rat.cast : ℚ → ℝ)) ∧
      latticeDet (B_Q.map (Rat.cast : ℚ → ℝ)) = (A.colMinorGcd : ℝ)⁻¹ ∧
      (∃ AB_Z : Matrix (Fin m) (Fin n) ℤ, AB_Z.map (Int.cast : ℤ → ℚ) =
        A.map (Int.cast : ℤ → ℚ) * B_Q) := by
  obtain ⟨_, _, d, hd_pos, _, hprod, _, _, _, hB_rhs, hdet_rhs, _, _, hAB⟩ :=
    exists_snf_latticeBasis_row_and_rhs A hm hr
  exact ⟨_, d, hd_pos, hprod, hB_rhs, hdet_rhs, hAB⟩

/-- **Lemma 2.2**: any lattice basis `B` of `rhsLattice A` has
`latticeDet B = (A.colMinorGcd : ℝ)⁻¹`. -/
theorem latticeDet_eq_inv_colMinorGcd_of_isLatticeBasis {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hm : m ≥ n) (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsLatticeBasis (rhsLattice A) B) :
    latticeDet B = (A.colMinorGcd : ℝ)⁻¹ := by
  obtain ⟨B_Q, _, _, _, hB_Q, hdet_Q, _⟩ := exists_rat_latticeBasis_rhsLattice A hm hr
  exact (latticeDet_eq_of_isLatticeBasis hB hB_Q).trans hdet_Q

/-- Any lattice basis `B` of `rowIntLattice A` has `latticeDet B = (A.colMinorGcd : ℝ)`. -/
theorem latticeDet_eq_colMinorGcd_of_isLatticeBasis_rowIntLattice {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hm : m ≥ n) (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsLatticeBasis (rowIntLattice A) B) :
    latticeDet B = (A.colMinorGcd : ℝ) := by
  obtain ⟨_, _, _, _, _, _, _, hB_row, hdet_row, _⟩ :=
    exists_snf_latticeBasis_row_and_rhs A hm hr
  exact (latticeDet_eq_of_isLatticeBasis hB hB_row).trans hdet_row

end LatticeDeterminant

/-! ### Quotient `Λ / ℤ^n`, finiteness, cardinality, and square-matrix specialization -/

section QuotientStructure

/-- Additive equivalence `(Fin n → ℤ) ≃+ ↥Γ` induced by any lattice basis `B` of `Γ`. -/
@[expose] noncomputable def latticeBasisAddEquiv {n : ℕ} {Γ : AddSubgroup (Fin n → ℝ)}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsLatticeBasis Γ B) : (Fin n → ℤ) ≃+ ↥Γ :=
  have hB' := isLatticeBasis_def Γ B ▸ hB
  let φ : (Fin n → ℤ) →+ ↥Γ :=
    { toFun := fun z ↦ ⟨B *ᵥ fun j ↦ (z j : ℝ), by rw [← SetLike.mem_coe, hB'.2]; exact ⟨z, rfl⟩⟩
      map_zero' := Subtype.ext <| by
        change B *ᵥ (fun j : Fin n ↦ ((0 : Fin n → ℤ) j : ℝ)) = 0
        rw [show (fun j : Fin n ↦ ((0 : Fin n → ℤ) j : ℝ)) = 0 from funext fun _ ↦ Int.cast_zero,
          Matrix.mulVec_zero]
      map_add' := fun z₁ z₂ ↦ Subtype.ext <| by
        change B *ᵥ (fun j ↦ ((z₁ + z₂) j : ℝ)) =
          B *ᵥ (fun j ↦ (z₁ j : ℝ)) + B *ᵥ fun j ↦ (z₂ j : ℝ)
        rw [show (fun j ↦ ((z₁ + z₂) j : ℝ)) = (fun j ↦ (z₁ j : ℝ)) + fun j ↦ (z₂ j : ℝ) from
          funext fun j ↦ Int.cast_add _ _, Matrix.mulVec_add] }
  AddEquiv.ofBijective φ
    ⟨fun z₁ z₂ h ↦ by
      have hinj : Function.Injective B.mulVec :=
        (Matrix.rank_eq_card_iff_mulVec_injective B).mp <| by
          rw [Matrix.rank_of_isUnit B ((Matrix.isUnit_iff_isUnit_det B).mpr hB'.1.isUnit),
            Fintype.card_fin]
      exact funext fun j ↦ Int.cast_injective (congrFun (hinj (congrArg Subtype.val h)) j),
    fun ⟨x, hx⟩ ↦ by
      obtain ⟨z, hz⟩ := (hB'.2 ▸ SetLike.mem_coe.mpr hx : ∃ z, _)
      exact ⟨z, Subtype.ext hz⟩⟩

@[simp]
lemma latticeBasisAddEquiv_apply {n : ℕ} {Γ : AddSubgroup (Fin n → ℝ)}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsLatticeBasis Γ B) (z : Fin n → ℤ) :
    (latticeBasisAddEquiv hB z : Fin n → ℝ) = B *ᵥ fun j ↦ (z j : ℝ) := by
  rfl

/-- Explicit additive isomorphism `((Fin n → ℤ) ⧸ intLatticeSubgroup (diagonal d)) ≃+ ∏ i, ZMod
(d i).natAbs`. -/
noncomputable def diagonal_quotient_addEquiv_pi_zmod {n : ℕ} (d : Fin n → ℤ) :
    ((Fin n → ℤ) ⧸ Matrix.intLatticeSubgroup (Matrix.diagonal d)) ≃+
      ((i : Fin n) → ZMod (d i).natAbs) :=
  let ψ : (Fin n → ℤ) →+ ((i : Fin n) → ZMod (d i).natAbs) :=
    { toFun := fun z i ↦ (z i : ZMod (d i).natAbs), map_zero' := by ext i; simp
      map_add' := fun z₁ z₂ ↦ by ext i; simp }
  have hsurj : Function.Surjective ψ := fun α ↦ by
    choose z hz using fun i ↦ ZMod.intCast_surjective (α i); exact ⟨z, funext hz⟩
  have hker : ψ.ker = Matrix.intLatticeSubgroup (Matrix.diagonal d) := by
    ext z; rw [AddMonoidHom.mem_ker, Matrix.mem_intLatticeSubgroup_iff, funext_iff]
    simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd]
    refine ⟨fun hdvd ↦ ?_, fun ⟨w, hw⟩ i ↦ ⟨w i, by
      simpa [Matrix.mulVec_diagonal] using (congrFun hw i).symm⟩⟩
    choose w hw using hdvd
    exact ⟨w, funext fun i ↦ by rw [Matrix.mulVec_diagonal]; exact (hw i).symm⟩
  (QuotientAddGroup.quotientAddEquivOfEq hker).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)

/-- Explicit additive equivalence `Λ / ℤ^n ≃+ (Fin n → ℤ) ⧸ intLatticeSubgroup (diagonal d)` for
the Smith-normal-form invariant factors `d` of `Aᵀ`. -/
theorem exists_rhsLattice_quotient_addEquiv_diagonal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hm : m ≥ n) (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) :
    ∃ d : Fin n → ℤ, (∀ i, 0 < d i) ∧ (∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j) ∧
      (∏ i : Fin n, d i = (A.colMinorGcd : ℤ)) ∧
      Nonempty (↥(rhsLattice A) ⧸ (intLattice n).addSubgroupOf (rhsLattice A) ≃+
        ((Fin n → ℤ) ⧸ Matrix.intLatticeSubgroup (Matrix.diagonal d))) := by
  obtain ⟨U, _, d, hd_pos, hd_dvd, hprod, _, _, _, hB_rhs, _, hdual₁, hdual₂, _⟩ :=
    exists_snf_latticeBasis_row_and_rhs A hm hr
  let B_row : Matrix (Fin n) (Fin n) ℤ := (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) * Matrix.diagonal d
  let B_Q : Matrix (Fin n) (Fin n) ℚ :=
    ((U : Matrix (Fin n) (Fin n) ℤ)ᵀ).map (Int.cast : ℤ → ℚ) * Matrix.diagonal fun i ↦ (d i : ℚ)⁻¹
  let B_R : Matrix (Fin n) (Fin n) ℝ := B_Q.map (Rat.cast : ℚ → ℝ)
  let B_row_R : Matrix (Fin n) (Fin n) ℝ := B_row.map (Int.cast : ℤ → ℝ)
  obtain ⟨hdual₁_R, hdual₂_R⟩ := real_dual_of_rat_dual B_row B_Q hdual₁ hdual₂
  let eΛ : (Fin n → ℤ) ≃+ ↥(rhsLattice A) := latticeBasisAddEquiv hB_rhs
  let qHom : ↥(rhsLattice A) →+
      ((Fin n → ℤ) ⧸ Matrix.intLatticeSubgroup (Matrix.diagonal d)) :=
    (QuotientAddGroup.mk' (Matrix.intLatticeSubgroup (Matrix.diagonal d))).comp
      eΛ.symm.toAddMonoidHom
  have hker : qHom.ker = (intLattice n).addSubgroupOf (rhsLattice A) := by
    have hU_unit : IsUnit ((↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ)ᵀ).det := by
      rw [Matrix.det_transpose]; exact isUnit_det_gl_inv U
    have hsub_eq : Matrix.intLatticeSubgroup B_rowᵀ =
        Matrix.intLatticeSubgroup (Matrix.diagonal d) := by
      rw [show B_rowᵀ = Matrix.diagonal d * (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ)ᵀ by
        rw [Matrix.transpose_mul, Matrix.diagonal_transpose]]
      exact Matrix.intLatticeSubgroup_mul_of_isUnit_det hU_unit
    have hBR_T' : B_row_Rᵀ = B_rowᵀ.map (Int.cast : ℤ → ℝ) := by ext i j; simp [B_row_R]
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, mem_intLattice_iff, intPoints_def]
    simp only [qHom, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
      QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, ← hsub_eq,
      Matrix.mem_intLatticeSubgroup_iff, Set.mem_range]
    have hx_eq : B_R *ᵥ (fun j ↦ ((eΛ.symm x) j : ℝ)) = (x : Fin n → ℝ) := by
      rw [← latticeBasisAddEquiv_apply hB_rhs]; exact congrArg Subtype.val (eΛ.apply_symm_apply x)
    refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩⟩
    · rw [← hx_eq, ← hw, show (fun j ↦ (((B_rowᵀ *ᵥ w) j : ℤ) : ℝ)) =
        B_row_Rᵀ *ᵥ fun k ↦ (w k : ℝ) by rw [hBR_T', mulVec_intCast],
        Matrix.mulVec_mulVec, hdual₂_R, Matrix.one_mulVec]
      ext i; simp [Pi.intCastAddMonoidHom_apply]
    · refine funext fun i ↦ Int.cast_injective (α := ℝ) ?_
      have hzx : (fun j ↦ ((eΛ.symm x) j : ℝ)) = B_row_Rᵀ *ᵥ (x : Fin n → ℝ) := by
        calc (fun j ↦ ((eΛ.symm x) j : ℝ))
            = (B_row_Rᵀ * B_R) *ᵥ fun j ↦ ((eΛ.symm x) j : ℝ) := by
              rw [hdual₁_R, Matrix.one_mulVec]
          _ = B_row_Rᵀ *ᵥ (x : Fin n → ℝ) := by rw [← Matrix.mulVec_mulVec, hx_eq]
      have hw' : (x : Fin n → ℝ) = fun k ↦ (w k : ℝ) := by
        ext k; simpa [Pi.intCastAddMonoidHom_apply] using congrFun hw.symm k
      have hi := congrFun hzx i; rw [hw', hBR_T', mulVec_intCast] at hi; exact hi.symm
  exact ⟨d, hd_pos, hd_dvd, hprod, ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective qHom
      ((QuotientAddGroup.mk'_surjective _).comp eΛ.symm.surjective))⟩⟩

/-- Additive isomorphism `Λ / ℤ^n ≃+ ∏ i, ZMod (d i).natAbs` via invariant factors `d` of `Aᵀ`. -/
theorem exists_rhsLattice_quotient_addEquiv_pi_zmod {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hm : m ≥ n) (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) :
    ∃ d : Fin n → ℤ, (∀ i, 0 < d i) ∧ (∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j) ∧
      (∏ i : Fin n, d i = (A.colMinorGcd : ℤ)) ∧
      Nonempty (↥(rhsLattice A) ⧸ (intLattice n).addSubgroupOf (rhsLattice A) ≃+
        ((i : Fin n) → ZMod (d i).natAbs)) := by
  obtain ⟨d, hd_pos, hd_dvd, hprod, ⟨e⟩⟩ := exists_rhsLattice_quotient_addEquiv_diagonal A hm hr
  exact ⟨d, hd_pos, hd_dvd, hprod, ⟨e.trans (diagonal_quotient_addEquiv_pi_zmod d)⟩⟩

/-- Finiteness of the quotient `Λ / ℤ^n` when `A` has `m ≥ n` and full column rank `n`. -/
theorem finite_quotient_rhsLattice {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (hm : m ≥ n)
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) :
    Finite (↥(rhsLattice A) ⧸ (intLattice n).addSubgroupOf (rhsLattice A)) := by
  obtain ⟨d, hd_pos, _, _, ⟨e⟩⟩ := exists_rhsLattice_quotient_addEquiv_diagonal A hm hr
  have hdet : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd_pos i).ne'
  exact @Finite.of_equiv _ _ (Matrix.finite_quotient_intLatticeSubgroup hdet) e.symm.toEquiv

/-- Cardinality of the quotient `Λ / ℤ^n` equals `A.colMinorGcd` (Lemma 2.2 index formula). -/
theorem natCard_quotient_rhsLattice {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (hm : m ≥ n)
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) :
    Nat.card (↥(rhsLattice A) ⧸ (intLattice n).addSubgroupOf (rhsLattice A)) = A.colMinorGcd := by
  obtain ⟨d, hd_pos, _, hprod, ⟨e⟩⟩ := exists_rhsLattice_quotient_addEquiv_diagonal A hm hr
  have hdet : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd_pos i).ne'
  rw [Nat.card_congr e.toEquiv, Matrix.natCard_quotient_intLatticeSubgroup hdet,
    Matrix.det_diagonal, hprod, Int.natAbs_natCast]

/-- Specialization to square nonsingular `A : Matrix (Fin n) (Fin n) ℤ`: `B_Q := (A.map ℚ)⁻¹`
is a lattice basis of `rhsLattice A`, and `Nat.card (Λ / ℤ^n) = A.det.natAbs`. -/
theorem isLatticeBasis_inv_of_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hdet : A.det ≠ 0) :
    let B_Q : Matrix (Fin n) (Fin n) ℚ := (A.map (Int.cast : ℤ → ℚ))⁻¹
    IsLatticeBasis (rhsLattice A) (B_Q.map (Rat.cast : ℚ → ℝ)) ∧
      Nat.card (↥(rhsLattice A) ⧸ (intLattice n).addSubgroupOf (rhsLattice A)) =
        A.det.natAbs := by
  intro B_Q
  let A_Q : Matrix (Fin n) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
  let A_R : Matrix (Fin n) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let B_R : Matrix (Fin n) (Fin n) ℝ := B_Q.map (Rat.cast : ℚ → ℝ)
  have hAQ_det : A_Q.det ≠ 0 := by
    have h := RingHom.map_det (Int.castRingHom ℚ) A
    rw [RingHom.mapMatrix_apply] at h; exact h.symm ▸ Int.cast_ne_zero.mpr hdet
  have hAB_R : A_R * B_R = 1 := by
    have h := congrArg (Matrix.map · (Rat.cast : ℚ → ℝ))
      (Matrix.mul_nonsing_inv A_Q (Ne.isUnit hAQ_det))
    rwa [map_ratCast_mul, map_intCast_ratCast,
      map_one_cast Rat.cast Rat.cast_zero Rat.cast_one n] at h
  have hBA_R : B_R * A_R = 1 := by
    have h := congrArg (Matrix.map · (Rat.cast : ℚ → ℝ))
      (Matrix.nonsing_inv_mul A_Q (Ne.isUnit hAQ_det))
    rwa [map_ratCast_mul, map_intCast_ratCast,
      map_one_cast Rat.cast Rat.cast_zero Rat.cast_one n] at h
  have hBR_det : B_R.det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Matrix.det hAB_R
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1; exact one_ne_zero h1.symm
  have hbasis : IsLatticeBasis (rhsLattice A) B_R := by
    rw [isLatticeBasis_def]; refine ⟨hBR_det, ?_⟩; ext x
    rw [SetLike.mem_coe, mem_rhsLattice_iff, intPoints_def, Set.mem_range, Set.mem_range]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨z, ?_⟩⟩
    · have hy' : A_R *ᵥ x = fun i ↦ (y i : ℝ) := by
        dsimp only [A_R]; rw [← hy]; ext i; simp [Pi.intCastAddMonoidHom_apply]
      rw [← hy', Matrix.mulVec_mulVec, hBA_R, Matrix.one_mulVec]
    · rw [← hz, Matrix.mulVec_mulVec, hAB_R, Matrix.one_mulVec]
      ext i; simp [Pi.intCastAddMonoidHom_apply]
  refine ⟨hbasis, ?_⟩
  rw [natCard_quotient_rhsLattice A le_rfl (rank_intCast_eq_of_det_ne_zero hdet),
    colMinorGcd_eq_natAbs_det A]

/-- Determinant of `((A.map ℚ)⁻¹).map ℝ` equals `A.det.natAbs⁻¹` for nonsingular square `A`. -/
theorem latticeDet_inv_of_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hdet : A.det ≠ 0) :
    latticeDet (((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)) =
      (A.det.natAbs : ℝ)⁻¹ := by
  rw [latticeDet_eq_inv_colMinorGcd_of_isLatticeBasis le_rfl (rank_intCast_eq_of_det_ne_zero hdet)
    (isLatticeBasis_inv_of_det_ne_zero hdet).1, colMinorGcd_eq_natAbs_det A]

end QuotientStructure

/-! ### Lemma 2.3: Dual linear bound via generator height and rational Weak HBC -/

section DualBound

/-- For any `h ∈ C(A)` and rational `a` with `-a ∈ C(A)*`, `-a ⬝ᵥ h` is bounded by
`genHeight R(A) h * Δ(Fin.snoc A a)`. -/
theorem neg_dotProduct_le_genHeight_mul_maxFullColMinor {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    {a : Fin n → ℚ}
    (ha : (fun j ↦ -(a j : ℝ)) ∈ Matrix.coneDual (A.map (Int.cast : ℤ → ℝ)).nonnegCone)
    {h : Fin n → ℝ} (hh : h ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone) :
    -((fun j ↦ (a j : ℝ)) ⬝ᵥ h) ≤
      Optimization.genHeight A.normalizedRayGensReal h *
        ((Matrix.of (Fin.snoc (A.map (Int.cast : ℤ → ℚ)) a)).maxFullColMinor : ℝ) := by
  have hh_hull : h ∈ PointedCone.hull ℝ A.normalizedRayGensReal := by
    rw [A.hull_normalizedRayGensReal_eq (mulVecLin_injective_of_rank_eq hr),
      Matrix.mem_nonnegPointedCone_iff, ← Matrix.mem_nonnegCone_iff]; exact hh
  obtain ⟨k, r, w, hr_mem, hw_nn, hw_sum, hw_ht⟩ :=
    Optimization.exists_nonneg_comb_eq_genHeight A.normalizedRayGensReal_finite hh_hull
  let aR : Fin n → ℝ := fun j ↦ (a j : ℝ)
  let M_Q : Matrix (Fin (m + 1)) (Fin n) ℚ := Matrix.of (Fin.snoc (A.map (Int.cast : ℤ → ℚ)) a)
  have hray_bound : ∀ i : Fin k, |aR ⬝ᵥ r i| ≤ (M_Q.maxFullColMinor : ℝ) := fun i ↦ by
    obtain ⟨u, hu_gen, hu_eq⟩ := (Matrix.mem_normalizedRayGensReal_iff).mp (hr_mem i)
    obtain ⟨-, e', ε, hε, -, hlap⟩ :=
      Matrix.exists_sign_det_snoc_eq_dotProduct_mem_normalizedRayGens hu_gen
    have habs_Q : |a ⬝ᵥ (fun j ↦ (u j : ℚ))| ≤ M_Q.maxFullColMinor := by
      rw [hlap a, abs_mul, (by rcases hε with rfl | rfl <;> norm_num : |(ε : ℚ)| = 1), one_mul]
      exact M_Q.abs_det_submatrix_le_maxFullColMinor e'
    have hcast : aR ⬝ᵥ r i = ((a ⬝ᵥ (fun j ↦ (u j : ℚ)) : ℚ) : ℝ) := by
      rw [← hu_eq]; simp [aR, dotProduct]
    rw [hcast, ← Rat.cast_abs]; exact Rat.cast_le.mpr habs_Q
  have hha : 0 ≤ -(aR ⬝ᵥ h) := by
    have h0 := Matrix.mem_coneDual_iff.mp ha h hh
    rwa [show h ⬝ᵥ (fun j ↦ -(a j : ℝ)) = -(aR ⬝ᵥ h) by simp [aR, dotProduct, mul_comm]] at h0
  rw [← abs_of_nonneg hha, abs_neg]; conv_lhs => rw [← hw_sum]
  calc |aR ⬝ᵥ ∑ i : Fin k, w i • r i|
      = |∑ i : Fin k, w i * (aR ⬝ᵥ r i)| := by
        simp [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    _ ≤ ∑ i : Fin k, |w i * (aR ⬝ᵥ r i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin k, w i * |aR ⬝ᵥ r i| :=
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hw_nn i)]
    _ ≤ ∑ i : Fin k, w i * (M_Q.maxFullColMinor : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hray_bound i) (hw_nn i)
    _ = Optimization.genHeight A.normalizedRayGensReal h * (M_Q.maxFullColMinor : ℝ) := by
        rw [← Finset.sum_mul, hw_ht]

/-- **Lemma 2.3**: for a full-column-rank cone `C(A)`, rational
dual vector `-a ∈ C(A)*`, and Hilbert basis element `h` of `(C(A), ℤ^n)`,
`-a ⬝ᵥ h ≤ hilbertBasisHeight R(A) C(A) ℤ^n * Δ(Fin.snoc A a)`. -/
theorem neg_dotProduct_le_hilbertBasisHeight_mul_maxFullColMinor {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    {a : Fin n → ℚ}
    (ha : (fun j ↦ -(a j : ℝ)) ∈ Matrix.coneDual (A.map (Int.cast : ℤ → ℝ)).nonnegCone)
    {h : Fin n → ℝ}
    (hh : h ∈ Optimization.coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone
      (Optimization.intLatticeReal (Fin n))) :
    -((fun j ↦ (a j : ℝ)) ⬝ᵥ h) ≤
      Optimization.hilbertBasisHeight A.normalizedRayGensReal
        (A.map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal (Fin n)) *
        ((Matrix.of (Fin.snoc (A.map (Int.cast : ℤ → ℚ)) a)).maxFullColMinor : ℝ) := by
  have hfin :=
    (Optimization.coneHilbertBasis_intLatticeReal_finite_and_closure
      (mulVecLin_injective_of_rank_eq hr)).1
  have hhC : h ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone :=
    (Optimization.isHilbertBasisElem_iff.mp (Optimization.mem_coneHilbertBasis_iff.mp hh)).2.1
  exact (neg_dotProduct_le_genHeight_mul_maxFullColMinor hr ha hhC).trans <|
    mul_le_mul_of_nonneg_right
      (Optimization.genHeight_le_hilbertBasisHeight A.normalizedRayGensReal hfin hh)
      (Rat.cast_nonneg.mpr (Matrix.maxFullColMinor_nonneg _))

/-- Specialization of Lemma 2.3 under `ConeSatisfiesSHC A`: for every rational `-a ∈ C(A)*` and
Hilbert basis element `h` of `(C(A), ℤ^n)`, `-a ⬝ᵥ h ≤ Δ(Fin.snoc A a)`. -/
theorem neg_dotProduct_le_maxFullColMinor_snoc_of_coneSatisfiesSHC {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hSHC : Optimization.ConeSatisfiesSHC A) {a : Fin n → ℚ}
    (ha : (fun j ↦ -(a j : ℝ)) ∈ Matrix.coneDual (A.map (Int.cast : ℤ → ℝ)).nonnegCone)
    {h : Fin n → ℝ}
    (hh : h ∈ Optimization.coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone
      (Optimization.intLatticeReal (Fin n))) :
    -((fun j ↦ (a j : ℝ)) ⬝ᵥ h) ≤
      ((Matrix.of (Fin.snoc (A.map (Int.cast : ℤ → ℚ)) a)).maxFullColMinor : ℝ) := by
  have hht := (Optimization.coneSatisfiesSHC_iff_hilbertBasisHeight_le_one
    (mulVecLin_injective_of_rank_eq hr)).mp hSHC
  have hmax_nn : (0 : ℝ) ≤
      ((Matrix.of (Fin.snoc (A.map (Int.cast : ℤ → ℚ)) a)).maxFullColMinor : ℝ) :=
    Rat.cast_nonneg.mpr (Matrix.maxFullColMinor_nonneg _)
  exact (neg_dotProduct_le_hilbertBasisHeight_mul_maxFullColMinor hr ha hh).trans
    (by simpa using mul_le_mul_of_nonneg_right hht hmax_nn)

/-- Section 2 rational Weak HBC reduction: the integer `WeakHilbertBasisConjecture` implies the
same dual bound `-a ⬝ᵥ h ≤ Δ(Fin.snoc A a)` for arbitrary rational vectors `-a ∈ C(A)*`. -/
theorem weakHilbertBasisConjecture_rat_of_weak (hWHC : Optimization.WeakHilbertBasisConjecture)
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (hm : m ≥ n)
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) {a : Fin n → ℚ}
    (ha : (fun j ↦ -(a j : ℝ)) ∈ Matrix.coneDual (A.map (Int.cast : ℤ → ℝ)).nonnegCone)
    {h : Fin n → ℝ}
    (hh : h ∈ Optimization.coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone
      (Optimization.intLatticeReal (Fin n))) :
    -((fun j ↦ (a j : ℝ)) ⬝ᵥ h) ≤
      ((Matrix.of (Fin.snoc (A.map (Int.cast : ℤ → ℚ)) a)).maxFullColMinor : ℝ) := by
  rw [Optimization.weakHilbertBasisConjecture_iff] at hWHC
  let D : ℕ := ∏ j : Fin n, (a j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (a j).pos
  let a_Z : Fin n → ℤ := fun j ↦ (a j).num * ↑(D / (a j).den)
  have haZ_eq : ∀ j : Fin n, (a_Z j : ℚ) = (D : ℚ) * a j := fun j ↦ by
    have hden : ((a j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a j).pos.ne'
    have hD_eq : (D : ℚ) = (a j).den * ((D / (a j).den : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))).symm
    simp only [a_Z, Int.cast_mul, Int.cast_natCast]
    calc ((a j).num : ℚ) * ↑(D / (a j).den)
        = (↑(a j).den * ↑(D / (a j).den)) * ((a j).num / (a j).den) := by field_simp [hden]
      _ = (D : ℚ) * a j := by rw [← hD_eq, Rat.num_div_den]
  have hdot_scale (x : Fin n → ℝ) :
      (fun j ↦ (a_Z j : ℝ)) ⬝ᵥ x = (D : ℝ) * ((fun j ↦ (a j : ℝ)) ⬝ᵥ x) := by
    simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : ((a_Z j : ℤ) : ℝ) = (D : ℝ) * (a j : ℝ) := by
      exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) (haZ_eq j)
    rw [hj]; ring
  have haZ_dual :
      (fun j ↦ -(a_Z j : ℝ)) ∈ Matrix.coneDual (A.map (Int.cast : ℤ → ℝ)).nonnegCone := by
    rw [Matrix.mem_coneDual_iff]; intro y hy
    have hcast : y ⬝ᵥ (fun j ↦ -(a_Z j : ℝ)) = (D : ℝ) * (y ⬝ᵥ fun j ↦ -(a j : ℝ)) := by
      simpa [dotProduct, mul_comm] using congrArg (- ·) (hdot_scale y)
    rw [hcast]; exact mul_nonneg (Nat.cast_nonneg D) (Matrix.mem_coneDual_iff.mp ha y hy)
  have hwhc_Z := hWHC m n A hm hr a_Z haZ_dual h hh
  let M_Z : Matrix (Fin (m + 1)) (Fin n) ℤ := Matrix.of (Fin.snoc A a_Z)
  let M_Q : Matrix (Fin (m + 1)) (Fin n) ℚ := Matrix.of (Fin.snoc (A.map (Int.cast : ℤ → ℚ)) a)
  obtain ⟨e, he⟩ := M_Z.exists_abs_det_eq_maxFullColMinor ⟨Fin.castLEEmb (by omega)⟩
  have hM_le : ((M_Z.maxFullColMinor : ℤ) : ℝ) ≤ (D : ℝ) * (M_Q.maxFullColMinor : ℝ) := by
    suffices hQ : ((M_Z.maxFullColMinor : ℤ) : ℚ) ≤ (D : ℚ) * M_Q.maxFullColMinor by
      exact_mod_cast Rat.cast_le.mpr hQ
    have hdet_Q : ((M_Z.submatrix e id).det : ℚ) =
        ((M_Z.map (Int.cast : ℤ → ℚ)).submatrix e id).det := by
      rw [show (M_Z.map (Int.cast : ℤ → ℚ)).submatrix e id =
        (Int.castRingHom ℚ).mapMatrix (M_Z.submatrix e id) by ext; simp, ← RingHom.map_det]; rfl
    rw [← he, Int.cast_abs, hdet_Q]
    by_cases hlast : Fin.last m ∈ Set.range e
    · obtain ⟨i₀, hi₀⟩ := hlast
      have hupd : (M_Z.map (Int.cast : ℤ → ℚ)).submatrix e id =
          (M_Q.submatrix e id).updateRow i₀ ((D : ℚ) • (M_Q.submatrix e id) i₀) := by
        ext i j; by_cases hi : i = i₀
        · subst hi
          simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply, id_eq,
            Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, M_Z, M_Q, hi₀]
          rw [snoc_last_apply, snoc_last_apply]; exact haZ_eq j
        · obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr
            (fun h ↦ hi (e.injective (h.trans hi₀.symm)))
          simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply, id_eq,
            Matrix.updateRow_ne hi, M_Z, M_Q, ← hk]
          rw [snoc_castSucc_apply, snoc_castSucc_apply]; rfl
      rw [hupd, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg D)]
      exact mul_le_mul_of_nonneg_left (M_Q.abs_det_submatrix_le_maxFullColMinor e)
        (Nat.cast_nonneg D)
    · have hsub : (M_Z.map (Int.cast : ℤ → ℚ)).submatrix e id = M_Q.submatrix e id := by
        ext i j; obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr (fun h ↦ hlast ⟨i, h⟩)
        simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply, id_eq,
          M_Z, M_Q, ← hk]
        rw [snoc_castSucc_apply, snoc_castSucc_apply]; rfl
      rw [hsub]
      exact (M_Q.abs_det_submatrix_le_maxFullColMinor e).trans
        ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hD_pos) M_Q.maxFullColMinor_nonneg))
  rw [hdot_scale h, ← mul_neg] at hwhc_Z
  exact le_of_mul_le_mul_left (hwhc_Z.trans hM_le) (Nat.cast_pos.mpr hD_pos)

/-- Transformation of `Δ(Fin.snoc A a)` under right multiplication by a rational matrix `B_Q`. -/
theorem maxFullColMinor_snoc_mul_rat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (B_Q : Matrix (Fin n) (Fin n) ℚ) (AB_Z : Matrix (Fin m) (Fin n) ℤ)
    (hAB : AB_Z.map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B_Q) (a : Fin n → ℚ) :
    ((Matrix.of (Fin.snoc (AB_Z.map (Int.cast : ℤ → ℚ)) (B_Qᵀ *ᵥ a))).maxFullColMinor : ℝ) =
      |((B_Q.det : ℚ) : ℝ)| *
        ((Matrix.of (Fin.snoc (A.map (Int.cast : ℤ → ℚ)) a)).maxFullColMinor : ℝ) := by
  have hmat : Matrix.of (Fin.snoc (AB_Z.map (Int.cast : ℤ → ℚ)) (B_Qᵀ *ᵥ a)) =
      Matrix.of (Fin.snoc (A.map (Int.cast : ℤ → ℚ)) a) * B_Q := by
    ext i j; refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · rw [Matrix.of_apply, snoc_last_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [Matrix.of_apply, snoc_last_apply, Matrix.transpose_apply, mul_comm]
    · rw [Matrix.of_apply, snoc_castSucc_apply, congrFun (congrFun hAB k) j,
        Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [Matrix.of_apply, snoc_castSucc_apply]
  rw [hmat, Matrix.maxFullColMinor_mul_right, Rat.cast_mul, Rat.cast_abs]

end DualBound

end Papers.arxiv_2110_02893
