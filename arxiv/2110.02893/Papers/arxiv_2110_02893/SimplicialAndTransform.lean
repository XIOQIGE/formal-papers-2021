module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Henk, Stefan Kuhlmann, Robert
   Weismantel, "On Lattice Width of Lattice-Free Polyhedra and Height of Hilbert Bases",
   arXiv:2110.02893, https://arxiv.org/abs/2110.02893, DOI: https://doi.org/10.1137/21m145416x.
   Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02893.Defs
public import PaperLib.Optimization.IntegerProgramming.NormalizedHilbertHeight
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.IntegerLattice
import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.MaximalMinor
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Simplicial Cones and Linear Transformations of Normalized Generators

Formalization of Proposition 1.5 and Corollary 1.6 from Henk–Kuhlmann–Weismantel
(`arXiv:2110.02893`), proved
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2110_02893

open scoped Matrix Pointwise

/-! ### Matrix, cofactor, and cone helpers -/

section Helpers

/-- Integer matrix multiplication commutes with real coercion. -/
lemma map_intCast_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin p) ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) =
      A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

/-- An invertible square integer matrix remains invertible over `ℝ`. -/
lemma map_intCast_det_ne_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    (B.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
  rw [show B.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix B from rfl,
    ← RingHom.map_det]
  exact Int.cast_ne_zero.mpr hB

/-- Full column rank over `ℝ` implies injectivity of `mulVecLin`. -/
lemma mulVecLin_injective_of_rank_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) :
    Function.Injective (A.map (Int.cast : ℤ → ℝ)).mulVecLin :=
  (Matrix.rank_eq_card_iff_mulVec_injective (A.map (Int.cast : ℤ → ℝ))).mp
    (hr.trans (Fintype.card_fin n).symm)

private lemma finset_sum_mem_and_ne_zero_of_salient {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    {C : ConvexCone ℝ V} (hSal : C.Salient) {s : Finset ι} {f : ι → V}
    (hne : s.Nonempty) (hf : ∀ i ∈ s, f i ∈ C ∧ f i ≠ 0) :
    (∑ i ∈ s, f i) ∈ C ∧ ∑ i ∈ s, f i ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a t ha ih =>
    have ha_mem := hf a (Finset.mem_insert_self a t)
    by_cases ht : t.Nonempty
    · have iht := ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha]
      refine ⟨C.add_mem ha_mem.1 iht.1, fun h0 ↦ ?_⟩
      exact hSal (f a) ha_mem.1 ha_mem.2 ((neg_eq_of_add_eq_zero_right h0).symm ▸ iht.1)
    · obtain rfl : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      simpa using ha_mem

/-- The `(k + 1)`-dimensional signed cofactor vector annihilating the `k` rows of `M`. -/
def rowCofactorVec {k : ℕ} (M : Matrix (Fin k) (Fin (k + 1)) ℤ) : Fin (k + 1) → ℤ :=
  fun j ↦ (-1 : ℤ) ^ (k + j.1) * (M.submatrix id j.succAboveEmb).det

/-- Definitional unfolding of `rowCofactorVec`. -/
lemma rowCofactorVec_def {k : ℕ} (M : Matrix (Fin k) (Fin (k + 1)) ℤ) :
    rowCofactorVec M =
      fun j ↦ (-1 : ℤ) ^ (k + j.1) * (M.submatrix id j.succAboveEmb).det := by rfl

/-- Entrywise formula for `rowCofactorVec`. -/
@[simp]
lemma rowCofactorVec_apply {k : ℕ} (M : Matrix (Fin k) (Fin (k + 1)) ℤ) (j : Fin (k + 1)) :
    rowCofactorVec M j = (-1 : ℤ) ^ (k + j.1) * (M.submatrix id j.succAboveEmb).det := by rfl

private def augSnocMat {k : ℕ} {R : Type*} (M : Matrix (Fin k) (Fin (k + 1)) R)
    (z : Fin (k + 1) → R) : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  Matrix.of (Fin.snoc (α := fun _ ↦ Fin (k + 1) → R) M z)

private lemma augSnocMat_castSucc {k : ℕ} {R : Type*} (M : Matrix (Fin k) (Fin (k + 1)) R)
    (z : Fin (k + 1) → R) (t : Fin k) (j : Fin (k + 1)) :
    augSnocMat M z t.castSucc j = M t j := by
  let f : Fin k → Fin (k + 1) → R := M
  exact congrFun (Fin.snoc_castSucc (α := fun _ ↦ Fin (k + 1) → R) z f t) j

private lemma augSnocMat_last {k : ℕ} {R : Type*} (M : Matrix (Fin k) (Fin (k + 1)) R)
    (z : Fin (k + 1) → R) (j : Fin (k + 1)) :
    augSnocMat M z (Fin.last k) j = z j := by
  let f : Fin k → Fin (k + 1) → R := M
  exact congrFun (Fin.snoc_last (α := fun _ ↦ Fin (k + 1) → R) z f) j

/-- Dot product with `rowCofactorVec M` equals the determinant obtained by appending `z`. -/
lemma dotProduct_rowCofactorVec {k : ℕ} (M : Matrix (Fin k) (Fin (k + 1)) ℤ)
    (z : Fin (k + 1) → ℤ) :
    z ⬝ᵥ rowCofactorVec M =
      (Matrix.of (Fin.snoc (α := fun _ ↦ Fin (k + 1) → ℤ) M z)).det := by
  change z ⬝ᵥ rowCofactorVec M = (augSnocMat M z).det
  rw [Matrix.det_succ_row (augSnocMat M z) (Fin.last k)]
  simp only [dotProduct, rowCofactorVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (augSnocMat M z).submatrix (Fin.last k).succAbove j.succAbove =
      M.submatrix id j.succAboveEmb := by
    ext r c; simp only [Matrix.submatrix_apply, Fin.succAbove_last, augSnocMat_castSucc]; rfl
  rw [augSnocMat_last, hsub, Fin.val_last]; ring

/-- `rowCofactorVec M` lies in the right kernel of `M`. -/
lemma mulVec_rowCofactorVec_eq_zero {k : ℕ} (M : Matrix (Fin k) (Fin (k + 1)) ℤ) :
    M *ᵥ rowCofactorVec M = 0 := by
  ext t
  change M t ⬝ᵥ rowCofactorVec M = 0
  rw [dotProduct_rowCofactorVec]
  change (augSnocMat M (M t)).det = 0
  exact Matrix.det_zero_of_row_eq (i := t.castSucc) (j := Fin.last k) (Fin.castSucc_ne_last t)
    (funext fun j ↦ by rw [augSnocMat_castSucc, augSnocMat_last])

/-- The coordinate gcd of `rowCofactorVec M` equals `M.minorGcd.natAbs`. -/
lemma intVecGcd_rowCofactorVec_eq_minorGcd {k : ℕ} (M : Matrix (Fin k) (Fin (k + 1)) ℤ) :
    Matrix.intVecGcd (rowCofactorVec M) = M.minorGcd.natAbs := by
  refine Nat.dvd_antisymm ?_ (Matrix.dvd_intVecGcd_iff.mpr fun j ↦ ?_)
  · rw [← Int.ofNat_dvd_left, Matrix.dvd_minorGcd_iff]; intro c
    obtain ⟨j, hj⟩ : ∃ j : Fin (k + 1), ∀ l : Fin k, c l ≠ j := by
      by_contra! hall
      have hcard := Finset.card_le_card (s := Finset.univ) (t := Finset.univ.image c)
        fun x _ ↦ let ⟨l, hl⟩ := hall x; Finset.mem_image.mpr ⟨l, Finset.mem_univ l, hl⟩
      simp [Finset.card_image_of_injective _ c.injective] at hcard
    let g := fun l ↦ (Fin.exists_succAbove_eq (hj l)).choose
    have hg (l) : j.succAbove (g l) = c l := (Fin.exists_succAbove_eq (hj l)).choose_spec
    let π := Equiv.ofBijective g ⟨fun l₁ l₂ h ↦ c.injective (by rw [← hg l₁, ← hg l₂, h]),
      Finite.surjective_of_injective fun l₁ l₂ h ↦ c.injective (by rw [← hg l₁, ← hg l₂, h])⟩
    have hdp := Matrix.det_permute π (M.submatrix id j.succAboveEmb)ᵀ
    have hsub : (M.submatrix id c)ᵀ = (M.submatrix id j.succAboveEmb)ᵀ.submatrix π id := by
      ext l r; exact congrArg (M r) (hg l).symm
    rw [← hsub, Matrix.det_transpose, Matrix.det_transpose] at hdp
    have hm : (M.submatrix id j.succAboveEmb).det =
        (-1 : ℤ) ^ (k + j.1) * rowCofactorVec M j := by
      rw [rowCofactorVec_apply, ← mul_assoc, ← pow_add, ← two_mul,
        Even.neg_one_pow ⟨_, two_mul _⟩, one_mul]
    rw [hdp, hm, ← mul_assoc]
    exact dvd_mul_of_dvd_right (Matrix.intVecGcd_dvd (rowCofactorVec M) j) _
  · rw [rowCofactorVec_apply, Int.natAbs_of_nonneg (Matrix.minorGcd_nonneg M)]
    exact dvd_mul_of_dvd_right (Matrix.minorGcd_dvd M j.succAboveEmb) _

private lemma rowCofactorVec_mul_right {k : ℕ} (M : Matrix (Fin k) (Fin (k + 1)) ℤ)
    {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ} (hB : B.det ≠ 0) :
    rowCofactorVec (M * B) = B.adjugate *ᵥ rowCofactorVec M := by
  ext j
  have hdot (z : Fin (k + 1) → ℤ) :
      z ⬝ᵥ rowCofactorVec (M * B) = z ⬝ᵥ (B.adjugate *ᵥ rowCofactorVec M) := by
    apply mul_left_cancel₀ hB
    have hupd (u : Fin (k + 1) → ℤ) : augSnocMat (M * B) u =
        (augSnocMat (M * B) z).updateRow (Fin.last k) u := by
      ext r c; refine Fin.lastCases (by simp [augSnocMat_last]) (fun t ↦ ?_) r
      rw [Matrix.updateRow_ne (Fin.castSucc_ne_last t), augSnocMat_castSucc,
        augSnocMat_castSucc]
    have hlhs : B.det * (z ⬝ᵥ rowCofactorVec (M * B)) =
        (augSnocMat (M * B) (B.det • z)).det := by
      rw [dotProduct_rowCofactorVec]; change B.det * (augSnocMat (M * B) z).det = _
      rw [hupd (B.det • z), Matrix.det_updateRow_smul, ← hupd z]
    have hmat : augSnocMat M (Bᵀ.adjugate *ᵥ z) * B = augSnocMat (M * B) (B.det • z) := by
      ext r c; refine Fin.lastCases ?_ (fun t ↦ ?_) r
      · rw [Matrix.mul_apply, augSnocMat_last]
        have hBmul : Bᵀ *ᵥ (Bᵀ.adjugate *ᵥ z) = B.det • z := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.det_transpose,
            Matrix.smul_mulVec, Matrix.one_mulVec]
        simpa [Matrix.mulVec, dotProduct, augSnocMat_last, mul_comm] using congrFun hBmul c
      · rw [Matrix.mul_apply, augSnocMat_castSucc, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [augSnocMat_castSucc]
    have hrhs : (augSnocMat M (Bᵀ.adjugate *ᵥ z)).det * B.det =
        B.det * (z ⬝ᵥ (B.adjugate *ᵥ rowCofactorVec M)) := by
      have hd := dotProduct_rowCofactorVec M (Bᵀ.adjugate *ᵥ z)
      change _ = (augSnocMat M (Bᵀ.adjugate *ᵥ z)).det at hd
      rw [← hd, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.adjugate_transpose, mul_comm]
    rw [hlhs, ← hmat, Matrix.det_mul, hrhs]
  simpa [dotProduct, Pi.single_apply] using hdot (Pi.single j 1)

/-- For a primitive kernel vector `r` of a rank-`k` matrix `M : Matrix (Fin k) (Fin (k + 1)) ℤ`,
`rowCofactorVec M` equals `± M.minorGcd.natAbs • r`. -/
lemma rowCofactorVec_eq_sign_smul {k : ℕ} (M : Matrix (Fin k) (Fin (k + 1)) ℤ)
    {r : Fin (k + 1) → ℤ} (hr : Matrix.IsPrimitiveIntVec r) (hMr : M *ᵥ r = 0)
    (hpos : 0 < M.minorGcd.natAbs) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      rowCofactorVec M = ε • ((M.minorGcd.natAbs : ℤ) • r) := by
  obtain ⟨i₀, hri₀⟩ := Function.ne_iff.mp hr.ne_zero
  let v := rowCofactorVec M
  have hMv : M *ᵥ v = 0 := mulVec_rowCofactorVec_eq_zero M
  have hli : LinearIndependent ℚ (M.map (Int.cast : ℤ → ℚ)).row := by
    rw [Matrix.linearIndependent_rat_row_iff, ← Matrix.minorGcd_pos_iff]
    have := Matrix.minorGcd_nonneg M; omega
  have hker_mem (u : Fin (k + 1) → ℤ) (hu : M *ᵥ u = 0) :
      (fun i ↦ (u i : ℚ)) ∈ LinearMap.ker (M.map (Int.cast : ℤ → ℚ)).mulVecLin := by
    ext t; simpa [Matrix.mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) (congrFun hu t)
  have hsp := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (hker_mem r hMr))
    ((finrank_span_singleton (fun h ↦ hri₀ (Int.cast_eq_zero.mp (congrFun h i₀)))).trans (by
      have := Matrix.finrank_ker_mulVecLin_of_linearIndependent_rows hli
      rw [Fintype.card_fin, Fintype.card_fin] at this; omega))
  obtain ⟨q, hqr⟩ := Submodule.mem_span_singleton.mp (hsp.symm ▸ hker_mem v hMv)
  have hrel : r i₀ • v = v i₀ • r := funext fun i ↦ Int.cast_injective (α := ℚ) <| by
    have hi := (congrFun hqr i).symm; have hi₀ := (congrFun hqr i₀).symm
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul] at hi hi₀ ⊢; rw [hi, hi₀]; ring
  have hprim : Matrix.intVecGcd r = 1 := Matrix.isPrimitiveIntVec_iff.mp hr
  have hgr : (r i₀).natAbs * M.minorGcd.natAbs = (v i₀).natAbs := by
    have hg := congrArg Matrix.intVecGcd hrel
    rwa [Matrix.intVecGcd_smul, Matrix.intVecGcd_smul, hprim, mul_one,
      intVecGcd_rowCofactorVec_eq_minorGcd M] at hg
  obtain ⟨c, hc⟩ := Int.natAbs_dvd_natAbs.mp ⟨M.minorGcd.natAbs, hgr.symm⟩
  have hvc : v = c • r := funext fun i ↦ mul_left_cancel₀ hri₀
    (by have hi : r i₀ * v i = v i₀ * r i := congrFun hrel i; rwa [hc, mul_assoc] at hi)
  have hc_abs : c.natAbs = M.minorGcd.natAbs := by
    have hg := congrArg Matrix.intVecGcd hvc
    rwa [intVecGcd_rowCofactorVec_eq_minorGcd M, Matrix.intVecGcd_smul, hprim, mul_one,
      eq_comm] at hg
  rcases Int.natAbs_eq_iff.mp hc_abs with rfl | rfl
  · exact ⟨1, Or.inl rfl, by rw [one_smul]; exact hvc⟩
  · exact ⟨-1, Or.inr rfl, by rw [neg_one_smul, ← neg_smul]; exact hvc⟩

private lemma minorGcd_mul_right_of_mulVec_eq_zero {k : ℕ}
    (M : Matrix (Fin k) (Fin (k + 1)) ℤ) (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (hB : B.det ≠ 0) {r : Fin (k + 1) → ℤ} (hr : Matrix.IsPrimitiveIntVec r)
    (hMr : M *ᵥ r = 0) :
    (M * B).minorGcd.natAbs = M.minorGcd.natAbs * Matrix.intVecGcd (B.adjugate *ᵥ r) := by
  by_cases hpos : 0 < M.minorGcd.natAbs
  · obtain ⟨ε, hε, hvc⟩ := rowCofactorVec_eq_sign_smul M hr hMr hpos
    have hmul : rowCofactorVec (M * B) =
        ε • ((M.minorGcd.natAbs : ℤ) • (B.adjugate *ᵥ r)) := by
      rw [rowCofactorVec_mul_right M hB, hvc, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hg := congrArg Matrix.intVecGcd hmul
    rw [intVecGcd_rowCofactorVec_eq_minorGcd (M * B), Matrix.intVecGcd_smul,
      Matrix.intVecGcd_smul, Int.natAbs_natCast] at hg
    have hε1 : ε.natAbs = 1 := by rcases hε with rfl | rfl <;> rfl
    rwa [hε1, one_mul] at hg
  · have hm0 : M.minorGcd.natAbs = 0 := Nat.eq_zero_of_not_pos hpos
    have hrc0 : rowCofactorVec M = 0 := by
      rw [← Matrix.intVecGcd_eq_zero_iff, intVecGcd_rowCofactorVec_eq_minorGcd M, hm0]
    have hrcB0 : rowCofactorVec (M * B) = 0 := by
      rw [rowCofactorVec_mul_right M hB, hrc0, Matrix.mulVec_zero]
    have hmB0 : (M * B).minorGcd.natAbs = 0 := by
      rw [← intVecGcd_rowCofactorVec_eq_minorGcd (M * B), hrcB0, Matrix.intVecGcd_eq_zero_iff]
    rw [hm0, hmB0, zero_mul]

private lemma isExtremalRayGen_mulVec_inv {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.det ≠ 0) {C₁ C₂ : PointedCone ℝ (Fin n → ℝ)}
    (hmap : ∀ x : Fin n → ℝ, x ∈ C₂ ↔ B *ᵥ x ∈ C₁) {v : Fin n → ℝ}
    (hv : C₁.IsExtremalRayGen v) :
    C₂.IsExtremalRayGen (B⁻¹ *ᵥ v) := by
  have hBBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (Ne.isUnit hB)
  have hBinvB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (Ne.isUnit hB)
  have hcancel (y : Fin n → ℝ) : B *ᵥ (B⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, hBBinv, Matrix.one_mulVec]
  have hcancel' (y : Fin n → ℝ) : B⁻¹ *ᵥ (B *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, hBinvB, Matrix.one_mulVec]
  rw [PointedCone.isExtremalRayGen_iff] at hv ⊢
  refine ⟨fun h0 ↦ hv.1 (by have := congrArg (B *ᵥ ·) h0; simpa [hcancel] using this),
    { le := ?_, mem_of_smul_add_mem := ?_ }⟩
  · rw [Submodule.span_singleton_le_iff_mem]; change B⁻¹ *ᵥ v ∈ C₂; rw [hmap, hcancel]
    exact hv.2.le (PointedCone.subset_hull (Set.mem_singleton v))
  · intro x y a hx hy ha hxy
    obtain ⟨t, ht, htv⟩ := PointedCone.mem_hull_singleton.mp hxy
    have hBsum : a • (B *ᵥ x) + (B *ᵥ y) ∈ ℝ ∙₊ v := by
      refine PointedCone.mem_hull_singleton.mpr ⟨t, ht, ?_⟩
      calc t • v = B *ᵥ (t • (B⁻¹ *ᵥ v)) := by rw [Matrix.mulVec_smul, hcancel]
        _ = B *ᵥ (a • x + y) := by rw [htv]
        _ = a • (B *ᵥ x) + B *ᵥ y := by rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    obtain ⟨s, hs, hxs⟩ := PointedCone.mem_hull_singleton.mp
      (hv.2.mem_of_smul_add_mem ((hmap x).mp hx) ((hmap y).mp hy) ha hBsum)
    refine PointedCone.mem_hull_singleton.mpr ⟨s, hs, ?_⟩
    calc s • (B⁻¹ *ᵥ v) = B⁻¹ *ᵥ (s • v) := (Matrix.mulVec_smul B⁻¹ s v).symm
      _ = B⁻¹ *ᵥ (B *ᵥ x) := by rw [hxs]
      _ = x := hcancel' x

private lemma minorGcd_natAbs_submatrix_equiv {a b c : ℕ} (σ : Fin a ≃ Fin b)
    (M : Matrix (Fin b) (Fin c) ℤ) :
    (M.submatrix σ id).minorGcd.natAbs = M.minorGcd.natAbs := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← Int.ofNat_dvd_left, Matrix.dvd_minorGcd_iff]; intro f
    let f' : Fin a ↪ Fin c := σ.toEmbedding.trans f
    have hsub : M.submatrix id f =
        ((M.submatrix σ id).submatrix id f').submatrix σ.symm σ.symm := by
      ext i j; simp [f']
    rw [hsub, Matrix.det_submatrix_equiv_self]
    exact Int.natAbs_dvd.mpr (Matrix.minorGcd_dvd (M.submatrix σ id) f')
  · rw [← Int.ofNat_dvd_left, Matrix.dvd_minorGcd_iff]; intro f'
    let f : Fin b ↪ Fin c := σ.symm.toEmbedding.trans f'
    have hsub : (M.submatrix σ id).submatrix id f' = (M.submatrix id f).submatrix σ σ := by
      ext i j; simp [f]
    rw [hsub, Matrix.det_submatrix_equiv_self]
    exact Int.natAbs_dvd.mpr (Matrix.minorGcd_dvd M f)

private lemma rayScaleFactor_mul_right {m k : ℕ} (A : Matrix (Fin m) (Fin (k + 1)) ℤ)
    {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ} (hB : B.det ≠ 0)
    {u r : Fin (k + 1) → ℤ} (hr : r ∈ A.primitiveRayGens)
    {c : ℕ} (hc_pos : 0 < c) (hBu : B *ᵥ u = (c : ℤ) • r) :
    (A * B).rayScaleFactor u = A.rayScaleFactor r * Matrix.intVecGcd (B.adjugate *ᵥ r) := by
  classical
  let σ : Fin k ≃ Fin (Fintype.card (Fin (k + 1)) - 1) := finCongr (by simp)
  have hr_prim := (Matrix.mem_primitiveRayGens_iff.mp hr).1
  have hactive (e : Fin (Fintype.card (Fin (k + 1)) - 1) ↪ Fin m) :
      ((A * B).submatrix e id) *ᵥ u = 0 ↔ (A.submatrix e id) *ᵥ r = 0 := by
    rw [Matrix.submatrix_mul A B e id id Function.bijective_id, Matrix.submatrix_id_id,
      ← Matrix.mulVec_mulVec, hBu, Matrix.mulVec_smul]
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by rw [h, smul_zero]⟩
    have hi := congrFun h i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast hc_pos.ne')
  have hgcd (e : Fin (Fintype.card (Fin (k + 1)) - 1) ↪ Fin m)
      (he : (A.submatrix e id) *ᵥ r = 0) :
      ((A * B).submatrix e id).minorGcd.natAbs =
        (A.submatrix e id).minorGcd.natAbs * Matrix.intVecGcd (B.adjugate *ᵥ r) := by
    let e' : Fin k ↪ Fin m := σ.toEmbedding.trans e
    have hmul : (A * B).submatrix e' id = A.submatrix e' id * B := by
      simpa [Matrix.submatrix_id_id] using
        Matrix.submatrix_mul A B e' id id Function.bijective_id
    have he' : (A.submatrix e' id) *ᵥ r = 0 := funext fun i ↦ congrFun he (σ i)
    have h1 : (A.submatrix e' id).minorGcd.natAbs = (A.submatrix e id).minorGcd.natAbs := by
      simpa [e'] using minorGcd_natAbs_submatrix_equiv σ (A.submatrix e id)
    have h2 : ((A * B).submatrix e' id).minorGcd.natAbs =
        ((A * B).submatrix e id).minorGcd.natAbs := by
      simpa [e'] using minorGcd_natAbs_submatrix_equiv σ ((A * B).submatrix e id)
    rw [← h2, hmul, ← h1]
    exact minorGcd_mul_right_of_mulVec_eq_zero (A.submatrix e' id) B hB hr_prim he'
  obtain ⟨-, e₀, he₀_zero, he₀_eq⟩ := Matrix.exists_active_submatrix_eq_rayScaleFactor hr
  let F := Finset.univ.filter fun e : Fin (Fintype.card (Fin (k + 1)) - 1) ↪ Fin m ↦
    (A.submatrix e id) *ᵥ r = 0
  have hF_eq : A.rayScaleFactor r = F.sup fun e ↦ (A.submatrix e id).minorGcd.natAbs := by
    rw [Matrix.rayScaleFactor_def]
  have hG_eq : (A * B).rayScaleFactor u =
      F.sup fun e ↦ ((A * B).submatrix e id).minorGcd.natAbs := by
    rw [Matrix.rayScaleFactor_def]; congr 1; ext e; simp [F, hactive e]
  rw [hF_eq, hG_eq]
  refine le_antisymm (Finset.sup_le fun e he ↦ ?_) ?_
  · rw [hgcd e (Finset.mem_filter.mp he).2]
    exact Nat.mul_le_mul_right _
      (Finset.le_sup (s := F) (f := fun e ↦ (A.submatrix e id).minorGcd.natAbs) he)
  · have he₀_F : e₀ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he₀_zero⟩
    have hle := Finset.le_sup (s := F)
      (f := fun e ↦ ((A * B).submatrix e id).minorGcd.natAbs) he₀_F
    rw [hgcd e₀ he₀_zero, he₀_eq] at hle
    exact hF_eq ▸ hle

private lemma exists_list_addSubmonoid_closure {M : Type*} [AddCommMonoid M] {S : Set M}
    {x : M} (hx : x ∈ AddSubmonoid.closure S) :
    ∃ L : List M, (∀ y ∈ L, y ∈ S) ∧ L.sum = x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    exact ⟨[y], fun z hz ↦ by simp only [List.mem_singleton] at hz; exact hz ▸ hy, by simp⟩
  | zero => exact ⟨[], fun _ h ↦ by simp at h, rfl⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨L₁, hL₁, hs₁⟩ := ih₁; obtain ⟨L₂, hL₂, hs₂⟩ := ih₂
    exact ⟨L₁ ++ L₂, fun z hz ↦ (List.mem_append.mp hz).elim (hL₁ z) (hL₂ z),
      by rw [List.sum_append, hs₁, hs₂]⟩

private lemma exists_list_hilbertBasis_mul_of_mem_coneHilbertBasis {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (hrA : (A.map (Int.cast : ℤ → ℝ)).rank = n) {u : Fin n → ℝ}
    (hu : u ∈ Optimization.coneHilbertBasis
      ((A * B).map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal (Fin n))) :
    ∃ L : List (Fin n → ℝ),
      (∀ y ∈ L, y ∈ Optimization.coneHilbertBasis
        (A.map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal (Fin n))) ∧
      L.sum = (B.map (Int.cast : ℤ → ℝ)) *ᵥ u ∧ L.length ≤ B.det.natAbs := by
  let A_R := A.map (Int.cast : ℤ → ℝ)
  let B_R := B.map (Int.cast : ℤ → ℝ)
  let AB_R := (A * B).map (Int.cast : ℤ → ℝ)
  have hinjA : Function.Injective A_R.mulVecLin := mulVecLin_injective_of_rank_eq hrA
  have hSal := Matrix.salient_nonnegPointedCone_of_injective hinjA
  rw [Optimization.mem_coneHilbertBasis_iff, Optimization.isHilbertBasisElem_iff] at hu
  obtain ⟨hu0, huC, huΛ, hu_irr⟩ := hu
  obtain ⟨uZ, rfl⟩ := Optimization.mem_intLatticeReal_iff.mp huΛ
  let uR := Pi.intCastAddMonoidHom (Fin n) uZ
  have hBu_cast : B_R *ᵥ uR = Pi.intCastAddMonoidHom (Fin n) (B *ᵥ uZ) := by
    ext i; simp [B_R, uR, Matrix.mulVec, dotProduct, Pi.intCastAddMonoidHom_apply]
  have hBu_C : B_R *ᵥ uR ∈ A_R.nonnegCone := by
    rw [Matrix.mem_nonnegCone_iff, Matrix.mulVec_mulVec, ← map_intCast_mul]
    exact Matrix.mem_nonnegCone_iff.mp huC
  have hBu_Λ : B_R *ᵥ uR ∈ Optimization.intLatticeReal (Fin n) :=
    hBu_cast ▸ Optimization.mem_intLatticeReal_iff.mpr ⟨B *ᵥ uZ, rfl⟩
  have hcl := (Optimization.coneHilbertBasis_intLatticeReal_finite_and_closure hinjA).2
    (B_R *ᵥ uR) hBu_C hBu_Λ
  obtain ⟨L, hL_mem, hL_sum⟩ := exists_list_addSubmonoid_closure hcl
  refine ⟨L, hL_mem, hL_sum, ?_⟩
  by_contra! hlt
  let yZ : Fin L.length → Fin n → ℤ := fun i ↦
    (Optimization.mem_intLatticeReal_iff.mp (Optimization.isHilbertBasisElem_iff.mp
      (Optimization.mem_coneHilbertBasis_iff.mp (hL_mem L[i] (List.getElem_mem _)))).2.2.1).choose
  have hyZ_spec (i : Fin L.length) : (fun j ↦ (yZ i j : ℝ)) = L[i] :=
    (Optimization.mem_intLatticeReal_iff.mp (Optimization.isHilbertBasisElem_iff.mp
      (Optimization.mem_coneHilbertBasis_iff.mp
        (hL_mem L[i] (List.getElem_mem _)))).2.2.1).choose_spec
  have hyZ_sum : ∑ i : Fin L.length, yZ i = B *ᵥ uZ := by
    ext j; apply Int.cast_injective (α := ℝ)
    rw [Finset.sum_apply]; push_cast
    have h1 : ∑ i : Fin L.length, (yZ i j : ℝ) = ∑ i : Fin L.length, L[i] j :=
      Finset.sum_congr rfl fun i _ ↦ congrFun (hyZ_spec i) j
    have h2 : ∑ i : Fin L.length, L[i] j = L.sum j := by
      have hsum : ∑ i : Fin L.length, L[i] = L.sum := by simp
      rw [← Finset.sum_apply, hsum]
    have h3 : L.sum j = ((B *ᵥ uZ) j : ℝ) := by rw [hL_sum, hBu_cast]; rfl
    exact h1.trans (h2.trans h3)
  let s : Fin L.length → Fin n → ℤ := fun k ↦ ∑ i ∈ Finset.univ.filter (· < k), yZ i
  let Q := (Fin n → ℤ) ⧸ Matrix.intLatticeSubgroup B
  have : Finite Q := Matrix.finite_quotient_intLatticeSubgroup hB
  let : Fintype Q := Fintype.ofFinite Q
  have hcardQ : Fintype.card Q = B.det.natAbs := by
    rw [← Nat.card_eq_fintype_card]; exact Matrix.natCard_quotient_intLatticeSubgroup hB
  let f : Fin L.length → Q := fun k ↦ QuotientAddGroup.mk (s k)
  obtain ⟨p₁, p₂, hp_ne, hfp⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by rw [hcardQ, Fintype.card_fin]; exact hlt)
  have hcontra (q₁ q₂ : Fin L.length) (hq : q₁ < q₂) (hfq : f q₁ = f q₂) : False := by
    let seg : Finset (Fin L.length) := Finset.univ.filter fun i ↦ q₁ ≤ i ∧ i < q₂
    have hseg_ne : seg.Nonempty := ⟨q₁, Finset.mem_filter.mpr ⟨Finset.mem_univ q₁, le_rfl, hq⟩⟩
    let top : Fin L.length := ⟨L.length - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) hlt)
      Nat.zero_lt_one⟩
    have htop_not : top ∉ seg := by
      intro hmem
      have h2 : top.1 < q₂.1 := (Finset.mem_filter.mp hmem).2.2
      have h3 : q₂.1 ≤ L.length - 1 := Nat.le_sub_one_of_lt q₂.isLt
      change L.length - 1 < q₂.1 at h2
      omega
    have hcomp_ne : segᶜ.Nonempty := ⟨top, Finset.mem_compl.mpr htop_not⟩
    let z₁ : Fin n → ℤ := ∑ i ∈ seg, yZ i
    let z₂ : Fin n → ℤ := ∑ i ∈ segᶜ, yZ i
    have hz₁_eq : z₁ = s q₂ - s q₁ := by
      have hdisj : Disjoint (Finset.univ.filter (· < q₁)) seg := by
        rw [Finset.disjoint_left]; intro i hi₁ hi₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, seg] at hi₁ hi₂; omega
      have hunion : Finset.univ.filter (· < q₁) ∪ seg = Finset.univ.filter (· < q₂) := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, seg]
        exact ⟨fun h ↦ h.elim (fun hi ↦ lt_of_lt_of_le hi hq.le) And.right,
          fun hi ↦ if h : i < q₁ then Or.inl h else Or.inr ⟨not_lt.mp h, hi⟩⟩
      exact eq_sub_of_add_eq' (show s q₁ + z₁ = s q₂ by
        dsimp only [s, z₁]; rw [← Finset.sum_union hdisj, hunion])
    have hz_sum : z₁ + z₂ = B *ᵥ uZ := by
      dsimp only [z₁, z₂]; rw [Finset.sum_add_sum_compl, hyZ_sum]
    obtain ⟨x₁, hx₁⟩ := Matrix.mem_intLatticeSubgroup_iff.mp
      (show z₁ ∈ Matrix.intLatticeSubgroup B by
        rw [hz₁_eq, ← neg_add_eq_sub]; exact QuotientAddGroup.eq.mp hfq)
    let x₂ : Fin n → ℤ := uZ - x₁
    have hx₂ : B *ᵥ x₂ = z₂ := by
      dsimp only [x₂]; rw [Matrix.mulVec_sub, hx₁]; exact (eq_sub_of_add_eq' hz_sum).symm
    have hf_mem (i : Fin L.length) : L[i] ∈ A_R.nonnegPointedCone ∧ L[i] ≠ 0 := by
      have hi := Optimization.isHilbertBasisElem_iff.mp
        (Optimization.mem_coneHilbertBasis_iff.mp (hL_mem L[i] (List.getElem_mem _)))
      exact ⟨Matrix.mem_nonnegPointedCone_iff.mpr (Matrix.mem_nonnegCone_iff.mp hi.2.1), hi.1⟩
    have hz₁_R := finset_sum_mem_and_ne_zero_of_salient hSal hseg_ne fun i _ ↦ hf_mem i
    have hz₂_R := finset_sum_mem_and_ne_zero_of_salient hSal hcomp_ne fun i _ ↦ hf_mem i
    have hseg_sum : (∑ i ∈ seg, L[i]) = fun j ↦ (z₁ j : ℝ) := by
      ext j; rw [Finset.sum_apply]; simp only [z₁, Finset.sum_apply, Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (congrFun (hyZ_spec i) j).symm
    have hcomp_sum : (∑ i ∈ segᶜ, L[i]) = fun j ↦ (z₂ j : ℝ) := by
      ext j; rw [Finset.sum_apply]; simp only [z₂, Finset.sum_apply, Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (congrFun (hyZ_spec i) j).symm
    rw [hseg_sum] at hz₁_R
    rw [hcomp_sum] at hz₂_R
    let x₁R : Fin n → ℝ := fun j ↦ (x₁ j : ℝ)
    let x₂R : Fin n → ℝ := fun j ↦ (x₂ j : ℝ)
    have hBx₁ : B_R *ᵥ x₁R = fun j ↦ (z₁ j : ℝ) := by
      ext i; simp [B_R, x₁R, ← hx₁, Matrix.mulVec, dotProduct]
    have hBx₂ : B_R *ᵥ x₂R = fun j ↦ (z₂ j : ℝ) := by
      ext i; simp [B_R, x₂R, ← hx₂, Matrix.mulVec, dotProduct]
    have hx₁C : x₁R ∈ AB_R.nonnegCone := by
      rw [Matrix.mem_nonnegCone_iff, show AB_R = A_R * B_R from map_intCast_mul A B,
        ← Matrix.mulVec_mulVec, hBx₁]
      exact Matrix.mem_nonnegPointedCone_iff.mp hz₁_R.1
    have hx₂C : x₂R ∈ AB_R.nonnegCone := by
      rw [Matrix.mem_nonnegCone_iff, show AB_R = A_R * B_R from map_intCast_mul A B,
        ← Matrix.mulVec_mulVec, hBx₂]
      exact Matrix.mem_nonnegPointedCone_iff.mp hz₂_R.1
    rcases hu_irr x₁R x₂R hx₁C (Optimization.mem_intLatticeReal_iff.mpr ⟨x₁, rfl⟩)
        hx₂C (Optimization.mem_intLatticeReal_iff.mpr ⟨x₂, rfl⟩)
        (by ext j; simp [x₁R, x₂R, x₂, Pi.intCastAddMonoidHom_apply]) with h0 | h0
    · exact hz₁_R.2 (by rw [← hBx₁, h0, Matrix.mulVec_zero])
    · exact hz₂_R.2 (by rw [← hBx₂, h0, Matrix.mulVec_zero])
  rcases lt_trichotomy p₁ p₂ with hlt' | rfl | hgt
  · exact hcontra p₁ p₂ hlt' hfp
  · exact hp_ne rfl
  · exact hcontra p₂ p₁ hgt hfp.symm

end Helpers

/-! ### Proposition 1.5: Linear transformations and reduction to `colMinorGcd = 1` -/

section TransformationProp

/-- Under right multiplication by an invertible `n × n` integer matrix `B`, the normalized
extreme-ray generators transform by `(B *ᵥ ·)` into `|det B| • A.normalizedRayGensReal`
(Proposition 1.5). -/
theorem normalizedRayGensReal_mul_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    (B.map (Int.cast : ℤ → ℝ)).mulVecLin '' (A * B).normalizedRayGensReal =
      (B.det.natAbs : ℝ) • A.normalizedRayGensReal := by
  cases n with
  | zero =>
    have h0 (M : Matrix (Fin m) (Fin 0) ℤ) : M.normalizedRayGensReal = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro v hv
      obtain ⟨_, hu, -⟩ := Matrix.mem_normalizedRayGensReal_iff.mp hv
      obtain ⟨r, hr, -⟩ := Matrix.mem_normalizedRayGens_iff.mp hu
      exact (Matrix.mem_primitiveRayGens_iff.mp hr).1.ne_zero (Subsingleton.elim r 0)
    rw [h0 (A * B), h0 A]; simp
  | succ k =>
  let A_R := A.map (Int.cast : ℤ → ℝ)
  let B_R := B.map (Int.cast : ℤ → ℝ)
  let AB_R := (A * B).map (Int.cast : ℤ → ℝ)
  have hB_R : B_R.det ≠ 0 := map_intCast_det_ne_zero hB
  have hmap (x : Fin (k + 1) → ℝ) :
      x ∈ AB_R.nonnegPointedCone ↔ B_R *ᵥ x ∈ A_R.nonnegPointedCone := by
    simp only [Matrix.mem_nonnegPointedCone_iff, AB_R, map_intCast_mul A B,
      ← Matrix.mulVec_mulVec]; rfl
  have hmap_inv (y : Fin (k + 1) → ℝ) :
      y ∈ A_R.nonnegPointedCone ↔ B_R⁻¹ *ᵥ y ∈ AB_R.nonnegPointedCone := by
    rw [hmap, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B_R (Ne.isUnit hB_R),
      Matrix.one_mulVec]
  have hforward : ∀ u₀ ∈ (A * B).primitiveRayGens, ∃ r ∈ A.primitiveRayGens,
      B_R *ᵥ (fun j ↦ ((((A * B).rayScaleFactor u₀ : ℤ) • u₀) j : ℝ)) =
        (B.det.natAbs : ℝ) • fun j ↦ (((A.rayScaleFactor r : ℤ) • r) j : ℝ) := by
    intro u₀ hu₀
    have hu₀_mem := Matrix.mem_primitiveRayGens_iff.mp hu₀
    have hBu₀_ext : A_R.nonnegPointedCone.IsExtremalRayGen (B_R *ᵥ fun j ↦ (u₀ j : ℝ)) := by
      rw [show B_R *ᵥ (fun j ↦ (u₀ j : ℝ)) = (B_R⁻¹)⁻¹ *ᵥ (fun j ↦ (u₀ j : ℝ)) by
        rw [Matrix.nonsing_inv_nonsing_inv B_R (Ne.isUnit hB_R)]]
      have hBinv_det : (B_R⁻¹).det ≠ 0 := fun h0 ↦ by
        have h1 := Matrix.det_nonsing_inv_mul_det (A := B_R) (Ne.isUnit hB_R)
        simp [h0] at h1
      exact isExtremalRayGen_mulVec_inv hBinv_det hmap_inv hu₀_mem.2
    obtain ⟨r, hr, t, ht_pos, htr⟩ := Matrix.exists_mem_primitiveRayGens_smul_eq hBu₀_ext
    have hr_mem := Matrix.mem_primitiveRayGens_iff.mp hr
    have hBu₀_ne : B *ᵥ u₀ ≠ 0 := fun h0 ↦ hu₀_mem.1.ne_zero (funext fun j ↦ Int.cast_injective
      (α := ℝ) <| by
        have hR : B_R *ᵥ (fun i ↦ (u₀ i : ℝ)) = B_R *ᵥ 0 := by
          rw [Matrix.mulVec_zero]; ext i
          simpa [B_R, Matrix.mulVec, dotProduct] using
            congrArg (Int.cast : ℤ → ℝ) (congrFun h0 i)
        simpa using congrFun (Matrix.mulVec_injective_of_det_ne_zero hB_R hR) j)
    let c := Matrix.intVecGcd (B *ᵥ u₀)
    have hc_pos : 0 < c := Matrix.intVecGcd_pos_iff.mpr hBu₀_ne
    obtain ⟨hr'_prim, hr'_mul⟩ := Matrix.div_intVecGcd_isPrimitiveIntVec hBu₀_ne
    let r' : Fin (k + 1) → ℤ := fun i ↦ (B *ᵥ u₀) i / (c : ℤ)
    have hrel : (fun i ↦ (r' i : ℝ)) = (t / (c : ℝ)) • fun i ↦ (r i : ℝ) := funext fun i ↦ by
      have hi : (c : ℝ) * (r' i : ℝ) = ((B *ᵥ u₀) i : ℝ) := by exact_mod_cast congrFun hr'_mul i
      have htri : t * (r i : ℝ) = ((B *ᵥ u₀) i : ℝ) := by
        simpa [B_R, Matrix.mulVec, dotProduct] using congrFun htr i
      have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← inv_mul_cancel_left₀ hcR (r' i : ℝ), hi, ← htri]; ring
    have hBu : B *ᵥ u₀ = (c : ℤ) • r :=
      (hr'_prim.eq_of_real_smul hr_mem.1
        (div_pos ht_pos (Nat.cast_pos.mpr hc_pos)) hrel).2 ▸ hr'_mul.symm
    have hs := rayScaleFactor_mul_right A hB hr hc_pos hBu
    have hadj : (c : ℤ) • (B.adjugate *ᵥ r) = B.det • u₀ := by
      rw [← Matrix.mulVec_smul, ← hBu, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have hg_adj := congrArg Matrix.intVecGcd hadj
    rw [Matrix.intVecGcd_smul, Matrix.intVecGcd_smul, Matrix.isPrimitiveIntVec_iff.mp hu₀_mem.1,
      mul_one, Int.natAbs_natCast] at hg_adj
    refine ⟨r, hr, funext fun i ↦ ?_⟩
    have hZ : B *ᵥ (((A * B).rayScaleFactor u₀ : ℤ) • u₀) =
        (B.det.natAbs : ℤ) • ((A.rayScaleFactor r : ℤ) • r) := by
      rw [Matrix.mulVec_smul, hBu, smul_smul, hs, smul_smul]; congr 1
      have hgcdZ : (c : ℤ) * (Matrix.intVecGcd (B.adjugate *ᵥ r) : ℤ) = (B.det.natAbs : ℤ) := by
        exact_mod_cast hg_adj
      calc ((A.rayScaleFactor r : ℤ) * (Matrix.intVecGcd (B.adjugate *ᵥ r) : ℤ)) * (c : ℤ)
          = (c : ℤ) * (Matrix.intVecGcd (B.adjugate *ᵥ r) : ℤ) * (A.rayScaleFactor r : ℤ) := by
              ring
        _ = (B.det.natAbs : ℤ) * (A.rayScaleFactor r : ℤ) := by rw [hgcdZ]
    simpa [B_R, Matrix.mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℝ) (congrFun hZ i)
  ext y
  refine ⟨?_, ?_⟩
  · intro hy; obtain ⟨_, hu_mem, rfl⟩ := hy
    obtain ⟨u, hu, rfl⟩ := Matrix.mem_normalizedRayGensReal_iff.mp hu_mem
    obtain ⟨u₀, hu₀, rfl⟩ := Matrix.mem_normalizedRayGens_iff.mp hu
    obtain ⟨r, hr, heq⟩ := hforward u₀ hu₀
    refine ⟨fun j ↦ (((A.rayScaleFactor r : ℤ) • r) j : ℝ),
      Matrix.mem_normalizedRayGensReal_iff.mpr
        ⟨_, Matrix.mem_normalizedRayGens_iff.mpr ⟨r, hr, rfl⟩, rfl⟩, ?_⟩
    simpa [Matrix.mulVecLin_apply] using heq.symm
  · intro hy; obtain ⟨_, hv_mem, rfl⟩ := hy
    obtain ⟨_, hv_gen, rfl⟩ := Matrix.mem_normalizedRayGensReal_iff.mp hv_mem
    obtain ⟨r, hr, rfl⟩ := Matrix.mem_normalizedRayGens_iff.mp hv_gen
    have hr_mem := Matrix.mem_primitiveRayGens_iff.mp hr
    let ε_B : ℤ := if 0 < B.det then 1 else -1
    have hεB : ε_B * B.det = (B.det.natAbs : ℤ) := by
      dsimp only [ε_B]; split_ifs with hpos
      · rw [one_mul, Int.natAbs_of_nonneg hpos.le]
      · rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos (lt_of_le_of_ne (not_lt.mp hpos) hB).le]
    let w' : Fin (k + 1) → ℤ := ε_B • (B.adjugate *ᵥ ((A.rayScaleFactor r : ℤ) • r))
    have hBw' : B *ᵥ w' = (B.det.natAbs : ℤ) • ((A.rayScaleFactor r : ℤ) • r) := by
      dsimp only [w']
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, hεB]
    have hdet_pos : (0 : ℝ) < B.det.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hB)
    have hsr_pos : (0 : ℝ) < A.rayScaleFactor r :=
      Nat.cast_pos.mpr (Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens hr)
    have hw'_ne : w' ≠ 0 := fun h0 ↦ by
      have hw0 : (B.det.natAbs : ℤ) • ((A.rayScaleFactor r : ℤ) • r) = 0 := by
        rw [← hBw', h0, Matrix.mulVec_zero]
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hr_mem.1.ne_zero
      have h0j := congrFun hw0 j₀
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0j
      exact hj₀ ((mul_eq_zero.mp ((mul_eq_zero.mp h0j).resolve_left
        (by exact_mod_cast hdet_pos.ne'))).resolve_left (by exact_mod_cast hsr_pos.ne'))
    let g' := Matrix.intVecGcd w'
    have hg'_pos : (0 : ℝ) < g' := Nat.cast_pos.mpr (Matrix.intVecGcd_pos_iff.mpr hw'_ne)
    obtain ⟨hu₀_prim, hu₀_mul⟩ := Matrix.div_intVecGcd_isPrimitiveIntVec hw'_ne
    let u₀ : Fin (k + 1) → ℤ := fun j ↦ w' j / (g' : ℤ)
    have hBR_eq : B_R *ᵥ ((g' : ℝ) • fun j ↦ (u₀ j : ℝ)) =
        ((B.det.natAbs : ℝ) * (A.rayScaleFactor r : ℝ)) • fun j ↦ (r j : ℝ) := by
      have hBu₀_Z : B *ᵥ ((g' : ℤ) • u₀) = ((B.det.natAbs : ℤ) * A.rayScaleFactor r) • r := by
        rw [hu₀_mul, hBw']; ext i; simp [mul_assoc]
      ext i; simpa [B_R, Matrix.mulVec, dotProduct, mul_assoc] using
        congrArg (Int.cast : ℤ → ℝ) (congrFun hBu₀_Z i)
    have hBu₀_R : (B_R⁻¹) *ᵥ (fun j ↦ (r j : ℝ)) =
        ((g' : ℝ) / ((B.det.natAbs : ℝ) * (A.rayScaleFactor r : ℝ))) • fun j ↦ (u₀ j : ℝ) := by
      have hinv := congrArg (B_R⁻¹ *ᵥ ·) hBR_eq
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B_R (Ne.isUnit hB_R), Matrix.one_mulVec,
        Matrix.mulVec_smul] at hinv
      ext i; have hi := congrFun hinv i; simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
      field_simp [hdet_pos.ne', hsr_pos.ne']; linarith
    have hu₀_ext : AB_R.nonnegPointedCone.IsExtremalRayGen (fun j ↦ (u₀ j : ℝ)) := by
      have heq : (fun j ↦ (u₀ j : ℝ)) =
          ((B.det.natAbs : ℝ) * (A.rayScaleFactor r : ℝ) / (g' : ℝ)) •
            (B_R⁻¹ *ᵥ fun j ↦ (r j : ℝ)) := by
        rw [hBu₀_R, smul_smul]; field_simp [hdet_pos.ne', hsr_pos.ne', hg'_pos.ne']; simp
      rw [heq, PointedCone.isExtremalRayGen_smul_iff (by positivity)]
      exact isExtremalRayGen_mulVec_inv hB_R hmap hr_mem.2
    have hu₀ : u₀ ∈ (A * B).primitiveRayGens :=
      Matrix.mem_primitiveRayGens_iff.mpr ⟨hu₀_prim, hu₀_ext⟩
    obtain ⟨r₁, hr₁, heq₁⟩ := hforward u₀ hu₀
    have hr₁_eq : r₁ = r := by
      have hr₁_mem := Matrix.mem_primitiveRayGens_iff.mp hr₁
      have hsr₁_pos : (0 : ℝ) < A.rayScaleFactor r₁ :=
        Nat.cast_pos.mpr (Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens hr₁)
      have hsAB : (0 : ℝ) < (A * B).rayScaleFactor u₀ :=
        Nat.cast_pos.mpr (Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens hu₀)
      have h1 : (fun j ↦ (r₁ j : ℝ)) =
          (((B.det.natAbs : ℝ) * (A.rayScaleFactor r : ℝ)) /
            ((g' : ℝ) * (A.rayScaleFactor r₁ : ℝ) * (B.det.natAbs : ℝ) /
              ((A * B).rayScaleFactor u₀ : ℝ))) • fun j ↦ (r j : ℝ) := by
        have hlhs : B_R *ᵥ (fun j ↦ (u₀ j : ℝ)) =
            (((B.det.natAbs : ℝ) * (A.rayScaleFactor r : ℝ)) / (g' : ℝ)) •
              fun j ↦ (r j : ℝ) := by
          have := congrArg (B_R *ᵥ ·) hBu₀_R
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B_R (Ne.isUnit hB_R),
            Matrix.one_mulVec, Matrix.mulVec_smul] at this
          ext i; have hi := congrFun this i; simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
          field_simp [hdet_pos.ne', hsr_pos.ne', hg'_pos.ne'] at hi ⊢; linarith
        have hrhs : B_R *ᵥ (fun j ↦ (u₀ j : ℝ)) =
            (((B.det.natAbs : ℝ) * (A.rayScaleFactor r₁ : ℝ)) /
              ((A * B).rayScaleFactor u₀ : ℝ)) • fun j ↦ (r₁ j : ℝ) := by
          ext i; have hi := congrFun heq₁ i
          rw [show (fun j ↦ ((((A * B).rayScaleFactor u₀ : ℤ) • u₀) j : ℝ)) =
            ((A * B).rayScaleFactor u₀ : ℝ) • fun j ↦ (u₀ j : ℝ) by ext; simp,
            Matrix.mulVec_smul] at hi
          simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast] at hi ⊢
          field_simp [hsAB.ne']; linarith
        ext i; have hi := congrFun (hlhs.symm.trans hrhs) i
        simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
        field_simp [hdet_pos.ne', hsr₁_pos.ne', hsAB.ne', hg'_pos.ne'] at hi ⊢; linarith
      exact (hr₁_mem.1.eq_of_real_smul hr_mem.1 (by positivity) h1).2
    subst hr₁_eq
    refine ⟨fun j ↦ ((((A * B).rayScaleFactor u₀ : ℤ) • u₀) j : ℝ),
      Matrix.mem_normalizedRayGensReal_iff.mpr
        ⟨_, Matrix.mem_normalizedRayGens_iff.mpr ⟨u₀, hu₀, rfl⟩, rfl⟩, ?_⟩
    simpa [Matrix.mulVecLin_apply] using heq₁

/-- **Proposition 1.5, Part 1**:
right multiplication by an invertible `n × n` integer matrix `B` preserves `ConeSatisfiesSHC`. -/
theorem coneSatisfiesSHC_mul_right {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (hrA : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hA : Optimization.ConeSatisfiesSHC A) :
    Optimization.ConeSatisfiesSHC (A * B) := by
  cases n with
  | zero =>
    rw [Optimization.coneSatisfiesSHC_iff]; intro h hh
    exact False.elim ((Optimization.isHilbertBasisElem_iff.mp
      (Optimization.mem_coneHilbertBasis_iff.mp hh)).1 (Subsingleton.elim h 0))
  | succ k =>
  let B_R := B.map (Int.cast : ℤ → ℝ)
  have hB_R : B_R.det ≠ 0 := map_intCast_det_ne_zero hB
  let d : ℕ := B.det.natAbs
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hB)
  let T : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) := (d : ℝ) • B_R⁻¹.mulVecLin
  have hT_img : T '' insert 0 A.normalizedRayGensReal ⊆
      insert 0 (A * B).normalizedRayGensReal := by
    rintro y ⟨v, hv, rfl⟩
    rcases hv with rfl | hvA
    · left; simp [T]
    · right
      have hv_smul : (d : ℝ) • v ∈ (d : ℝ) • A.normalizedRayGensReal := ⟨v, hvA, rfl⟩
      rw [← normalizedRayGensReal_mul_right A hB] at hv_smul
      obtain ⟨w, hw, hw_eq⟩ := hv_smul
      have hTw : T v = w := by
        change (d : ℝ) • (B_R⁻¹ *ᵥ v) = w
        rw [Matrix.mulVecLin_apply] at hw_eq
        rw [← Matrix.mulVec_smul, ← hw_eq, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul B_R (Ne.isUnit hB_R), Matrix.one_mulVec]
      exact hTw ▸ hw
  rw [Optimization.coneSatisfiesSHC_iff]; intro h hh
  obtain ⟨L, hL_mem, hL_sum, hL_len⟩ :=
    exists_list_hilbertBasis_mul_of_mem_coneHilbertBasis hB hrA hh
  let S := convexHull ℝ (insert 0 A.normalizedRayGensReal)
  let w : Option (Fin L.length) → ℝ
    | none => 1 - (L.length : ℝ) / (d : ℝ)
    | some _ => (d : ℝ)⁻¹
  let z : Option (Fin L.length) → Fin (k + 1) → ℝ
    | none => 0
    | some i => L[i]
  have hw_nn : ∀ o, 0 ≤ w o := by
    rintro (_ | i)
    · have hle : (L.length : ℝ) ≤ (d : ℝ) := by exact_mod_cast hL_len
      have hdiv : (L.length : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hle
      linarith
    · positivity
  have hw_sum : ∑ o : Option (Fin L.length), w o = 1 := by
    rw [Fintype.sum_option]
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_eq_mul_inv]; ring
  have hcomb_mem : (d : ℝ)⁻¹ • (B_R *ᵥ h) ∈ S := by
    have hz_mem (o : Option (Fin L.length)) (_ : o ∈ Finset.univ) : z o ∈ S := by
      cases o with
      | none =>
        exact subset_convexHull ℝ _ (Set.mem_insert (0 : Fin (k + 1) → ℝ) A.normalizedRayGensReal)
      | some i =>
        exact (Optimization.coneSatisfiesSHC_iff.mp hA) L[i] (hL_mem L[i] (List.getElem_mem _))
    have hcm :=
      (convex_convexHull ℝ (insert (0 : Fin (k + 1) → ℝ) A.normalizedRayGensReal)).sum_mem
        (fun o _ ↦ hw_nn o) hw_sum hz_mem
    have hcm_eq : ∑ o : Option (Fin L.length), w o • z o = (d : ℝ)⁻¹ • (B_R *ᵥ h) := by
      rw [Fintype.sum_option]
      simp only [w, z, smul_zero, zero_add, ← Finset.smul_sum]
      congr 1
      exact (by simp : ∑ i : Fin L.length, L[i] = L.sum).trans hL_sum
    exact hcm_eq ▸ hcm
  have hTh : T ((d : ℝ)⁻¹ • (B_R *ᵥ h)) = h := by
    dsimp only [T]
    rw [LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul,
      Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul B_R (Ne.isUnit hB_R), Matrix.one_mulVec]
  rw [← hTh]
  exact (convexHull_mono hT_img)
    ((LinearMap.image_convexHull T (insert 0 A.normalizedRayGensReal)) ▸
      Set.mem_image_of_mem T hcomb_mem)

/-- Factor any full-column-rank integer matrix `A` as `A = A' * B` with `A'.colMinorGcd = 1`
and `B.det ≠ 0`. -/
lemma exists_colMinorGcd_eq_one_factorization {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) :
    ∃ (A' : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin n) ℤ),
      A'.colMinorGcd = 1 ∧ B.det ≠ 0 ∧
        (A'.map (Int.cast : ℤ → ℝ)).rank = n ∧ A = A' * B := by
  have hgcd_pos : 0 < A.colMinorGcd := Matrix.colMinorGcd_pos_of_rank_eq hr
  have hminor_pos : 0 < Aᵀ.minorGcd := by
    have hne : Aᵀ.minorGcd ≠ 0 := fun h ↦ by
      have h0 : ∀ e : Fin n ↪ Fin m, ((A.colMinorGcd + 1 : ℕ) : ℤ) ∣ (A.submatrix e id).det :=
        fun e ↦ by
          rw [← Matrix.det_transpose]
          exact ((Matrix.minorGcd_eq_zero_iff).mp h e) ▸ dvd_zero _
      exact absurd (Nat.le_of_dvd hgcd_pos (Matrix.dvd_colMinorGcd_iff.mpr h0))
        (Nat.not_succ_le_self _)
    exact lt_of_le_of_ne (Matrix.minorGcd_nonneg Aᵀ) hne.symm
  obtain ⟨B₀, A'₀, hA'₀_gcd, hfacT, -⟩ :=
    Matrix.exists_same_shape_minorGcd_eq_one_of_linearIndependent_row
      (Matrix.minorGcd_pos_iff.mp hminor_pos)
  have hfac : A = A'₀ᵀ * B₀ᵀ := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hfacT
  have hA'_gcd : A'₀ᵀ.colMinorGcd = 1 := by
    have hdvd : ((A'₀ᵀ.colMinorGcd : ℤ) ∣ A'₀.minorGcd) := by
      rw [Matrix.dvd_minorGcd_iff]; intro e
      have hsub := A'₀ᵀ.colMinorGcd_dvd_det_submatrix e
      rwa [← Matrix.det_transpose] at hsub
    rw [hA'₀_gcd] at hdvd
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd)
  refine ⟨A'₀ᵀ, B₀ᵀ, hA'_gcd, ?_, ?_, hfac⟩
  · have hmul := Matrix.colMinorGcd_mul_right A'₀ᵀ B₀ᵀ
    rw [← hfac, hA'_gcd, mul_one] at hmul
    exact Int.natAbs_pos.mp (hmul ▸ hgcd_pos)
  · refine le_antisymm (by simpa using Matrix.rank_le_width (A'₀ᵀ.map (Int.cast : ℤ → ℝ))) ?_
    calc n = (A.map (Int.cast : ℤ → ℝ)).rank := hr.symm
      _ = (A'₀ᵀ.map (Int.cast : ℤ → ℝ) * B₀ᵀ.map (Int.cast : ℤ → ℝ)).rank := by
            rw [hfac, map_intCast_mul]
      _ ≤ (A'₀ᵀ.map (Int.cast : ℤ → ℝ)).rank := Matrix.rank_mul_le_left _ _

/-- **Proposition 1.5, Part 2**:
the Strong Hilbert Basis Conjecture reduces to matrices with `A.colMinorGcd = 1`. -/
theorem strongHilbertBasisConjecture_iff_colMinorGcd_eq_one :
    Optimization.StrongHilbertBasisConjecture ↔
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
        m ≥ n → (A.map (Int.cast : ℤ → ℝ)).rank = n → A.colMinorGcd = 1 →
          Optimization.ConeSatisfiesSHC A := by
  rw [Optimization.strongHilbertBasisConjecture_iff]
  refine ⟨fun h m n A hm hr _ ↦ h m n A hm hr, fun h m n A hm hr ↦ ?_⟩
  obtain ⟨A', B, hgcd, hB, hrA', rfl⟩ := exists_colMinorGcd_eq_one_factorization hr
  exact coneSatisfiesSHC_mul_right hB hrA' (h m n A' hm hrA' hgcd)

end TransformationProp

/-! ### Corollary 1.6: Simplicial cones and spindle dimension bound -/

section Simplicial

/-- **Corollary 1.6, Part 1**:
every simplicial cone (`A : Matrix (Fin n) (Fin n) ℤ` with `A.det ≠ 0`) satisfies `SHC`. -/
theorem coneSatisfiesSHC_simplicial {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hdet : A.det ≠ 0) :
    Optimization.ConeSatisfiesSHC A := by
  have hr1 : ((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)).rank = n := by
    have hI : (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [hI, Matrix.rank_one, Fintype.card_fin]
  simpa using coneSatisfiesSHC_mul_right hdet hr1 (Optimization.coneSatisfiesSHC_one n)

private lemma mem_coneHilbertBasis_one_iff {n : ℕ} {y : Fin n → ℝ} :
    y ∈ Optimization.coneHilbertBasis
        ((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)).nonnegCone
        (Optimization.intLatticeReal (Fin n)) ↔
      ∃ i : Fin n, y = Pi.single i (1 : ℝ) := by
  have hI : (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [Optimization.mem_coneHilbertBasis_iff, Optimization.isHilbertBasisElem_iff]
  refine ⟨fun ⟨hy0, hyC, hyΛ, hy_irr⟩ ↦ ?_, fun ⟨i, hy_eq⟩ ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := Optimization.mem_intLatticeReal_iff.mp hyΛ
    have hz_nn (j : Fin n) : 0 ≤ z j := by
      rw [Matrix.mem_nonnegCone_iff, hI, Matrix.one_mulVec] at hyC
      exact Int.cast_nonneg_iff.mp (hyC j)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, z i₀ ≠ 0 := by
      by_contra! hall; exact hy0 (by ext j; simp [Pi.intCastAddMonoidHom_apply, hall j])
    let e₀ : Fin n → ℤ := Pi.single i₀ 1; let zr : Fin n → ℤ := z - e₀
    have hC_nn (w : Fin n → ℤ) (hw : ∀ j, 0 ≤ w j) :
        Pi.intCastAddMonoidHom (Fin n) w ∈
          ((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)).nonnegCone := by
      rw [Matrix.mem_nonnegCone_iff, hI, Matrix.one_mulVec]; exact fun j ↦ Int.cast_nonneg (hw j)
    have he₀_C := hC_nn e₀ fun j ↦ by by_cases hj : j = i₀ <;> simp [e₀, hj]
    have hzr_C := hC_nn zr fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp only [zr, e₀, Pi.sub_apply, Pi.single_eq_same]; have := hz_nn j; omega
      · simp [zr, e₀, hj, hz_nn j]
    have he₀_ne : Pi.intCastAddMonoidHom (Fin n) e₀ ≠ 0 := fun h0 ↦ by
      have := congrFun h0 i₀; simp [e₀, Pi.intCastAddMonoidHom_apply] at this
    obtain rfl : z = e₀ := sub_eq_zero.mp <| funext fun j ↦ Int.cast_eq_zero.mp <|
      congrFun ((hy_irr _ _ he₀_C (Optimization.mem_intLatticeReal_iff.mpr ⟨e₀, rfl⟩)
        hzr_C (Optimization.mem_intLatticeReal_iff.mpr ⟨zr, rfl⟩)
        (by rw [← map_add, add_sub_cancel])).resolve_left he₀_ne) j
    exact ⟨i₀, funext fun j ↦ by
      by_cases hj : j = i₀ <;> simp [e₀, hj, Pi.intCastAddMonoidHom_apply]⟩
  · subst hy_eq
    refine ⟨fun h0 ↦ by have := congrFun h0 i; simp at this, ?_, ?_, ?_⟩
    · rw [Matrix.mem_nonnegCone_iff, hI, Matrix.one_mulVec]
      intro j; by_cases hj : j = i <;> simp [hj]
    · exact Optimization.mem_intLatticeReal_iff.mpr
        ⟨Pi.single i 1, funext fun j ↦ by by_cases hj : j = i <;> simp [hj]⟩
    · intro z₁ z₂ hz₁C hz₁Λ hz₂C hz₂Λ hsum
      obtain ⟨w₁, rfl⟩ := Optimization.mem_intLatticeReal_iff.mp hz₁Λ
      obtain ⟨w₂, rfl⟩ := Optimization.mem_intLatticeReal_iff.mp hz₂Λ
      rw [Matrix.mem_nonnegCone_iff, hI, Matrix.one_mulVec] at hz₁C hz₂C
      have hw₁ (j) : 0 ≤ w₁ j := Int.cast_nonneg_iff.mp (hz₁C j)
      have hw₂ (j) : 0 ≤ w₂ j := Int.cast_nonneg_iff.mp (hz₂C j)
      have hi : w₁ i + w₂ i = 1 := Int.cast_injective (α := ℝ) <| by
        simpa [Pi.intCastAddMonoidHom_apply] using (congrFun hsum i).symm
      have hne (j) (hj : j ≠ i) : w₁ j = 0 ∧ w₂ j = 0 := by
        have hsumj : w₁ j + w₂ j = 0 := Int.cast_injective (α := ℝ) <| by
          simpa [Pi.intCastAddMonoidHom_apply, hj] using (congrFun hsum j).symm
        have := hw₁ j; have := hw₂ j; omega
      have h1i := hw₁ i; have h2i := hw₂ i
      rcases (by omega : w₁ i = 0 ∨ w₂ i = 0) with h0 | h0
      · left; ext j; by_cases hj : j = i
        · simp [Pi.intCastAddMonoidHom_apply, hj, h0]
        · simp [Pi.intCastAddMonoidHom_apply, (hne j hj).1]
      · right; ext j; by_cases hj : j = i
        · simp [Pi.intCastAddMonoidHom_apply, hj, h0]
        · simp [Pi.intCastAddMonoidHom_apply, (hne j hj).2]

/-- **Corollary 1.6, Part 2a**:
for every Hilbert basis element `h` of a simplicial cone `C(A)` with respect to `ℤ^n`, the number
of strictly positive coordinates of `A *ᵥ h` is at most `|det A|`. -/
theorem card_pos_mulVec_le_natAbs_det_of_simplicial {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hdet : A.det ≠ 0) {h : Fin n → ℝ}
    (hh : h ∈ Optimization.coneHilbertBasis
      (A.map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal (Fin n))) :
    (Finset.univ.filter fun i : Fin n ↦
      0 < ((A.map (Int.cast : ℤ → ℝ)) *ᵥ h) i).card ≤ A.det.natAbs := by
  have hr1 : ((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)).rank = n := by
    have hI : (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [hI, Matrix.rank_one, Fintype.card_fin]
  obtain ⟨L, hL_mem, hL_sum, hL_len⟩ :=
    exists_list_hilbertBasis_mul_of_mem_coneHilbertBasis hdet hr1
      (show h ∈ Optimization.coneHilbertBasis
        (((1 : Matrix (Fin n) (Fin n) ℤ) * A).map (Int.cast : ℤ → ℝ)).nonnegCone
        (Optimization.intLatticeReal (Fin n)) by simpa using hh)
  let S := Finset.univ.filter fun i : Fin n ↦ 0 < ((A.map (Int.cast : ℤ → ℝ)) *ᵥ h) i
  have hsub : S.image (fun i : Fin n ↦ Pi.single i (1 : ℝ)) ⊆ L.toFinset := by
    intro y hy; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    have hi_pos : 0 < (L.sum) i := by rw [hL_sum]; exact (Finset.mem_filter.mp hi).2
    have hex : ∃ z ∈ L, (0 : ℝ) < z i := by
      by_contra! hall
      have hle : L.sum i ≤ 0 := by
        clear hi hi_pos hL_sum hL_len hL_mem
        induction L with
        | nil => simp
        | cons x xs ih =>
          have hx := hall x (by simp); have hxs := ih fun z hz ↦ hall z (by simp [hz])
          simp only [List.sum_cons, Pi.add_apply]; linarith
      linarith
    obtain ⟨z, hzL, hzi⟩ := hex
    obtain ⟨j, rfl⟩ := mem_coneHilbertBasis_one_iff.mp (hL_mem z hzL)
    have hij : j = i := by by_contra hne; simp [Pi.single_eq_of_ne (Ne.symm hne)] at hzi
    subst hij; exact List.mem_toFinset.mpr hzL
  have hinj : Set.InjOn (fun i : Fin n ↦ Pi.single i (1 : ℝ)) (S : Set (Fin n)) := by
    intro i₁ _ i₂ _ heq; have h1 := congrFun heq i₁
    by_contra hne; simp [Pi.single_eq_of_ne hne] at h1
  calc S.card = (S.image (fun i : Fin n ↦ Pi.single i (1 : ℝ))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ L.toFinset.card := Finset.card_le_card hsub
    _ ≤ L.length := List.toFinset_card_le L
    _ ≤ A.det.natAbs := hL_len

/-- For any invertible square integer matrix `A` and `h ∈ C(A)`, the linear span of the spindle
`spindle A h` has dimension equal to the number of strictly positive coordinates of `A *ᵥ h`. -/
theorem finrank_span_spindle_eq_card_pos_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hdet : A.det ≠ 0) {h : Fin n → ℝ}
    (hh : h ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone) :
    Module.finrank ℝ (Submodule.span ℝ (spindle A h)) =
      (Finset.univ.filter fun i : Fin n ↦ 0 < ((A.map (Int.cast : ℤ → ℝ)) *ᵥ h) i).card := by
  let A_R := A.map (Int.cast : ℤ → ℝ)
  have hA_R : A_R.det ≠ 0 := map_intCast_det_ne_zero hdet
  have hinj : Function.Injective A_R.mulVecLin := Matrix.mulVec_injective_of_det_ne_zero hA_R
  let S := Finset.univ.filter fun i : Fin n ↦ 0 < (A_R *ᵥ h) i
  let E : Set (Fin n → ℝ) := (fun i : Fin n ↦ Pi.single i (1 : ℝ)) '' (S : Set (Fin n))
  have hmap_eq : (Submodule.span ℝ (spindle A h)).map A_R.mulVecLin = Submodule.span ℝ E := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      intro x hx; rw [mem_spindle_iff] at hx
      rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply]
      have hcoord (i : Fin n) (hi : i ∉ S) : (A_R *ᵥ x) i = 0 := by
        have hAh_nn := (Matrix.mem_nonnegCone_iff.mp hh) i
        have hAh_le : ¬ 0 < (A_R *ᵥ h) i :=
          fun hp ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
        exact le_antisymm ((le_antisymm (not_lt.mp hAh_le) hAh_nn) ▸ hx.2 i) (hx.1 i)
      have hsum : A_R *ᵥ x = ∑ i ∈ S, (A_R *ᵥ x) i • Pi.single i (1 : ℝ) := by
        ext j; rw [Finset.sum_apply]
        by_cases hj : j ∈ S
        · rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
          · intro hnot; exact (hnot hj).elim
        · rw [hcoord j hj, Finset.sum_eq_zero]
          intro i hi; simp [Pi.single_eq_of_ne (fun (heq : j = i) ↦ hj (heq.symm ▸ hi))]
      rw [hsum]
      exact Submodule.sum_mem _ fun i hi ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hi_pos : 0 < (A_R *ᵥ h) i := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      let a : ℝ := (A_R *ᵥ h) i
      let x : Fin n → ℝ := A_R⁻¹ *ᵥ (a • Pi.single i (1 : ℝ))
      have hAx : A_R *ᵥ x = a • Pi.single i (1 : ℝ) := by
        dsimp only [x]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A_R (Ne.isUnit hA_R),
          Matrix.one_mulVec]
      have hx_sp : x ∈ spindle A h := by
        rw [mem_spindle_iff, hAx]
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> by_cases hj : j = i
        · subst hj; simp [a, hi_pos.le]
        · simp [hj]
        · subst hj; simp [a, A_R]
        · simpa [hj] using (Matrix.mem_nonnegCone_iff.mp hh) j
      have hmem : a • Pi.single i (1 : ℝ) ∈
          (Submodule.span ℝ (spindle A h)).map A_R.mulVecLin :=
        ⟨x, Submodule.subset_span hx_sp, by simp [hAx]⟩
      have hsm := ((Submodule.span ℝ (spindle A h)).map A_R.mulVecLin).smul_mem a⁻¹ hmem
      rwa [inv_smul_smul₀ hi_pos.ne'] at hsm
  have hfin_map : Module.finrank ℝ (Submodule.span ℝ (spindle A h)) =
      Module.finrank ℝ ((Submodule.span ℝ (spindle A h)).map A_R.mulVecLin) :=
    (Submodule.equivMapOfInjective A_R.mulVecLin hinj _).finrank_eq
  rw [hfin_map, hmap_eq]
  have hli : LinearIndependent ℝ (fun i : S ↦ (Pi.single i.1 (1 : ℝ) : Fin n → ℝ)) := by
    have hcomp := (Pi.basisFun ℝ (Fin n)).linearIndependent.comp
      (fun i : S ↦ i.1) Subtype.coe_injective
    convert hcomp using 2 with i; simp [Pi.basisFun_apply]
  have hE_eq : E = Set.range (fun i : S ↦ (Pi.single i.1 (1 : ℝ) : Fin n → ℝ)) := by
    ext y; simp [E]
  rw [hE_eq, finrank_span_eq_card hli, Fintype.card_coe]

/-- **Corollary 1.6, Part 2b**:
for every Hilbert basis element `h` of a simplicial cone `C(A)` with respect to `ℤ^n`, the
dimension of the face containing `h` in its relative interior (`dim (span (spindle A h))`) is at
most `|det A|`. -/
theorem finrank_span_spindle_le_natAbs_det_of_simplicial {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hdet : A.det ≠ 0) {h : Fin n → ℝ}
    (hh : h ∈ Optimization.coneHilbertBasis
      (A.map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal (Fin n))) :
    Module.finrank ℝ (Submodule.span ℝ (spindle A h)) ≤ A.det.natAbs :=
  (finrank_span_spindle_eq_card_pos_mulVec hdet
    (Optimization.isHilbertBasisElem_iff.mp
      (Optimization.mem_coneHilbertBasis_iff.mp hh)).2.1).trans_le
    (card_pos_mulVec_le_natAbs_det_of_simplicial hdet hh)

end Simplicial

end Papers.arxiv_2110_02893
