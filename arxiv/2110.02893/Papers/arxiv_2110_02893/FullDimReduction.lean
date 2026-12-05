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
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2110_02893.Defs
public import Papers.arxiv_2110_02893.SpindleAndAdjugate
public import Papers.arxiv_2110_02893.UnimodularRayInvariance

import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.MaximalMinor
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Reduction of the Strong Hilbert Basis Conjecture to the Full-Dimensional Case

Formalization of the face-projection reduction and Proposition 3.1 from
Section 3.1 of Henk–Kuhlmann–Weismantel (`arXiv:2110.02893`, *SIAM J. Discrete Math.* 2022)
under standard Lean axioms.

## Main declarations

- `liftVec`, `projVec`, `liftVecLinearMap`, `mulVec_liftVec`: zero-padded coordinate embedding
  `Fin k → Fin n` and projection `Fin n → Fin k` for `r + k = n`.
- `exists_fullDim_face_projection`: Smith-normal-form face reduction taking a boundary Hilbert
  basis element `h` of a full-column-rank cone `C(A)` to an interior Hilbert basis element `hTail`
  of a full-column-rank projected cone `C(A'_tail)`, preserving triviality, scaling minors by
  `|det H|`, lifting primitive ray generators, and scaling `rayScaleFactor` by at least `|det H|`.
- `fullDimStrongHilbertBasisConjecture_imp_strongHilbertBasisConjecture`: Proposition 3.1,
  reducing `StrongHilbertBasisConjecture` to
  `FullDimStrongHilbertBasisConjecture`.
-/

public section

namespace Papers.arxiv_2110_02893

open scoped Matrix

/-! ### Coordinate lifting and projection -/

section LiftAndProj

/-- Zero-padded coordinate lift `(0_r, v) : Fin n → R` of `v : Fin k → R` along `r + k = n`. -/
def liftVec {R : Type*} [Zero R] (r k n : ℕ) (hrk : r + k = n) (v : Fin k → R) : Fin n → R :=
  fun i ↦ if _ : (i : ℕ) < r then 0 else v ⟨i.1 - r, by omega⟩

/-- Definitional unfolding of `liftVec`. -/
lemma liftVec_def {R : Type*} [Zero R] (r k n : ℕ) (hrk : r + k = n) (v : Fin k → R) :
    liftVec r k n hrk v = fun i : Fin n ↦ if _ : (i : ℕ) < r then 0 else v ⟨i.1 - r, by omega⟩ :=
  by rfl

/-- Projection onto the last `k` coordinates of `w : Fin n → R` along `r + k = n`. -/
def projVec {R : Type*} (r k n : ℕ) (hrk : r + k = n) (w : Fin n → R) : Fin k → R :=
  fun j ↦ w ⟨r + j.1, by omega⟩

/-- Definitional unfolding of `projVec`. -/
lemma projVec_def {R : Type*} (r k n : ℕ) (hrk : r + k = n) (w : Fin n → R) :
    projVec r k n hrk w = fun j ↦ w ⟨r + j.1, by omega⟩ := by rfl

/-- Entrywise evaluation of `projVec`. -/
@[simp] lemma projVec_apply {R : Type*} (r k n : ℕ) (hrk : r + k = n) (w : Fin n → R)
    (j : Fin k) : projVec r k n hrk w j = w ⟨r + j.1, by omega⟩ := by rfl

/-- Lower-coordinate vanishing of `liftVec`. -/
@[simp] lemma liftVec_lt {R : Type*} [Zero R] {r k n : ℕ} (hrk : r + k = n) (v : Fin k → R)
    {i : Fin n} (hi : (i : ℕ) < r) : liftVec r k n hrk v i = 0 := by simp [liftVec_def, hi]

/-- Tail-coordinate evaluation of `liftVec`. -/
lemma liftVec_ge {R : Type*} [Zero R] {r k n : ℕ} (hrk : r + k = n) (v : Fin k → R)
    {i : Fin n} (hi : r ≤ (i : ℕ)) : liftVec r k n hrk v i = v ⟨i.1 - r, by omega⟩ := by
  simp [liftVec_def, show ¬ (i : ℕ) < r by omega]

/-- Evaluation of `liftVec` at shifted index `r + j`. -/
@[simp] lemma liftVec_add {R : Type*} [Zero R] {r k n : ℕ} (hrk : r + k = n) (v : Fin k → R)
    (j : Fin k) : liftVec r k n hrk v ⟨r + j.1, by omega⟩ = v j := by
  simp [liftVec_def, show ¬ r + j.1 < r by omega]

/-- Projection cancels lifting: `projVec (liftVec v) = v`. -/
@[simp] lemma projVec_liftVec {R : Type*} [Zero R] {r k n : ℕ} (hrk : r + k = n) (v : Fin k → R) :
    projVec r k n hrk (liftVec r k n hrk v) = v := by ext j; exact liftVec_add hrk v j

/-- Lifting cancels projection on vectors supported on coordinates `≥ r`. -/
lemma liftVec_projVec {R : Type*} [Zero R] {r k n : ℕ} (hrk : r + k = n) {w : Fin n → R}
    (hw : ∀ i : Fin n, (i : ℕ) < r → w i = 0) :
    liftVec r k n hrk (projVec r k n hrk w) = w := by
  ext i; by_cases hi : (i : ℕ) < r
  · rw [liftVec_lt hrk _ hi, hw i hi]
  · rw [liftVec_ge hrk _ (Nat.le_of_not_lt hi), projVec_apply]; congr 1; ext; dsimp; omega

/-- `liftVec` is injective. -/
lemma liftVec_inj {R : Type*} [Zero R] {r k n : ℕ} (hrk : r + k = n) :
    Function.Injective (liftVec (R := R) r k n hrk) := fun v₁ v₂ h ↦ by
  rw [← projVec_liftVec hrk v₁, ← projVec_liftVec hrk v₂, h]

/-- `liftVec` maps `0` to `0`. -/
@[simp] lemma liftVec_zero {R : Type*} [Zero R] {r k n : ℕ} (hrk : r + k = n) :
    liftVec (R := R) r k n hrk 0 = 0 := by
  ext i; by_cases hi : (i : ℕ) < r <;> simp [liftVec_def, hi]

/-- Integer-to-real cast commutes with `liftVec`. -/
lemma liftVec_intCast {r k n : ℕ} (hrk : r + k = n) (v : Fin k → ℤ) :
    (fun i ↦ (liftVec (R := ℤ) r k n hrk v i : ℝ)) = liftVec r k n hrk (fun j ↦ (v j : ℝ)) := by
  ext i; by_cases hi : (i : ℕ) < r <;> simp [liftVec_def, hi]

/-- `liftVec` bundled as an `R`-linear map. -/
def liftVecLinearMap {R : Type*} [Semiring R] (r k n : ℕ) (hrk : r + k = n) :
    (Fin k → R) →ₗ[R] (Fin n → R) where
  toFun := liftVec r k n hrk
  map_add' x y := by ext i; by_cases hi : (i : ℕ) < r <;> simp [liftVec_def, hi]
  map_smul' c x := by ext i; by_cases hi : (i : ℕ) < r <;> simp [liftVec_def, hi]

/-- Definitional unfolding of `liftVecLinearMap`. -/
lemma liftVecLinearMap_def {R : Type*} [Semiring R] (r k n : ℕ) (hrk : r + k = n) :
    ⇑(liftVecLinearMap (R := R) r k n hrk) = liftVec r k n hrk := by rfl

/-- Function application of `liftVecLinearMap`. -/
@[simp] lemma liftVecLinearMap_apply {R : Type*} [Semiring R] (r k n : ℕ) (hrk : r + k = n)
    (v : Fin k → R) : liftVecLinearMap r k n hrk v = liftVec r k n hrk v := by rfl

/-- Multiplying a matrix `A` by `liftVec r k n hrk v` restricts to the last `k` columns of `A`. -/
theorem mulVec_liftVec {R : Type*} [CommSemiring R] {m r k n : ℕ} (hrk : r + k = n)
    (A : Matrix (Fin m) (Fin n) R) (v : Fin k → R) :
    A *ᵥ liftVec r k n hrk v = (A.submatrix id fun j : Fin k ↦ ⟨r + j.1, by omega⟩) *ᵥ v := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [← Equiv.sum_comp (finCongr hrk) (fun x ↦ A i x * liftVec r k n hrk v x), Fin.sum_univ_add,
    Finset.sum_eq_zero (fun t _ ↦ by rw [liftVec_lt hrk v (by simp [t.isLt]), mul_zero]),
    zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (finCongr hrk) (Fin.natAdd r j) = ⟨r + j.1, by omega⟩ by ext; simp,
    liftVec_add hrk v j]

end LiftAndProj

/-! ### Block-determinant scaling and full-dimensional face projection -/

section FaceProjection

private lemma mulVec_intCast_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (v : Fin n → ℤ) (i : Fin m) :
    ((A.map (Int.cast : ℤ → ℝ)) *ᵥ fun j ↦ (v j : ℝ)) i = ((A *ᵥ v) i : ℝ) := by
  simp [Matrix.mulVec, dotProduct]

private lemma units_inv_mul_map {n : ℕ} (V : GL (Fin n) ℤ) :
    ((↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) *
      ((V : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) = 1 := by
  ext i j; simpa [Matrix.mul_apply, Matrix.one_apply] using
    congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun (Units.inv_mul V) i) j)

private lemma units_mul_inv_map {n : ℕ} (V : GL (Fin n) ℤ) :
    ((V : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) *
      ((↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) = 1 := by
  ext i j; simpa [Matrix.mul_apply, Matrix.one_apply] using
    congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun (Units.mul_inv V) i) j)

private def sumDisjEmb {α : Type*} {a b c : ℕ} (habc : a + b = c)
    (e₁ : Fin a ↪ α) (e₂ : Fin b ↪ α) (hdisj : ∀ i j, e₁ i ≠ e₂ j) : Fin c ↪ α :=
  ((finSumFinEquiv (m := a) (n := b)).trans (finCongr habc)).symm.toEmbedding.trans
    ⟨Sum.elim e₁ e₂, fun x₁ x₂ h ↦ by
      rcases x₁ with i₁ | j₁ <;> rcases x₂ with i₂ | j₂
      · exact congrArg Sum.inl (e₁.injective h)
      · exact (hdisj i₁ j₂ h).elim
      · exact (hdisj i₂ j₁ h.symm).elim
      · exact congrArg Sum.inr (e₂.injective h)⟩

private lemma sumDisjEmb_inl {α : Type*} {a b c : ℕ} (habc : a + b = c)
    (e₁ : Fin a ↪ α) (e₂ : Fin b ↪ α) (hdisj : ∀ i j, e₁ i ≠ e₂ j) (i : Fin a) :
    sumDisjEmb habc e₁ e₂ hdisj ((finSumFinEquiv.trans (finCongr habc)) (Sum.inl i)) = e₁ i := by
  simp [sumDisjEmb]; rfl

private lemma sumDisjEmb_inr {α : Type*} {a b c : ℕ} (habc : a + b = c)
    (e₁ : Fin a ↪ α) (e₂ : Fin b ↪ α) (hdisj : ∀ i j, e₁ i ≠ e₂ j) (j : Fin b) :
    sumDisjEmb habc e₁ e₂ hdisj ((finSumFinEquiv.trans (finCongr habc)) (Sum.inr j)) = e₂ j := by
  simp [sumDisjEmb]; rfl

private lemma block_minorGcd_eq_abs_det_mul {m r k k₁ n n₁ : ℕ} (hrk : r + k = n) (hk_pos : 1 ≤ k)
    (hk₁ : k₁ = k - 1) (hn₁ : r + k₁ = n₁) (A' : Matrix (Fin m) (Fin n) ℤ)
    (e₁ : Fin r ↪ Fin m) (e₂ : Fin k₁ ↪ Fin m) (hdisj : ∀ a b, e₁ a ≠ e₂ b)
    (hzero : ∀ a : Fin r, ∀ j : Fin k, A' (e₁ a) ⟨r + j.1, by omega⟩ = 0) :
    let e := sumDisjEmb hn₁ e₁ e₂ hdisj
    let H : Matrix (Fin r) (Fin r) ℤ := A'.submatrix e₁ fun j ↦ ⟨j.1, by omega⟩
    let C₂ : Matrix (Fin k₁) (Fin k) ℤ :=
      (A'.submatrix id fun j : Fin k ↦ ⟨r + j.1, by omega⟩).submatrix e₂ id
    (A'.submatrix e id).minorGcd = |H.det| * C₂.minorGcd := by
  intro e H C₂
  let σ_row : Fin r ⊕ Fin k₁ ≃ Fin n₁ := (finSumFinEquiv (m := r) (n := k₁)).trans (finCongr hn₁)
  let M : Matrix (Fin n₁) (Fin n) ℤ := A'.submatrix e id
  have he_inl (a : Fin r) : e (σ_row (Sum.inl a)) = e₁ a := sumDisjEmb_inl hn₁ e₁ e₂ hdisj a
  have he_inr (b : Fin k₁) : e (σ_row (Sum.inr b)) = e₂ b := sumDisjEmb_inr hn₁ e₁ e₂ hdisj b
  have hzero_ge (a : Fin r) (col : Fin n) (hcol : r ≤ (col : ℕ)) : A' (e₁ a) col = 0 := by
    rw [show col = ⟨r + (col.1 - r), by omega⟩ by ext; dsimp; omega]
    exact hzero a ⟨col.1 - r, by omega⟩
  have hdvd₁ : |H.det| * C₂.minorGcd ∣ M.minorGcd := by
    rw [Matrix.dvd_minorGcd_iff]; intro c
    let S_col : Finset (Fin n₁) := Finset.univ.filter fun j ↦ (c j : ℕ) < r
    let f_L : S_col → Fin r := fun j ↦ ⟨(c j.1 : ℕ), (Finset.mem_filter.mp j.2).2⟩
    have hf_L_inj : Function.Injective f_L := fun j₁ j₂ h ↦
      Subtype.ext (c.injective (Fin.ext (by simpa [f_L, Fin.ext_iff] using h)))
    have hcard_le : S_col.card ≤ r := by simpa using Fintype.card_le_of_injective f_L hf_L_inj
    by_cases hcard_lt : S_col.card < r
    · let N : Matrix (Fin n₁) (Fin n₁) ℚ := (M.submatrix id c).map (Int.cast : ℤ → ℚ)
      let T : (Fin r → ℚ) →ₗ[ℚ] (S_col → ℚ) :=
        { toFun := fun w j ↦ ∑ a : Fin r, w a * N (σ_row (Sum.inl a)) j.1
          map_add' := fun w₁ w₂ ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun s w ↦ by ext j; simp [mul_assoc, Finset.mul_sum] }
      have hker_ne : LinearMap.ker T ≠ ⊥ := fun hbot ↦ by
        have hrk := LinearMap.finrank_range_add_finrank_ker T
        have hrg : Module.finrank ℚ (LinearMap.range T) ≤ S_col.card := by
          simpa using Submodule.finrank_le (LinearMap.range T)
        rw [hbot, finrank_bot, Module.finrank_fin_fun] at hrk; omega
      obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      let w' : Fin n₁ → ℚ := fun i ↦ Sum.elim w 0 (σ_row.symm i)
      have hw'_ne : w' ≠ 0 := fun h0 ↦ hw_ne <| funext fun a ↦ by
        simpa [w'] using congrFun h0 (σ_row (Sum.inl a))
      have hvecMul : w' ᵥ* N = 0 := by
        ext j; change (∑ i : Fin n₁, w' i * N i j) = 0; rw [← Equiv.sum_comp σ_row]
        simp only [w', Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        by_cases hj : j ∈ S_col
        · exact congrFun (LinearMap.mem_ker.mp hw_ker) ⟨j, hj⟩
        · refine Finset.sum_eq_zero fun a _ ↦ ?_
          have hN0 : N (σ_row (Sum.inl a)) j = 0 := by
            simp only [N, Matrix.map_apply, Matrix.submatrix_apply, id_eq, M, he_inl]
            exact Int.cast_eq_zero.mpr (hzero_ge a (c j) (by simpa [S_col] using hj))
          rw [hN0, mul_zero]
      have hN_det : N.det = 0 := Matrix.det_eq_zero_of_not_linearIndependent_rows fun hli ↦
        hw'_ne (funext (Fintype.linearIndependent_iff.mp hli w' (funext fun j ↦ by
          simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
            congrFun hvecMul j)))
      have hdet0 : (M.submatrix id c).det = 0 := by simpa [N, ← Int.cast_det] using hN_det
      rw [hdet0]; exact dvd_zero _
    · have hcard_eq : S_col.card = r := by omega
      let e_L : S_col ≃ Fin r := Equiv.ofBijective f_L
        ((Fintype.bijective_iff_injective_and_card f_L).mpr ⟨hf_L_inj, by simp [hcard_eq]⟩)
      let e_R : {j : Fin n₁ // j ∉ S_col} ≃ Fin k₁ := Fintype.equivFinOfCardEq (by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcard_eq]; omega)
      let f_col : Fin r ⊕ Fin k₁ → Fin n₁ :=
        Sum.elim (fun a ↦ (e_L.symm a).1) (fun b ↦ (e_R.symm b).1)
      have hf_col_inj : Function.Injective f_col := fun x₁ x₂ h ↦ by
        rcases x₁ with a₁ | b₁ <;> rcases x₂ with a₂ | b₂
        · exact congrArg Sum.inl (e_L.symm.injective (Subtype.ext h))
        · change (e_L.symm a₁).1 = (e_R.symm b₂).1 at h
          exact ((e_R.symm b₂).2 (h ▸ (e_L.symm a₁).2)).elim
        · change (e_R.symm b₁).1 = (e_L.symm a₂).1 at h
          exact ((e_R.symm b₁).2 (h.symm ▸ (e_L.symm a₂).2)).elim
        · exact congrArg Sum.inr (e_R.symm.injective (Subtype.ext h))
      let e_col : Fin r ⊕ Fin k₁ ≃ Fin n₁ := Equiv.ofBijective f_col
        ((Fintype.bijective_iff_injective_and_card f_col).mpr ⟨hf_col_inj, by simp; omega⟩)
      have heR (b : Fin k₁) : r ≤ (c (e_R.symm b).1 : ℕ) := by simpa [S_col] using (e_R.symm b).2
      let c₂ : Fin k₁ ↪ Fin k :=
        ⟨fun b ↦ ⟨(c (e_R.symm b).1 : ℕ) - r, by have := heR b; omega⟩,
          fun b₁ b₂ h ↦ e_R.symm.injective (Subtype.ext (c.injective (Fin.ext (by
            have h₁ := heR b₁; have h₂ := heR b₂
            have hv := congrArg Fin.val h; dsimp at hv; omega))))⟩
      let B₂ : Matrix (Fin k₁) (Fin r) ℤ := Matrix.of fun a b ↦ A' (e₂ a) ⟨b.1, by omega⟩
      have he_col_inl (b : Fin r) : c (e_col (Sum.inl b)) = ⟨b.1, by omega⟩ := by
        have hb : (e_L (e_L.symm b)).1 = b.1 := congrArg Fin.val (e_L.apply_symm_apply b)
        exact Fin.ext (hb.symm ▸ rfl)
      have he_col_inr (b : Fin k₁) : e_col (Sum.inr b) = (e_R.symm b).1 := rfl
      have hblk : (M.submatrix id c).submatrix σ_row e_col =
          Matrix.fromBlocks H 0 B₂ (C₂.submatrix id c₂) := by
        ext x y; rcases x with a | a <;> rcases y with b | b <;>
          simp only [Matrix.submatrix_apply, id_eq, M, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
            Matrix.zero_apply]
        · rw [he_inl, he_col_inl]; rfl
        · rw [he_inl, he_col_inr]; exact hzero_ge a _ (heR b)
        · rw [he_inr, he_col_inl]; rfl
        · rw [he_inr, he_col_inr]; dsimp only [C₂, Matrix.submatrix_apply, id_eq]; congr 1
          exact Fin.ext (by
            have := heR b; have hc₂ : (c₂ b : ℕ) = (c (e_R.symm b).1 : ℕ) - r := rfl
            dsimp only; omega)
      have habs_det : |(M.submatrix id c).det| = |H.det * (C₂.submatrix id c₂).det| := by
        rw [← Matrix.abs_det_submatrix_equiv_equiv σ_row e_col _, hblk,
          Matrix.det_fromBlocks_zero₁₂]
      rw [← dvd_abs, habs_det, abs_mul]
      refine mul_dvd_mul_left |H.det| ?_; rw [dvd_abs]; exact Matrix.minorGcd_dvd C₂ c₂
  have hdvd₂ : M.minorGcd ∣ |H.det| * C₂.minorGcd := by
    have hgcd_eq : |H.det| * C₂.minorGcd =
        Finset.univ.gcd fun c₂ : Fin k₁ ↪ Fin k ↦ H.det * (C₂.submatrix id c₂).det := by
      rw [Matrix.minorGcd_def, Finset.gcd_mul_left, Int.abs_eq_normalize]
    rw [hgcd_eq, Finset.dvd_gcd_iff]; intro c₂ _
    let cL : Fin r ↪ Fin n := ⟨fun a ↦ ⟨a.1, by omega⟩, fun _ _ h ↦
      Fin.ext (by simpa using congrArg Fin.val h)⟩
    let cR : Fin k₁ ↪ Fin n := ⟨fun b ↦ ⟨r + (c₂ b).1, by omega⟩, fun _ _ h ↦
      c₂.injective (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))⟩
    have hcdj : ∀ a b, cL a ≠ cR b := fun a b h ↦ by
      have hv : (a : ℕ) = r + (c₂ b : ℕ) := congrArg Fin.val h; have ha := a.isLt; omega
    let c := sumDisjEmb hn₁ cL cR hcdj
    have hc_inl (a : Fin r) : c (σ_row (Sum.inl a)) = cL a := sumDisjEmb_inl hn₁ cL cR hcdj a
    have hc_inr (b : Fin k₁) : c (σ_row (Sum.inr b)) = cR b := sumDisjEmb_inr hn₁ cL cR hcdj b
    let B₂' : Matrix (Fin k₁) (Fin r) ℤ := Matrix.of fun a b ↦ A' (e₂ a) ⟨b.1, by omega⟩
    have hblk' : (M.submatrix id c).submatrix σ_row σ_row =
        Matrix.fromBlocks H 0 B₂' (C₂.submatrix id c₂) := by
      ext x y; rcases x with a | a <;> rcases y with b | b <;>
        simp only [Matrix.submatrix_apply, id_eq, M, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply]
      · rw [he_inl, hc_inl]; rfl
      · rw [he_inl, hc_inr]; exact hzero a (c₂ b)
      · rw [he_inr, hc_inl]; rfl
      · rw [he_inr, hc_inr]; rfl
    have hdet' : (M.submatrix id c).det = H.det * (C₂.submatrix id c₂).det := by
      rw [← Matrix.det_submatrix_equiv_self σ_row _, hblk', Matrix.det_fromBlocks_zero₁₂]
    exact hdet' ▸ Matrix.minorGcd_dvd M c
  exact Int.dvd_antisymm (Matrix.minorGcd_nonneg M)
    (mul_nonneg (abs_nonneg H.det) (Matrix.minorGcd_nonneg C₂)) hdvd₂ hdvd₁

private lemma exists_active_topLeft_det_ne_zero {m p r k n : ℕ} (hrp : r ≤ p) (hrk : r + k = n)
    {I_all : Finset (Fin m)} (eqvI : Fin p ≃ I_all) (U : GL (Fin p) ℤ) (d : Fin r → ℤ)
    (hd_pos : ∀ i : Fin r, 0 < d i) {A' : Matrix (Fin m) (Fin n) ℤ}
    (hAI'_eq : A'.submatrix (fun t ↦ (eqvI t).1) id =
      (↑U⁻¹ : Matrix (Fin p) (Fin p) ℤ) * Matrix.rectDiagonal p n d) :
    ∃ e₁ : Fin r ↪ Fin m, (∀ a : Fin r, e₁ a ∈ I_all) ∧
      (A'.submatrix e₁ fun j ↦ ⟨j.1, by omega⟩).det ≠ 0 := by
  let A'_I := A'.submatrix (fun t ↦ (eqvI t).1) id
  let M_I : Matrix (Fin p) (Fin r) ℤ := A'_I.submatrix id fun j : Fin r ↦ ⟨j.1, by omega⟩
  have hUM : (U : Matrix (Fin p) (Fin p) ℤ) * M_I = Matrix.rectDiagonal p r d := by
    ext t j
    have hmul : ((U : Matrix (Fin p) (Fin p) ℤ) * A'_I) t ⟨j.1, by omega⟩ =
        Matrix.rectDiagonal p n d t ⟨j.1, by omega⟩ := by
      dsimp only [A'_I]; rw [hAI'_eq, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    simpa [M_I, Matrix.mul_apply, Matrix.rectDiagonal_def] using hmul
  have hUM_rank :
      r ≤ (((U : Matrix (Fin p) (Fin p) ℤ) * M_I).map (Int.cast : ℤ → ℚ)).rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨Fin.castLEEmb hrp, Function.Embedding.refl (Fin r), ?_⟩
    have hsub : ((U : Matrix (Fin p) (Fin p) ℤ) * M_I).submatrix (Fin.castLE hrp) id =
        Matrix.diagonal d := by
      ext i j; rw [Matrix.submatrix_apply, id_eq, hUM]
      by_cases hij : i = j
      · subst hij; simp [Matrix.rectDiagonal_apply_same]
      · simp [Matrix.rectDiagonal_apply_ne p r d
          (show ((Fin.castLE hrp i : Fin p) : ℕ) ≠ (j : ℕ) by
            simpa using Fin.val_ne_of_ne hij), Matrix.diagonal_apply_ne d hij]
    rw [show (((U : Matrix (Fin p) (Fin p) ℤ) * M_I).map (Int.cast : ℤ → ℚ)).submatrix
        (Fin.castLEEmb hrp) (Function.Embedding.refl (Fin r)) =
        (((U : Matrix (Fin p) (Fin p) ℤ) * M_I).submatrix (Fin.castLE hrp) id).map
          (Int.cast : ℤ → ℚ) from rfl, ← Int.cast_det, hsub, Matrix.det_diagonal]
    exact Int.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd_pos i).ne')
  have hM_rank : r ≤ (M_I.map (Int.cast : ℤ → ℚ)).rank := by
    have hmulQ : ((U : Matrix (Fin p) (Fin p) ℤ) * M_I).map (Int.cast : ℤ → ℚ) =
        (U : Matrix (Fin p) (Fin p) ℤ).map (Int.cast : ℤ → ℚ) *
          M_I.map (Int.cast : ℤ → ℚ) := by ext i j; simp [Matrix.mul_apply]
    exact hUM_rank.trans (hmulQ ▸ Matrix.rank_mul_le_right _ _)
  obtain ⟨f₁, c₁, hf₁_det⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hM_rank
  let πc₁ : Equiv.Perm (Fin r) :=
    Equiv.ofBijective c₁ ⟨c₁.injective, Finite.surjective_of_injective c₁.injective⟩
  have hf₁_id : (M_I.submatrix f₁ id).det ≠ 0 := fun h0 ↦ hf₁_det <| by
    rw [show ((M_I.map (Int.cast : ℤ → ℚ)).submatrix f₁ c₁) =
        ((M_I.submatrix f₁ id).map (Int.cast : ℤ → ℚ)).submatrix id πc₁ from rfl,
      Matrix.det_permute', ← Int.cast_det, h0, Int.cast_zero, mul_zero]
  exact ⟨f₁.trans ⟨fun t ↦ (eqvI t).1, fun _ _ hab ↦ eqvI.injective (Subtype.ext hab)⟩,
    fun a ↦ (eqvI (f₁ a)).2, hf₁_id⟩

private lemma liftVec_isExtremalRayGen {m p r k n : ℕ} (hrp : r ≤ p) (hrn : r ≤ n)
    (hrk : r + k = n) {I_all : Finset (Fin m)} (eqvI : Fin p ≃ I_all) (U : GL (Fin p) ℤ)
    (d : Fin r → ℤ) (hd_pos : ∀ i : Fin r, 0 < d i) {A' : Matrix (Fin m) (Fin n) ℤ}
    (hAI'_eq : A'.submatrix (fun t ↦ (eqvI t).1) id =
      (↑U⁻¹ : Matrix (Fin p) (Fin p) ℤ) * Matrix.rectDiagonal p n d)
    (hA'_zero : ∀ i ∈ I_all, ∀ j : Fin k, A' i ⟨r + j.1, by omega⟩ = 0) {v : Fin k → ℝ}
    (hv : ((A'.submatrix id fun j : Fin k ↦ ⟨r + j.1, by omega⟩).map
      (Int.cast : ℤ → ℝ)).nonnegPointedCone.IsExtremalRayGen v) :
    (A'.map (Int.cast : ℤ → ℝ)).nonnegPointedCone.IsExtremalRayGen (liftVec r k n hrk v) := by
  let A'_I := A'.submatrix (fun t ↦ (eqvI t).1) id
  let A'_tail := A'.submatrix id fun j : Fin k ↦ ⟨r + j.1, by omega⟩
  have hmv_tail (x : Fin k → ℝ) : (A'.map (Int.cast : ℤ → ℝ)) *ᵥ liftVec r k n hrk x =
      (A'_tail.map (Int.cast : ℤ → ℝ)) *ᵥ x := mulVec_liftVec hrk _ x
  rw [PointedCone.isExtremalRayGen_iff] at hv ⊢; obtain ⟨hv_ne, hv_C, hv_face⟩ := hv
  have hA'v_mem : liftVec r k n hrk v ∈ (A'.map (Int.cast : ℤ → ℝ)).nonnegPointedCone := by
    rw [Matrix.mem_nonnegPointedCone_iff, hmv_tail]
    exact Matrix.mem_nonnegPointedCone_iff.mp ((Submodule.span_singleton_le_iff_mem _ _).mp hv_C)
  refine ⟨fun h0 ↦ hv_ne (liftVec_inj hrk (h0.trans (liftVec_zero hrk).symm)),
    (Submodule.span_singleton_le_iff_mem _ _).mpr hA'v_mem, fun {x y a} hx hy ha hxy ↦ ?_⟩
  obtain ⟨t, ht_nn, htv⟩ := PointedCone.mem_hull_singleton.mp hxy
  have hzero_coord (z : Fin n → ℝ)
      (hzI : ∀ i ∈ I_all, ((A'.map (Int.cast : ℤ → ℝ)) *ᵥ z) i = 0) :
      ∀ s : Fin n, (s : ℕ) < r → z s = 0 := fun s hs ↦ by
    have hAIz : (A'_I.map (Int.cast : ℤ → ℝ)) *ᵥ z = 0 := by ext q; exact hzI _ (eqvI q).2
    have hrect_z : ((Matrix.rectDiagonal p n d).map (Int.cast : ℤ → ℝ)) *ᵥ z = 0 := by
      rw [show Matrix.rectDiagonal p n d = (U : Matrix (Fin p) (Fin p) ℤ) * A'_I by
        dsimp only [A'_I]; rw [hAI'_eq, ← Matrix.mul_assoc]; simp]
      have hmul : ((U : Matrix (Fin p) (Fin p) ℤ) * A'_I).map (Int.cast : ℤ → ℝ) =
          (U : Matrix (Fin p) (Fin p) ℤ).map (Int.cast : ℤ → ℝ) *
            A'_I.map (Int.cast : ℤ → ℝ) := by ext i j; simp [Matrix.mul_apply]
      rw [hmul, ← Matrix.mulVec_mulVec, hAIz, Matrix.mulVec_zero]
    have hrow := congrFun hrect_z ⟨s.1, lt_of_lt_of_le hs hrp⟩
    rw [show (Matrix.rectDiagonal p n d).map (Int.cast : ℤ → ℝ) =
        Matrix.rectDiagonal p n (fun i ↦ (d i : ℝ)) by
          ext i j; simp [Matrix.rectDiagonal_def]; split_ifs <;> simp,
      Matrix.rectDiagonal_mulVec_apply] at hrow
    split_ifs at hrow with hcond
    · exact (mul_eq_zero.mp hrow).resolve_left (Int.cast_ne_zero.mpr (hd_pos ⟨s.1, hs⟩).ne')
    · exact False.elim (hcond ⟨hs, lt_of_lt_of_le hs hrn⟩)
  have hzero_xy : (∀ i ∈ I_all, ((A'.map (Int.cast : ℤ → ℝ)) *ᵥ x) i = 0) ∧
      (∀ i ∈ I_all, ((A'.map (Int.cast : ℤ → ℝ)) *ᵥ y) i = 0) := by
    have hmul_eq (i : Fin m) (hi : i ∈ I_all) :
        ((A'.map (Int.cast : ℤ → ℝ)) *ᵥ liftVec r k n hrk v) i = 0 := by
      rw [congrFun (hmv_tail v) i]; simp [A'_tail, Matrix.mulVec, dotProduct, hA'_zero i hi]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;> {
      have hsum_i := congrFun (congrArg ((A'.map (Int.cast : ℤ → ℝ)) *ᵥ ·) htv) i
      rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.smul_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hmul_eq i hi, mul_zero] at hsum_i
      have hx_nn := (Matrix.mem_nonnegPointedCone_iff.mp hx) i
      have hy_nn := (Matrix.mem_nonnegPointedCone_iff.mp hy) i
      simp only [Pi.zero_apply] at hx_nn hy_nn; nlinarith }
  have hx_lift := liftVec_projVec hrk (hzero_coord x hzero_xy.1)
  have hy_lift := liftVec_projVec hrk (hzero_coord y hzero_xy.2)
  have hpxC : projVec r k n hrk x ∈ (A'_tail.map (Int.cast : ℤ → ℝ)).nonnegPointedCone := by
    rw [Matrix.mem_nonnegPointedCone_iff, ← hmv_tail, hx_lift]
    exact Matrix.mem_nonnegPointedCone_iff.mp hx
  have hpyC : projVec r k n hrk y ∈ (A'_tail.map (Int.cast : ℤ → ℝ)).nonnegPointedCone := by
    rw [Matrix.mem_nonnegPointedCone_iff, ← hmv_tail, hy_lift]
    exact Matrix.mem_nonnegPointedCone_iff.mp hy
  have hcomb_p : a • projVec r k n hrk x + projVec r k n hrk y = t • v := funext fun j ↦ by
    simpa [projVec, liftVec_add hrk v j] using (congrFun htv ⟨r + j.1, by omega⟩).symm
  obtain ⟨s, hs_nn, hsv⟩ := PointedCone.mem_hull_singleton.mp
    (hv_face hpxC hpyC ha (PointedCone.mem_hull_singleton.mpr ⟨t, ht_nn, hcomb_p.symm⟩))
  refine PointedCone.mem_hull_singleton.mpr ⟨s, hs_nn, ?_⟩
  rw [← hx_lift, ← hsv, ← liftVecLinearMap_apply r k n hrk (s • v),
    (liftVecLinearMap r k n hrk).map_smul]; rfl

private lemma liftVec_mem_primitiveRayGens {m p r k n : ℕ} (hrp : r ≤ p) (hrn : r ≤ n)
    (hrk : r + k = n) {I_all : Finset (Fin m)} (eqvI : Fin p ≃ I_all) (U : GL (Fin p) ℤ)
    (d : Fin r → ℤ) (hd_pos : ∀ i : Fin r, 0 < d i) {A' : Matrix (Fin m) (Fin n) ℤ}
    (hAI'_eq : A'.submatrix (fun t ↦ (eqvI t).1) id =
      (↑U⁻¹ : Matrix (Fin p) (Fin p) ℤ) * Matrix.rectDiagonal p n d)
    (hA'_zero : ∀ i ∈ I_all, ∀ j : Fin k, A' i ⟨r + j.1, by omega⟩ = 0) {rTail : Fin k → ℤ}
    (hrTail : rTail ∈ (A'.submatrix id fun j : Fin k ↦ ⟨r + j.1, by omega⟩).primitiveRayGens) :
    liftVec r k n hrk rTail ∈ A'.primitiveRayGens := by
  rw [Matrix.mem_primitiveRayGens_iff] at hrTail ⊢
  let r_full : Fin n → ℤ := liftVec r k n hrk rTail
  have hr_prim : Matrix.IsPrimitiveIntVec r_full := by
    rw [Matrix.isPrimitiveIntVec_iff]
    refine Nat.dvd_antisymm ?_ (one_dvd _)
    rw [← Matrix.isPrimitiveIntVec_iff.mp hrTail.1, Matrix.dvd_intVecGcd_iff]
    intro j
    simpa [r_full, liftVec_add hrk rTail j] using Matrix.intVecGcd_dvd r_full ⟨r + j.1, by omega⟩
  refine ⟨hr_prim, ?_⟩
  rw [liftVec_intCast hrk rTail]
  exact liftVec_isExtremalRayGen hrp hrn hrk eqvI U d hd_pos hAI'_eq hA'_zero hrTail.2

/-- **Face projection onto a full-dimensional cone**: given a full-column-rank integer matrix `A`
and a Hilbert basis element `h ∉ interior C(A)`, there exist a unimodular column change `V`, a
decomposition `r + k = n` (`1 ≤ r`, `1 ≤ k`, `k ≤ m`), an active invertible `r × r` block `H`,
and a projected Hilbert basis element `hTail ∈ interior C(A'_tail)` of `A'_tail` (the last `k`
columns of `A * V`) satisfying full-dimensionality, minor scaling by `|det H|`, primitive ray
lifting, `rayScaleFactor` scaling `|det H| * s_tail ≤ s_full`, and preservation of triviality. -/
theorem exists_fullDim_face_projection {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n) {h : Fin n → ℝ}
    (hh : h ∈ Optimization.coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone
      (Optimization.intLatticeReal (Fin n)))
    (hint : h ∉ interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone) :
    ∃ (r k : ℕ) (hrk : r + k = n) (_ : 1 ≤ r) (_ : 1 ≤ k) (_ : k ≤ m)
      (V : GL (Fin n) ℤ) (H : Matrix (Fin r) (Fin r) ℤ) (hTail : Fin k → ℝ),
      let A' : Matrix (Fin m) (Fin n) ℤ := A * (V : Matrix (Fin n) (Fin n) ℤ)
      let A'_tail : Matrix (Fin m) (Fin k) ℤ :=
        A'.submatrix id fun j : Fin k ↦ ⟨r + j.1, by omega⟩
      H.det ≠ 0 ∧
        (A'_tail.map (Int.cast : ℤ → ℝ)).rank = k ∧
        hTail ∈ Optimization.coneHilbertBasis (A'_tail.map (Int.cast : ℤ → ℝ)).nonnegCone
          (Optimization.intLatticeReal (Fin k)) ∧
        hTail ∈ interior (A'_tail.map (Int.cast : ℤ → ℝ)).nonnegCone ∧
        liftVec r k n hrk hTail =
          ((↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ h ∧
        (∀ x : Fin k → ℝ,
          (A'.map (Int.cast : ℤ → ℝ)) *ᵥ liftVec r k n hrk x =
            (A'_tail.map (Int.cast : ℤ → ℝ)) *ᵥ x) ∧
        (H.det.natAbs : ℤ) * A'_tail.maxFullColMinor ≤ A.maxFullColMinor ∧
        (∀ rTail ∈ A'_tail.primitiveRayGens,
          liftVec r k n hrk rTail ∈ A'.primitiveRayGens ∧
          H.det.natAbs * A'_tail.rayScaleFactor rTail ≤
            A'.rayScaleFactor (liftVec r k n hrk rTail)) ∧
        (IsTrivialHilbertElem A'_tail hTail → IsTrivialHilbertElem A h) := by
  obtain ⟨hh0, hhC, hhΛ, _⟩ :=
    Optimization.isHilbertBasisElem_iff.mp (Optimization.mem_coneHilbertBasis_iff.mp hh)
  obtain ⟨h_int, rfl⟩ := Optimization.mem_intLatticeReal_iff.mp hhΛ
  have hi₀_ex : ∃ i₀ : Fin m, A i₀ ≠ 0 ∧ (A *ᵥ h_int) i₀ = 0 := by
    have hnot := (Matrix.mem_interior_nonnegCone_iff (A := A.map (Int.cast : ℤ → ℝ))).not.mp hint
    push Not at hnot; obtain ⟨i₀, hi₀_R, hi₀_le⟩ := hnot
    have hmv : ((A.map (Int.cast : ℤ → ℝ)) *ᵥ Pi.intCastAddMonoidHom (Fin n) h_int) i₀ =
        ((A *ᵥ h_int) i₀ : ℝ) := mulVec_intCast_apply A h_int i₀
    have hi₀_nn : 0 ≤ (A *ᵥ h_int) i₀ := by
      have h0 : (0 : ℝ) ≤ ((A *ᵥ h_int) i₀ : ℝ) := hmv ▸ Matrix.mem_nonnegCone_iff.mp hhC i₀
      exact_mod_cast h0
    have hi₀_le' : (A *ᵥ h_int) i₀ ≤ 0 := by
      have h0 : ((A *ᵥ h_int) i₀ : ℝ) ≤ 0 := hmv ▸ hi₀_le; exact_mod_cast h0
    exact ⟨i₀, fun h0 ↦ hi₀_R (funext fun j ↦ by simp [congrFun h0 j]),
      le_antisymm hi₀_le' hi₀_nn⟩
  obtain ⟨i₀, hi₀_ne, hi₀_eq⟩ := hi₀_ex
  let I_all : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (A *ᵥ h_int) i = 0
  have hi₀_mem : i₀ ∈ I_all := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_eq⟩
  let p : ℕ := I_all.card; let eqvI : Fin p ≃ I_all := I_all.equivFin.symm
  let A_I : Matrix (Fin p) (Fin n) ℤ := A.submatrix (fun t ↦ (eqvI t).1) id
  obtain ⟨r, hrp, hrn, U, V, d, hd_pos, _, hSNF⟩ := Matrix.exists_rect_smith_normal_form A_I
  have hr_pos : 1 ≤ r := by
    by_contra hlt; obtain rfl : r = 0 := by omega
    have hrect0 : Matrix.rectDiagonal p n d = 0 := by ext i j; simp
    have hAI0 : A_I = 0 := by
      calc A_I = (↑U⁻¹ : Matrix (Fin p) (Fin p) ℤ) * ((U : Matrix (Fin p) (Fin p) ℤ) *
            A_I * (V : Matrix (Fin n) (Fin n) ℤ)) * (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ) := by
              simp [Matrix.mul_assoc]
        _ = 0 := by rw [hSNF, hrect0, Matrix.mul_zero, Matrix.zero_mul]
    exact hi₀_ne (funext fun j ↦ by
      simpa [A_I] using congrFun (congrFun hAI0 (eqvI.symm ⟨i₀, hi₀_mem⟩)) j)
  let A' : Matrix (Fin m) (Fin n) ℤ := A * (V : Matrix (Fin n) (Fin n) ℤ)
  let h'_int : Fin n → ℤ := (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ) *ᵥ h_int
  let h' : Fin n → ℝ := fun j ↦ (h'_int j : ℝ)
  have hh'_lt : ∀ i : Fin n, (i : ℕ) < r → h'_int i = 0 := fun i hi ↦ by
    have hAIh : A_I *ᵥ h_int = 0 := by ext t; exact (Finset.mem_filter.mp (eqvI t).2).2
    have hrect_h : Matrix.rectDiagonal p n d *ᵥ h'_int = 0 := by
      dsimp only [h'_int]
      rw [← hSNF, Matrix.mulVec_mulVec, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hAIh, Matrix.mulVec_zero]
    have hi_mul := congrFun hrect_h ⟨i.1, lt_of_lt_of_le hi hrp⟩
    rw [Matrix.rectDiagonal_mulVec_apply] at hi_mul
    split_ifs at hi_mul with hcond
    · exact (mul_eq_zero.mp hi_mul).resolve_left (hd_pos ⟨i.1, hi⟩).ne'
    · exact False.elim (hcond ⟨hi, lt_of_lt_of_le hi hrn⟩)
  have hr_lt : r < n := by
    by_contra hge
    have hh'_zero : h'_int = 0 := funext fun i ↦ hh'_lt i (by omega)
    have hh_int_zero : h_int = 0 := by
      simpa [h'_int, Matrix.mulVec_mulVec] using
        congrArg ((V : Matrix (Fin n) (Fin n) ℤ) *ᵥ ·) hh'_zero
    exact hh0 (funext fun i ↦ by change (h_int i : ℝ) = 0; rw [hh_int_zero]; simp)
  let k : ℕ := n - r; have hrk : r + k = n := by omega
  have hk_pos : 1 ≤ k := by omega
  let A'_I : Matrix (Fin p) (Fin n) ℤ := A'.submatrix (fun t ↦ (eqvI t).1) id
  have hAI'_eq : A'_I = (↑U⁻¹ : Matrix (Fin p) (Fin p) ℤ) * Matrix.rectDiagonal p n d := by
    have h1 : (U : Matrix (Fin p) (Fin p) ℤ) * A'_I = Matrix.rectDiagonal p n d := by
      have hsub : A'_I = A_I * (V : Matrix (Fin n) (Fin n) ℤ) := by
        ext t j; simp [A'_I, A', A_I, Matrix.mul_apply]
      rw [hsub, ← Matrix.mul_assoc, hSNF]
    simpa [← Matrix.mul_assoc] using congrArg ((↑U⁻¹ : Matrix (Fin p) (Fin p) ℤ) * ·) h1
  have hA'_zero : ∀ i ∈ I_all, ∀ j : Fin k, A' i ⟨r + j.1, by omega⟩ = 0 := fun i hi j ↦ by
    have h1 := congrFun (congrFun hAI'_eq (eqvI.symm ⟨i, hi⟩)) ⟨r + j.1, by omega⟩
    have hrect_col (t : Fin p) : Matrix.rectDiagonal p n d t ⟨r + j.1, by omega⟩ = 0 := by
      by_cases hlt : (t : ℕ) < r
      · exact Matrix.rectDiagonal_apply_ne p n d (by dsimp; omega)
      · exact Matrix.rectDiagonal_apply_of_ge p n d (Nat.le_of_not_lt hlt)
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun t _ ↦ by rw [hrect_col t, mul_zero]] at h1
    simpa [A'_I] using h1
  let A'_tail : Matrix (Fin m) (Fin k) ℤ := A'.submatrix id fun j : Fin k ↦ ⟨r + j.1, by omega⟩
  have hmv_tail (x : Fin k → ℝ) : (A'.map (Int.cast : ℤ → ℝ)) *ᵥ liftVec r k n hrk x =
      (A'_tail.map (Int.cast : ℤ → ℝ)) *ᵥ x :=
    mulVec_liftVec hrk (A'.map (Int.cast : ℤ → ℝ)) x
  have hrank_A' : (A'.map (Int.cast : ℤ → ℝ)).rank = n := by
    let V_R : Matrix (Fin n) (Fin n) ℝ := (V : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)
    let V_inv_R : Matrix (Fin n) (Fin n) ℝ :=
      (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)
    have hmul_R : A'.map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * V_R := by
      ext i j; simp [A', V_R, Matrix.mul_apply]
    have hinj_A := (Matrix.rank_eq_card_iff_mulVec_injective _).mp
      (hrank.trans (Fintype.card_fin n).symm)
    have hinj_V : Function.Injective V_R.mulVec := fun x₁ x₂ h12 ↦ by
      have h := congrArg (V_inv_R *ᵥ ·) h12; dsimp only [V_inv_R, V_R] at h
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, units_inv_mul_map V,
        Matrix.one_mulVec, Matrix.one_mulVec] at h
    conv_rhs => rw [← Fintype.card_fin n]
    rw [Matrix.rank_eq_card_iff_mulVec_injective]
    intro x₁ x₂ h12; rw [hmul_R, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h12
    exact hinj_V (hinj_A h12)
  have hrank_tail : (A'_tail.map (Int.cast : ℤ → ℝ)).rank = k := by
    conv_rhs => rw [← Fintype.card_fin k]
    rw [Matrix.rank_eq_card_iff_mulVec_injective]
    intro v₁ v₂ h12
    have hinj_A' := (Matrix.rank_eq_card_iff_mulVec_injective _).mp
      (hrank_A'.trans (Fintype.card_fin n).symm)
    exact liftVec_inj hrk (hinj_A' ((hmv_tail v₁).trans (h12.trans (hmv_tail v₂).symm)))
  have hkm : k ≤ m := hrank_tail ▸ Matrix.rank_le_height (A'_tail.map (Int.cast : ℤ → ℝ))
  obtain ⟨hhb_unit, _⟩ := unimodular_hilbert_and_hull A V
  have hh'_eq_mul : h' = ((↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ
      Pi.intCastAddMonoidHom (Fin n) h_int := by
    ext i; simp [h', h'_int, Matrix.mulVec, dotProduct]
  have hh'_hb := hh'_eq_mul ▸ (hhb_unit (Pi.intCastAddMonoidHom (Fin n) h_int)).mp hh
  let hTail_int : Fin k → ℤ := projVec r k n hrk h'_int
  let hTail : Fin k → ℝ := projVec r k n hrk h'
  have hh'_lift : liftVec r k n hrk hTail = h' :=
    liftVec_projVec hrk fun i hi ↦ by simp [h', hh'_lt i hi]
  have hmul_tail_hTail : (A'_tail.map (Int.cast : ℤ → ℝ)) *ᵥ hTail =
      (A.map (Int.cast : ℤ → ℝ)) *ᵥ Pi.intCastAddMonoidHom (Fin n) h_int := by
    have h1 := hmv_tail hTail
    rw [hh'_lift] at h1; rw [← h1]; ext i; dsimp only [h']
    rw [mulVec_intCast_apply,
      show ((A.map (Int.cast : ℤ → ℝ)) *ᵥ Pi.intCastAddMonoidHom (Fin n) h_int) i =
        ((A *ᵥ h_int) i : ℝ) from mulVec_intCast_apply A h_int i]
    congr 1; simp [A', h'_int, Matrix.mulVec_mulVec]
  have hhTail_int : hTail ∈ interior (A'_tail.map (Int.cast : ℤ → ℝ)).nonnegCone := by
    rw [Matrix.mem_interior_nonnegCone_iff]; intro i hi
    have hne : (A *ᵥ h_int) i ≠ 0 := fun h0 ↦ hi (funext fun j ↦ by
      simp [A'_tail, hA'_zero i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩) j])
    have hmv : ((A.map (Int.cast : ℤ → ℝ)) *ᵥ Pi.intCastAddMonoidHom (Fin n) h_int) i =
        ((A *ᵥ h_int) i : ℝ) := mulVec_intCast_apply A h_int i
    have hnn : 0 ≤ (A *ᵥ h_int) i := by
      have h0 : (0 : ℝ) ≤ ((A *ᵥ h_int) i : ℝ) := hmv ▸ Matrix.mem_nonnegCone_iff.mp hhC i
      exact_mod_cast h0
    rw [hmul_tail_hTail, hmv]; exact Int.cast_pos (R := ℝ).mpr (by omega)
  have hhTail_hb : hTail ∈ Optimization.coneHilbertBasis
      (A'_tail.map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal (Fin k)) := by
    rw [Optimization.mem_coneHilbertBasis_iff, Optimization.isHilbertBasisElem_iff]
    obtain ⟨hh'0, _, _, hh'_irr⟩ :=
      Optimization.isHilbertBasisElem_iff.mp (Optimization.mem_coneHilbertBasis_iff.mp hh'_hb)
    refine ⟨fun h0 ↦ hh'0 (by rw [← hh'_lift, h0, liftVec_zero]), ?_, ?_, ?_⟩
    · rw [Matrix.mem_nonnegCone_iff, hmul_tail_hTail]; exact Matrix.mem_nonnegCone_iff.mp hhC
    · exact Optimization.mem_intLatticeReal_iff.mpr ⟨hTail_int, rfl⟩
    · intro z₁ z₂ hz₁ hz₁Λ hz₂ hz₂Λ hsum
      have hlC (z : Fin k → ℝ) (hz : z ∈ (A'_tail.map (Int.cast : ℤ → ℝ)).nonnegCone) :
          liftVec r k n hrk z ∈ (A'.map (Int.cast : ℤ → ℝ)).nonnegCone := by
        rw [Matrix.mem_nonnegCone_iff, hmv_tail z]; exact Matrix.mem_nonnegCone_iff.mp hz
      have hlΛ (z : Fin k → ℝ) (hz : z ∈ Optimization.intLatticeReal (Fin k)) :
          liftVec r k n hrk z ∈ Optimization.intLatticeReal (Fin n) := by
        obtain ⟨z_int, hz_eq⟩ := Optimization.mem_intLatticeReal_iff.mp hz
        exact Optimization.mem_intLatticeReal_iff.mpr
          ⟨liftVec r k n hrk z_int, (liftVec_intCast hrk z_int).trans (congrArg _ hz_eq)⟩
      have hsum_lift : h' = liftVec r k n hrk z₁ + liftVec r k n hrk z₂ := by
        rw [← hh'_lift, hsum]; exact (liftVecLinearMap r k n hrk).map_add z₁ z₂
      rcases hh'_irr _ _ (hlC z₁ hz₁) (hlΛ z₁ hz₁Λ) (hlC z₂ hz₂)
          (hlΛ z₂ hz₂Λ) hsum_lift with h0 | h0
      · left; exact liftVec_inj hrk (h0.trans (liftVec_zero hrk).symm)
      · right; exact liftVec_inj hrk (h0.trans (liftVec_zero hrk).symm)
  obtain ⟨e₁, he₁_mem, hH_det⟩ :=
    exists_active_topLeft_det_ne_zero hrp hrk eqvI U d hd_pos hAI'_eq
  let H : Matrix (Fin r) (Fin r) ℤ := A'.submatrix e₁ fun j ↦ ⟨j.1, by omega⟩
  have hmax_minor : (H.det.natAbs : ℤ) * A'_tail.maxFullColMinor ≤ A.maxFullColMinor := by
    obtain ⟨e₂, he₂_max⟩ := Matrix.exists_abs_det_eq_maxFullColMinor A'_tail ⟨Fin.castLEEmb hkm⟩
    by_cases hdet2 : (A'_tail.submatrix e₂ id).det = 0
    · rw [← he₂_max, hdet2, abs_zero, mul_zero]; exact Matrix.maxFullColMinor_nonneg A
    · have hdisj : ∀ a b, e₁ a ≠ e₂ b := fun a b hab ↦ hdet2 <|
        Matrix.det_eq_zero_of_row_eq_zero b fun j ↦ hA'_zero (e₂ b) (hab ▸ he₁_mem a) j
      let σ : Fin r ⊕ Fin k ≃ Fin n := (finSumFinEquiv (m := r) (n := k)).trans (finCongr hrk)
      have hσ_inl (b : Fin r) : σ (Sum.inl b) = ⟨b.1, by omega⟩ := Fin.ext (by simp [σ])
      have hσ_inr (b : Fin k) : σ (Sum.inr b) = ⟨r + b.1, by omega⟩ := Fin.ext (by simp [σ])
      let e := sumDisjEmb hrk e₁ e₂ hdisj
      let B₂ : Matrix (Fin k) (Fin r) ℤ := Matrix.of fun a b ↦ A' (e₂ a) ⟨b.1, by omega⟩
      have hblk : (A'.submatrix e id).submatrix σ σ =
          Matrix.fromBlocks H 0 B₂ (A'_tail.submatrix e₂ id) := by
        ext x y; rcases x with a | a <;> rcases y with b | b <;>
          simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
            Matrix.zero_apply]
        · rw [sumDisjEmb_inl hrk e₁ e₂ hdisj a, hσ_inl b]; rfl
        · rw [sumDisjEmb_inl hrk e₁ e₂ hdisj a, hσ_inr b]; exact hA'_zero (e₁ a) (he₁_mem a) b
        · rw [sumDisjEmb_inr hrk e₁ e₂ hdisj a, hσ_inl b]; rfl
        · rw [sumDisjEmb_inr hrk e₁ e₂ hdisj a, hσ_inr b]; rfl
      have hdet_eq : (A'.submatrix e id).det = H.det * (A'_tail.submatrix e₂ id).det := by
        rw [← Matrix.det_submatrix_equiv_self σ _, hblk, Matrix.det_fromBlocks_zero₁₂]
      have hV_abs : |(V : Matrix (Fin n) (Fin n) ℤ).det| = 1 := by
        have hmul :
            (V : Matrix (Fin n) (Fin n) ℤ).det * (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ).det = 1 := by
          rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨hv, _⟩ | ⟨hv, _⟩ <;> simp [hv]
      have hmax_eq : A'.maxFullColMinor = A.maxFullColMinor := by
        dsimp only [A']; rw [Matrix.maxFullColMinor_mul_right, hV_abs, one_mul]
      rw [← he₂_max, Int.natCast_natAbs H.det, ← abs_mul, ← hdet_eq, ← hmax_eq]
      exact A'.abs_det_submatrix_le_maxFullColMinor e
  have hray_prop : ∀ rTail ∈ A'_tail.primitiveRayGens,
      liftVec r k n hrk rTail ∈ A'.primitiveRayGens ∧
        H.det.natAbs * A'_tail.rayScaleFactor rTail ≤
          A'.rayScaleFactor (liftVec r k n hrk rTail) := fun rTail hrTail ↦ by
    let r_full : Fin n → ℤ := liftVec r k n hrk rTail
    have hr_full : r_full ∈ A'.primitiveRayGens :=
      liftVec_mem_primitiveRayGens hrp hrn hrk eqvI U d hd_pos hAI'_eq hA'_zero hrTail
    obtain ⟨_, e₂, he₂_zero, he₂_eq⟩ := Matrix.exists_active_submatrix_eq_rayScaleFactor hrTail
    have hdisj : ∀ a b, e₁ a ≠ e₂ b := fun a b hab ↦ by
      have hC₂_zero : (A'_tail.submatrix e₂ id).minorGcd = 0 := by
        rw [Matrix.minorGcd_eq_zero_iff]; intro c
        exact Matrix.det_eq_zero_of_row_eq_zero b fun j ↦ by
          simp [A'_tail, hA'_zero (e₂ b) (hab ▸ he₁_mem a) (c j)]
      rw [hC₂_zero] at he₂_eq; simp at he₂_eq; omega
    let k₁ := Fintype.card (Fin k) - 1; let n₁ := Fintype.card (Fin n) - 1
    have hk₁ : k₁ = k - 1 := by simp [k₁]
    have hn₁ : r + k₁ = n₁ := by simp [n₁, k₁]; omega
    let σ_row : Fin r ⊕ Fin k₁ ≃ Fin n₁ :=
      (finSumFinEquiv (m := r) (n := k₁)).trans (finCongr hn₁)
    let e := sumDisjEmb hn₁ e₁ e₂ hdisj
    have he_act : (A'.submatrix e id) *ᵥ r_full = 0 := by
      ext i; obtain ⟨x, rfl⟩ := σ_row.surjective i
      have hmul := mulVec_liftVec hrk A' rTail
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply]
      dsimp only [σ_row]; rcases x with a | b
      · rw [sumDisjEmb_inl hn₁ e₁ e₂ hdisj a,
          show ∑ j, A' (e₁ a) j * r_full j = (A' *ᵥ r_full) (e₁ a) from rfl, hmul]
        simp [Matrix.mulVec, dotProduct, hA'_zero (e₁ a) (he₁_mem a)]
      · rw [sumDisjEmb_inr hn₁ e₁ e₂ hdisj b,
          show ∑ j, A' (e₂ b) j * r_full j = (A' *ᵥ r_full) (e₂ b) from rfl, hmul]
        simpa [A'_tail, Matrix.mulVec, dotProduct] using congrFun he₂_zero b
    have hgcd_blk := block_minorGcd_eq_abs_det_mul hrk hk_pos hk₁ hn₁ A' e₁ e₂ hdisj
      (fun a j ↦ hA'_zero (e₁ a) (he₁_mem a) j)
    dsimp only at hgcd_blk
    have hnat : (A'.submatrix e id).minorGcd.natAbs =
        H.det.natAbs * A'_tail.rayScaleFactor rTail := by
      rw [hgcd_blk, Int.natAbs_mul, Int.natAbs_abs, ← he₂_eq]
    have hle_sup : (A'.submatrix e id).minorGcd.natAbs ≤ A'.rayScaleFactor r_full := by
      classical
      let φ : (Fin (Fintype.card (Fin n) - 1) ↪ Fin m) → ℕ :=
        fun e' ↦ (A'.submatrix e' id).minorGcd.natAbs
      rw [Matrix.rayScaleFactor_def]
      exact Finset.le_sup (f := φ) (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_act⟩)
    exact ⟨hr_full, hnat ▸ hle_sup⟩
  have htriv : IsTrivialHilbertElem A'_tail hTail →
      IsTrivialHilbertElem A (Pi.intCastAddMonoidHom (Fin n) h_int) := fun hT ↦ by
    rw [isTrivialHilbertElem_def] at hT
    have hT' := (isTrivialHilbertElem_def A' (liftVec r k n hrk hTail)).mpr
      (liftVec_isExtremalRayGen hrp hrn hrk eqvI U d hd_pos hAI'_eq hA'_zero hT)
    rwa [isTrivialHilbertElem_mul_unit_iff, hh'_lift, hh'_eq_mul,
      Matrix.mulVec_mulVec, units_mul_inv_map V, Matrix.one_mulVec] at hT'
  exact ⟨r, k, hrk, hr_pos, hk_pos, hkm, V, H, hTail, hH_det, hrank_tail, hhTail_hb,
    hhTail_int, hh'_lift.trans hh'_eq_mul, hmv_tail, hmax_minor, hray_prop, htriv⟩

end FaceProjection

/-! ### Proposition 3.1: Reduction to the full-dimensional conjecture -/

section Prop31Reduction

/-- **Proposition 3.1** (`\label{pointinterior}`, L751–828): the full-dimensional Strong Hilbert
Basis Conjecture implies the general Strong Hilbert Basis Conjecture. -/
theorem fullDimStrongHilbertBasisConjecture_imp_strongHilbertBasisConjecture :
    Optimization.FullDimStrongHilbertBasisConjecture →
      Optimization.StrongHilbertBasisConjecture := by
  rw [Optimization.fullDimStrongHilbertBasisConjecture_iff,
    Optimization.strongHilbertBasisConjecture_iff]
  intro hFull m n A hmn hrank
  rw [Optimization.coneSatisfiesSHC_iff]
  intro h hh
  by_cases hint : h ∈ interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone
  · exact hFull m n A hmn hrank h hh hint
  obtain ⟨r, k, hrk, _, _, hkm, V, H, hTail, hH_det, hrank_tail, hhTail_hb, hhTail_int,
    hlift_eq, _, _, hray_prop, _⟩ := exists_fullDim_face_projection hrank hh hint
  let A' : Matrix (Fin m) (Fin n) ℤ := A * (V : Matrix (Fin n) (Fin n) ℤ)
  let A'_tail : Matrix (Fin m) (Fin k) ℤ := A'.submatrix id fun j : Fin k ↦ ⟨r + j.1, by omega⟩
  let h' : Fin n → ℝ := ((↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ h
  have hhTail_hull := hFull m k A'_tail hkm hrank_tail hTail hhTail_hb hhTail_int
  have hh'_hull_lift : h' ∈ convexHull ℝ
      (insert (0 : Fin n → ℝ) (liftVec r k n hrk '' A'_tail.normalizedRayGensReal)) := by
    have hmem : h' ∈ liftVecLinearMap r k n hrk ''
        convexHull ℝ (insert (0 : Fin k → ℝ) A'_tail.normalizedRayGensReal) :=
      ⟨hTail, hhTail_hull, hlift_eq⟩
    rwa [(liftVecLinearMap r k n hrk).image_convexHull, Set.image_insert_eq,
      (liftVecLinearMap r k n hrk).map_zero] at hmem
  have hh'_hull : h' ∈ convexHull ℝ (insert (0 : Fin n → ℝ) A'.normalizedRayGensReal) := by
    refine convexHull_min ?_ (convex_convexHull ℝ _) hh'_hull_lift
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_image, Matrix.mem_normalizedRayGensReal_iff,
      Matrix.mem_normalizedRayGens_iff] at hv
    rcases hv with rfl | ⟨vTail, ⟨uTail, ⟨rTail, hrTail, rfl⟩, rfl⟩, rfl⟩
    · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
    · obtain ⟨hr_full, hscale_blk⟩ := hray_prop rTail hrTail
      have hscale_le :
          A'_tail.rayScaleFactor rTail ≤ A'.rayScaleFactor (liftVec r k n hrk rTail) :=
        (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hH_det)).trans hscale_blk
      let s_tail : ℝ := (A'_tail.rayScaleFactor rTail : ℝ)
      let s_full : ℝ := (A'.rayScaleFactor (liftVec r k n hrk rTail) : ℝ)
      have hs_full_pos : 0 < s_full :=
        Nat.cast_pos.mpr (Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens hr_full)
      let q : ℝ := s_tail / s_full
      let u_full : Fin n → ℤ :=
        (A'.rayScaleFactor (liftVec r k n hrk rTail) : ℤ) • liftVec r k n hrk rTail
      have hv_eq : liftVec r k n hrk
          (fun j ↦ (((A'_tail.rayScaleFactor rTail : ℤ) • rTail) j : ℝ)) =
          (1 - q) • (0 : Fin n → ℝ) + q • fun i ↦ (u_full i : ℝ) := by
        ext i; by_cases hi : (i : ℕ) < r
        · simp [hi, u_full]
        · simp only [liftVec_ge hrk _ (Nat.le_of_not_lt hi), Pi.smul_apply, smul_eq_mul,
            Int.cast_mul, Int.cast_natCast, Pi.add_apply, Pi.zero_apply, smul_zero, zero_add,
            u_full]
          change s_tail * (rTail ⟨i.1 - r, by omega⟩ : ℝ) =
            q * (s_full * (rTail ⟨i.1 - r, by omega⟩ : ℝ))
          rw [← mul_assoc, div_mul_cancel₀ _ hs_full_pos.ne']
      rw [hv_eq]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Set.mem_insert _ _))
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem 0
          (Matrix.mem_normalizedRayGensReal_iff.mpr ⟨u_full,
            Matrix.mem_normalizedRayGens_iff.mpr ⟨_, hr_full, rfl⟩, rfl⟩)))
        (sub_nonneg.mpr ((div_le_one hs_full_pos).mpr (Nat.cast_le.mpr hscale_le)))
        (div_nonneg (Nat.cast_nonneg _) hs_full_pos.le) (by ring)
  exact ((unimodular_hilbert_and_hull A V).2 h).mpr hh'_hull

end Prop31Reduction

end Papers.arxiv_2110_02893
