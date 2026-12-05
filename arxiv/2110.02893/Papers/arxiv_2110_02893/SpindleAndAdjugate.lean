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
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2110_02893.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.MaximalMinor

/-!
# Spindle Dimension, Face Reduction, and Adjugate Normalized Generators

Formalization of the Section 3.1 geometric preliminaries from Henk–Kuhlmann–Weismantel
(`arXiv:2110.02893`, *SIAM J. Discrete Math.* 2022) under standard Lean axioms.

## Main declarations

- `finrank_span_spindle_eq_iff_mem_interior`: equivalence between `dim(span(S(h))) = n` and
  `h ∈ interior C(A)` for a full-column-rank cone `C(A)`.
- `spindle_subset_face`, `isHilbertBasisElem_face_iff`: spindle inclusion in an active face `F`
  and Hilbert-basis equivalence between `F` and `C(A)`.
- `normalizedRayGen_eq_adjugate_snoc`, `normalizedRayGen_eq_adjugate`: adjugate and inverse
  formulas (Equation (13)) for normalized extreme-ray
  generators.
-/

public section

namespace Papers.arxiv_2110_02893

open scoped Matrix

/-! ### Spindle dimension, interior equivalence, and face reduction -/

section SpindleAndFace

/-- For a full-column-rank integer matrix `A` and `h ∈ C(A)`, the linear span of the spindle
`S(h)` has dimension `n` if and only if `h` lies in the interior of `C(A)`. -/
theorem finrank_span_spindle_eq_iff_mem_interior {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (_hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    {h : Fin n → ℝ} (hh : h ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone) :
    Module.finrank ℝ (Submodule.span ℝ (spindle A h)) = n ↔
      h ∈ interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone := by
  set A_R := A.map (Int.cast : ℤ → ℝ)
  refine ⟨fun hdim ↦ ?_, fun hint ↦ ?_⟩
  · rw [Matrix.mem_interior_nonnegCone_iff]
    intro i hi
    by_contra hle
    have hh_nn : 0 ≤ (A_R *ᵥ h) i := Matrix.mem_nonnegCone_iff.mp hh i
    have hi0 : (A_R *ᵥ h) i = 0 := le_antisymm (not_lt.mp hle) hh_nn
    let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i ∘ₗ A_R.mulVecLin
    have hsp_le : Submodule.span ℝ (spindle A h) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      intro x hx
      rw [mem_spindle_iff] at hx
      change (A_R *ᵥ x) i = 0
      exact le_antisymm ((hx.2 i).trans_eq hi0) (hx.1 i)
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hi
    have hsurj : Function.Surjective φ := fun c ↦
      ⟨(c / A_R i j₀) • Pi.single j₀ (1 : ℝ), by
        simp [φ, Matrix.mulVec, dotProduct, Pi.single_apply, div_mul_cancel₀ _ hj₀]⟩
    have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_self] at hrk
    have hle_ker := Submodule.finrank_mono hsp_le
    omega
  · have hhalf : (1 / 2 : ℝ) • h ∈ interior A_R.nonnegCone := by
      rw [Matrix.mem_interior_nonnegCone_iff] at hint ⊢
      intro i hi
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_pos one_half_pos (hint i hi)
    have hsub_eq : h - (1 / 2 : ℝ) • h = (1 / 2 : ℝ) • h := by module
    let U : Set (Fin n → ℝ) :=
      interior A_R.nonnegCone ∩ (fun y ↦ h - y) ⁻¹' interior A_R.nonnegCone
    have hU_open : IsOpen U :=
      isOpen_interior.inter (isOpen_interior.preimage (continuous_const.sub continuous_id))
    have hU_mem : (1 / 2 : ℝ) • h ∈ U := ⟨hhalf, by rw [Set.mem_preimage, hsub_eq]; exact hhalf⟩
    have hU_sub : U ⊆ spindle A h := fun y hy ↦ by
      rw [mem_spindle_iff]
      have hy1 : y ∈ A_R.nonnegCone := interior_subset hy.1
      have hy2 : h - y ∈ A_R.nonnegCone := interior_subset hy.2
      rw [Matrix.mem_nonnegCone_iff] at hy1 hy2
      rw [Matrix.mulVec_sub, sub_nonneg] at hy2
      exact ⟨hy1, hy2⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open _ hU_mem
    have hspan_top : Submodule.span ℝ (spindle A h) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv_eq : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv_eq]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      let x₀ : Fin n → ℝ := (1 / 2 : ℝ) • h
      have hx₀_sp : x₀ ∈ spindle A h := hU_sub hU_mem
      have hstep_ball : x₀ + (ε / 2) • Pi.single j (1 : ℝ) ∈ Metric.ball x₀ ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        refine ((pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun k ↦ ?_).trans_lt
          (half_lt_self hε)
        by_cases hk : k = j
        · subst hk
          rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
            Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        · simp [hk, (half_pos hε).le]
      have hstep_sp : x₀ + (ε / 2) • Pi.single j (1 : ℝ) ∈ spindle A h :=
        hU_sub (hball hstep_ball)
      have hsmul_mem : (ε / 2) • Pi.single j (1 : ℝ) ∈ Submodule.span ℝ (spindle A h) := by
        have hdiff := Submodule.sub_mem (Submodule.span ℝ (spindle A h))
          (Submodule.subset_span hstep_sp) (Submodule.subset_span hx₀_sp)
        simpa [add_sub_cancel_left] using hdiff
      have hinv := Submodule.smul_mem (Submodule.span ℝ (spindle A h)) (ε / 2)⁻¹ hsmul_mem
      rwa [smul_smul, inv_mul_cancel₀ (half_pos hε).ne', one_smul] at hinv
    rw [hspan_top, finrank_top, Module.finrank_fin_fun]

/-- Every point of the spindle `spindle A h` vanishes on all rows active at `h`. -/
theorem spindle_subset_face {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (I : Set (Fin m))
    {h : Fin n → ℝ} (hhI : ∀ i ∈ I, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ h) i = 0) :
    spindle A h ⊆
      (A.map (Int.cast : ℤ → ℝ)).nonnegCone ∩
        {x : Fin n → ℝ | ∀ i ∈ I, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i = 0} := by
  intro x hx
  rw [mem_spindle_iff] at hx
  refine ⟨Matrix.mem_nonnegCone_iff.mpr hx.1, fun i hi ↦ ?_⟩
  exact le_antisymm ((hx.2 i).trans_eq (hhI i hi)) (hx.1 i)

/-- A vector `h` lying on the active face `F = C(A) ∩ {x | ∀ i ∈ I, (A_R *ᵥ x) i = 0}` is a
Hilbert basis element of `(F, Λ)` if and only if it is a Hilbert basis element of `(C(A), Λ)`. -/
theorem isHilbertBasisElem_face_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {I : Set (Fin m)} {Λ : AddSubgroup (Fin n → ℝ)} {h : Fin n → ℝ}
    (hhI : ∀ i ∈ I, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ h) i = 0) :
    Optimization.IsHilbertBasisElem
        ((A.map (Int.cast : ℤ → ℝ)).nonnegCone ∩
          {x : Fin n → ℝ | ∀ i ∈ I, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i = 0})
        Λ h ↔
      Optimization.IsHilbertBasisElem (A.map (Int.cast : ℤ → ℝ)).nonnegCone Λ h := by
  set A_R := A.map (Int.cast : ℤ → ℝ)
  rw [Optimization.isHilbertBasisElem_iff, Optimization.isHilbertBasisElem_iff]
  refine ⟨fun ⟨hh0, hhF, hhΛ, hirr⟩ ↦ ⟨hh0, hhF.1, hhΛ, fun z₁ z₂ hz₁ hz₁Λ hz₂ hz₂Λ hsum ↦ ?_⟩,
    fun ⟨hh0, hhC, hhΛ, hirr⟩ ↦ ⟨hh0, ⟨hhC, hhI⟩, hhΛ, fun z₁ z₂ hz₁ hz₁Λ hz₂ hz₂Λ hsum ↦ ?_⟩⟩
  · have hz₁_nn : 0 ≤ A_R *ᵥ z₁ := Matrix.mem_nonnegCone_iff.mp hz₁
    have hz₂_nn : 0 ≤ A_R *ᵥ z₂ := Matrix.mem_nonnegCone_iff.mp hz₂
    have hsp₁ : z₁ ∈ spindle A h := by
      rw [mem_spindle_iff]
      refine ⟨hz₁_nn, fun i ↦ ?_⟩
      have hadd : (A_R *ᵥ h) i = (A_R *ᵥ z₁) i + (A_R *ᵥ z₂) i := by
        rw [hsum, Matrix.mulVec_add, Pi.add_apply]
      have h2 : 0 ≤ (A_R *ᵥ z₂) i := hz₂_nn i
      change (A_R *ᵥ z₁) i ≤ (A_R *ᵥ h) i
      linarith
    have hsp₂ : z₂ ∈ spindle A h := by
      rw [mem_spindle_iff]
      refine ⟨hz₂_nn, fun i ↦ ?_⟩
      have hadd : (A_R *ᵥ h) i = (A_R *ᵥ z₁) i + (A_R *ᵥ z₂) i := by
        rw [hsum, Matrix.mulVec_add, Pi.add_apply]
      have h1 : 0 ≤ (A_R *ᵥ z₁) i := hz₁_nn i
      change (A_R *ᵥ z₂) i ≤ (A_R *ᵥ h) i
      linarith
    exact hirr z₁ z₂ (spindle_subset_face A I hhI hsp₁) hz₁Λ
      (spindle_subset_face A I hhI hsp₂) hz₂Λ hsum
  · exact hirr z₁ z₂ hz₁.1 hz₁Λ hz₂.1 hz₂Λ hsum

end SpindleAndFace

/-! ### Adjugate and inverse formulas for normalized generators (Equation (13)) -/

section AdjugateFormula

private lemma intVecGcd_cofactor_eq_minorGcd {k : ℕ} (M : Matrix (Fin k) (Fin (k + 1)) ℤ)
    (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (hB : ∀ (t : Fin k) (j : Fin (k + 1)), B t.castSucc j = M t j) :
    Matrix.intVecGcd (B.adjugate *ᵥ Pi.single (Fin.last k) 1) = M.minorGcd.natAbs := by
  let eLast : Fin (k + 1) → ℤ := Pi.single (Fin.last k) 1
  let w : Fin (k + 1) → ℤ := B.adjugate *ᵥ eLast
  have hw_eq (i : Fin (k + 1)) :
      w i = (-1 : ℤ) ^ (k + i.1) * (M.submatrix id i.succAbove).det := by
    have hdot : w i = B.adjugate i (Fin.last k) := by
      simp [w, eLast, Matrix.mulVec_single]
    rw [hdot, Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.val_last]
    congr 2
    ext t s
    simp [Fin.succAbove_last, hB]
  refine Nat.dvd_antisymm ?_ (Matrix.dvd_intVecGcd_iff.mpr fun i ↦ ?_)
  · rw [← Int.ofNat_dvd_left, Matrix.dvd_minorGcd_iff]
    intro c
    obtain ⟨i, hi⟩ : ∃ i : Fin (k + 1), ∀ t : Fin k, c t ≠ i := by
      by_contra hall
      push Not at hall
      have hcard := Finset.card_le_card (s := Finset.univ) (t := Finset.univ.image c) fun x _ ↦
        let ⟨t, ht⟩ := hall x; Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩
      simp [Finset.card_image_of_injective _ c.injective] at hcard
    let g := fun t ↦ (Fin.exists_succAbove_eq (hi t)).choose
    have hg (t) : i.succAbove (g t) = c t := (Fin.exists_succAbove_eq (hi t)).choose_spec
    let π := Equiv.ofBijective g ⟨fun t₁ t₂ h ↦ c.injective (by rw [← hg t₁, ← hg t₂, h]),
      Finite.surjective_of_injective fun t₁ t₂ h ↦ c.injective (by rw [← hg t₁, ← hg t₂, h])⟩
    have hsub : (M.submatrix id c)ᵀ = (M.submatrix id i.succAbove)ᵀ.submatrix π id := by
      ext t s
      change M s (c t) = M s (i.succAbove (g t))
      rw [hg t]
    have hdp := Matrix.det_permute π (M.submatrix id i.succAbove)ᵀ
    rw [← hsub, Matrix.det_transpose, Matrix.det_transpose] at hdp
    have hpow : (-1 : ℤ) ^ (k + i.1) * (-1 : ℤ) ^ (k + i.1) = 1 := by
      rw [← pow_add, ← two_mul]; exact Even.neg_one_pow ⟨_, two_mul _⟩
    have hm : (M.submatrix id i.succAbove).det = (-1 : ℤ) ^ (k + i.1) * w i := by
      rw [hw_eq i, ← mul_assoc, hpow, one_mul]
    rw [hdp, hm]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Matrix.intVecGcd_dvd w i) _) _
  · change (M.minorGcd.natAbs : ℤ) ∣ w i
    rw [hw_eq i, Int.natAbs_of_nonneg (Matrix.minorGcd_nonneg M)]
    exact dvd_mul_of_dvd_right (Matrix.minorGcd_dvd M (Fin.succAboveEmb i)) _

/-- **Equation (13)**: for any `u ∈ A.normalizedRayGens`,
active `k`-row embedding `e` attaining `rayScaleFactor` (`intVecGcd u`), and row `j` with
`0 < (A *ᵥ u) j`, forming `B := Matrix.of (Fin.snoc (A.submatrix e id) (A j))` gives `B.det ≠ 0`,
`u_R = |det B| • B⁻¹ *ᵥ e_{k+1}`, and `u = sign(det B) • adj(B) *ᵥ e_{k+1}`. -/
theorem normalizedRayGen_eq_adjugate_snoc {m k : ℕ} {A : Matrix (Fin m) (Fin (k + 1)) ℤ}
    {u : Fin (k + 1) → ℤ} (hu : u ∈ A.normalizedRayGens) {e : Fin k ↪ Fin m}
    (he0 : (A.submatrix e id) *ᵥ u = 0)
    (he_att : (A.submatrix e id).minorGcd.natAbs = Matrix.intVecGcd u)
    {j : Fin m} (hj : 0 < (A *ᵥ u) j) :
    let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of (Fin.snoc (A.submatrix e id) (A j))
    B.det ≠ 0 ∧
      (fun i ↦ (u i : ℝ)) =
        |(B.det : ℝ)| • ((B.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ Pi.single (Fin.last k) (1 : ℝ)) ∧
      u = (if 0 < B.det then 1 else -1 : ℤ) • (B.adjugate *ᵥ Pi.single (Fin.last k) 1) := by
  intro B
  let eLast : Fin (k + 1) → ℤ := Pi.single (Fin.last k) 1
  let w : Fin (k + 1) → ℤ := B.adjugate *ᵥ eLast
  have hB_cast (t : Fin k) (s : Fin (k + 1)) : B t.castSucc s = A (e t) s := by
    have hrow := congrFun (Fin.snoc_castSucc (α := fun _ ↦ Fin (k + 1) → ℤ)
      (A j) (A.submatrix e id) t) s
    simpa [B] using hrow
  have hB_last (s : Fin (k + 1)) : B (Fin.last k) s = A j s := by
    have hrow := congrFun (Fin.snoc_last (α := fun _ ↦ Fin (k + 1) → ℤ)
      (A j) (A.submatrix e id)) s
    simpa [B] using hrow
  have hBu : B *ᵥ u = ((A *ᵥ u) j) • eLast := by
    ext i
    refine Fin.lastCases ?_ (fun t ↦ ?_) i
    · simp only [Matrix.mulVec, dotProduct, hB_last, Pi.smul_apply, eLast, Pi.single_eq_same,
        smul_eq_mul, mul_one]
    · have ht := congrFun he0 t
      simp only [Matrix.mulVec, dotProduct, hB_cast, Pi.smul_apply, eLast,
        Pi.single_eq_of_ne (Fin.castSucc_ne_last t), smul_eq_mul, mul_zero] at ht ⊢
      exact ht
  have hadj : B.det • u = ((A *ᵥ u) j) • w := by
    calc B.det • u = (B.det • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)) *ᵥ u := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (B.adjugate * B) *ᵥ u := by rw [← Matrix.adjugate_mul]
      _ = B.adjugate *ᵥ (B *ᵥ u) := by rw [Matrix.mulVec_mulVec]
      _ = ((A *ᵥ u) j) • w := by rw [hBu, Matrix.mulVec_smul]
  have hw_gcd : Matrix.intVecGcd w = (A.submatrix e id).minorGcd.natAbs :=
    intVecGcd_cofactor_eq_minorGcd (A.submatrix e id) B hB_cast
  have hu_ne : u ≠ 0 := Matrix.ne_zero_of_mem_normalizedRayGens hu
  have hu_gcd_pos : 0 < Matrix.intVecGcd u := Matrix.intVecGcd_pos_iff.mpr hu_ne
  have hdet_abs : B.det.natAbs = ((A *ᵥ u) j).natAbs := by
    have hg := congrArg Matrix.intVecGcd hadj
    rw [Matrix.intVecGcd_smul, Matrix.intVecGcd_smul, hw_gcd, he_att] at hg
    exact Nat.eq_of_mul_eq_mul_right hu_gcd_pos hg
  have hdet_pos_abs : (B.det.natAbs : ℤ) = (A *ᵥ u) j := by
    rw [hdet_abs, Int.natAbs_of_nonneg hj.le]
  have hdet_ne : B.det ≠ 0 := by
    rw [← Int.natAbs_ne_zero, hdet_abs]
    exact Int.natAbs_ne_zero.mpr hj.ne'
  have hu_adj : u = (if 0 < B.det then 1 else -1 : ℤ) • w := by
    split_ifs with hp
    · rw [one_smul]
      have hdet_eq : B.det = (A *ᵥ u) j := by
        rcases Int.natAbs_eq B.det with h | h <;> omega
      rw [hdet_eq] at hadj
      ext i
      exact mul_left_cancel₀ hj.ne' (congrFun hadj i)
    · have hdet_eq : -B.det = (A *ᵥ u) j := by
        rcases Int.natAbs_eq B.det with h | h <;> omega
      rw [← hdet_eq] at hadj
      have hneg : B.det • u = B.det • ((-1 : ℤ) • w) := by
        simpa [smul_smul, mul_comm] using hadj
      ext i
      exact mul_left_cancel₀ hdet_ne (congrFun hneg i)
  have hu_inv : (fun i ↦ (u i : ℝ)) =
      |(B.det : ℝ)| • ((B.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ Pi.single (Fin.last k) (1 : ℝ)) := by
    let B_R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := B.map (Int.cast : ℤ → ℝ)
    let u_R : Fin (k + 1) → ℝ := fun i ↦ (u i : ℝ)
    have hunit : IsUnit B_R.det := by
      have hdet_R : B_R.det = (B.det : ℝ) := by rw [← Int.cast_det]
      exact Ne.isUnit (hdet_R ▸ Int.cast_ne_zero.mpr hdet_ne)
    have hBu_R : B_R *ᵥ u_R = |(B.det : ℝ)| • Pi.single (Fin.last k) (1 : ℝ) := by
      have hcast : B_R *ᵥ u_R = fun i ↦ ((B *ᵥ u) i : ℝ) := by
        ext i; simp [B_R, u_R, Matrix.mulVec, dotProduct]
      rw [hcast, hBu]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, eLast]
      have habs : ((A *ᵥ u) j : ℝ) = |(B.det : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast (by
          rw [← hdet_pos_abs]; exact Int.natCast_natAbs B.det)
      rw [habs]
      by_cases hi : i = Fin.last k <;> simp [hi]
    calc u_R = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) *ᵥ u_R := (Matrix.one_mulVec u_R).symm
      _ = (B_R⁻¹ * B_R) *ᵥ u_R := by rw [Matrix.nonsing_inv_mul _ hunit]
      _ = B_R⁻¹ *ᵥ (B_R *ᵥ u_R) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = |(B.det : ℝ)| • (B_R⁻¹ *ᵥ Pi.single (Fin.last k) (1 : ℝ)) := by
          rw [hBu_R, Matrix.mulVec_smul]
  exact ⟨hdet_ne, hu_inv, hu_adj⟩

/-- General-`n` form of **Equation (13)**: deduces `1 ≤ n`
from `0 < (A *ᵥ u) j` and expresses `u` via the adjugate and inverse of the active square matrix
formed from `e : Fin (n - 1) ↪ Fin m` and `j : Fin m`. -/
theorem normalizedRayGen_eq_adjugate {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {u : Fin n → ℤ} (hu : u ∈ A.normalizedRayGens) {e : Fin (n - 1) ↪ Fin m}
    (he0 : (A.submatrix e id) *ᵥ u = 0)
    (he_att : (A.submatrix e id).minorGcd.natAbs = Matrix.intVecGcd u)
    {j : Fin m} (hj : 0 < (A *ᵥ u) j) :
    ∃ hn : 1 ≤ n,
      let σ : Fin n ≃ Fin ((n - 1) + 1) := finCongr (by omega)
      let B : Matrix (Fin n) (Fin n) ℤ :=
        Matrix.of fun i ↦ Fin.snoc (α := fun _ ↦ Fin n → ℤ) (A.submatrix e id) (A j) (σ i)
      let eLast : Fin n := σ.symm (Fin.last (n - 1))
      B.det ≠ 0 ∧
        (fun i ↦ (u i : ℝ)) =
          |(B.det : ℝ)| • ((B.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ Pi.single eLast (1 : ℝ)) ∧
        u = (if 0 < B.det then 1 else -1 : ℤ) • (B.adjugate *ᵥ Pi.single eLast 1) := by
  have hn : 1 ≤ n := by
    by_contra hlt
    have hn0 : n = 0 := by omega
    subst hn0
    simp [Matrix.mulVec, dotProduct] at hj
  refine ⟨hn, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hred := normalizedRayGen_eq_adjugate_snoc hu he0 he_att hj
  dsimp only at hred ⊢
  simpa using hred

end AdjugateFormula

end Papers.arxiv_2110_02893
