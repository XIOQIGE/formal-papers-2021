module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Mickelin, Sertac Karaman, "Recovering
   orthogonal tensors under arbitrarily strong, but locally correlated, noise",
   arXiv:2102.09661, https://arxiv.org/abs/2102.09661. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09661.AlternatingRowBlock
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Finset.Sort

/-!
# Alternating Row-Block Least-Squares Solver and Convergence (`\ref{sec:details2}`)

This module formalizes the full alternating sweep `alternatingRowSweep` of `\eqref{eq:update}`
(`draft.tex:439-455`) inside `namespace Papers.arxiv_2102_09661`, proves equivalence with the
block Gauss–Seidel splitting `(blockGSM, blockGSN)`, establishes `IsPRegularSplitting` and
`spectralRadius < 1`, and proves global geometric (Q-linear) convergence to the unique
normal-equations solution.
-/

public section

namespace Papers.arxiv_2102_09661

open Filter
open scoped BigOperators Matrix Topology ComplexOrder

private lemma posDef_map_ofReal {I : Type*} [Finite I] {A : Matrix I I ℝ} (hA : A.PosDef) :
    (A.map Complex.ofReal).PosDef := by
  have : Fintype I := Fintype.ofFinite I
  have hH : (A.map Complex.ofReal).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congr_fun (congr_fun hA.1 i) j)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun z hz ↦ ?_
  let xr : I → ℝ := fun i ↦ (z i).re
  let xi : I → ℝ := fun i ↦ (z i).im
  have hre : (star z ⬝ᵥ (A.map Complex.ofReal *ᵥ z)).re =
      xr ⬝ᵥ (A *ᵥ xr) + xi ⬝ᵥ (A *ᵥ xi) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
      Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, xr, xi]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [zero_mul, sub_zero, add_zero, neg_mul]
    ring
  rw [Complex.pos_iff, hre]
  refine ⟨?_, RCLike.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm z z) |>.symm⟩
  have hxy : xr ≠ 0 ∨ xi ≠ 0 := by
    by_contra hnot; push Not at hnot; apply hz; funext i; apply Complex.ext
    · exact congr_fun hnot.1 i
    · exact congr_fun hnot.2 i
  have h1 : 0 ≤ xr ⬝ᵥ (A *ᵥ xr) := by simpa using hA.posSemidef.dotProduct_mulVec_nonneg xr
  have h2 : 0 ≤ xi ⬝ᵥ (A *ᵥ xi) := by simpa using hA.posSemidef.dotProduct_mulVec_nonneg xi
  rcases hxy with hxr | hxi
  · exact add_pos_of_pos_of_nonneg (by simpa using hA.dotProduct_mulVec_pos hxr) h2
  · exact add_pos_of_nonneg_of_pos h1 (by simpa using hA.dotProduct_mulVec_pos hxi)

/-- Full alternating row-block sweep `\eqref{eq:update}` over all `(i, ℓ) : RowBlockIdx n m` in
lexicographical order. -/
noncomputable def alternatingRowSweep {n m : ℕ} (b : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (x : SylvesterVarIdx n b m → ℝ) : SylvesterVarIdx n b m → ℝ :=
  ((Finset.univ : Finset (RowBlockIdx n m)).sort (· ≤ ·)).foldl
    (fun acc p ↦ rowBlockUpdate b M p acc) x

/-- Definitional unfolding of `alternatingRowSweep`. -/
theorem alternatingRowSweep_def {n m : ℕ} (b : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (x : SylvesterVarIdx n b m → ℝ) :
    alternatingRowSweep b M x =
      ((Finset.univ : Finset (RowBlockIdx n m)).sort (· ≤ ·)).foldl
        (fun acc p ↦ rowBlockUpdate b M p acc) x := by rfl

private lemma pairwise_lt_of_pairwise_le_nodup {α : Type*} [LinearOrder α] {l : List α}
    (hle : l.Pairwise (· ≤ ·)) (hnd : l.Nodup) : l.Pairwise (· < ·) := by
  induction l with
  | nil => exact .nil
  | cons a t ih =>
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnd
    exact ⟨fun b hb ↦ lt_of_le_of_ne (hle.1 b hb) (fun h ↦ hnd.1 (h ▸ hb)), ih hle.2 hnd.2⟩

/-- The sorted list of `RowBlockIdx n m` equals the slice-outer, row-inner flatMap of `Fin m` and
`Fin n`. -/
theorem sort_univ_rowBlockIdx_eq (n m : ℕ) :
    ((Finset.univ : Finset (RowBlockIdx n m)).sort (· ≤ ·)) =
      (List.finRange m).flatMap (fun i ↦ (List.finRange n).map fun ℓ ↦ toLex (i, ℓ)) := by
  let L₁ := ((Finset.univ : Finset (RowBlockIdx n m)).sort (· ≤ ·))
  let L₂ := (List.finRange m).flatMap (fun i ↦ (List.finRange n).map fun ℓ ↦ toLex (i, ℓ))
  have hperm : L₁.Perm L₂ := by
    refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun p ↦ ?_
    · exact Finset.sort_nodup _ _
    · refine List.nodup_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩
      · exact (List.nodup_finRange n).map fun ℓ₁ ℓ₂ h ↦
          congrArg (fun q : RowBlockIdx n m ↦ (ofLex q).2) h
      · refine (List.nodup_finRange m).pairwise_of_forall_ne fun i _ j _ hij p hpi hpj ↦ ?_
        simp only [List.mem_map, List.mem_finRange, true_and] at hpi hpj
        obtain ⟨ℓ₁, h₁⟩ := hpi
        obtain ⟨ℓ₂, h₂⟩ := hpj
        exact hij ((congrArg (fun q : RowBlockIdx n m ↦ (ofLex q).1) h₁).trans
          (congrArg (fun q : RowBlockIdx n m ↦ (ofLex q).1) h₂.symm))
    · simp only [L₁, L₂, Finset.mem_sort, Finset.mem_univ, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and, true_iff]
      exact ⟨(ofLex p).1, (ofLex p).2, toLex_ofLex p⟩
  have hsorted₁ : L₁.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hsorted₂ : L₂.Pairwise (· ≤ ·) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun i _ ↦ List.pairwise_map.mpr ?_, ?_⟩
    · exact (List.pairwise_lt_finRange n).imp fun {a b} hab ↦
        (Prod.Lex.toLex_le_toLex (x := (i, a)) (y := (i, b))).mpr (Or.inr ⟨rfl, hab.le⟩)
    · refine (List.pairwise_lt_finRange m).imp fun hij x hx y hy ↦ ?_
      simp only [List.mem_map, List.mem_finRange, true_and] at hx hy
      obtain ⟨ℓ₁, rfl⟩ := hx
      obtain ⟨ℓ₂, rfl⟩ := hy
      exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hij)
  exact hperm.eq_of_pairwise' hsorted₁ hsorted₂

/-- `alternatingRowSweep` coincides with the nested slice-then-row sequential update in
`\eqref{eq:update}`. -/
theorem alternatingRowSweep_eq_nested_foldl {n m : ℕ} (b : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (x : SylvesterVarIdx n b m → ℝ) :
    alternatingRowSweep b M x =
      (List.finRange m).foldl
        (fun acc₁ i ↦
          (List.finRange n).foldl (fun acc₂ ℓ ↦ rowBlockUpdate b M (toLex (i, ℓ)) acc₂) acc₁)
        x := by
  rw [alternatingRowSweep_def, sort_univ_rowBlockIdx_eq, List.foldl_flatMap]
  refine congrArg (fun f ↦ (List.finRange m).foldl f x) (funext fun acc₁ ↦ funext fun i ↦ ?_)
  rw [List.foldl_map]

/-- Block Gauss–Seidel preconditioner `M_GS` of `sylvesterGramMatrix b M` (block lower-triangular
part with respect to `varRowBlock`). -/
noncomputable def blockGSM {n m : ℕ} (b : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (SylvesterVarIdx n b m) (SylvesterVarIdx n b m) ℝ :=
  Matrix.of fun v w ↦
    if varRowBlock w ≤ varRowBlock v then sylvesterGramMatrix b M v w else 0

/-- Definitional unfolding of `blockGSM`. -/
theorem blockGSM_def {n m : ℕ} (b : ℕ) (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    blockGSM b M = Matrix.of fun v w ↦
      if varRowBlock w ≤ varRowBlock v then sylvesterGramMatrix b M v w else 0 := by rfl

/-- Entrywise evaluation of `blockGSM`. -/
@[simp, grind =] theorem blockGSM_apply {n m : ℕ} (b : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (v w : SylvesterVarIdx n b m) :
    blockGSM b M v w =
      if varRowBlock w ≤ varRowBlock v then sylvesterGramMatrix b M v w else 0 := by rfl

/-- Block Gauss–Seidel remainder `N_GS` of `sylvesterGramMatrix b M` (negated strictly upper
block-triangular part). -/
noncomputable def blockGSN {n m : ℕ} (b : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (SylvesterVarIdx n b m) (SylvesterVarIdx n b m) ℝ :=
  Matrix.of fun v w ↦
    if varRowBlock v < varRowBlock w then -sylvesterGramMatrix b M v w else 0

/-- Definitional unfolding of `blockGSN`. -/
theorem blockGSN_def {n m : ℕ} (b : ℕ) (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    blockGSN b M = Matrix.of fun v w ↦
      if varRowBlock v < varRowBlock w then -sylvesterGramMatrix b M v w else 0 := by rfl

/-- Entrywise evaluation of `blockGSN`. -/
@[simp, grind =] theorem blockGSN_apply {n m : ℕ} (b : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (v w : SylvesterVarIdx n b m) :
    blockGSN b M v w =
      if varRowBlock v < varRowBlock w then -sylvesterGramMatrix b M v w else 0 := by rfl

/-- Exact splitting identity `sylvesterGramMatrix b M = blockGSM b M - blockGSN b M`. -/
theorem sylvesterGramMatrix_eq_blockGSM_sub_blockGSN {n m : ℕ} (b : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    sylvesterGramMatrix b M = blockGSM b M - blockGSN b M := by
  ext v w
  rw [Matrix.sub_apply, blockGSM_apply, blockGSN_apply]
  rcases le_or_gt (varRowBlock w) (varRowBlock v) with hle | hgt
  · simp [hle, hle.not_gt]
  · simp [hgt, hgt.not_ge]

/-- `blockGSM b M` is block lower-triangular with respect to `varRowBlock`. -/
theorem blockGSM_blockTriangular {n m : ℕ} (b : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    (blockGSM b M).BlockTriangular (OrderDual.toDual ∘ varRowBlock) := by
  intro v w hvw
  change varRowBlock v < varRowBlock w at hvw
  simp [blockGSM_apply, hvw.not_ge]

/-- When `sylvesterMatrix b M` has trivial kernel, `blockGSM b M` is nonsingular (`IsUnit`). -/
theorem isUnit_blockGSM {n m b : ℕ} {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hM : Function.Injective (sylvesterMatrix b M).mulVec) :
    IsUnit (blockGSM b M) := by
  classical
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, (blockGSM_blockTriangular b M).det,
    Finset.prod_ne_zero_iff]
  intro a _
  let B := (blockGSM b M).toSquareBlock (OrderDual.toDual ∘ varRowBlock) a
  have hB_eq : B = (sylvesterGramMatrix b M).submatrix Subtype.val Subtype.val := by
    ext v w
    change blockGSM b M v.1 w.1 = sylvesterGramMatrix b M v.1 w.1
    have hvw : varRowBlock w.1 ≤ varRowBlock v.1 :=
      (OrderDual.toDual.injective (w.2.trans v.2.symm)).le
    simp [blockGSM_apply, hvw]
  have hB_pos : B.PosDef := hB_eq ▸ (sylvesterGramMatrix_posDef hM).submatrix Subtype.val_injective
  exact hB_pos.det_pos.ne'

/-- `(blockGSM b M, blockGSN b M)` is a nonsingular matrix splitting of
`sylvesterGramMatrix b M`. -/
theorem isMatrixSplitting_blockGS {n m b : ℕ} {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hM : Function.Injective (sylvesterMatrix b M).mulVec) :
    (sylvesterGramMatrix b M).IsMatrixSplitting (blockGSM b M) (blockGSN b M) :=
  Matrix.isMatrixSplitting_iff.mpr
    ⟨isUnit_blockGSM hM, sylvesterGramMatrix_eq_blockGSM_sub_blockGSN b M⟩

private lemma foldl_rowBlockUpdate_invariant {n m b : ℕ}
    {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hM : Function.Injective (sylvesterMatrix b M).mulVec)
    (x : SylvesterVarIdx n b m → ℝ) (ps : List (RowBlockIdx n m))
    (hps : ps.Pairwise (· < ·)) :
    let y := ps.foldl (fun acc p ↦ rowBlockUpdate b M p acc) x
    (∀ v : SylvesterVarIdx n b m, varRowBlock v ∉ ps → y v = x v) ∧
      (∀ v : SylvesterVarIdx n b m, varRowBlock v ∈ ps →
        (blockGSM b M *ᵥ y) v = (blockGSN b M *ᵥ x + sylvesterNormalRhs b M) v) := by
  induction ps using List.reverseRecOn with
  | nil => exact ⟨fun _ _ ↦ rfl, fun v hv ↦ False.elim (List.not_mem_nil hv)⟩
  | append_singleton l p ih =>
    have hl : l.Pairwise (· < ·) := (List.pairwise_append.mp hps).1
    have hlp : ∀ q ∈ l, q < p := fun q hq ↦ (List.pairwise_append.mp hps).2.2 q hq p (by simp)
    obtain ⟨ih_off, ih_on⟩ := ih hl
    let y₀ := l.foldl (fun acc q ↦ rowBlockUpdate b M q acc) x
    let y := rowBlockUpdate b M p y₀
    rw [show (l ++ [p]).foldl (fun acc q ↦ rowBlockUpdate b M q acc) x = y by
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]]
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · have hvp : varRowBlock v ≠ p := fun h ↦ hv (by simp [h])
      have hvl : varRowBlock v ∉ l := fun h ↦ hv (by simp [h])
      exact (rowBlockUpdate_apply_of_ne b M y₀ hvp).trans (ih_off v hvl)
    · simp only [List.mem_append, List.mem_singleton] at hv
      rcases hv with hvl | hvp
      · have hGSM : (blockGSM b M *ᵥ y) v = (blockGSM b M *ᵥ y₀) v := by
          simp only [Matrix.mulVec, dotProduct, blockGSM_apply]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          split_ifs with hle
          · dsimp only [y]; rw [rowBlockUpdate_apply_of_ne b M y₀ (hle.trans_lt (hlp _ hvl)).ne]
          · simp
        exact hGSM.trans (ih_on v hvl)
      · have hnorm : (sylvesterGramMatrix b M *ᵥ y) v = sylvesterNormalRhs b M v :=
          rowBlockUpdate_normal_eq hM p y₀ hvp
        have hlhs : (blockGSM b M *ᵥ y) v =
            ∑ w : SylvesterVarIdx n b m,
              if varRowBlock w ≤ p then sylvesterGramMatrix b M v w * y w else 0 := by
          simp only [Matrix.mulVec, dotProduct, blockGSM_apply, hvp, ite_mul, zero_mul]
        have hsplit1 : (sylvesterGramMatrix b M *ᵥ y) v =
            (∑ w : SylvesterVarIdx n b m,
              if varRowBlock w ≤ p then sylvesterGramMatrix b M v w * y w else 0) +
            (∑ w : SylvesterVarIdx n b m,
              if p < varRowBlock w then sylvesterGramMatrix b M v w * y₀ w else 0) := by
          change ∑ w : SylvesterVarIdx n b m, sylvesterGramMatrix b M v w * y w = _
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rcases le_or_gt (varRowBlock w) p with hle | hgt
          · simp [hle, hle.not_gt]
          · simp only [hgt, hgt.not_ge, ↓reduceIte, zero_add]
            dsimp only [y]; rw [rowBlockUpdate_apply_of_ne b M y₀ hgt.ne']
        have hrhs : (blockGSN b M *ᵥ x + sylvesterNormalRhs b M) v =
            sylvesterNormalRhs b M v - ∑ w : SylvesterVarIdx n b m,
              if p < varRowBlock w then sylvesterGramMatrix b M v w * x w else 0 := by
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct, blockGSN_apply, hvp,
            ite_mul, zero_mul, neg_mul]
          rw [show (∑ w, if p < varRowBlock w then -(sylvesterGramMatrix b M v w * x w) else 0) =
              - ∑ w, if p < varRowBlock w then sylvesterGramMatrix b M v w * x w else 0 by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring]
          ring
        have hx_gt : (∑ w : SylvesterVarIdx n b m,
              if p < varRowBlock w then sylvesterGramMatrix b M v w * y₀ w else 0) =
            ∑ w : SylvesterVarIdx n b m,
              if p < varRowBlock w then sylvesterGramMatrix b M v w * x w else 0 := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          split_ifs with hgt
          · dsimp only [y₀]; rw [ih_off w fun hw ↦ (hlp _ hw).asymm hgt]
          · rfl
        rw [hlhs, hrhs, ← hx_gt]; linarith

/-- Equivalence of one alternating row-block sweep `\eqref{eq:update}` with one step of the block
Gauss–Seidel splitting `(blockGSM b M, blockGSN b M)`. -/
theorem alternatingRowSweep_eq_splittingStep {n m b : ℕ}
    {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hM : Function.Injective (sylvesterMatrix b M).mulVec)
    (x : SylvesterVarIdx n b m → ℝ) :
    alternatingRowSweep b M x =
      Matrix.splittingStep (blockGSM b M) (blockGSN b M) (sylvesterNormalRhs b M) x := by
  let ps := (Finset.univ : Finset (RowBlockIdx n m)).sort (· ≤ ·)
  have hps : ps.Pairwise (· < ·) :=
    pairwise_lt_of_pairwise_le_nodup (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _)
  have hinv := (foldl_rowBlockUpdate_invariant hM x ps hps).2
  have heq : blockGSM b M *ᵥ alternatingRowSweep b M x =
      blockGSN b M *ᵥ x + sylvesterNormalRhs b M := by
    ext v
    exact hinv v ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ _))
  have hdet : IsUnit (blockGSM b M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_blockGSM hM)
  rw [Matrix.splittingStep_def]
  calc alternatingRowSweep b M x
      = ((blockGSM b M)⁻¹ * blockGSM b M) *ᵥ alternatingRowSweep b M x := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (blockGSM b M)⁻¹ *ᵥ (blockGSN b M *ᵥ x + sylvesterNormalRhs b M) := by
        rw [← Matrix.mulVec_mulVec, heq]

private lemma map_ofReal_mul {I : Type*} [Fintype I] (A B : Matrix I I ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_one {I : Type*} [DecidableEq I] :
    (1 : Matrix I I ℝ).map Complex.ofReal = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Complexified block Gauss–Seidel splitting
`((blockGSM b M).map ofReal, (blockGSN b M).map ofReal)` is a `Matrix.IsPRegularSplitting` of
`(sylvesterGramMatrix b M).map ofReal` whenever `sylvesterMatrix b M` has trivial kernel. -/
theorem isPRegularSplitting_blockGS {n m b : ℕ}
    {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hM : Function.Injective (sylvesterMatrix b M).mulVec) :
    ((sylvesterGramMatrix b M).map Complex.ofReal).IsPRegularSplitting
      ((blockGSM b M).map Complex.ofReal) ((blockGSN b M).map Complex.ofReal) := by
  obtain ⟨Minv, hMinv⟩ := isUnit_iff_exists_inv.mp (isUnit_blockGSM hM)
  have hunitC : IsUnit ((blockGSM b M).map Complex.ofReal) :=
    isUnit_iff_exists_inv.mpr ⟨Minv.map Complex.ofReal, by
      rw [← map_ofReal_mul, hMinv, map_ofReal_one]⟩
  have hsub : (sylvesterGramMatrix b M).map Complex.ofReal =
      (blockGSM b M).map Complex.ofReal - (blockGSN b M).map Complex.ofReal := by
    ext v w
    have he := congr_fun (congr_fun (sylvesterGramMatrix_eq_blockGSM_sub_blockGSN b M) v) w
    simp only [Matrix.sub_apply, Matrix.map_apply] at he ⊢
    exact_mod_cast he
  refine Matrix.isPRegularSplitting_iff.mpr
    ⟨Matrix.isMatrixSplitting_iff.mpr ⟨hunitC, hsub⟩, ?_⟩
  let D : Matrix (SylvesterVarIdx n b m) (SylvesterVarIdx n b m) ℝ :=
    Matrix.of fun v w ↦
      if varRowBlock v = varRowBlock w then sylvesterGramMatrix b M v w else 0
  have hsym : ∀ v w, sylvesterGramMatrix b M w v = sylvesterGramMatrix b M v w := fun v w ↦
    congr_fun (congr_fun (sylvesterGramMatrix_isSymm b M) v) w
  have hsum_eq : ((blockGSM b M).map Complex.ofReal)ᴴ + (blockGSN b M).map Complex.ofReal =
      D.map Complex.ofReal := by
    ext v w
    simp only [Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Complex.star_def, Complex.conj_ofReal, blockGSM_apply, blockGSN_apply, D, Matrix.of_apply]
    rcases lt_trichotomy (varRowBlock v) (varRowBlock w) with hlt | heq | hgt
    · simp [hlt.le, hlt, hlt.ne, hsym v w]
    · simp [heq, hsym v w]
    · simp [hgt.not_ge, hgt.not_gt, hgt.ne']
  rw [hsum_eq]
  have hH_pos := sylvesterGramMatrix_posDef hM
  have hD_sym : D.IsHermitian := by
    ext v w
    simp only [Matrix.conjTranspose_apply, star_trivial, D, Matrix.of_apply]
    by_cases hvw : varRowBlock v = varRowBlock w
    · rw [ite_eq_left hvw.symm, ite_eq_left hvw]
      exact hsym v w
    · have hwv : varRowBlock w ≠ varRowBlock v := fun h ↦ hvw h.symm
      rw [ite_eq_right hwv, ite_eq_right hvw]
  have hD_pos : D.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hD_sym fun x hx ↦ ?_
    let xp : RowBlockIdx n m → (SylvesterVarIdx n b m → ℝ) := fun p v ↦
      if varRowBlock v = p then x v else 0
    have hquad : x ⬝ᵥ (D *ᵥ x) =
        ∑ p : RowBlockIdx n m, xp p ⬝ᵥ (sylvesterGramMatrix b M *ᵥ xp p) := by
      simp only [dotProduct, Matrix.mulVec, D, Matrix.of_apply, xp]
      have hlhs : (∑ v : SylvesterVarIdx n b m, x v * ∑ w : SylvesterVarIdx n b m,
            (if varRowBlock v = varRowBlock w then sylvesterGramMatrix b M v w else 0) * x w) =
          ∑ v : SylvesterVarIdx n b m, ∑ w : SylvesterVarIdx n b m,
            if varRowBlock v = varRowBlock w then
              x v * (sylvesterGramMatrix b M v w * x w) else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
      have hrhs : (∑ p : RowBlockIdx n m, ∑ v : SylvesterVarIdx n b m,
            (if varRowBlock v = p then x v else 0) * ∑ w : SylvesterVarIdx n b m,
              sylvesterGramMatrix b M v w * (if varRowBlock w = p then x w else 0)) =
          ∑ v : SylvesterVarIdx n b m, ∑ w : SylvesterVarIdx n b m,
            if varRowBlock v = varRowBlock w then
              x v * (sylvesterGramMatrix b M v w * x w) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_eq_single (varRowBlock v) (fun p _ hp ↦ by simp [Ne.symm hp])
          (fun hv ↦ False.elim (hv (Finset.mem_univ _)))]
        simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hvw : varRowBlock v = varRowBlock w
        · simp only [hvw, ↓reduceIte]
        · have hwv : varRowBlock w ≠ varRowBlock v := fun h ↦ hvw h.symm
          simp [hvw, hwv]
      rw [hlhs, hrhs]
    rw [star_trivial, hquad]
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx
    let p₀ := varRowBlock v₀
    have hxp₀ : xp p₀ ≠ 0 := fun h0 ↦ hv₀ (by simpa [xp, p₀] using congr_fun h0 v₀)
    have hnn : ∀ p : RowBlockIdx n m, 0 ≤ xp p ⬝ᵥ (sylvesterGramMatrix b M *ᵥ xp p) := fun p ↦ by
      simpa using hH_pos.posSemidef.dotProduct_mulVec_nonneg (xp p)
    have hpos : 0 < xp p₀ ⬝ᵥ (sylvesterGramMatrix b M *ᵥ xp p₀) := by
      simpa using hH_pos.dotProduct_mulVec_pos hxp₀
    exact Finset.sum_pos' (fun p _ ↦ hnn p) ⟨p₀, Finset.mem_univ p₀, hpos⟩
  exact posDef_map_ofReal hD_pos

/-- Complexified block Gauss–Seidel iteration matrix has spectral radius strictly less than `1`
whenever `sylvesterMatrix b M` has trivial kernel. -/
theorem spectralRadius_blockGS_lt_one {n m b : ℕ}
    {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hM : Function.Injective (sylvesterMatrix b M).mulVec) :
    spectralRadius ℂ
      ((Matrix.splittingIterMatrix (blockGSM b M) (blockGSN b M)).map Complex.ofReal) < 1 := by
  have hdet : IsUnit (blockGSM b M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_blockGSM hM)
  have hinv_map : ((blockGSM b M)⁻¹).map Complex.ofReal = ((blockGSM b M).map Complex.ofReal)⁻¹ :=
    (Matrix.inv_eq_right_inv (by
      rw [← map_ofReal_mul, Matrix.mul_nonsing_inv (blockGSM b M) hdet, map_ofReal_one])).symm
  have hmap : (Matrix.splittingIterMatrix (blockGSM b M) (blockGSN b M)).map Complex.ofReal =
      Matrix.splittingIterMatrix
        ((blockGSM b M).map Complex.ofReal) ((blockGSN b M).map Complex.ofReal) := by
    rw [Matrix.splittingIterMatrix_def, Matrix.splittingIterMatrix_def, map_ofReal_mul, hinv_map]
  rw [hmap]
  have hH_pos : ((sylvesterGramMatrix b M).map Complex.ofReal).PosDef :=
    posDef_map_ofReal (sylvesterGramMatrix_posDef hM)
  exact (hH_pos.isHermitian.posDef_iff_spectralRadius_splittingIterMatrix_lt_one
    (isPRegularSplitting_blockGS hM)).mp hH_pos

private lemma l2_opNorm_pow_le_of_conj_lt_one {I : Type*} [Fintype I] [DecidableEq I]
    {T : Matrix I I ℂ} (hT : spectralRadius ℂ T < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      open scoped Matrix.Norms.L2Operator in ∀ t : ℕ, ‖T ^ t‖ ≤ C * ρ ^ t := by
  classical
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨S, hS_unit, hB_lt⟩ :=
    (Matrix.tendsto_pow_atTop_nhds_zero_iff_exists_isUnit_l2_opNorm_conj_lt_one T).mp
      ((Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one T).mpr hT)
  have hdetS : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS_unit
  let B := S * T * S⁻¹
  have hB_pow : ∀ t : ℕ, B ^ t = S * T ^ t * S⁻¹ := fun t ↦ by
    induction t with
    | zero => simp [B, Matrix.mul_nonsing_inv S hdetS]
    | succ t ih =>
      rw [pow_succ, ih, pow_succ,
        show (S * T ^ t * S⁻¹) * (S * T * S⁻¹) = S * T ^ t * (S⁻¹ * S) * T * S⁻¹ by
          simp only [Matrix.mul_assoc],
        Matrix.nonsing_inv_mul S hdetS, Matrix.mul_one, Matrix.mul_assoc S (T ^ t) T]
  have hpow_conj : ∀ t : ℕ, T ^ t = S⁻¹ * B ^ t * S := fun t ↦ by
    rw [hB_pow t]
    exact (show T ^ t = (S⁻¹ * S) * T ^ t * (S⁻¹ * S) by
      rw [Matrix.nonsing_inv_mul S hdetS, Matrix.one_mul, Matrix.mul_one]).trans
        (by simp only [Matrix.mul_assoc])
  have hB_norm_pow : ∀ t : ℕ, ‖B ^ t‖ ≤ ‖B‖ ^ t := fun t ↦ by
    induction t with
    | zero =>
      change ‖(1 : Matrix I I ℂ)‖ ≤ 1
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
    | succ t ih =>
      rw [pow_succ, pow_succ]
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  refine ⟨‖S⁻¹‖ * ‖S‖, mul_nonneg (norm_nonneg _) (norm_nonneg _), ‖B‖,
    ⟨norm_nonneg _, hB_lt⟩, fun t ↦ ?_⟩
  rw [hpow_conj t]
  have h1 : ‖S⁻¹ * B ^ t * S‖ ≤ ‖S⁻¹‖ * ‖B ^ t‖ * ‖S‖ :=
    (Matrix.l2_opNorm_mul (S⁻¹ * B ^ t) S).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul S⁻¹ (B ^ t)) (norm_nonneg S))
  have h2 : ‖S⁻¹‖ * ‖B ^ t‖ * ‖S‖ ≤ (‖S⁻¹‖ * ‖S‖) * ‖B‖ ^ t :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB_norm_pow t) (norm_nonneg S⁻¹)) (norm_nonneg S)).trans_eq
      (by ring)
  exact h1.trans h2

private lemma norm_toLp_ofReal_comp {I : Type*} [Fintype I] (v : I → ℝ) :
    ‖(WithLp.toLp 2 (Complex.ofReal ∘ v) : EuclideanSpace ℂ I)‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ I)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma map_ofReal_pow {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (t : ℕ) :
    (A ^ t).map Complex.ofReal = (A.map Complex.ofReal) ^ t := by
  induction t with
  | zero => exact map_ofReal_one
  | succ t ih => rw [pow_succ, pow_succ, map_ofReal_mul, ih]

/-- Explicit geometric (Q-linear) convergence rate for `alternatingRowSweep` toward the unique
normal-equations solution `x_star = (sylvesterGramMatrix b M)⁻¹ *ᵥ sylvesterNormalRhs b M`. -/
theorem alternatingRowSweep_geometric_rate {n m b : ℕ}
    {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hM : Function.Injective (sylvesterMatrix b M).mulVec)
    (x₀ : SylvesterVarIdx n b m → ℝ) :
    let x_star := (sylvesterGramMatrix b M)⁻¹ *ᵥ sylvesterNormalRhs b M
    ∃ C ≥ 0, ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ t : ℕ,
      ‖WithLp.toLp 2 ((alternatingRowSweep b M)^[t] x₀ - x_star)‖ ≤
        C * ρ ^ t * ‖WithLp.toLp 2 (x₀ - x_star)‖ := by
  classical
  open scoped Matrix.Norms.L2Operator in
  let G := Matrix.splittingIterMatrix (blockGSM b M) (blockGSN b M)
  let Gℂ := G.map Complex.ofReal
  obtain ⟨C, hC, ρ, hρ, hpow⟩ := l2_opNorm_pow_le_of_conj_lt_one (spectralRadius_blockGS_lt_one hM)
  refine ⟨C, hC, ρ, hρ, fun t ↦ ?_⟩
  let x_star := (sylvesterGramMatrix b M)⁻¹ *ᵥ sylvesterNormalRhs b M
  have hstep : ∀ k : ℕ, (alternatingRowSweep b M)^[k] x₀ =
      (Matrix.splittingStep (blockGSM b M) (blockGSN b M) (sylvesterNormalRhs b M))^[k] x₀ :=
    fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          alternatingRowSweep_eq_splittingStep hM]
  have herr : (alternatingRowSweep b M)^[t] x₀ - x_star = G ^ t *ᵥ (x₀ - x_star) := by
    rw [hstep t]
    exact Matrix.splittingStep_iterate_sub_inv_mulVec
      (isMatrixSplitting_blockGS hM) (sylvesterGramMatrix_isUnit hM) (sylvesterNormalRhs b M) x₀ t
  rw [herr, ← norm_toLp_ofReal_comp (G ^ t *ᵥ (x₀ - x_star)), ← norm_toLp_ofReal_comp (x₀ - x_star)]
  have hvec : (WithLp.toLp 2 (Complex.ofReal ∘ (G ^ t *ᵥ (x₀ - x_star))) :
        EuclideanSpace ℂ (SylvesterVarIdx n b m)) =
      (EuclideanSpace.equiv _ ℂ).symm
        (Gℂ ^ t *ᵥ (WithLp.toLp 2 (Complex.ofReal ∘ (x₀ - x_star)))) := by
    ext v
    change Complex.ofReal ((G ^ t *ᵥ (x₀ - x_star)) v) =
      (Gℂ ^ t *ᵥ (Complex.ofReal ∘ (x₀ - x_star))) v
    rw [← map_ofReal_pow G t]
    simp [Matrix.mulVec, dotProduct]
  rw [hvec]
  calc ‖(EuclideanSpace.equiv _ ℂ).symm
          (Gℂ ^ t *ᵥ (WithLp.toLp 2 (Complex.ofReal ∘ (x₀ - x_star))))‖
      ≤ ‖Gℂ ^ t‖ * ‖WithLp.toLp 2 (Complex.ofReal ∘ (x₀ - x_star))‖ :=
        Matrix.l2_opNorm_mulVec _ _
    _ ≤ (C * ρ ^ t) * ‖WithLp.toLp 2 (Complex.ofReal ∘ (x₀ - x_star))‖ :=
        mul_le_mul_of_nonneg_right (hpow t) (norm_nonneg _)
    _ = C * ρ ^ t * ‖WithLp.toLp 2 (Complex.ofReal ∘ (x₀ - x_star))‖ := rfl

/-- Global convergence of `alternatingRowSweep` iterates to the unique normal-equations solution
`x_star = (sylvesterGramMatrix b M)⁻¹ *ᵥ sylvesterNormalRhs b M`. -/
theorem tendsto_alternatingRowSweep {n m b : ℕ}
    {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hM : Function.Injective (sylvesterMatrix b M).mulVec)
    (x₀ : SylvesterVarIdx n b m → ℝ) :
    let x_star := (sylvesterGramMatrix b M)⁻¹ *ᵥ sylvesterNormalRhs b M
    Tendsto (fun t : ℕ ↦ (alternatingRowSweep b M)^[t] x₀) atTop (nhds x_star) ∧
      sylvesterGramMatrix b M *ᵥ x_star = sylvesterNormalRhs b M := by
  let x_star := (sylvesterGramMatrix b M)⁻¹ *ᵥ sylvesterNormalRhs b M
  have hdet : IsUnit (sylvesterGramMatrix b M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (sylvesterGramMatrix_isUnit hM)
  have hnormal : sylvesterGramMatrix b M *ᵥ x_star = sylvesterNormalRhs b M := by
    dsimp [x_star]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  refine ⟨?_, hnormal⟩
  obtain ⟨C, _, ρ, hρ, hrate⟩ := alternatingRowSweep_geometric_rate hM x₀
  have hzero_rhs : Tendsto (fun t : ℕ ↦ C * ρ ^ t * ‖WithLp.toLp 2 (x₀ - x_star)‖)
      atTop (nhds 0) := by
    have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1 hρ.2
    simpa using (hpow0.const_mul C).mul_const ‖WithLp.toLp 2 (x₀ - x_star)‖
  have hnorm0 : Tendsto (fun t : ℕ ↦ ‖WithLp.toLp 2 ((alternatingRowSweep b M)^[t] x₀ - x_star)‖)
      atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ hrate t) hzero_rhs
  rw [tendsto_pi_nhds]
  intro v
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hnorm0
  exact PiLp.norm_apply_le (WithLp.toLp 2 ((alternatingRowSweep b M)^[t] x₀ - x_star)) v

/-- When the coupled Sylvester system `\eqref{eq:sylvester}` is consistent with exact solution
`x_star`, `alternatingRowSweep` converges globally to `x_star`. -/
theorem tendsto_alternatingRowSweep_of_consistent {n m b : ℕ}
    {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hM : Function.Injective (sylvesterMatrix b M).mulVec)
    {x_star : SylvesterVarIdx n b m → ℝ}
    (hx : sylvesterMatrix b M *ᵥ x_star = sylvesterRhsVec b M)
    (x₀ : SylvesterVarIdx n b m → ℝ) :
    Tendsto (fun t : ℕ ↦ (alternatingRowSweep b M)^[t] x₀) atTop (nhds x_star) ∧
      ∃ C ≥ 0, ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ t : ℕ,
        ‖WithLp.toLp 2 ((alternatingRowSweep b M)^[t] x₀ - x_star)‖ ≤
          C * ρ ^ t * ‖WithLp.toLp 2 (x₀ - x_star)‖ := by
  have hdet : IsUnit (sylvesterGramMatrix b M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (sylvesterGramMatrix_isUnit hM)
  have hsol : (sylvesterGramMatrix b M)⁻¹ *ᵥ sylvesterNormalRhs b M = x_star := by
    have hnorm : sylvesterGramMatrix b M *ᵥ x_star = sylvesterNormalRhs b M := by
      rw [sylvesterGramMatrix_def, sylvesterNormalRhs_def, ← Matrix.mulVec_mulVec, hx]
    rw [← hnorm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  obtain ⟨htend, _⟩ := tendsto_alternatingRowSweep hM x₀
  have hrate := alternatingRowSweep_geometric_rate hM x₀
  rw [hsol] at htend hrate
  exact ⟨htend, hrate⟩

/-- Combined convergence theorem for `\eqref{eq:update}`: whenever `sylvesterMatrix b M` has
trivial kernel, (1) the block Gauss–Seidel spectral radius is strictly less than `1`, (2) iterates
converge to the unique least-squares solution `x_star`, and (3) error decays geometrically. -/
theorem alternatingRowSweep_converges {n m b : ℕ}
    {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hM : Function.Injective (sylvesterMatrix b M).mulVec)
    (x₀ : SylvesterVarIdx n b m → ℝ) :
    let x_star := (sylvesterGramMatrix b M)⁻¹ *ᵥ sylvesterNormalRhs b M
    spectralRadius ℂ
        ((Matrix.splittingIterMatrix (blockGSM b M) (blockGSN b M)).map Complex.ofReal) < 1 ∧
      Tendsto (fun t : ℕ ↦ (alternatingRowSweep b M)^[t] x₀) atTop (nhds x_star) ∧
      sylvesterGramMatrix b M *ᵥ x_star = sylvesterNormalRhs b M ∧
      ∃ C ≥ 0, ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ t : ℕ,
        ‖WithLp.toLp 2 ((alternatingRowSweep b M)^[t] x₀ - x_star)‖ ≤
          C * ρ ^ t * ‖WithLp.toLp 2 (x₀ - x_star)‖ := by
  obtain ⟨htend, hnorm⟩ := tendsto_alternatingRowSweep hM x₀
  exact ⟨spectralRadius_blockGS_lt_one hM, htend, hnorm, alternatingRowSweep_geometric_rate hM x₀⟩

end Papers.arxiv_2102_09661
