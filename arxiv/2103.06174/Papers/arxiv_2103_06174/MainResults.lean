module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Yan Xi, Fuzhen Zhang, "Some matrix
   inequalities of log-majorization type", arXiv:2103.06174, https://arxiv.org/abs/2103.06174,
   DOI: https://doi.org/10.4153/s0008439521000102. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MultiplicativeMinimax
public import Papers.arxiv_2103_06174.Defs
public import Papers.arxiv_2103_06174.ScalarBounds

import PaperLib.Analysis.Matrix.ProductEigenvalues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Subsequence Eigenvalue Product Inequalities for Sums of Positive Semidefinite Matrices

This module formalizes Section 3 of Xi and Zhang (`arXiv:2103.06174`), establishing the
spectral-flag determinant lower bound, the main subsequence eigenvalue product inequalities for
sums of positive semidefinite matrices, Oppenheim's and Fiedler's inequalities as specializations,
and the paper's counterexamples to naive pointwise eigenvalue sum bounds.

## Main declarations

* `Papers.«arxiv-2103.06174».spectral_flag_det_ge`: determinant lower bound
  `∏ t, λ_{I t}(A) ≤ Re det(U_k^* A U_k)` for an orthonormal frame adapted to the spectral flag
  of a positive semidefinite matrix `A`.
* `Papers.«arxiv-2103.06174».subsequence_rpow_eigenvalues_add_ge`: fractional-power subsequence
  eigenvalue inequality
  `∏ t, λ_{I t}(A)^{1/k} + ∏ t, λ_{n - 1 - t}(B)^{1/k} ≤ ∏ t, λ_{I t}(A + B)^{1/k}`.
* `Papers.«arxiv-2103.06174».subsequence_eigenvalues_add_ge`: strengthened subsequence eigenvalue
  product inequality with the `(2^k - 2)` geometric-mean cross-term.
* `Papers.«arxiv-2103.06174».oppenheim_trailing_rpow_eigenvalues_add_ge`: Oppenheim's fractional
  product inequality for the `k` smallest eigenvalues.
* `Papers.«arxiv-2103.06174».leading_rpow_eigenvalues_add_ge`: fractional product inequality for
  the `k` largest eigenvalues of `A` and `A + B`.
* `Papers.«arxiv-2103.06174».two_eigenvalues_add_ge`: product bound for any two eigenvalues
  `λ_i(A + B) λ_j(A + B)`.
* `Papers.«arxiv-2103.06174».fiedler_trailing_eigenvalues_add_ge`,
  `Papers.«arxiv-2103.06174».trailing_eigenvalues_add_geom_ge`, and
  `Papers.«arxiv-2103.06174».leading_eigenvalues_add_geom_ge`: Fiedler's trailing product
  inequality and its geometric-mean refinements.
* `Papers.«arxiv-2103.06174».counterexample_pointwise_subsequence_add` and
  `Papers.«arxiv-2103.06174».counterexample_leading_pointwise_add`: `2 × 2` counterexamples
  refuting naive pointwise eigenvalue sum product bounds.
* `Papers.«arxiv-2103.06174».main_results_nonvacuity_witness`: concrete non-commuting `2 × 2`
  positive definite witness verifying joint satisfiability of the standing hypotheses.

## Source correspondence

* `main.tex` (Section 3, Theorem 3.1 `\label{thm10}`,
  `\label{thm10-1z}`, `\label{thm10-1}`, `\label{KeyLemma}`, lines 383–479; Oppenheim
  `\label{Mink-2}`, lines 498–500; Corollary 3.1 `\label{cor2020Dec6a}`, lines 502–508;
  Corollary 3.2 `\label{cor2020Dec6a}`, lines 512–520; Remark `\label{thm10-1z2020Dec6}`,
  lines 522–536; Corollary 3.3 `\label{cor1-2}`, `\label{cor1-21a}`, `\label{cor1-21b}`,
  `\label{cor1-21c}`, lines 547–563; Remark, lines 572–583) of `arXiv:2103.06174`.

## Formalization notes

None.
-/

public section

open Matrix
open scoped BigOperators ComplexOrder

namespace Papers.arxiv_2103_06174

section KeyLemma

/-- Inductive partial-isometry diagonal determinant bound: for a partial isometry `W` of size
`M × p` (`1 ≤ p`) whose `s`-th column vanishes below row `J s` (`J : Fin p ↪o Fin M`) and an
antitone nonnegative diagonal `μ` agreeing with `lam` from row `J ⟨0, _⟩` onward,
`∏ s, lam (J s) ≤ Re det(Wᴴ * diag(μ) * W)`. -/
private lemma partial_isometry_subseq_diag_det_ge {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    {lam : Fin M → ℝ} (hlam_nonneg : ∀ r, 0 ≤ lam r) :
    ∀ {p : ℕ} (hp : 1 ≤ p) (J : Fin p ↪o Fin M) (W : Matrix (Fin M) (Fin p) 𝕜),
      Wᴴ * W = 1 →
      (∀ (s : Fin p) (r : Fin M), (J s).1 < r.1 → W r s = 0) →
      ∀ (μ : Fin M → ℝ), Antitone μ → (∀ r, 0 ≤ μ r) →
      (∀ r : Fin M, (J ⟨0, by omega⟩).1 ≤ r.1 → μ r = lam r) →
      ∏ s : Fin p, lam (J s) ≤
        RCLike.re (Wᴴ * diagonal (fun r : Fin M ↦ (μ r : 𝕜)) * W).det := by
  intro p hp
  induction p, hp using Nat.le_induction with
  | base =>
    intro J W hW hW_supp μ hμ_anti hμ_nonneg hμ_agree
    have hstep := partial_isometry_diag_det_ge (n := M) (k := 0) hμ_anti hμ_nonneg hW
      (m := J 0) (fun r hr ↦ hW_supp 0 r hr)
    dsimp only at hstep
    have hdet_empty :
        ((W.submatrix id Fin.succ)ᴴ *
          diagonal (fun i : Fin M ↦ ((if i ≤ J 0 then μ (J 0) else μ i : ℝ) : 𝕜)) *
          W.submatrix id Fin.succ).det = 1 :=
      Matrix.det_isEmpty
    rw [hdet_empty, RCLike.one_re, mul_one, hμ_agree (J 0) (le_refl _)] at hstep
    simpa [Fin.prod_univ_one] using hstep
  | succ p hp ih =>
    intro J W hW hW_supp μ hμ_anti hμ_nonneg hμ_agree
    have hstep := partial_isometry_diag_det_ge (n := M) (k := p) hμ_anti hμ_nonneg hW
      (m := J 0) (fun r hr ↦ hW_supp 0 r hr)
    dsimp only at hstep
    let μ' : Fin M → ℝ := fun r ↦ if r ≤ J 0 then μ (J 0) else μ r
    let J' : Fin p ↪o Fin M :=
      OrderEmbedding.ofStrictMono (fun s ↦ J s.succ)
        (fun a b hab ↦ J.strictMono (Fin.succ_lt_succ_iff.mpr hab))
    let W' : Matrix (Fin M) (Fin p) 𝕜 := W.submatrix id Fin.succ
    have hW' : W'ᴴ * W' = 1 := by
      ext a b
      have hmul : (W'ᴴ * W') a b = (Wᴴ * W) a.succ b.succ := by
        simp [W', Matrix.mul_apply, conjTranspose_apply]
      rw [hmul, hW, Matrix.one_apply, Matrix.one_apply]
      simp
    have hW'_supp : ∀ (s : Fin p) (r : Fin M), (J' s).1 < r.1 → W' r s = 0 :=
      fun s r hr ↦ hW_supp s.succ r hr
    have hμ'_anti : Antitone μ' := by
      intro r₁ r₂ hr
      by_cases h1 : r₁ ≤ J 0 <;> by_cases h2 : r₂ ≤ J 0
      · simp only [μ', h1, h2, ↓reduceIte, le_refl]
      · simp only [μ', h1, h2, ↓reduceIte]
        exact hμ_anti (le_of_not_ge h2)
      · exact absurd (hr.trans h2) h1
      · simp only [μ', h1, h2, ↓reduceIte]
        exact hμ_anti hr
    have hμ'_nonneg : ∀ r, 0 ≤ μ' r := by
      intro r
      by_cases h1 : r ≤ J 0 <;> simp only [μ', h1, ↓reduceIte] <;> exact hμ_nonneg _
    let p0 : Fin p := ⟨0, by omega⟩
    have h0_eq : (0 : Fin (p + 1)) = ⟨0, by omega⟩ := rfl
    have hμ'_agree : ∀ r : Fin M, (J' p0).1 ≤ r.1 → μ' r = lam r := by
      intro r hr
      have hlt : (J 0).1 < (J' p0).1 := J.strictMono (Fin.succ_pos p0)
      have hnotle : ¬ (r ≤ J 0) := not_le.mpr (Fin.lt_def.mpr (by omega))
      dsimp only [μ']
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotle]
      rw [← h0_eq] at hμ_agree
      exact hμ_agree r (by omega)
    have hih := ih J' W' hW' hW'_supp μ' hμ'_anti hμ'_nonneg hμ'_agree
    have hJ0_eq : μ (J 0) = lam (J 0) := by
      rw [← h0_eq] at hμ_agree
      exact hμ_agree (J 0) (le_refl _)
    have hmul :
        lam (J 0) * ∏ s : Fin p, lam (J' s) ≤
          μ (J 0) * RCLike.re (W'ᴴ * diagonal (fun r : Fin M ↦ (μ' r : 𝕜)) * W').det := by
      rw [hJ0_eq]
      exact mul_le_mul_of_nonneg_left hih (hlam_nonneg (J 0))
    rw [Fin.prod_univ_succ]
    exact hmul.trans hstep

/-- **Spectral-flag determinant lower bound** (`\label{KeyLemma}`, `main.tex:399-446`): for a
positive semidefinite matrix `A : Matrix (Fin n) (Fin n) 𝕜`, an increasing index subsequence
`I : Fin k ↪o Fin n` (`1 ≤ k`), and any orthonormal frame
`x : Fin k → EuclideanSpace 𝕜 (Fin n)` with each `x t` in the span of the first `(I t).1 + 1`
sorted eigenvectors of `A`,
`∏ t : Fin k, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)) ≤`
`RCLike.re ((Matrix.orthonormalFrameMatrix x)ᴴ * A * Matrix.orthonormalFrameMatrix x).det`. -/
theorem spectral_flag_det_ge {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}
    (hk1 : 1 ≤ k) (I : Fin k ↪o Fin n)
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef)
    {x : Fin k → EuclideanSpace 𝕜 (Fin n)} (hx : Orthonormal 𝕜 x)
    (hxS : ∀ t : Fin k,
      x t ∈ ((isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian).eigenvectorBasis
        finrank_euclideanSpace).spanIndices
          ↑(Finset.Iic (Fin.cast (Fintype.card_fin n).symm (I t)))) :
    ∏ t : Fin k, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)) ≤
      RCLike.re ((Matrix.orthonormalFrameMatrix x)ᴴ * A * Matrix.orthonormalFrameMatrix x).det := by
  let b₀ := (isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian).eigenvectorBasis
    finrank_euclideanSpace
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let klast : Fin k := ⟨k - 1, by omega⟩
  let M : ℕ := (I klast).1 + 1
  have hM_le : M ≤ n := (I klast).2
  have hx_zero_above : ∀ (t : Fin k) (j : Fin (Fintype.card (Fin n))),
      (I t).1 < j.1 → b₀.repr (x t) j = 0 := by
    intro t j hj
    refine b₀.repr_eq_zero_of_mem_spanIndices (hxS t) ?_
    simp only [Finset.mem_coe, Finset.mem_Iic, Fin.le_def, Fin.val_cast]
    omega
  let U : Matrix (Fin n) (Fin n) 𝕜 :=
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) 𝕜)
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  let idxN : Fin M → Fin (Fintype.card (Fin n)) := fun r ↦
    ⟨r.1, by simpa using (by omega : r.1 < n)⟩
  have hidxN_inj : Function.Injective idxN := fun r s h ↦
    Fin.ext (Fin.mk.inj h)
  let U' : Matrix (Fin n) (Fin M) 𝕜 := Matrix.of fun i (r : Fin M) ↦ U i (e (idxN r))
  let V : Matrix (Fin M) (Fin k) 𝕜 := Matrix.of fun (r : Fin M) (t : Fin k) ↦
    b₀.repr (x t) (idxN r)
  let Uk : Matrix (Fin n) (Fin k) 𝕜 := Matrix.orthonormalFrameMatrix x
  have hUk_factor : Uk = U' * V := by
    ext i t
    change (Matrix.orthonormalFrameMatrix x) i t = (U' * V) i t
    rw [Matrix.orthonormalFrameMatrix_apply, Matrix.mul_apply]
    have hsum_full : x t = ∑ j : Fin (Fintype.card (Fin n)), b₀.repr (x t) j • b₀ j :=
      (b₀.sum_repr (x t)).symm
    have hcoord : (x t) i = ∑ j : Fin (Fintype.card (Fin n)), b₀.repr (x t) j * (b₀ j) i := by
      have h := congrArg (fun v : EuclideanSpace 𝕜 (Fin n) ↦ v i) hsum_full
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h
    rw [hcoord]
    have hsplit : (∑ j : Fin (Fintype.card (Fin n)), b₀.repr (x t) j * (b₀ j) i) =
        ∑ r : Fin M, b₀.repr (x t) (idxN r) * (b₀ (idxN r)) i := by
      have himg :
          (∑ j ∈ Finset.univ.image idxN, b₀.repr (x t) j * (b₀ j) i) =
            ∑ r : Fin M, b₀.repr (x t) (idxN r) * (b₀ (idxN r)) i :=
        Finset.sum_image fun _ _ _ _ h ↦ hidxN_inj h
      rw [← himg]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not_mem ↦ ?_).symm
      have hjM : M ≤ j.1 := by
        by_contra hlt
        push Not at hlt
        refine hj_not_mem (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, ?_⟩)
        exact Fin.ext rfl
      have hIt_le : (I t).1 ≤ (I klast).1 :=
        I.monotone (Fin.le_def.mpr (by dsimp [klast]; omega))
      rw [hx_zero_above t j (by omega), zero_mul]
    rw [hsplit]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hU_entry : U' i r = (b₀ (idxN r)) i := by
      have h1 : U i (e (idxN r)) = (hA.isHermitian.eigenvectorBasis (e (idxN r))) i :=
        Matrix.IsHermitian.eigenvectorUnitary_apply hA.isHermitian i (e (idxN r))
      have h2 : hA.isHermitian.eigenvectorBasis (e (idxN r)) = b₀ (idxN r) := by
        simp [Matrix.IsHermitian.eigenvectorBasis, b₀, e]
      change U i (e (idxN r)) = (b₀ (idxN r)) i
      rw [h1, h2]
    rw [hU_entry]
    change (b₀.repr (x t)) (idxN r) * (b₀ (idxN r)) i =
      (b₀ (idxN r)) i * (b₀.repr (x t)) (idxN r)
    exact mul_comm _ _
  have hU' : U'ᴴ * U' = 1 := by
    ext r s
    have hmul : (U'ᴴ * U') r s = (Uᴴ * U) (e (idxN r)) (e (idxN s)) := by
      simp [U', Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hmul, hUU, Matrix.one_apply, Matrix.one_apply]
    simp [e.injective.eq_iff, hidxN_inj.eq_iff]
  have hUk_orth : Ukᴴ * Uk = 1 :=
    (Matrix.orthonormal_iff_conjTranspose_orthonormalFrameMatrix_mul_self x).mp hx
  have hV_orth : Vᴴ * V = 1 := by
    calc
      Vᴴ * V = Vᴴ * (U'ᴴ * U') * V := by rw [hU', Matrix.mul_one]
      _ = (U' * V)ᴴ * (U' * V) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Ukᴴ * Uk := by rw [← hUk_factor]
      _ = 1 := hUk_orth
  let lam : Fin M → ℝ := fun r ↦ hA.isHermitian.eigenvalues₀ (idxN r)
  have hlam_anti : Antitone lam := fun r₁ r₂ hr ↦
    hA.isHermitian.eigenvalues₀_antitone (Fin.le_def.mpr hr)
  have hlam_nonneg : ∀ r : Fin M, 0 ≤ lam r := fun r ↦ hA.eigenvalues₀_nonneg _
  have hspec : A = U * diagonal (fun j : Fin n ↦ (hA.isHermitian.eigenvalues j : 𝕜)) * Uᴴ := by
    have h0 := hA.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h0
    exact h0
  have hU'AU' : U'ᴴ * A * U' = diagonal (fun r : Fin M ↦ (lam r : 𝕜)) := by
    have hleft : U'ᴴ * U = Matrix.of fun (r : Fin M) (j : Fin n) ↦
        if e (idxN r) = j then (1 : 𝕜) else 0 := by
      ext r j
      have hmul : (U'ᴴ * U) r j = (Uᴴ * U) (e (idxN r)) j := by
        simp [U', Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hmul, hUU, Matrix.one_apply]
      rfl
    have hright : Uᴴ * U' = Matrix.of fun (j : Fin n) (s : Fin M) ↦
        if j = e (idxN s) then (1 : 𝕜) else 0 := by
      ext j s
      have hmul : (Uᴴ * U') j s = (Uᴴ * U) j (e (idxN s)) := by
        simp [U', Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hmul, hUU, Matrix.one_apply]
      rfl
    calc
      U'ᴴ * A * U' =
          U'ᴴ * (U * diagonal (fun j : Fin n ↦ (hA.isHermitian.eigenvalues j : 𝕜)) * Uᴴ) *
            U' := by
        conv_lhs => rw [hspec]
      _ = (U'ᴴ * U) * diagonal (fun j : Fin n ↦ (hA.isHermitian.eigenvalues j : 𝕜)) *
            (Uᴴ * U') := by
        simp only [Matrix.mul_assoc]
      _ = diagonal (fun r : Fin M ↦ (lam r : 𝕜)) := by
        ext r s
        rw [hleft, hright, Matrix.mul_apply]
        simp only [Matrix.mul_apply, Matrix.of_apply, diagonal_apply, ite_mul, zero_mul,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
        by_cases hrs : r = s
        · subst hrs
          have heig : hA.isHermitian.eigenvalues (e (idxN r)) = lam r :=
            hA.isHermitian.eigenvalues_apply_equivOfCardEq (idxN r)
          simp [heig]
        · have hne : e (idxN r) ≠ e (idxN s) := fun h ↦ hrs (hidxN_inj (e.injective h))
          simp [hrs, hne]
  have hUkAUk :
      Ukᴴ * A * Uk = Vᴴ * diagonal (fun r : Fin M ↦ (lam r : 𝕜)) * V := by
    calc
      Ukᴴ * A * Uk = (U' * V)ᴴ * A * (U' * V) := by rw [hUk_factor]
      _ = Vᴴ * (U'ᴴ * A * U') * V := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Vᴴ * diagonal (fun r : Fin M ↦ (lam r : 𝕜)) * V := by rw [hU'AU']
  let J : Fin k ↪o Fin M :=
    OrderEmbedding.ofStrictMono
      (fun t ↦ ⟨(I t).1, Nat.lt_succ_of_le (Fin.le_def.mp (I.monotone (Fin.le_def.mpr (by
        dsimp [klast]; omega))))⟩)
      (fun a b hab ↦ Fin.lt_def.mpr (I.strictMono hab))
  have hV_supp : ∀ (s : Fin k) (r : Fin M), (J s).1 < r.1 → V r s = 0 := by
    intro s r hr
    exact hx_zero_above s (idxN r) hr
  have hbound := partial_isometry_subseq_diag_det_ge hlam_nonneg hk1 J V hV_orth hV_supp
    lam hlam_anti hlam_nonneg (fun _ _ ↦ rfl)
  rw [← hUkAUk] at hbound
  refine le_trans ?_ hbound
  refine le_of_eq (Finset.prod_congr rfl fun t _ ↦ ?_)
  dsimp only [lam, idxN, J, OrderEmbedding.coe_ofStrictMono]
  congr 1

end KeyLemma

section MainTheorems

/-- **Theorem 3.1 (fractional-power subsequence bound)** (`\label{thm10-1z}`, `main.tex:385-388`):
for `n × n` positive semidefinite matrices `A` and `B`, `1 ≤ k ≤ n`, and any strictly increasing
index sequence `I : Fin k ↪o Fin n`,
`∏ t, λ_{I t}(A)^{1/k} + ∏ t, λ_{n - 1 - t}(B)^{1/k} ≤ ∏ t, λ_{I t}(A + B)^{1/k}`. -/
theorem subsequence_rpow_eigenvalues_add_ge {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ n) (I : Fin k ↪o Fin n)
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (∏ t : Fin k,
        (hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t))) ^
          ((1 : ℝ) / k)) +
      (∏ t : Fin k,
        (hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t))) ^
          ((1 : ℝ) / k)) ≤
    ∏ t : Fin k,
      ((hA.add hB).isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t))) ^
        ((1 : ℝ) / k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hexp_nonneg : (0 : ℝ) ≤ (1 : ℝ) / k := div_nonneg zero_le_one hk_pos.le
  let bA := (isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian).eigenvectorBasis
    finrank_euclideanSpace
  let icast : Fin k ↪o Fin (Fintype.card (Fin n)) :=
    I.trans (Fin.castOrderIso (Fintype.card_fin n).symm).toOrderEmbedding
  let S₀ : Fin k → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    fun t ↦ bA.spanIndices ↑(Finset.Iic (icast t))
  have hS₀_mono : Monotone S₀ := fun s t hst ↦
    bA.spanIndices_mono (Finset.coe_subset.mpr (Finset.Iic_subset_Iic.mpr (icast.monotone hst)))
  have hS₀_dim : ∀ t : Fin k, Module.finrank 𝕜 (S₀ t) = (I t).1 + 1 := fun t ↦ by
    simpa [S₀, icast, Fin.card_Iic] using bA.finrank_spanIndices (Finset.Iic (icast t))
  obtain ⟨x, hx, hxS₀, hxAB⟩ :=
    (hA.add hB).exists_orthonormal_det_le_prod_eigenvalues₀ I S₀ hS₀_mono hS₀_dim
  let Uk : Matrix (Fin n) (Fin k) 𝕜 := Matrix.orthonormalFrameMatrix x
  have hUk_orth : Ukᴴ * Uk = 1 :=
    (Matrix.orthonormal_iff_conjTranspose_orthonormalFrameMatrix_mul_self x).mp hx
  have hA_det :
      ∏ t : Fin k, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)) ≤
        RCLike.re (Ukᴴ * A * Uk).det :=
    spectral_flag_det_ge hk1 I hA hx hxS₀
  have hB_det :
      ∏ t : Fin k, hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)) ≤
        RCLike.re (Ukᴴ * B * Uk).det :=
    hB.prod_rev_eigenvalues₀_le_det_conjTranspose_mul_mul hk hUk_orth
  have hA_rpow :
      (∏ t : Fin k,
          (hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t))) ^
            ((1 : ℝ) / k)) ≤
        (RCLike.re (Ukᴴ * A * Uk).det) ^ ((1 : ℝ) / k) := by
    rw [Real.finsetProd_rpow Finset.univ
      (fun t : Fin k ↦ hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)))
      (fun t _ ↦ hA.eigenvalues₀_nonneg _) ((1 : ℝ) / k)]
    exact Real.rpow_le_rpow
      (Finset.prod_nonneg fun t _ ↦ hA.eigenvalues₀_nonneg _) hA_det hexp_nonneg
  have hB_rpow :
      (∏ t : Fin k,
          (hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t))) ^
            ((1 : ℝ) / k)) ≤
        (RCLike.re (Ukᴴ * B * Uk).det) ^ ((1 : ℝ) / k) := by
    rw [Real.finsetProd_rpow Finset.univ
      (fun t : Fin k ↦
        hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)))
      (fun t _ ↦ hB.eigenvalues₀_nonneg _) ((1 : ℝ) / k)]
    exact Real.rpow_le_rpow
      (Finset.prod_nonneg fun t _ ↦ hB.eigenvalues₀_nonneg _) hB_det hexp_nonneg
  have hMink := (hA.conjTranspose_mul_mul_same Uk).rpow_det_add_ge (by omega : 0 < k)
    (hB.conjTranspose_mul_mul_same Uk)
  have hsum_congr : Ukᴴ * A * Uk + Ukᴴ * B * Uk = Ukᴴ * (A + B) * Uk := by
    simp only [Matrix.mul_add, Matrix.add_mul]
  rw [hsum_congr] at hMink
  have hAB_rpow :
      (RCLike.re (Ukᴴ * (A + B) * Uk).det) ^ ((1 : ℝ) / k) ≤
        ∏ t : Fin k,
          ((hA.add hB).isHermitian.eigenvalues₀
            (Fin.cast (Fintype.card_fin n).symm (I t))) ^ ((1 : ℝ) / k) := by
    rw [Real.finsetProd_rpow Finset.univ
      (fun t : Fin k ↦
        (hA.add hB).isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)))
      (fun t _ ↦ (hA.add hB).eigenvalues₀_nonneg _) ((1 : ℝ) / k)]
    exact Real.rpow_le_rpow
      ((hA.add hB).conjTranspose_mul_mul_same Uk).re_det_nonneg hxAB hexp_nonneg
  linarith

/-- **Theorem 3.1 (strengthened subsequence product bound)** (`\label{thm10-1}`,
`main.tex:390-394`): for `n × n` positive semidefinite matrices `A` and `B`, `1 ≤ k ≤ n`, and any
strictly increasing index sequence `I : Fin k ↪o Fin n`,
`∏ t, λ_{I t}(A) + ∏ t, λ_{n - 1 - t}(B) + (2^k - 2) * √(∏ t, λ_{I t}(A) λ_{n - 1 - t}(B)) ≤`
`∏ t, λ_{I t}(A + B)`. -/
theorem subsequence_eigenvalues_add_ge {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ n) (I : Fin k ↪o Fin n)
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∏ t : Fin k, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)) +
      ∏ t : Fin k, hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)) +
      ((2 : ℝ) ^ k - 2) *
        √(∏ t : Fin k,
          hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)) *
            hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t))) ≤
    ∏ t : Fin k,
      (hA.add hB).isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)) := by
  let X : ℝ :=
    ∏ t : Fin k, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t))
  let Y : ℝ :=
    ∏ t : Fin k, hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t))
  have hX : 0 ≤ X := Finset.prod_nonneg fun t _ ↦ hA.eigenvalues₀_nonneg _
  have hY : 0 ≤ Y := Finset.prod_nonneg fun t _ ↦ hB.eigenvalues₀_nonneg _
  have hXY :
      ∏ t : Fin k,
        hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)) *
          hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)) = X * Y :=
    Finset.prod_mul_distrib
  rw [hXY]
  have hscalar := rpow_add_rpow_pow_ge hk1 hX hY
  have hXrpow : X ^ ((1 : ℝ) / k) =
      ∏ t : Fin k,
        (hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t))) ^
          ((1 : ℝ) / k) :=
    (Real.finsetProd_rpow Finset.univ
      (fun t : Fin k ↦ hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)))
      (fun t _ ↦ hA.eigenvalues₀_nonneg _) ((1 : ℝ) / k)).symm
  have hYrpow : Y ^ ((1 : ℝ) / k) =
      ∏ t : Fin k,
        (hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t))) ^
          ((1 : ℝ) / k) :=
    (Real.finsetProd_rpow Finset.univ
      (fun t : Fin k ↦
        hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)))
      (fun t _ ↦ hB.eigenvalues₀_nonneg _) ((1 : ℝ) / k)).symm
  have hsub := subsequence_rpow_eigenvalues_add_ge hk1 hk I hA hB
  rw [← hXrpow, ← hYrpow] at hsub
  have hpow :
      (X ^ ((1 : ℝ) / k) + Y ^ ((1 : ℝ) / k)) ^ k ≤
        (∏ t : Fin k,
          ((hA.add hB).isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t))) ^
            ((1 : ℝ) / k)) ^ k :=
    pow_le_pow_left₀ (add_nonneg (Real.rpow_nonneg hX _) (Real.rpow_nonneg hY _)) hsub k
  have hABrpow :
      (∏ t : Fin k,
          ((hA.add hB).isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t))) ^
            ((1 : ℝ) / k)) ^ k =
        ∏ t : Fin k,
          (hA.add hB).isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)) := by
    rw [Real.finsetProd_rpow Finset.univ
      (fun t : Fin k ↦
        (hA.add hB).isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)))
      (fun t _ ↦ (hA.add hB).eigenvalues₀_nonneg _) ((1 : ℝ) / k),
      one_div, Real.rpow_inv_natCast_pow
        (Finset.prod_nonneg fun t _ ↦ (hA.add hB).eigenvalues₀_nonneg _) (by omega)]
  exact hscalar.trans (hpow.trans_eq hABrpow)

end MainTheorems

section Corollaries

/-- **Oppenheim's inequality** (`\label{Mink-2}`, `main.tex:498-499`): specializing
`subsequence_rpow_eigenvalues_add_ge` to the `k` smallest eigenvalues gives
`∏ t, λ_{n - 1 - t}(A)^{1/k} + ∏ t, λ_{n - 1 - t}(B)^{1/k} ≤ ∏ t, λ_{n - 1 - t}(A + B)^{1/k}`. -/
theorem oppenheim_trailing_rpow_eigenvalues_add_ge {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ n)
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (∏ t : Fin k,
        (hA.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t))) ^
          ((1 : ℝ) / k)) +
      (∏ t : Fin k,
        (hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t))) ^
          ((1 : ℝ) / k)) ≤
    ∏ t : Fin k,
      ((hA.add hB).isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t))) ^
        ((1 : ℝ) / k) := by
  let I : Fin k ↪o Fin n :=
    OrderEmbedding.ofStrictMono
      (fun t ↦ Fin.rev (Fin.castLE hk (Fin.rev t)))
      (by
        intro a b hab
        simp only [Fin.lt_def, Fin.val_rev, Fin.val_castLE] at hab ⊢
        omega)
  have h := subsequence_rpow_eigenvalues_add_ge hk1 hk I hA hB
  have hA_eq :
      (∏ t : Fin k,
          (hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t))) ^
            ((1 : ℝ) / k)) =
        ∏ t : Fin k,
          (hA.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t))) ^
            ((1 : ℝ) / k) :=
    Fintype.prod_equiv Fin.revPerm _ _ fun t ↦ by
      congr 2
      ext
      change (Fin.rev (Fin.castLE hk (Fin.rev t))).1 =
        (Fin.rev (Fin.castLE (by simpa using hk) (Fin.revPerm t))).1
      simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castLE, Fintype.card_fin]
  have hAB_eq :
      (∏ t : Fin k,
          ((hA.add hB).isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t))) ^
            ((1 : ℝ) / k)) =
        ∏ t : Fin k,
          ((hA.add hB).isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t))) ^
            ((1 : ℝ) / k) :=
    Fintype.prod_equiv Fin.revPerm _ _ fun t ↦ by
      congr 2
      ext
      change (Fin.rev (Fin.castLE hk (Fin.rev t))).1 =
        (Fin.rev (Fin.castLE (by simpa using hk) (Fin.revPerm t))).1
      simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castLE, Fintype.card_fin]
  rw [hA_eq, hAB_eq] at h
  exact h

/-- **Corollary 3.1** (`\label{cor2020Dec6a}`, `main.tex:502-508`): fractional-power inequality for
the `k` largest eigenvalues of `A` and `A + B`:
`∏ t, λ_t(A)^{1/k} + ∏ t, λ_{n - 1 - t}(B)^{1/k} ≤ ∏ t, λ_t(A + B)^{1/k}`. -/
theorem leading_rpow_eigenvalues_add_ge {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ n)
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (∏ t : Fin k,
        (hA.isHermitian.eigenvalues₀ (Fin.castLE (by simpa using hk) t)) ^ ((1 : ℝ) / k)) +
      (∏ t : Fin k,
        (hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t))) ^
          ((1 : ℝ) / k)) ≤
    ∏ t : Fin k,
      ((hA.add hB).isHermitian.eigenvalues₀ (Fin.castLE (by simpa using hk) t)) ^
        ((1 : ℝ) / k) := by
  have h := subsequence_rpow_eigenvalues_add_ge hk1 hk (Fin.castLEOrderEmb hk) hA hB
  have hA_eq :
      (∏ t : Fin k,
          (hA.isHermitian.eigenvalues₀
            (Fin.cast (Fintype.card_fin n).symm (Fin.castLEOrderEmb hk t))) ^ ((1 : ℝ) / k)) =
        ∏ t : Fin k,
          (hA.isHermitian.eigenvalues₀ (Fin.castLE (by simpa using hk) t)) ^ ((1 : ℝ) / k) :=
    Finset.prod_congr rfl fun t _ ↦ by
      congr 2
  have hAB_eq :
      (∏ t : Fin k,
          ((hA.add hB).isHermitian.eigenvalues₀
            (Fin.cast (Fintype.card_fin n).symm (Fin.castLEOrderEmb hk t))) ^ ((1 : ℝ) / k)) =
        ∏ t : Fin k,
          ((hA.add hB).isHermitian.eigenvalues₀ (Fin.castLE (by simpa using hk) t)) ^
            ((1 : ℝ) / k) :=
    Finset.prod_congr rfl fun t _ ↦ by
      congr 2
  rw [hA_eq, hAB_eq] at h
  exact h

/-- **Corollary 3.2** (`\label{cor2020Dec6a}`, `main.tex:512-520`): for `2 ≤ n` and any two indices
`i < j` in `Fin n`,
`λ_i(A) λ_j(A) + λ_{n - 2}(B) λ_{n - 1}(B) + 2 √(λ_i(A) λ_j(A) λ_{n - 2}(B) λ_{n - 1}(B)) ≤`
`λ_i(A + B) λ_j(A + B)`. -/
theorem two_eigenvalues_add_ge {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {i j : Fin n} (hij : i < j)
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) *
        hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) +
      hB.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨n - 2, by omega⟩) *
        hB.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨n - 1, by omega⟩) +
      2 * √(hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) *
        hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) *
        (hB.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨n - 2, by omega⟩) *
          hB.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨n - 1, by omega⟩))) ≤
    (hA.add hB).isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) *
      (hA.add hB).isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) := by
  let I : Fin 2 ↪o Fin n :=
    OrderEmbedding.ofStrictMono ![i, j] (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all)
  have h := subsequence_eigenvalues_add_ge (by omega : 1 ≤ 2) hn I hA hB
  simp only [Fin.prod_univ_two] at h
  have hI0 : I 0 = i := rfl
  have hI1 : I 1 = j := rfl
  have hrev0 :
      Fin.rev (Fin.castLE (by simpa using hn) (0 : Fin 2)) =
        Fin.cast (Fintype.card_fin n).symm ⟨n - 1, by omega⟩ :=
    Fin.ext (by simp [Fintype.card_fin])
  have hrev1 :
      Fin.rev (Fin.castLE (by simpa using hn) (1 : Fin 2)) =
        Fin.cast (Fintype.card_fin n).symm ⟨n - 2, by omega⟩ :=
    Fin.ext (by simp [Fintype.card_fin])
  rw [hI0, hI1, hrev0, hrev1] at h
  have hpow2 : ((2 : ℝ) ^ (2 : ℕ) - 2) = 2 := by norm_num
  rw [hpow2,
    mul_comm (hB.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨n - 1, by omega⟩))]
    at h
  have hinner :
      hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) *
          hB.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨n - 1, by omega⟩) *
        (hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) *
          hB.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨n - 2, by omega⟩)) =
      hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) *
        hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) *
        (hB.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨n - 2, by omega⟩) *
          hB.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨n - 1, by omega⟩)) := by
    ring
  rwa [hinner] at h

/-- **Corollary 3.3(a)** (`\label{cor1-21a}`, `main.tex:550`): Fiedler's trailing eigenvalue
product inequality
`∏ t, (λ_{n - 1 - t}(A) + λ_{n - 1 - t}(B)) ≤ ∏ t, λ_{n - 1 - t}(A + B)`. -/
theorem fiedler_trailing_eigenvalues_add_ge {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}
    (hk : k ≤ n)
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (∏ t : Fin k,
        (hA.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)) +
          hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)))) ≤
    ∏ t : Fin k,
      (hA.add hB).isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)) :=
  hA.fiedler_prod_rev_eigenvalues₀_add hk hB

/-- **Corollary 3.3(b)** (`\label{cor1-21b}`, `main.tex:551-554`): geometric-mean refinement of
Fiedler's second inequality for the `k` smallest eigenvalues (`1 ≤ k ≤ n`):
`∏ t, λ_{n - 1 - t}(A) + ∏ t, λ_{n - 1 - t}(B) +`
`(2^k - 2) * √(∏ t, λ_{n - 1 - t}(A) λ_{n - 1 - t}(B)) ≤ ∏ t, λ_{n - 1 - t}(A + B)`. -/
theorem trailing_eigenvalues_add_geom_ge {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ n)
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∏ t : Fin k, hA.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)) +
      ∏ t : Fin k, hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)) +
      ((2 : ℝ) ^ k - 2) *
        √(∏ t : Fin k,
          hA.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)) *
            hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t))) ≤
    ∏ t : Fin k,
      (hA.add hB).isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)) := by
  have hscalar := prod_add_ge_prod_add_prod_add_geom hk1
    (a := fun t : Fin k ↦
      hA.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)))
    (b := fun t : Fin k ↦
      hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)))
    (fun _ ↦ hA.eigenvalues₀_nonneg _)
    (fun _ ↦ hB.eigenvalues₀_nonneg _)
  exact hscalar.trans (fiedler_trailing_eigenvalues_add_ge hk hA hB)

/-- **Corollary 3.3(c)** (`\label{cor1-21c}`, `main.tex:558-561`): geometric-mean product bound
for the `k` largest eigenvalues (`1 ≤ k ≤ n`):
`∏ t, λ_t(A) + ∏ t, λ_{n - 1 - t}(B) + (2^k - 2) * √(∏ t, λ_t(A) λ_{n - 1 - t}(B)) ≤`
`∏ t, λ_t(A + B)`. -/
theorem leading_eigenvalues_add_geom_ge {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ n)
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∏ t : Fin k, hA.isHermitian.eigenvalues₀ (Fin.castLE (by simpa using hk) t) +
      ∏ t : Fin k, hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t)) +
      ((2 : ℝ) ^ k - 2) *
        √(∏ t : Fin k,
          hA.isHermitian.eigenvalues₀ (Fin.castLE (by simpa using hk) t) *
            hB.isHermitian.eigenvalues₀ (Fin.rev (Fin.castLE (by simpa using hk) t))) ≤
    ∏ t : Fin k, (hA.add hB).isHermitian.eigenvalues₀ (Fin.castLE (by simpa using hk) t) := by
  have h := subsequence_eigenvalues_add_ge hk1 hk (Fin.castLEOrderEmb hk) hA hB
  have hidx : ∀ t : Fin k,
      Fin.cast (Fintype.card_fin n).symm (Fin.castLEOrderEmb hk t) =
        Fin.castLE (by simpa using hk) t := fun t ↦
    Fin.ext (by simp)
  simpa only [hidx] using h

end Corollaries

section CounterexamplesAndWitness

private lemma eigenvalues₀_eq_of_charpoly_prod_fin_two {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix (Fin 2) (Fin 2) 𝕜} (hM : M.IsHermitian) {a b : ℝ} (hab : b ≤ a)
    (hchar :
      M.charpoly =
        (Polynomial.X - Polynomial.C (a : 𝕜)) * (Polynomial.X - Polynomial.C (b : 𝕜))) :
    hM.eigenvalues₀ ⟨0, by simp⟩ = a ∧ hM.eigenvalues₀ ⟨1, by simp⟩ = b := by
  let μ : Fin (Fintype.card (Fin 2)) → ℝ := fun i ↦ if i.1 = 0 then a else b
  have hanti : Antitone μ := by
    intro i j hij
    have hij' : i.1 ≤ j.1 := hij
    dsimp only [μ]
    split_ifs <;> first | exact le_refl _ | exact hab | omega
  have hchar' :
      M.charpoly =
        ∏ i : Fin (Fintype.card (Fin 2)), (Polynomial.X - Polynomial.C (μ i : 𝕜)) := by
    rw [hchar]
    let e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := (finCongr (Fintype.card_fin 2)).symm
    have hprod_e :
        (∏ i : Fin 2, (Polynomial.X - Polynomial.C (μ (e i) : 𝕜))) =
          ∏ i : Fin (Fintype.card (Fin 2)), (Polynomial.X - Polynomial.C (μ i : 𝕜)) :=
      Fintype.prod_equiv e _ _ fun _ ↦ rfl
    rw [← hprod_e, Fin.prod_univ_two]
    simp [μ, e]
  have hroots : (M.charpoly.roots.map RCLike.re) = Multiset.map μ Finset.univ.val := by
    rw [hchar', Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have heq : hM.eigenvalues₀ = μ := by
    apply List.ofFn_injective
    rw [← hM.sort_roots_charpoly_eq_eigenvalues₀]
    simp only [hroots, Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hanti.sortedGE_ofFn
  exact ⟨congrFun heq ⟨0, by simp⟩, congrFun heq ⟨1, by simp⟩⟩

private lemma posSemidef_diag_fin_two {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (diagonal ![((a : ℝ) : 𝕜), ((b : ℝ) : 𝕜)]).PosSemidef := by
  rw [posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> exact RCLike.ofReal_nonneg.mpr (by assumption)

private lemma eigenvalues₀_diag_fin_two_antitone {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ} (hab : b ≤ a)
    (hD : (diagonal ![((a : ℝ) : 𝕜), ((b : ℝ) : 𝕜)]).IsHermitian) :
    hD.eigenvalues₀ ⟨0, by simp⟩ = a ∧ hD.eigenvalues₀ ⟨1, by simp⟩ = b := by
  refine eigenvalues₀_eq_of_charpoly_prod_fin_two hD hab ?_
  rw [charpoly_diagonal, Fin.prod_univ_two]
  simp

private lemma eigenvalues₀_diag_fin_two_swap {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ} (hab : b ≤ a)
    (hD : (diagonal ![((b : ℝ) : 𝕜), ((a : ℝ) : 𝕜)]).IsHermitian) :
    hD.eigenvalues₀ ⟨0, by simp⟩ = a ∧ hD.eigenvalues₀ ⟨1, by simp⟩ = b := by
  refine eigenvalues₀_eq_of_charpoly_prod_fin_two hD hab ?_
  rw [charpoly_diagonal, Fin.prod_univ_two]
  simp [mul_comm]

/-- **Counterexample remark after Corollary 3.2** (`\label{thm10-1z2020Dec6}`,
`main.tex:522-536`): the stronger pointwise product bound
`∏ t, (λ_{I t}(A) + λ_{n - 1 - t}(B)) ≤ ∏ t, λ_{I t}(A + B)` fails in general. Taking
`A = B = diag(1, 0)` and `k = 2` (`I = id`), the left-hand side of the paper's display is
`∏ t, λ_t(A + B) = 2 * 0 = 0` whereas `∏ t, (λ_t(A) + λ_{1 - t}(B)) = (1 + 0)(0 + 1) = 1`. -/
theorem counterexample_pointwise_subsequence_add (𝕜 : Type*) [RCLike 𝕜] :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((1 : ℝ) : 𝕜), ((0 : ℝ) : 𝕜)]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((1 : ℝ) : 𝕜), ((0 : ℝ) : 𝕜)]
    ∃ (hA : A.PosSemidef) (hB : B.PosSemidef),
      (∏ t : Fin 2, (hA.add hB).isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin 2).symm t)) =
        0 ∧
      (∏ t : Fin 2,
        (hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin 2).symm t) +
          hB.isHermitian.eigenvalues₀
            (Fin.rev (Fin.castLE (by simp : 2 ≤ Fintype.card (Fin 2)) t)))) = 1 ∧
      (∏ t : Fin 2, (hA.add hB).isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin 2).symm t)) <
        ∏ t : Fin 2,
          (hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin 2).symm t) +
            hB.isHermitian.eigenvalues₀
              (Fin.rev (Fin.castLE (by simp : 2 ≤ Fintype.card (Fin 2)) t))) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((1 : ℝ) : 𝕜), ((0 : ℝ) : 𝕜)]
  let B : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((1 : ℝ) : 𝕜), ((0 : ℝ) : 𝕜)]
  have hA : A.PosSemidef := posSemidef_diag_fin_two zero_le_one (le_refl 0)
  have hB : B.PosSemidef := hA
  have hAB_eq : A + B = diagonal ![((2 : ℝ) : 𝕜), ((0 : ℝ) : 𝕜)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B]; norm_cast
  obtain ⟨heigA0, heigA1⟩ :=
    eigenvalues₀_diag_fin_two_antitone (by norm_num : (0 : ℝ) ≤ 1) hA.isHermitian
  have hD : (diagonal ![((2 : ℝ) : 𝕜), ((0 : ℝ) : 𝕜)]).IsHermitian :=
    Eq.mp (congrArg IsHermitian hAB_eq) (hA.add hB).isHermitian
  have hcongr : (hA.add hB).isHermitian.eigenvalues₀ = hD.eigenvalues₀ := by
    congr 1
  obtain ⟨heigD0, heigD1⟩ :=
    eigenvalues₀_diag_fin_two_antitone (by norm_num : (0 : ℝ) ≤ 2) hD
  have heigAB0 : (hA.add hB).isHermitian.eigenvalues₀ ⟨0, by simp⟩ = 2 := by
    rw [hcongr]; exact heigD0
  have heigAB1 : (hA.add hB).isHermitian.eigenvalues₀ ⟨1, by simp⟩ = 0 := by
    rw [hcongr]; exact heigD1
  have hprod_lhs :
      (∏ t : Fin 2,
        (hA.add hB).isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin 2).symm t)) = 0 := by
    rw [Fin.prod_univ_two]
    have hc0 : Fin.cast (Fintype.card_fin 2).symm (0 : Fin 2) = ⟨0, by simp⟩ := rfl
    have hc1 : Fin.cast (Fintype.card_fin 2).symm (1 : Fin 2) = ⟨1, by simp⟩ := rfl
    rw [hc0, hc1, heigAB0, heigAB1]
    norm_num
  have hprod_rhs :
      (∏ t : Fin 2,
        (hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin 2).symm t) +
          hB.isHermitian.eigenvalues₀
            (Fin.rev (Fin.castLE (by simp : 2 ≤ Fintype.card (Fin 2)) t)))) = 1 := by
    rw [Fin.prod_univ_two]
    have hc0 : Fin.cast (Fintype.card_fin 2).symm (0 : Fin 2) = ⟨0, by simp⟩ := rfl
    have hc1 : Fin.cast (Fintype.card_fin 2).symm (1 : Fin 2) = ⟨1, by simp⟩ := rfl
    have hr0 :
        Fin.rev (Fin.castLE (by simp : 2 ≤ Fintype.card (Fin 2)) (0 : Fin 2)) = ⟨1, by simp⟩ :=
      Fin.ext (by simp)
    have hr1 :
        Fin.rev (Fin.castLE (by simp : 2 ≤ Fintype.card (Fin 2)) (1 : Fin 2)) = ⟨0, by simp⟩ :=
      Fin.ext (by simp)
    rw [hc0, hc1, hr0, hr1, heigA0, heigA1]
    norm_num
  refine ⟨hA, hB, hprod_lhs, hprod_rhs, ?_⟩
  rw [hprod_lhs, hprod_rhs]
  norm_num

/-- **Counterexample remark after Corollary 3.3** (`main.tex:572-583`): neither
`∏ t < k, (λ_t(A) + λ_t(B)) ≤ ∏ t < k, λ_t(A + B)` nor
`∏ t < k, (λ_t(A) + λ_{n - 1 - t}(B)) ≤ ∏ t < k, λ_t(A + B)` holds in general:
for `A = diag(1, 0)`, `B = diag(0, 1)`, and `k = 1`, `λ_0(A + B) = 1 < 2 = λ_0(A) + λ_0(B)`;
for `A = B = diag(1, 0)` and `k = 2`, `∏ t, λ_t(A + B) = 0 < 1 = ∏ t, (λ_t(A) + λ_{1 - t}(B))`. -/
theorem counterexample_leading_pointwise_add (𝕜 : Type*) [RCLike 𝕜] :
    (let A₁ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((1 : ℝ) : 𝕜), ((0 : ℝ) : 𝕜)]
     let B₁ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((0 : ℝ) : 𝕜), ((1 : ℝ) : 𝕜)]
     ∃ (hA₁ : A₁.PosSemidef) (hB₁ : B₁.PosSemidef),
       (∏ t : Fin 1,
         (hA₁.add hB₁).isHermitian.eigenvalues₀
           (Fin.castLE (by simp : 1 ≤ Fintype.card (Fin 2)) t)) = 1 ∧
       (∏ t : Fin 1,
         (hA₁.isHermitian.eigenvalues₀ (Fin.castLE (by simp : 1 ≤ Fintype.card (Fin 2)) t) +
           hB₁.isHermitian.eigenvalues₀
             (Fin.castLE (by simp : 1 ≤ Fintype.card (Fin 2)) t))) = 2) ∧
    (let A₂ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((1 : ℝ) : 𝕜), ((0 : ℝ) : 𝕜)]
     let B₂ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((1 : ℝ) : 𝕜), ((0 : ℝ) : 𝕜)]
     ∃ (hA₂ : A₂.PosSemidef) (hB₂ : B₂.PosSemidef),
       (∏ t : Fin 2,
         (hA₂.add hB₂).isHermitian.eigenvalues₀
           (Fin.castLE (by simp : 2 ≤ Fintype.card (Fin 2)) t)) = 0 ∧
       (∏ t : Fin 2,
         (hA₂.isHermitian.eigenvalues₀ (Fin.castLE (by simp : 2 ≤ Fintype.card (Fin 2)) t) +
           hB₂.isHermitian.eigenvalues₀
             (Fin.rev (Fin.castLE (by simp : 2 ≤ Fintype.card (Fin 2)) t)))) = 1) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    let A₁ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((1 : ℝ) : 𝕜), ((0 : ℝ) : 𝕜)]
    let B₁ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((0 : ℝ) : 𝕜), ((1 : ℝ) : 𝕜)]
    have hA₁ : A₁.PosSemidef := posSemidef_diag_fin_two zero_le_one (le_refl 0)
    have hB₁ : B₁.PosSemidef := posSemidef_diag_fin_two (le_refl 0) zero_le_one
    have hAB₁_eq : A₁ + B₁ = diagonal ![((1 : ℝ) : 𝕜), ((1 : ℝ) : 𝕜)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A₁, B₁]
    obtain ⟨heigA0, _⟩ :=
      eigenvalues₀_diag_fin_two_antitone (by norm_num : (0 : ℝ) ≤ 1) hA₁.isHermitian
    obtain ⟨heigB0, _⟩ :=
      eigenvalues₀_diag_fin_two_swap (by norm_num : (0 : ℝ) ≤ 1) hB₁.isHermitian
    have hD₁ : (diagonal ![((1 : ℝ) : 𝕜), ((1 : ℝ) : 𝕜)]).IsHermitian :=
      Eq.mp (congrArg IsHermitian hAB₁_eq) (hA₁.add hB₁).isHermitian
    have hcongr₁ : (hA₁.add hB₁).isHermitian.eigenvalues₀ = hD₁.eigenvalues₀ := by
      congr 1
    obtain ⟨heigD0, _⟩ := eigenvalues₀_diag_fin_two_antitone (le_refl 1) hD₁
    have heigAB0 : (hA₁.add hB₁).isHermitian.eigenvalues₀ ⟨0, by simp⟩ = 1 := by
      rw [hcongr₁]; exact heigD0
    refine ⟨hA₁, hB₁, ?_, ?_⟩
    · rw [Fin.prod_univ_one]
      have hc0 :
          Fin.castLE (by simp : 1 ≤ Fintype.card (Fin 2)) (0 : Fin 1) = ⟨0, by simp⟩ :=
        Fin.ext rfl
      rw [hc0, heigAB0]
    · rw [Fin.prod_univ_one]
      have hc0 :
          Fin.castLE (by simp : 1 ≤ Fintype.card (Fin 2)) (0 : Fin 1) = ⟨0, by simp⟩ :=
        Fin.ext rfl
      rw [hc0, heigA0, heigB0]
      norm_num
  · obtain ⟨hA₂, hB₂, h0, h1, _⟩ := counterexample_pointwise_subsequence_add 𝕜
    have hidx : ∀ t : Fin 2,
        Fin.castLE (by simp : 2 ≤ Fintype.card (Fin 2)) t =
          Fin.cast (Fintype.card_fin 2).symm t := fun t ↦
      Fin.ext rfl
    simpa only [hidx] using ⟨hA₂, hB₂, h0, h1⟩

/-- Non-vacuity witness for Theorem 3.1 and Corollaries 3.1–3.3: concrete non-commuting
`2 × 2` positive semidefinite matrices `A = diag(1, 4)` and `B = !![16, 12; 12, 13]` satisfy all
standing hypotheses (`1 ≤ k ≤ n`, `2 ≤ n`, `i < j`, `A ≥ 0`, `B ≥ 0`). -/
theorem main_results_nonvacuity_witness (𝕜 : Type*) [RCLike 𝕜] :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((1 : ℝ) : 𝕜), ((4 : ℝ) : 𝕜)]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of ![![((16 : ℝ) : 𝕜), ((12 : ℝ) : 𝕜)], ![((12 : ℝ) : 𝕜), ((13 : ℝ) : 𝕜)]]
    A.PosSemidef ∧ B.PosSemidef ∧ A * B ≠ B * A ∧
      (1 : ℕ) ≤ 2 ∧ (2 : ℕ) ≤ 2 ∧ ((0 : Fin 2) < (1 : Fin 2)) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![((1 : ℝ) : 𝕜), ((4 : ℝ) : 𝕜)]
  let B : Matrix (Fin 2) (Fin 2) 𝕜 :=
    Matrix.of ![![((16 : ℝ) : 𝕜), ((12 : ℝ) : 𝕜)], ![((12 : ℝ) : 𝕜), ((13 : ℝ) : 𝕜)]]
  have hA : A.PosSemidef := posSemidef_diag_fin_two (by norm_num) (by norm_num)
  have hB : B.PosSemidef := by
    let L : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of ![![((4 : ℝ) : 𝕜), 0], ![((3 : ℝ) : 𝕜), ((2 : ℝ) : 𝕜)]]
    have hLL : L * Lᴴ = B := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [L, B, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.conj_ofReal] <;>
        norm_cast
    rw [← hLL]
    exact posSemidef_self_mul_conjTranspose L
  have hcomm : A * B ≠ B * A := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [A, B, Matrix.mul_apply] at h01
  exact ⟨hA, hB, hcomm, by omega, by omega, Fin.zero_lt_one⟩

end CounterexamplesAndWitness

end Papers.arxiv_2103_06174
