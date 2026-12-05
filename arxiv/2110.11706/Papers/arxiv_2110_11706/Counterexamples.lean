module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yueh Chiang, "The convergence analysis
   of an accelerated iteration for solving algebraic Riccati equations", arXiv:2110.11706v1,
   https://arxiv.org/abs/2110.11706v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11706.Accelerated

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Explicit Counterexamples Witnessing Source Discrepancies in `arXiv:2110.11706v1`

Constructs and machine-checks concrete low-dimensional complex matrix counterexamples witnessing
the exact errata (plus the `H ≠ 0` sharpness witness for `Theorem \ref{solution}`) in
`arXiv:2110.11706v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lemma `\ref{op}` (2) nullity equality (`erratum_op_nullity_counterexample`)**:
   For `A = !![0, 1; 0, 0]` and `X₀ = 1 > 0`, `S_A(X₀) = diag(1, 0) ≥ 0` has nullity `1`, whereas
   `A` is Lyapunov stable (`ρ(A) = 0`) with `0` unimodular eigenvalues.
2. **Lemma `\ref{op1}` (2) multi-block `ρ(J) = 1` (`erratum_op1_multiblock_counterexample`)**:
   For `J = J₁(1) ⊕ J₁(1) = I₂` and `X_p = diag(1, 0) ≥ 0`, `S_J(X_p) = 0` yet `X_p ≠ x e₂ e₂ᵀ`.
3. **Corollary `\ref{thm:pd1}` (2) boundary `ρ(Aᴴ A) = 1`
   (`erratum_pd1_boundary_counterexample`)**:
   For `n = 1, A = 1, G = 0, H = 1`, `ρ(Aᴴ A) = 1`, yet `dareSuperSet A G H = ∅` and
   `R_d(X) = 1 + X` has no fixed point (strict `ρ(Aᴴ A) < 1` is needed when `G` is singular).
4. **Corollary `\ref{thm:pdd}` Lyapunov stability of `T_{X_⋆}`
   (`erratum_pdd_not_lyap_counterexample`, `erratum_pdd_nonzeroH_counterexample`)**:
   For `H = 0` (`A = 2, G = 1, X_+ = 3, X_⋆ = 0`) and `H ≠ 0` (`A = diag(2, 0), G = diag(1, 0),`
   `H = diag(0, 1), X_+ = diag(3, 1), X_⋆ = diag(0, 1)`), `X_+ > 0` solves the DARE, yet `T_{X_⋆}`
   has eigenvalue `2` (`T_{X_+}`, not `T_{X_⋆}`, is Lyapunov stable).
5. **Theorem `\ref{solution}` sharpness for `H ≠ 0` (`erratum_solution_zeroH_counterexample`)**:
   For `n = 1, A = 2, G = 1, H = 0`, `dareSuperSet A G H` is nonempty (`3 ∈ ℝ_≥`), `X_⋆ = 0`,
   and `σ(T_0) ∩ 𝔻 = ∅`, showing why `Theorem \ref{solution}` requires `H ≠ 0` for its rate bound.
6. **Theorem `\ref{pre}` (1b)–(1d) continuity (`erratum_pre_discontinuous_counterexample`)**:
   A `1 × 1` Hermitian order-preserving operator `F` (`f(x) = x/2 + 1/4` for `x < 1/2`, else `1`)
   maps `X₂ = 0, X₁ = 1` with `X₂ ≤ F X₂`, `F X₁ ≤ X₁`, yet `F^[k] X₂ → (1/2 : ℂ) • 1` while
   `F ((1/2 : ℂ) • 1) ≠ (1/2 : ℂ) • 1`.
7. **Lemma `\ref{op1}` (1) & (2) multi-block `ρ(J) > 1`
   (`erratum_op1_mixed_block_counterexample`)**:
   For `J = diag(2, 0)` (`ρ(J) = 2 > 1`) and `X_p = diag(0, 1) ≥ 0`, `S_J(X_p) = X_p ≥ 0`, yet
   `S_J(X_p) ≠ 0` and `X_p ≠ 0`.
8. **Scalar `Remark` (`erratum_scalar_remark_counterexample`)**:
   For `n = 1, g = 1, a = 1/2`, `X₂ = -3/4` is not PSD; for `n = 1, g = 1, a = -2`, `X₂ = 3 ≥ 0`
   solves the DARE, yet `closedLoop A G X₂ = -1/2 • 1 ≠ (‖a‖⁻¹ : ℂ) • 1`.
9. **Theorem `\ref{lem:conv}` AFPI exponent (`erratum_afpi_exponent_counterexample`)**:
   For `n = 1, A = !![(1/2 : ℂ)], G = 0, H = 1, r = 2`, `X_⋆ = (4/3 : ℂ) • 1` and
   `stableSpecMaxSq (closedLoop A G X_⋆) = 1/4`, yet `afpiSeq A G H 2 1 ≠ dareIter A G H H (2^1)`
   and `limsup_{k → ∞} ‖afpiSeq A G H 2 k - X_⋆‖ ^ (1 / 2^k) = 1/2 > 1/4`.

## Main declarations

* `Papers.arxiv_2110_11706.erratum_op_nullity_counterexample`
* `Papers.arxiv_2110_11706.erratum_op1_multiblock_counterexample`
* `Papers.arxiv_2110_11706.erratum_pd1_boundary_counterexample`
* `Papers.arxiv_2110_11706.erratum_pdd_not_lyap_counterexample`
* `Papers.arxiv_2110_11706.erratum_pdd_nonzeroH_counterexample`
* `Papers.arxiv_2110_11706.erratum_solution_zeroH_counterexample`
* `Papers.arxiv_2110_11706.erratum_pre_discontinuous_counterexample`
* `Papers.arxiv_2110_11706.erratum_op1_mixed_block_counterexample`
* `Papers.arxiv_2110_11706.erratum_scalar_remark_counterexample`
* `Papers.arxiv_2110_11706.erratum_afpi_exponent_counterexample`

## Source correspondence

Corresponds to errata analysis of `CDARE_by_Chiang_1009_revise.tex`
(`arXiv:2110.11706v1`, 2021-10-22):
* Theorem `\ref{pre}` (1b)–(1d) (lines 342–349): `erratum_pre_discontinuous_counterexample`.
* Lemma `\ref{op}` (2) (line 497, Appendix line 1377): `erratum_op_nullity_counterexample`.
* Lemma `\ref{op1}` (1) & (2) (lines 525–529): `erratum_op1_multiblock_counterexample`,
  `erratum_op1_mixed_block_counterexample`.
* Corollary `\ref{thm:pd1}` (2) (line 597): `erratum_pd1_boundary_counterexample`.
* Theorem `\ref{solution}` (lines 924–930, sharpness for `H ≠ 0`):
  `erratum_solution_zeroH_counterexample`.
* Scalar `Remark` (line 967): `erratum_scalar_remark_counterexample`.
* Corollary `\ref{thm:pdd}` (line 973): `erratum_pdd_not_lyap_counterexample`,
  `erratum_pdd_nonzeroH_counterexample`.
* Theorem `\ref{lem:conv}` (lines 1123 & 1130): `erratum_afpi_exponent_counterexample`.

## Formalization notes

Documents and proves concrete counterexamples to the eight source discrepancies listed above
(plus the
`H ≠ 0` sharpness witness for `Theorem \ref{solution}`) in `arXiv:2110.11706v1`.
-/

public section

open Filter Matrix
open scoped Topology ENNReal NNReal MatrixOrder ComplexOrder

namespace Papers.arxiv_2110_11706

/-! ### Private Diagonal and Spectral Evaluation Helpers -/

private lemma inv_diagonal_of_ne_zero {n : ℕ} {v : Fin n → ℂ} (hv : ∀ i, v i ≠ 0) :
    (Matrix.diagonal v)⁻¹ = Matrix.diagonal (fun i ↦ (v i)⁻¹) := by
  let u : (Fin n → ℂ)ˣ :=
    ⟨v, fun i ↦ (v i)⁻¹, funext fun i ↦ mul_inv_cancel₀ (hv i),
      funext fun i ↦ inv_mul_cancel₀ (hv i)⟩
  change (Matrix.diagonal (u : Fin n → ℂ))⁻¹ = Matrix.diagonal (↑u⁻¹ : Fin n → ℂ)
  rw [Matrix.inv_diagonal, Ring.inverse_unit]

private lemma dareOp_diagonal {n : ℕ} (a g h x : Fin n → ℂ)
    (hu : ∀ i, 1 + g i * x i ≠ 0) :
    dareOp (Matrix.diagonal a) (Matrix.diagonal g) (Matrix.diagonal h) (Matrix.diagonal x) =
      Matrix.diagonal (fun i ↦ h i + star (a i) * x i * (1 + g i * x i)⁻¹ * a i) := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal g * Matrix.diagonal x =
      Matrix.diagonal (fun i ↦ 1 + g i * x i) := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, ← Matrix.diagonal_add]
  rw [dareOp_def, Matrix.diagonal_conjTranspose, h1, inv_diagonal_of_ne_zero hu,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_add]
  rfl

private lemma closedLoop_diagonal {n : ℕ} (a g x : Fin n → ℂ)
    (hu : ∀ i, 1 + g i * x i ≠ 0) :
    closedLoop (Matrix.diagonal a) (Matrix.diagonal g) (Matrix.diagonal x) =
      Matrix.diagonal (fun i ↦ (1 + g i * x i)⁻¹ * a i) := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal g * Matrix.diagonal x =
      Matrix.diagonal (fun i ↦ 1 + g i * x i) := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, ← Matrix.diagonal_add]
  rw [closedLoop_def, h1, inv_diagonal_of_ne_zero hu, Matrix.diagonal_mul_diagonal]

private lemma le_dareOp_of_posSemidef {n : ℕ} {A G H S : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hS : S.PosSemidef) :
    H ≤ dareOp A G H S := by
  rw [Matrix.le_iff, dareOp_def, add_sub_cancel_left, Matrix.mul_assoc Aᴴ S (1 + G * S)⁻¹]
  exact (posSemidef_mul_one_add_mul_inv hG hS).conjTranspose_mul_mul_same A

private lemma fin_one_eq_diagonal (c : ℂ) (M : Matrix (Fin 1) (Fin 1) ℂ) (h : M 0 0 = c) :
    M = Matrix.diagonal (fun _ : Fin 1 ↦ c) := by
  ext i j; fin_cases i; fin_cases j; simpa using h

private lemma two_le_spectralRadius_of_two_mem {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (h2 : (2 : ℂ) ∈ spectrum ℂ T) :
    (2 : ℝ≥0∞) ≤ spectralRadius ℂ T := by
  rw [spectralRadius_eq_of_unital]
  have hle := le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ T) ↦ (‖k‖₊ : ℝ≥0∞)) (2 : ℂ) h2
  have hnorm : (‖(2 : ℂ)‖₊ : ℝ≥0∞) = 2 := by
    have hn : ‖(2 : ℂ)‖₊ = (2 : ℝ≥0) := by ext; norm_num
    rw [hn]; norm_cast
  rwa [hnorm] at hle

/-! ### 1. Counterexample to Lemma `\ref{op}` (2) Nullity Equality -/

/-- **Counterexample to Lemma `\ref{op}` (2) (nullity equality, `arXiv:2110.11706v1`, L497/L1377)**:
for `A = !![0, 1; 0, 0]` and `X₀ = I₂`, `X₀` is positive definite, `S_A(X₀) = diag(1, 0)` is
positive semidefinite, and `A` is discrete-time Lyapunov stable with zero unimodular eigenvalues
(`(A.charpoly.roots.filter (‖·‖ = 1)).card = 0`), yet `nullity(S_A(X₀)) = 1 ≠ 0`. -/
theorem erratum_op_nullity_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let X₀ : Matrix (Fin 2) (Fin 2) ℂ := 1
    X₀.PosDef ∧
      (steinOp A X₀).PosSemidef ∧
      isDiscreteLyapStable A ∧
      (A.charpoly.roots.filter (fun z : ℂ ↦ ‖z‖ = 1)).card = 0 ∧
      Module.finrank ℂ (LinearMap.ker (steinOp A X₀).mulVecLin) = 1 := by
  intro A X₀
  have hstein : steinOp A X₀ = Matrix.diagonal ![(1 : ℂ), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [steinOp_apply, A, X₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hchar : A.charpoly = Polynomial.X ^ 2 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [Matrix.charmatrix, A]
    ring
  have hspec : spectrum ℂ A = {0} := by
    ext μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot.def,
      Polynomial.eval_pow, Polynomial.eval_X, sq_eq_zero_iff, Set.mem_singleton_iff]
  have hpsd : (steinOp A X₀).PosSemidef := by
    rw [hstein, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hlyap : isDiscreteLyapStable A := by
    rw [isDiscreteLyapStable_iff]
    refine ⟨?_, fun μ hμ hnorm ↦ ?_⟩
    · rw [spectralRadius_eq_of_unital, hspec]
      simp
    · rw [hspec, Set.mem_singleton_iff] at hμ
      subst hμ
      norm_num at hnorm
  have hroots : (A.charpoly.roots.filter (fun z : ℂ ↦ ‖z‖ = 1)).card = 0 := by
    rw [hchar, Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro z hz
    have hroot : Polynomial.IsRoot ((Polynomial.X : Polynomial ℂ) ^ 2) z :=
      Polynomial.isRoot_of_mem_roots hz
    rw [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_X, sq_eq_zero_iff] at hroot
    subst hroot
    norm_num
  have hker : Module.finrank ℂ (LinearMap.ker (steinOp A X₀).mulVecLin) = 1 := by
    let e₁ : Fin 2 → ℂ := ![0, 1]
    have he₁ : e₁ ≠ 0 := by
      intro h
      have h1 := congr_fun h 1
      norm_num [e₁] at h1
    have hker_eq : LinearMap.ker (steinOp A X₀).mulVecLin = Submodule.span ℂ {e₁} := by
      rw [hstein]
      ext v
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
      constructor
      · intro hv
        have hv0 : v 0 = 0 := by
          have h0 := congr_fun hv 0
          rwa [Matrix.mulVec_diagonal, Matrix.cons_val_zero, one_mul, Pi.zero_apply] at h0
        refine ⟨v 1, ?_⟩
        ext i; fin_cases i <;> simp [e₁, hv0]
      · rintro ⟨c, rfl⟩
        ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal, e₁]
    rw [hker_eq, finrank_span_singleton he₁]
  exact ⟨PosDef.one, hpsd, hlyap, hroots, hker⟩

/-! ### 2. Counterexample to Lemma `\ref{op1}` (2) Multi-Block Jordan Matrix -/

/-- **Counterexample to Lemma `\ref{op1}` (2) (multi-block Jordan matrix, `arXiv:2110.11706v1`,
L528)**: for the two-block Jordan canonical matrix `J = J₁(1) ⊕ J₁(1) = I₂` and
`X_p = diag(1, 0)`, one has `ρ(J) = 1`, `X_p ≥ 0`, `X_p ≠ 0`, and `S_J(X_p) = 0`, yet
`X_p ≠ x e₂ e₂ᵀ` for every `x ∈ ℂ`. -/
theorem erratum_op1_multiblock_counterexample :
    let J : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.jordanNormalMatrix (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) rfl
    let X_p : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    spectralRadius ℂ J = 1 ∧
      X_p.PosSemidef ∧
      X_p ≠ 0 ∧
      steinOp J X_p = 0 ∧
      ∀ x : ℂ, X_p ≠ Matrix.of (fun i j : Fin 2 ↦ if i.val + 1 = 2 ∧ j.val + 1 = 2 then x else 0) :=
  by
  intro J X_p
  have hblock : (fun _ : Fin 2 ↦ Matrix.upperJordanBlock 1 (1 : ℂ)) =
      fun _ : Fin 2 ↦ algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) 1 := by
    funext k; ext i j; fin_cases i; fin_cases j; simp
  have hJ : J = 1 := by
    refine (Matrix.jordanNormalMatrix_def (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ (1 : ℂ))
      (by decide : ∑ _ : Fin 2, 1 = 2)).trans ?_
    rw [hblock, Matrix.sigmaBlockDiag_algebraMap, map_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hJ, spectrum.spectralRadius_one]
  · rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  · intro h0; have h00 := congr_fun (congr_fun h0 0) 0; norm_num [X_p] at h00
  · rw [steinOp_def, hJ, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, sub_self]
  · intro x hx; have h00 := congr_fun (congr_fun hx 0) 0; norm_num [X_p] at h00

/-! ### 3. Counterexample to Corollary `\ref{thm:pd1}` (2) at Boundary `ρ(Aᴴ A) = 1` -/

/-- **Counterexample to Corollary `\ref{thm:pd1}` (2) (boundary `ρ(Aᴴ A) = 1`,
`arXiv:2110.11706v1`, L597)**: for `n = 1`, `A = 1`, `G = 0` (singular PSD), and `H = 1 ≥ 0`,
one has `ρ(Aᴴ A) = 1`, yet `dareSuperSet A G H = ∅` and `dareOp A G H X ≠ X` for all `X`. -/
theorem erratum_pd1_boundary_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    let G : Matrix (Fin 1) (Fin 1) ℂ := 0
    let H : Matrix (Fin 1) (Fin 1) ℂ := 1
    G.PosSemidef ∧
      ¬ IsUnit G ∧
      H.PosSemidef ∧
      spectralRadius ℂ (Aᴴ * A) = 1 ∧
      dareSuperSet A G H = ∅ ∧
      ∀ X : Matrix (Fin 1) (Fin 1) ℂ, dareOp A G H X ≠ X := by
  intro A G H
  have hdare : ∀ X : Matrix (Fin 1) (Fin 1) ℂ, dareOp A G H X = 1 + X := fun X ↦ by
    rw [dareOp_def]; simp [A, G, H]
  refine ⟨PosSemidef.zero, not_isUnit_zero, PosSemidef.one, ?_, ?_, ?_⟩
  · simp [A, spectrum.spectralRadius_one]
  · rw [Set.eq_empty_iff_forall_notMem]
    intro X hX
    rw [mem_dareSuperSet_iff, hdare X, Matrix.le_iff] at hX
    have hsub : X - (1 + X) = (-1 : Matrix (Fin 1) (Fin 1) ℂ) := by abel
    rw [hsub] at hX
    have hdiag := hX.2.diag_nonneg (i := 0)
    norm_num at hdiag
  · intro X hX
    rw [hdare X] at hX
    have h00 := congr_fun (congr_fun hX 0) 0
    simp at h00

/-! ### 4. Counterexamples to Corollary `\ref{thm:pdd}` on Lyapunov Stability of `T_{X_⋆}` -/

/-- **Counterexample to Corollary `\ref{thm:pdd}` (`H = 0` scalar case, `arXiv:2110.11706v1`,
L973)**: for `n = 1`, `A = 2`, `G = 1`, `H = 0`, `X_+ = 3` is a positive definite DARE solution
and `X_⋆ = 0` is the minimal positive semidefinite DARE solution, yet `T_{X_⋆} = 2` satisfies
`2 ≤ ρ(T_{X_⋆})` and is not discrete-time Lyapunov stable. -/
theorem erratum_pdd_not_lyap_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℂ := 2
    let G : Matrix (Fin 1) (Fin 1) ℂ := 1
    let H : Matrix (Fin 1) (Fin 1) ℂ := 0
    let Xplus : Matrix (Fin 1) (Fin 1) ℂ := 3
    let Xstar : Matrix (Fin 1) (Fin 1) ℂ := 0
    G.PosSemidef ∧
      H.PosSemidef ∧
      Xplus.PosDef ∧
      dareOp A G H Xplus = Xplus ∧
      Xstar.PosSemidef ∧
      dareOp A G H Xstar = Xstar ∧
      (∀ S : Matrix (Fin 1) (Fin 1) ℂ, S.PosSemidef → dareOp A G H S = S → Xstar ≤ S) ∧
      (2 : ℝ≥0∞) ≤ spectralRadius ℂ (closedLoop A G Xstar) ∧
      ¬ isDiscreteLyapStable (closedLoop A G Xstar) := by
  intro A G H Xplus Xstar
  have hA : A = Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℂ)) := fin_one_eq_diagonal 2 A rfl
  have hG : G = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℂ)) := fin_one_eq_diagonal 1 G rfl
  have hH : H = Matrix.diagonal (fun _ : Fin 1 ↦ (0 : ℂ)) := fin_one_eq_diagonal 0 H rfl
  have hXp : Xplus = Matrix.diagonal (fun _ : Fin 1 ↦ (3 : ℂ)) := fin_one_eq_diagonal 3 Xplus rfl
  have hXs : Xstar = Matrix.diagonal (fun _ : Fin 1 ↦ (0 : ℂ)) := fin_one_eq_diagonal 0 Xstar rfl
  have hsol_plus : dareOp A G H Xplus = Xplus := by
    rw [hA, hG, hH, hXp, dareOp_diagonal _ _ _ _ (fun _ ↦ by norm_num)]
    congr 1; ext i; norm_num
  have hsol_star : dareOp A G H Xstar = Xstar := by
    rw [hA, hG, hH, hXs, dareOp_diagonal _ _ _ _ (fun _ ↦ by norm_num)]
    congr 1; ext i; norm_num
  have hT : closedLoop A G Xstar = Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℂ)) := by
    rw [hA, hG, hXs, closedLoop_diagonal _ _ _ (fun _ ↦ by norm_num)]
    congr 1; ext i; norm_num
  have h2mem : (2 : ℂ) ∈ spectrum ℂ (closedLoop A G Xstar) := by
    rw [hT, spectrum_diagonal]; exact ⟨0, rfl⟩
  have hsr : (2 : ℝ≥0∞) ≤ spectralRadius ℂ (closedLoop A G Xstar) :=
    two_le_spectralRadius_of_two_mem h2mem
  have hnot_lyap : ¬ isDiscreteLyapStable (closedLoop A G Xstar) := by
    rw [isDiscreteLyapStable_iff]
    rintro ⟨hle, -⟩
    have h2le1 : (2 : ℝ≥0∞) ≤ 1 := hsr.trans hle
    norm_num at h2le1
  refine ⟨PosSemidef.one, PosSemidef.zero, PosDef.ofNat 3, hsol_plus, PosSemidef.zero,
    hsol_star, ?_, hsr, hnot_lyap⟩
  intro S hS _
  exact Matrix.nonneg_iff_posSemidef.mpr hS

/-- **Counterexample to Corollary `\ref{thm:pdd}` with `H ≠ 0` (`arXiv:2110.11706v1`, L973)**:
for `n = 2`, `A = diag(2, 0)`, `G = diag(1, 0)`, and `H = diag(0, 1) ≠ 0`, `X_+ = diag(3, 1)` is
a positive definite DARE solution and `X_⋆ = diag(0, 1)` is the minimal positive semidefinite
DARE solution, yet `T_{X_⋆} = diag(2, 0)` has `2 ∈ σ(T_{X_⋆})`, so `¬ ρ(T_{X_⋆}) ≤ 1` and
`T_{X_⋆}` is not discrete-time Lyapunov stable. -/
theorem erratum_pdd_nonzeroH_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 0]
    let G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
    let Xplus : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![3, 1]
    let Xstar : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
    G.PosSemidef ∧
      H.PosSemidef ∧
      H ≠ 0 ∧
      Xplus.PosDef ∧
      dareOp A G H Xplus = Xplus ∧
      Xstar.PosSemidef ∧
      dareOp A G H Xstar = Xstar ∧
      (∀ S : Matrix (Fin 2) (Fin 2) ℂ, S.PosSemidef → dareOp A G H S = S → Xstar ≤ S) ∧
      (2 : ℂ) ∈ spectrum ℂ (closedLoop A G Xstar) ∧
      ¬ spectralRadius ℂ (closedLoop A G Xstar) ≤ 1 ∧
      ¬ isDiscreteLyapStable (closedLoop A G Xstar) := by
  intro A G H Xplus Xstar
  have hG_psd : G.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hH_psd : H.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hH_ne : H ≠ 0 := by
    intro h0; have h11 := congr_fun (congr_fun h0 1) 1; norm_num [H] at h11
  have hXp_pd : Xplus.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hsol_plus : dareOp A G H Xplus = Xplus := by
    rw [dareOp_diagonal _ _ _ _ (fun i ↦ by fin_cases i <;> norm_num)]
    congr 1; ext i; fin_cases i <;> norm_num
  have hsol_star : dareOp A G H Xstar = Xstar := by
    rw [dareOp_diagonal _ _ _ _ (fun i ↦ by fin_cases i <;> norm_num)]
    congr 1; ext i; fin_cases i <;> norm_num
  have hT : closedLoop A G Xstar = Matrix.diagonal ![(2 : ℂ), 0] := by
    rw [closedLoop_diagonal _ _ _ (fun i ↦ by fin_cases i <;> norm_num)]
    congr 1; ext i; fin_cases i <;> norm_num
  have h2mem : (2 : ℂ) ∈ spectrum ℂ (closedLoop A G Xstar) := by
    rw [hT, spectrum_diagonal]; exact ⟨0, rfl⟩
  have hsr_not_le : ¬ spectralRadius ℂ (closedLoop A G Xstar) ≤ 1 := by
    intro hle
    have h2le1 : (2 : ℝ≥0∞) ≤ 1 := (two_le_spectralRadius_of_two_mem h2mem).trans hle
    norm_num at h2le1
  have hnot_lyap : ¬ isDiscreteLyapStable (closedLoop A G Xstar) := by
    rw [isDiscreteLyapStable_iff]
    rintro ⟨hle, -⟩
    exact hsr_not_le hle
  refine ⟨hG_psd, hH_psd, hH_ne, hXp_pd, hsol_plus, hH_psd, hsol_star, ?_,
    h2mem, hsr_not_le, hnot_lyap⟩
  intro S hS hsolS
  have hle : H ≤ dareOp A G H S := le_dareOp_of_posSemidef hG_psd hS
  rwa [hsolS] at hle

/-! ### 5. Sharpness Witness for `H ≠ 0` in Theorem `\ref{solution}` -/

/-- **Sharpness witness for `H ≠ 0` in Theorem `\ref{solution}` (`arXiv:2110.11706v1`,
L924–930)**: shows why `Theorem \ref{solution}` requires `H ≠ 0` (as noted on L930, when `H = 0`
one has `X_⋆ = 0` and `T_{X_⋆} = A`). For `n = 1`, `A = 2`, `G = 1`, `H = 0`, `dareSuperSet A G H`
is nonempty (`3 ∈ dareSuperSet A G H`), `0` solves `dareOp A G H 0 = 0`, and `σ(T_0) = {2}` has
empty intersection with the open unit disk `{z | ‖z‖ < 1}` (`∀ z ∈ σ(T_0), 1 ≤ ‖z‖`). -/
theorem erratum_solution_zeroH_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℂ := 2
    let G : Matrix (Fin 1) (Fin 1) ℂ := 1
    let H : Matrix (Fin 1) (Fin 1) ℂ := 0
    G.PosSemidef ∧
      H.PosSemidef ∧
      (3 : Matrix (Fin 1) (Fin 1) ℂ) ∈ dareSuperSet A G H ∧
      (dareSuperSet A G H).Nonempty ∧
      dareOp A G H 0 = 0 ∧
      spectrum ℂ (closedLoop A G 0) = {2} ∧
      {z ∈ spectrum ℂ (closedLoop A G 0) | ‖z‖ < 1} = ∅ ∧
      ∀ z ∈ spectrum ℂ (closedLoop A G 0), 1 ≤ ‖z‖ := by
  intro A G H
  have hA : A = Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℂ)) := fin_one_eq_diagonal 2 A rfl
  have hG : G = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℂ)) := fin_one_eq_diagonal 1 G rfl
  have hH : H = Matrix.diagonal (fun _ : Fin 1 ↦ (0 : ℂ)) := fin_one_eq_diagonal 0 H rfl
  have h3 : (3 : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.diagonal (fun _ : Fin 1 ↦ (3 : ℂ)) :=
    fin_one_eq_diagonal 3 3 rfl
  have h0 : (0 : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.diagonal (fun _ : Fin 1 ↦ (0 : ℂ)) :=
    fin_one_eq_diagonal 0 0 rfl
  have hdare3 : dareOp A G H 3 = 3 := by
    rw [hA, hG, hH, h3, dareOp_diagonal _ _ _ _ (fun _ ↦ by norm_num)]
    congr 1; ext i; norm_num
  have hmem3 : (3 : Matrix (Fin 1) (Fin 1) ℂ) ∈ dareSuperSet A G H := by
    rw [mem_dareSuperSet_iff, hdare3]
    exact ⟨PosSemidef.ofNat 3, le_rfl⟩
  have hdare0 : dareOp A G H 0 = 0 := by
    rw [hA, hG, hH, h0, dareOp_diagonal _ _ _ _ (fun _ ↦ by norm_num)]
    congr 1; ext i; norm_num
  have hspec : spectrum ℂ (closedLoop A G 0) = {2} := by
    have hT : closedLoop A G 0 = Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℂ)) := by
      rw [hA, hG, h0, closedLoop_diagonal _ _ _ (fun _ ↦ by norm_num)]
      congr 1; ext i; norm_num
    rw [hT, spectrum_diagonal]
    ext z; simp
  have hempty : {z ∈ spectrum ℂ (closedLoop A G 0) | ‖z‖ < 1} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz, hlt⟩
    rw [hspec, Set.mem_singleton_iff] at hz
    subst hz; norm_num at hlt
  have hge1 : ∀ z ∈ spectrum ℂ (closedLoop A G 0), 1 ≤ ‖z‖ := by
    intro z hz
    rw [hspec, Set.mem_singleton_iff] at hz
    subst hz; norm_num
  exact ⟨PosSemidef.one, PosSemidef.zero, hmem3, ⟨3, hmem3⟩, hdare0, hspec, hempty, hge1⟩

/-! ### 6. Counterexample to Theorem `\ref{pre}` (1b)–(1d) without Continuity -/

private lemma real_smul_one_le_of_le {r s : ℝ} (hrs : r ≤ s) :
    ((r : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ≤ ((s : ℝ) : ℂ) • 1 := by
  rw [Matrix.le_iff, ← sub_smul,
    show ((s : ℝ) : ℂ) - ((r : ℝ) : ℂ) = (((s - r : ℝ) : ℂ)) by push_cast; ring,
    Matrix.smul_one_eq_diagonal, Matrix.posSemidef_diagonal_iff]
  exact fun _ ↦ Complex.zero_le_real.mpr (sub_nonneg.mpr hrs)

/-- **Counterexample to Theorem `\ref{pre}` (1b)–(1d) without continuity on `[X₂, X₁]`
(`arXiv:2110.11706v1`, L342–349)**: for the `1 × 1` Hermitian order-preserving operator
`F(X) = f((X 0 0).re) • 1` with `f(x) = x / 2 + 1 / 4` (`x < 1 / 2`) and `f(x) = 1` (`x ≥ 1 / 2`),
`X₂ = 0` and `X₁ = 1` satisfy `X₂ ≤ X₁`, `X₂ ≤ F X₂`, and `F X₁ ≤ X₁`, and `F^[k] X₂` increases
to `(1 / 2 : ℂ) • 1`, yet `F ((1 / 2 : ℂ) • 1) ≠ (1 / 2 : ℂ) • 1`. -/
theorem erratum_pre_discontinuous_counterexample :
    let f : ℝ → ℝ := fun x ↦ if x < 1 / 2 then x / 2 + 1 / 4 else 1
    let F : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ :=
      fun X ↦ ((f (X 0 0).re : ℝ) : ℂ) • 1
    let X₂ : Matrix (Fin 1) (Fin 1) ℂ := 0
    let X₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
    Set.MapsTo F {X | X.IsHermitian} {X | X.IsHermitian} ∧
      MonotoneOn F {X | X.IsHermitian} ∧
      X₂.IsHermitian ∧
      X₁.IsHermitian ∧
      X₂ ≤ X₁ ∧
      X₂ ≤ F X₂ ∧
      F X₁ ≤ X₁ ∧
      (∀ k, F^[k] X₂ ≤ F^[k + 1] X₂) ∧
      Tendsto (fun k ↦ F^[k] X₂) atTop (𝓝 ((1 / 2 : ℂ) • 1)) ∧
      F ((1 / 2 : ℂ) • 1) ≠ (1 / 2 : ℂ) • 1 := by
  intro f F X₂ X₁
  have hf_mono : Monotone f := fun x y hxy ↦ by dsimp only [f]; split_ifs <;> linarith
  have hmaps : Set.MapsTo F {X | X.IsHermitian} {X | X.IsHermitian} := fun X _ ↦
    Matrix.IsHermitian.ext fun i j ↦ by fin_cases i; fin_cases j; simp [F]
  have hmono : MonotoneOn F {X | X.IsHermitian} := fun X _ Y _ hXY ↦ by
    have hdiag : (0 : ℂ) ≤ (Y - X) 0 0 := (Matrix.le_iff.mp hXY).diag_nonneg
    have h0 := (Complex.le_def.mp hdiag).1
    simp only [Complex.zero_re, Matrix.sub_apply, Complex.sub_re] at h0
    exact real_smul_one_le_of_le (hf_mono (by linarith))
  have hX₂_sub : X₂ ≤ F X₂ := by
    have h00 : (X₂ 0 0).re = 0 := by simp [X₂]
    have hFX₂ : F X₂ = ((1 / 4 : ℝ) : ℂ) • 1 := by
      dsimp only [F]; rw [h00]; dsimp only [f]
      split_ifs with h
      · norm_num
      · exact absurd (by norm_num) h
    rw [hFX₂, show X₂ = ((0 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) by simp [X₂]]
    exact real_smul_one_le_of_le (by norm_num)
  have hX₁_sup : F X₁ ≤ X₁ := by
    have h11 : (X₁ 0 0).re = 1 := by simp [X₁]
    have hFX₁ : F X₁ = 1 := by
      dsimp only [F]; rw [h11]; dsimp only [f]
      split_ifs with h
      · exact absurd h (by norm_num)
      · simp
    rw [hFX₁]
  let xk : ℕ → ℝ := fun k ↦ 1 / 2 - (1 / 2 : ℝ) ^ (k + 1)
  have hxk_lt (k : ℕ) : xk k < 1 / 2 := by
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    dsimp only [xk]; linarith
  have hiter (k : ℕ) : F^[k] X₂ = ((xk k : ℝ) : ℂ) • 1 := by
    induction k with
    | zero => simp [xk, X₂]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      have hre : ((((xk k : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0).re = xk k := by simp
      dsimp only [F]
      rw [hre]
      dsimp only [f]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hxk_lt k) h]
      congr 1; norm_cast; dsimp only [xk]; rw [pow_succ]; ring
  have hinc : ∀ k, F^[k] X₂ ≤ F^[k + 1] X₂ := fun k ↦ by
    rw [hiter k, hiter (k + 1)]
    refine real_smul_one_le_of_le ?_
    have hp : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    dsimp only [xk]; linarith
  have hlim : Tendsto (fun k ↦ F^[k] X₂) atTop (𝓝 ((1 / 2 : ℂ) • 1)) := by
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have hxk_lim : Tendsto xk atTop (𝓝 (1 / 2 : ℝ)) := by
      simpa [xk] using tendsto_const_nhds.sub hpow
    have hmat := (Complex.continuous_ofReal.tendsto _ |>.comp hxk_lim).smul_const
      (1 : Matrix (Fin 1) (Fin 1) ℂ)
    rw [show (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = (1 / 2 : ℂ) • 1 by
      norm_num] at hmat
    exact hmat.congr fun k ↦ (hiter k).symm
  have hnotfix : F ((1 / 2 : ℂ) • 1) ≠ (1 / 2 : ℂ) • 1 := fun heq ↦ by
    have h00 := congr_fun (congr_fun heq 0) 0
    dsimp only [F, f] at h00
    simp at h00
  exact ⟨hmaps, hmono, isHermitian_zero, isHermitian_one,
    Matrix.nonneg_iff_posSemidef.mpr PosSemidef.one, hX₂_sub, hX₁_sup, hinc, hlim, hnotfix⟩

/-! ### 7. Counterexample to Lemma `\ref{op1}` (1) & (2) for Multi-Block `ρ(J) > 1` -/

/-- **Counterexample to Lemma `\ref{op1}` (1) & (2) with `ρ(J) > 1` (`arXiv:2110.11706v1`,
L525–529)**: for `J = J₁(2) ⊕ J₁(0) = diag(2, 0)` and `X_p = diag(0, 1)`, one has `ρ(J) = 2 > 1`,
`X_p ≥ 0`, and `S_J(X_p) = X_p ≥ 0`, yet `S_J(X_p) ≠ 0` and `X_p ≠ 0`. -/
theorem erratum_op1_mixed_block_counterexample :
    let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 : ℂ), 0]
    let X_p : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(0 : ℂ), 1]
    J = Matrix.jordanNormalMatrix (fun _ : Fin 2 ↦ 1) ![(2 : ℂ), 0] rfl ∧
      spectralRadius ℂ J = 2 ∧
      (1 : ℝ≥0∞) < spectralRadius ℂ J ∧
      X_p.PosSemidef ∧
      (steinOp J X_p).PosSemidef ∧
      steinOp J X_p ≠ 0 ∧
      X_p ≠ 0 := by
  intro J X_p
  have hJ_jnf : J = Matrix.jordanNormalMatrix (fun _ : Fin 2 ↦ 1) ![(2 : ℂ), 0] rfl := by
    let r : Fin 2 → ℕ := fun _ ↦ 1
    let hsum : ∑ i, r i = 2 := rfl
    let e : (Σ i : Fin 2, Fin (r i)) ≃ Fin 2 := finSigmaFinEquiv.trans (finCongr hsum)
    ext a b
    obtain ⟨⟨k₁, i₁⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨k₂, i₂⟩, rfl⟩ := e.surjective b
    change J (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, i₂⟩)) =
      Matrix.jordanNormalMatrix r ![(2 : ℂ), 0] hsum
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, i₂⟩))
    rcases eq_or_ne k₁ k₂ with rfl | hne
    · rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_one]
      fin_cases k₁ <;> fin_cases i₁ <;> fin_cases i₂ <;> rfl
    · rw [Matrix.jordanNormalMatrix_apply_ne r ![(2 : ℂ), 0] hsum hne]
      fin_cases k₁ <;> fin_cases k₂ <;> fin_cases i₁ <;> fin_cases i₂ <;>
        first | exact absurd rfl hne | rfl
  have hspec : spectrum ℂ J = {2, 0} := by
    rw [show J = Matrix.diagonal ![(2 : ℂ), 0] from rfl, spectrum_diagonal]
    ext z; simp [or_comm]
  have hrad : spectralRadius ℂ J = 2 := by
    have h2mem : (2 : ℂ) ∈ spectrum ℂ J := by rw [hspec]; simp
    refine le_antisymm ?_ (two_le_spectralRadius_of_two_mem h2mem)
    rw [spectralRadius_eq_of_unital, hspec]
    refine iSup₂_le fun z hz ↦ ?_
    rcases hz with rfl | rfl
    · have hn : ‖(2 : ℂ)‖₊ = (2 : ℝ≥0) := by ext; norm_num
      rw [hn]; norm_cast
    · simp
  have hX_psd : X_p.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hX_ne : X_p ≠ 0 := fun h0 ↦ by
    have h11 := congr_fun (congr_fun h0 1) 1; norm_num [X_p] at h11
  have hstein : steinOp J X_p = X_p := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [steinOp_apply, J, X_p]
  refine ⟨hJ_jnf, hrad, by rw [hrad]; norm_num, hX_psd,
    by rw [hstein]; exact hX_psd, by rw [hstein]; exact hX_ne, hX_ne⟩

/-! ### 8. Counterexample to the Scalar `Remark` (`L967`) -/

/-- **Counterexample to the scalar `Remark` (`arXiv:2110.11706v1`, L967)**:
1. For `n = 1`, `g = 1`, `a = 1/2`, `X₂ = (‖a‖² - 1) / g = -3/4` solves `dareOp A G 0 X₂ = X₂`
   but fails `X₂.PosSemidef` (`‖a‖ < 1` is omitted in the Remark).
2. For `n = 1`, `g = 1`, `a = -2`, `X₂ = (‖a‖² - 1) / g = 3` is a PSD solution of
   `dareOp A G 0 X₂ = X₂`, yet `closedLoop A G X₂ = -1/2 • 1 ≠ ((‖a‖)⁻¹ : ℂ) • 1`. -/
theorem erratum_scalar_remark_counterexample :
    (let a₁ : ℂ := 1 / 2
    let g₁ : ℝ := 1
    let A₁ : Matrix (Fin 1) (Fin 1) ℂ := a₁ • 1
    let G₁ : Matrix (Fin 1) (Fin 1) ℂ := (g₁ : ℂ) • 1
    let X₂₁ : Matrix (Fin 1) (Fin 1) ℂ := (((‖a₁‖ ^ 2 - 1) / g₁ : ℝ) : ℂ) • 1
    G₁.PosDef ∧ X₂₁ = (-3 / 4 : ℂ) • 1 ∧ dareOp A₁ G₁ 0 X₂₁ = X₂₁ ∧ ¬ X₂₁.PosSemidef) ∧
    (let a₂ : ℂ := -2
    let g₂ : ℝ := 1
    let A₂ : Matrix (Fin 1) (Fin 1) ℂ := a₂ • 1
    let G₂ : Matrix (Fin 1) (Fin 1) ℂ := (g₂ : ℂ) • 1
    let X₂₂ : Matrix (Fin 1) (Fin 1) ℂ := (((‖a₂‖ ^ 2 - 1) / g₂ : ℝ) : ℂ) • 1
    G₂.PosDef ∧ X₂₂ = (3 : ℂ) • 1 ∧ X₂₂.PosSemidef ∧ dareOp A₂ G₂ 0 X₂₂ = X₂₂ ∧
      closedLoop A₂ G₂ X₂₂ = (-1 / 2 : ℂ) • 1 ∧ closedLoop A₂ G₂ X₂₂ ≠ ((‖a₂‖)⁻¹ : ℂ) • 1) := by
  have h0 : (0 : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.diagonal (fun _ : Fin 1 ↦ (0 : ℂ)) :=
    fin_one_eq_diagonal 0 0 rfl
  refine ⟨?_, ?_⟩
  · intro a₁ g₁ A₁ G₁ X₂₁
    have hG₁_eq : G₁ = 1 := by simp [G₁, g₁]
    have hX₂₁_eq : X₂₁ = (-3 / 4 : ℂ) • 1 := by dsimp only [X₂₁, a₁, g₁]; norm_num
    have hdare₁ : dareOp A₁ G₁ 0 X₂₁ = X₂₁ := by
      rw [show A₁ = Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 2 : ℂ)) from
          by dsimp only [A₁, a₁]; rw [Matrix.smul_one_eq_diagonal],
        show G₁ = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℂ)) from
          by rw [hG₁_eq, ← Matrix.smul_one_eq_diagonal, one_smul], h0,
        show X₂₁ = Matrix.diagonal (fun _ : Fin 1 ↦ (-3 / 4 : ℂ)) from
          by rw [hX₂₁_eq, Matrix.smul_one_eq_diagonal],
        dareOp_diagonal _ _ _ _ (fun _ ↦ by norm_num)]
      congr 1; ext i; norm_num
    have hnot_psd : ¬ X₂₁.PosSemidef := fun hpsd ↦ by
      have hdiag := hpsd.diag_nonneg (i := 0)
      rw [hX₂₁_eq] at hdiag
      have hre := (Complex.le_def.mp hdiag).1
      norm_num at hre
    exact ⟨hG₁_eq ▸ PosDef.one, hX₂₁_eq, hdare₁, hnot_psd⟩
  · intro a₂ g₂ A₂ G₂ X₂₂
    have hG₂_eq : G₂ = 1 := by simp [G₂, g₂]
    have hX₂₂_eq : X₂₂ = (3 : ℂ) • 1 := by dsimp only [X₂₂, a₂, g₂]; norm_num
    have hX₂₂_psd : X₂₂.PosSemidef := by
      rw [hX₂₂_eq, Matrix.smul_one_eq_diagonal, Matrix.posSemidef_diagonal_iff]
      intro _; norm_num
    have hA : A₂ = Matrix.diagonal (fun _ : Fin 1 ↦ (-2 : ℂ)) := by
      dsimp only [A₂, a₂]; rw [Matrix.smul_one_eq_diagonal]
    have hG : G₂ = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℂ)) := by
      rw [hG₂_eq, ← Matrix.smul_one_eq_diagonal, one_smul]
    have hX : X₂₂ = Matrix.diagonal (fun _ : Fin 1 ↦ (3 : ℂ)) := by
      rw [hX₂₂_eq, Matrix.smul_one_eq_diagonal]
    have hdare₂ : dareOp A₂ G₂ 0 X₂₂ = X₂₂ := by
      rw [hA, hG, h0, hX, dareOp_diagonal _ _ _ _ (fun _ ↦ by norm_num)]
      congr 1; ext i; norm_num
    have hcl₂ : closedLoop A₂ G₂ X₂₂ = (-1 / 2 : ℂ) • 1 := by
      rw [hA, hG, hX, closedLoop_diagonal _ _ _ (fun _ ↦ by norm_num),
        ← Matrix.smul_one_eq_diagonal]
      congr 1; norm_num
    have hne : closedLoop A₂ G₂ X₂₂ ≠ ((‖a₂‖)⁻¹ : ℂ) • 1 := fun heq ↦ by
      rw [hcl₂] at heq
      have h00 := congr_fun (congr_fun heq 0) 0; norm_num [a₂] at h00
    exact ⟨hG₂_eq ▸ PosDef.one, hX₂₂_eq, hX₂₂_psd, hdare₂, hcl₂, hne⟩

/-! ### 9. Counterexample to Theorem `\ref{lem:conv}` Unshifted Exponent (`L1123` & `L1130`) -/

private lemma inducedMatrixNorm_refl_smul_one {c : ℂ} :
    inducedMatrixNorm (LinearEquiv.refl ℂ (Fin 1 → ℂ))
      (c • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = ‖c‖ := by
  rw [inducedMatrixNorm_eq_opNorm _ _ (c • ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
    fun v ↦ by simp [Matrix.smul_mulVec]]
  simp [norm_smul]

/-- **Counterexample to Theorem `\ref{lem:conv}` unshifted exponent (`arXiv:2110.11706v1`,
L1123 & L1130)**: for `n = 1`, `A = !![(1 / 2 : ℂ)]`, `G = 0`, `H = 1`, and `r = 2`, one has
`G ≥ 0`, `H ≥ 0`, `H ≠ 0`, `(dareSuperSet A G H).Nonempty`, `X_⋆ = minimalDareSol A G H =
(4 / 3 : ℂ) • 1`, and `stableSpecMaxSq (closedLoop A G X_⋆) = 1 / 4`, yet
`afpiSeq A G H 2 1 ≠ dareIter A G H H (2 ^ 1)` (disproving L1130) and the unshifted `2^k`-th root
`limsup_{k → ∞} (inducedMatrixNorm (LinearEquiv.refl ℂ _) (afpiSeq A G H 2 k - X_⋆)) ^ (1 / 2^k)`
equals `1 / 2 > 1 / 4` (disproving L1123). -/
theorem erratum_afpi_exponent_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℂ := !![(1 / 2 : ℂ)]
    let G : Matrix (Fin 1) (Fin 1) ℂ := 0
    let H : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Xstar : Matrix (Fin 1) (Fin 1) ℂ := minimalDareSol A G H
    G.PosSemidef ∧
      H.PosSemidef ∧
      H ≠ 0 ∧
      (dareSuperSet A G H).Nonempty ∧
      Xstar = (4 / 3 : ℂ) • 1 ∧
      stableSpecMaxSq (closedLoop A G Xstar) = 1 / 4 ∧
      afpiSeq A G H 2 1 ≠ dareIter A G H H (2 ^ 1) ∧
      Filter.limsup (fun k : ℕ ↦
          (inducedMatrixNorm (LinearEquiv.refl ℂ (Fin 1 → ℂ))
            (afpiSeq A G H 2 k - Xstar)) ^ (((2 : ℝ) ^ k)⁻¹))
        Filter.atTop = 1 / 2 ∧
      stableSpecMaxSq (closedLoop A G Xstar) <
        Filter.limsup (fun k : ℕ ↦
            (inducedMatrixNorm (LinearEquiv.refl ℂ (Fin 1 → ℂ))
              (afpiSeq A G H 2 k - Xstar)) ^ (((2 : ℝ) ^ k)⁻¹))
          Filter.atTop := by
  intro A G H Xstar
  have hH_ne : H ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0; norm_num [H] at h00
  have hdare_smul (c : ℂ) :
      dareOp A G H (c • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = (1 + c / 4) • 1 := by
    rw [dareOp_def]
    simp only [G, H, Matrix.zero_mul, add_zero, inv_one, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply]; ring
  have h43_super : ((4 / 3 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ∈ dareSuperSet A G H := by
    have h43_psd : ((4 / 3 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef := by
      rw [Matrix.smul_one_eq_diagonal, Matrix.posSemidef_diagonal_iff]
      exact fun _ ↦ by norm_num [Complex.le_def]
    rw [mem_dareSuperSet_iff, hdare_smul]
    exact ⟨h43_psd, le_of_eq (by congr 1; norm_num)⟩
  have hiter_zero (m : ℕ) :
      (dareOp A G H)^[m] 0 = (((4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ m) : ℝ) : ℂ) • 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, hdare_smul]
      congr 1; push_cast; rw [pow_succ]; ring
  have hXstar : Xstar = (4 / 3 : ℂ) • 1 := by
    dsimp only [Xstar]; rw [minimalDareSol_def]; refine loewnerLim_eq_of_tendsto ?_
    have hpow : Tendsto (fun m : ℕ ↦ (1 / 4 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hcoeff : Tendsto (fun m : ℕ ↦ (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ m))
        atTop (𝓝 (4 / 3 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (4 / 3 : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow)
    have hmat := (Complex.continuous_ofReal.tendsto _ |>.comp hcoeff).smul_const
      (1 : Matrix (Fin 1) (Fin 1) ℂ)
    rw [show (((4 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = (4 / 3 : ℂ) • 1 by
      norm_num] at hmat
    exact hmat.congr fun m ↦ (hiter_zero m).symm
  have hspec : spectrum ℂ (closedLoop A G Xstar) = {1 / 2} := by
    rw [show closedLoop A G Xstar = A by rw [closedLoop_def]; simp [G],
      show A = Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 2 : ℂ)) from
        fin_one_eq_diagonal (1 / 2) A rfl, spectrum_diagonal]
    ext z; simp
  have hstab_sq : stableSpecMaxSq (closedLoop A G Xstar) = 1 / 4 := by
    rw [stableSpecMaxSq_def]
    have hset : {z ∈ spectrum ℂ (closedLoop A G Xstar) | ‖z‖ < 1} = {(1 / 2 : ℂ)} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hspec]
      exact ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, by subst hz; norm_num⟩⟩
    rw [hset, Set.image_singleton, csSup_singleton]; norm_num
  have hshift_ne : afpiSeq A G H 2 1 ≠ dareIter A G H H (2 ^ 1) := by
    have hH1 : dareOp A G H H = (5 / 4 : ℂ) • 1 := by
      have h1 := hdare_smul 1
      rw [one_smul] at h1
      change dareOp A G H 1 = (1 + 1 / 4 : ℂ) • 1 at h1
      rw [show H = (1 : Matrix (Fin 1) (Fin 1) ℂ) from rfl, h1]
      congr 1; norm_num
    rw [afpiSeq_one, show (2 ^ 1 : ℕ) = 1 + 1 by decide, dareIter_succ A G H H le_rfl,
      dareIter_one, hH1]
    intro heq
    have h00 := congr_fun (congr_fun heq 0) 0; norm_num [H] at h00
  have hlimsup : Filter.limsup (fun k : ℕ ↦
      (inducedMatrixNorm (LinearEquiv.refl ℂ (Fin 1 → ℂ))
        (afpiSeq A G H 2 k - Xstar)) ^ (((2 : ℝ) ^ k)⁻¹))
      Filter.atTop = 1 / 2 := by
    have hseq_ev : (fun k : ℕ ↦
        (inducedMatrixNorm (LinearEquiv.refl ℂ (Fin 1 → ℂ))
          (afpiSeq A G H 2 k - Xstar)) ^ (((2 : ℝ) ^ k)⁻¹)) =ᶠ[atTop]
        (fun k : ℕ ↦ (4 / 3 : ℝ) ^ (((2 : ℝ) ^ k)⁻¹) * (1 / 2 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      rw [afpiSeq_eq_dareIter_pow_sub_one PosSemidef.zero PosSemidef.one (by decide : 1 < 2) hk,
        dareIter_eq_iterate_zero A G H (Nat.one_le_pow (k - 1) 2 (by decide)), hiter_zero, hXstar,
        show ((((4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ 2 ^ (k - 1)) : ℝ) : ℂ) •
            (1 : Matrix (Fin 1) (Fin 1) ℂ)) - (4 / 3 : ℂ) • 1 =
          (((-((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ 2 ^ (k - 1)) : ℝ) : ℂ)) • 1 by
          rw [← sub_smul]; congr 1; push_cast; ring,
        inducedMatrixNorm_refl_smul_one, Complex.norm_real,
        Real.norm_of_nonpos (neg_nonpos.mpr (by positivity))]
      have hpow_eq : (1 / 4 : ℝ) ^ 2 ^ (k - 1) = (1 / 2 : ℝ) ^ 2 ^ k := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul,
          show 2 * 2 ^ (k - 1) = 2 ^ k by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']]
      rw [neg_neg, hpow_eq, Real.mul_rpow (by norm_num) (by positivity),
        show (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) by push_cast; rfl,
        Real.pow_rpow_inv_natCast (by norm_num) (by positivity)]
    have hpow_atTop : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hlim_base : Tendsto (fun k : ℕ ↦ (4 / 3 : ℝ) ^ (((2 : ℝ) ^ k)⁻¹) * (1 / 2 : ℝ))
        atTop (𝓝 (1 / 2 : ℝ)) := by
      have h1 : Tendsto (fun k : ℕ ↦ (4 / 3 : ℝ) ^ (((2 : ℝ) ^ k)⁻¹)) atTop (𝓝 1) :=
        ((Real.continuous_const_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)).tendsto' 0 1
          (Real.rpow_zero _)).comp (tendsto_inv_atTop_zero.comp hpow_atTop)
      simpa using h1.mul_const (1 / 2 : ℝ)
    exact (hlim_base.congr' hseq_ev.symm).limsup_eq
  refine ⟨PosSemidef.zero, PosSemidef.one, hH_ne, ⟨_, h43_super⟩, hXstar, hstab_sq, hshift_ne,
    hlimsup, ?_⟩
  rw [hstab_sq, hlimsup]; norm_num

end Papers.arxiv_2110_11706
