module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyue Zhang, Bingjie Li, "Exterior Point
   Method for Completely Positive Factorization", arXiv:2102.08048 (v1),
   https://arxiv.org/abs/2102.08048. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08048.Defs
public import Papers.arxiv_2102_08048.FactorizationModel
public import Papers.arxiv_2102_08048.GlobalOptimality
public import Papers.arxiv_2102_08048.StationaryOptimality
import PaperLib.Geometry.RealAlgebraic.NashGerm
import PaperLib.Geometry.RealAlgebraic.NashOneDim
import PaperLib.ModelTheory.OMinimality.Closure.CurveSelection
import PaperLib.ModelTheory.OMinimality.RealClosedField
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.RingLanguage

/-!
# Gradient–Objective Dichotomy Near Stationary Points and REPM Stopping Criteria

Formalization of Section 2.3 (`lines 467–599`, Theorem 4 `\label{thm:fdf}` and Eq. `\label{dff}`)
and Section 5.2 (`lines 1186–1225`, Algorithm 3 `\label{alg:REPM}`, `\label{opt_local}`,
`\label{opt_global}`, and multi-start probability `1 - (1 - p)^k`) of Zhenyue Zhang and Bingjie
Li, *Exterior Point Method for Completely Positive Factorization* (`arXiv:2102.08048v1`), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2102.08048».norm_mul_transpose_sub_one_sq_on_stationary`,
  `norm_negPart_sq_on_signPreservingSet`, `epmObj_eq_on_signPreservingSet_of_isStationaryPoint`,
  `epmObj_eq_on_signPreservingSet_of_mem_inter`: exact quartic neighborhood identities
  (`\label{tilde_X}`, `\label{W tilde_X}`, `\label{f:df}`).
- `Papers.«arxiv-2102.08048».epmObj_le_norm_grad_mul_dist_near`,
  `Papers.«arxiv-2102.08048».epmObj_lt_norm_grad_mul_dist_of_pos_near`: Theorem 4
  (`\label{thm:fdf}`), proved via semialgebraic curve selection and Puiseux-order asymptotics.
- `Papers.«arxiv-2102.08048».not_strict_lt_of_globalMin_near_cayley`,
  `Papers.«arxiv-2102.08048».not_ell_lower_bound_on_N_minus`: explicit $2 \times 2$
  counterexamples documenting the `0 < f(Xtilde)` guard in Theorem 4 and refuting the lower bound
  `‖ℓ(Δ)‖_F ≥ c‖Δ‖_F` on `N_-` in the source proof.
- `Papers.«arxiv-2102.08048».tendsto_norm_epmGrad_div_epmObj_zero`,
  `Papers.«arxiv-2102.08048».tendsto_norm_epmGrad_div_epmObj_atTop`: Eq. (`\label{dff}`).
- `Papers.«arxiv-2102.08048».SatisfiesREPMStopLocal`, `SatisfiesREPMStopGlobal`,
  `repmSuccessProb`: Section 5.2 REPM stopping criteria and multi-start success probability.

## Source correspondence

- Source file: `EPM_CPF.tex` (`arXiv:2102.08048v1`)
- Section 2.3 (`lines 467–598`, `\label{thm:fdf}`, `\label{dff}`): local identities, Theorem 4,
  and the gradient-to-objective ratio dichotomy.
- Section 5.2 (`lines 1186–1225`, `\label{alg:REPM}`, `\label{opt_local}`, `\label{opt_global}`):
  REPM stopping criteria and multi-start formula `1 - (1 - p)^k`.

## Formalization Notes

- **Theorem 4 (`\label{thm:fdf}`)**: the strict inequality
  `f(Xtilde) < ‖∇f(Xtilde)‖_F ‖Xtilde - X‖_F`
  fails on nearby global minimizers `Xtilde ∈ Q ∩ P` (`0 < 0` on the Cayley orthogonal family
  `not_strict_lt_of_globalMin_near_cayley`) and requires `0 < f(Xtilde)`
  (`epmObj_lt_norm_grad_mul_dist_of_pos_near`). Moreover, the source proof's lower bound
  `‖ℓ(Δ)‖_F ≥ c‖Δ‖_F` on `N_-` (`line 583`) is false (`not_ell_lower_bound_on_N_minus`); we
  prove Theorem 4 rigorously via semialgebraic curve selection and 1D Puiseux asymptotics.
-/

public section

namespace Papers.arxiv_2102_08048

open Asymptotics Filter Matrix Metric Set Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix

/-! ### 1. Exact Identities `\label{tilde_X}`, `\label{W tilde_X}`, `\label{f:df}` -/

section LocalIdentities

private lemma frob_inner_tr {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    ⟪Aᵀ, Bᵀ⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    Finset.sum_comm]
  rfl

private lemma frob_smul_left {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (A B : Matrix m n ℝ) : ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left c A B

private lemma frob_eq_trace {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma frob_mul_tr_right {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m k ℝ) (C : Matrix n k ℝ) : ⟪A, B * Cᵀ⟫_ℝ = ⟪A * C, B⟫_ℝ := by
  rw [frob_eq_trace, frob_eq_trace, Matrix.transpose_mul, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm (Aᵀ * B) Cᵀ, ← Matrix.mul_assoc]

private lemma frob_tr_mul_left {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m k ℝ) (B : Matrix m n ℝ) (C : Matrix k n ℝ) : ⟪Aᵀ * B, C⟫_ℝ = ⟪B, A * C⟫_ℝ := by
  rw [frob_eq_trace, frob_eq_trace, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

private lemma frob_inner_mul_tr_sub_one_symm {r rPlus : Type*} [Fintype r]
    [Fintype rPlus] (S : Matrix r r ℝ) (hS : Sᵀ = S) (A B : Matrix r rPlus ℝ) :
    ⟪S, A * Bᵀ⟫_ℝ = ⟪S, B * Aᵀ⟫_ℝ := by
  calc
    ⟪S, A * Bᵀ⟫_ℝ = ⟪Sᵀ, (A * Bᵀ)ᵀ⟫_ℝ := (frob_inner_tr S (A * Bᵀ)).symm
    _ = ⟪S, B * Aᵀ⟫_ℝ := by rw [hS, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Identity (`\label{tilde_X}`, `line 489`) around any stationary point `X` (`Δ := Xtilde - X`). -/
theorem norm_mul_transpose_sub_one_sq_on_stationary {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} {X : Matrix r rPlus ℝ}
    (hX : IsStationaryPoint W lam X) (Xtilde : Matrix r rPlus ℝ) :
    let Δ := Xtilde - X
    ‖Xtilde * Xtildeᵀ - 1‖ ^ 2 = ‖X * Xᵀ - 1‖ ^ 2 +
      2 * ⟪(Xtilde * Xtildeᵀ - 1) * Xtilde, Δ⟫_ℝ - 2 * lam * ⟪negPart (W * X), W * Δ⟫_ℝ -
      2 * ⟪Δ * Δᵀ * X, Δ⟫_ℝ - ‖Δ * Δᵀ‖ ^ 2 := by
  intro Δ
  have hXtilde : Xtilde = X + Δ := (add_sub_cancel X Xtilde).symm
  have hM : Xtilde * Xtildeᵀ - 1 = (X * Xᵀ - 1) + (X * Δᵀ + Δ * Xᵀ + Δ * Δᵀ) := by
    rw [hXtilde, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  have hstat_inner : ⟪(X * Xᵀ - 1) * X, Δ⟫_ℝ = -lam * ⟪negPart (W * X), W * Δ⟫_ℝ := by
    have hst : (X * Xᵀ - 1) * X = (-lam) • (Wᵀ * negPart (W * X)) := by
      have h0 := isStationaryPoint_iff.mp hX
      rw [eq_neg_iff_add_eq_zero.mpr h0, ← neg_smul]
    rw [hst, frob_smul_left, frob_tr_mul_left]
  have hSym1 : (X * Xᵀ - 1)ᵀ = X * Xᵀ - 1 := by simp [Matrix.transpose_sub, Matrix.transpose_mul]
  have hSym2 : (Δ * Δᵀ)ᵀ = Δ * Δᵀ := by simp [Matrix.transpose_mul]
  have hLHS : ‖Xtilde * Xtildeᵀ - 1‖ ^ 2 = ‖X * Xᵀ - 1‖ ^ 2 +
      4 * ⟪(X * Xᵀ - 1) * X, Δ⟫_ℝ + 2 * ⟪X * Xᵀ - 1, Δ * Δᵀ⟫_ℝ +
      ‖X * Δᵀ + Δ * Xᵀ + Δ * Δᵀ‖ ^ 2 := by
    rw [hM, norm_add_sq_real (X * Xᵀ - 1) _, inner_add_right, inner_add_right,
      frob_inner_mul_tr_sub_one_symm _ hSym1 X Δ,
      frob_mul_tr_right (X * Xᵀ - 1) Δ X]
    ring
  have h2grad : 2 * ⟪(Xtilde * Xtildeᵀ - 1) * Xtilde, Δ⟫_ℝ =
      2 * ⟪(X * Xᵀ - 1) * X, Δ⟫_ℝ + 2 * ⟪X * Xᵀ - 1, Δ * Δᵀ⟫_ℝ +
      ‖X * Δᵀ + Δ * Xᵀ + Δ * Δᵀ‖ ^ 2 + 2 * ⟪Δ * Δᵀ * X, Δ⟫_ℝ + ‖Δ * Δᵀ‖ ^ 2 := by
    have hS : (Xtilde * Xtildeᵀ - 1)ᵀ = Xtilde * Xtildeᵀ - 1 := by
      simp [Matrix.transpose_sub, Matrix.transpose_mul]
    have hsplit : 2 * ⟪(Xtilde * Xtildeᵀ - 1) * Xtilde, Δ⟫_ℝ =
        ⟪Xtilde * Xtildeᵀ - 1, (X * Δᵀ + Δ * Xᵀ + Δ * Δᵀ) + Δ * Δᵀ⟫_ℝ := by
      rw [← frob_mul_tr_right]
      have hsym := frob_inner_mul_tr_sub_one_symm (Xtilde * Xtildeᵀ - 1) hS Xtilde Δ
      have heq : 2 * ⟪Xtilde * Xtildeᵀ - 1, Δ * Xtildeᵀ⟫_ℝ =
          ⟪Xtilde * Xtildeᵀ - 1, Xtilde * Δᵀ + Δ * Xtildeᵀ⟫_ℝ := by
        rw [inner_add_right, hsym]; ring
      rw [heq, show Xtilde * Δᵀ + Δ * Xtildeᵀ = (X * Δᵀ + Δ * Xᵀ + Δ * Δᵀ) + Δ * Δᵀ by
        rw [hXtilde, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel]
    have h1 : ⟪X * Δᵀ, Δ * Δᵀ⟫_ℝ = ⟪Δ * Δᵀ * X, Δ⟫_ℝ := by
      rw [real_inner_comm, frob_inner_mul_tr_sub_one_symm _ hSym2, frob_mul_tr_right]
    have h2 : ⟪Δ * Xᵀ, Δ * Δᵀ⟫_ℝ = ⟪Δ * Δᵀ * X, Δ⟫_ℝ := by
      rw [real_inner_comm, frob_mul_tr_right]
    rw [hsplit, hM, inner_add_left, inner_add_right (X * Δᵀ + Δ * Xᵀ + Δ * Δᵀ),
      real_inner_self_eq_norm_sq, inner_add_right, inner_add_right, inner_add_right,
      inner_add_left _ _ (Δ * Δᵀ), inner_add_left _ _ (Δ * Δᵀ), real_inner_self_eq_norm_sq,
      frob_inner_mul_tr_sub_one_symm _ hSym1 X Δ,
      frob_mul_tr_right (X * Xᵀ - 1) Δ X, h1, h2]
    ring
  linarith

/-- Identity (`\label{W tilde_X}`, `line 492`) on `signPreservingSet W X`. -/
theorem norm_negPart_sq_on_signPreservingSet {n r rPlus : Type*} [Fintype n] [Fintype r]
    [Fintype rPlus] {W : Matrix n r ℝ} {X Xtilde : Matrix r rPlus ℝ}
    (hmem : Xtilde ∈ signPreservingSet W X) :
    let Δ := Xtilde - X
    ‖negPart (W * Xtilde)‖ ^ 2 = ‖negPart (W * X)‖ ^ 2 +
      ⟪negPart (W * Xtilde), W * Δ⟫_ℝ + ⟪negPart (W * X), W * Δ⟫_ℝ := by
  intro Δ
  have hsum : ∀ i j, (W * Xtilde) i j = (W * X) i j + (W * Δ) i j := fun i j ↦ by
    have : W * Xtilde = W * X + W * Δ := by rw [← Matrix.mul_add, add_sub_cancel]
    exact congr_fun (congr_fun this i) j
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij := (mem_signPreservingSet_iff.mp hmem) i j
  simp only [negPart_apply]
  rw [hsum i j]
  rcases lt_trichotomy ((W * X) i j) 0 with hlt | heq | hgt
  · have hlt2 : (W * X) i j + (W * Δ) i j < 0 := hsum i j ▸ hij.1 hlt
    rw [min_eq_left hlt2.le, min_eq_left hlt.le]
    ring
  · rw [heq, zero_add, min_self, zero_pow two_ne_zero, zero_mul, add_zero, zero_add]
    rcases le_total ((W * Δ) i j) 0 with hd | hd
    · rw [min_eq_left hd, sq]
    · rw [min_eq_right hd, zero_pow two_ne_zero, zero_mul]
  · have hgt2 : 0 < (W * X) i j + (W * Δ) i j := hsum i j ▸ hij.2 hgt
    rw [min_eq_right hgt2.le, min_eq_right hgt.le]
    ring

/-- Exact local identity (`\label{f:df}`, `line 469`): for any stationary point `X` and any
`Xtilde ∈ signPreservingSet W X`,
`f(Xtilde) = f(X) + (1 / 2) ⟪∇f(Xtilde), Δ⟫_F - (1 / 2) ⟪Δ Δᵀ X, Δ⟫_F - (1 / 4) ‖Δ Δᵀ‖_F^2`. -/
theorem epmObj_eq_on_signPreservingSet_of_isStationaryPoint {n r rPlus : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ}
    {X : Matrix r rPlus ℝ} (hX : IsStationaryPoint W lam X) {Xtilde : Matrix r rPlus ℝ}
    (hmem : Xtilde ∈ signPreservingSet W X) :
    let Δ := Xtilde - X
    epmObj W lam Xtilde = epmObj W lam X + (1 / 2 : ℝ) * ⟪epmGrad W lam Xtilde, Δ⟫_ℝ -
      (1 / 2 : ℝ) * ⟪Δ * Δᵀ * X, Δ⟫_ℝ - (1 / 4 : ℝ) * ‖Δ * Δᵀ‖ ^ 2 := by
  intro Δ
  have ht := norm_mul_transpose_sub_one_sq_on_stationary hX Xtilde
  have hw := norm_negPart_sq_on_signPreservingSet hmem
  have hgrad : ⟪epmGrad W lam Xtilde, Δ⟫_ℝ =
      ⟪(Xtilde * Xtildeᵀ - 1) * Xtilde, Δ⟫_ℝ + lam * ⟪negPart (W * Xtilde), W * Δ⟫_ℝ := by
    rw [epmGrad_def, inner_add_left, frob_smul_left, frob_tr_mul_left]
  rw [epmObj_def, epmObj_def, ht, hw, hgrad]
  ring

/-- Global-minimum specialization of `\label{f:df}`: for `X ∈ Q ∩ P` and
`Xtilde ∈ signPreservingSet W X`,
`f(Xtilde) = (1 / 2) ⟪∇f(Xtilde), Δ⟫_F - (1 / 4) ⟪Xtilde * Xtildeᵀ - 1, Δ * Δᵀ⟫_F`. -/
theorem epmObj_eq_on_signPreservingSet_of_mem_inter {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} (lam : ℝ) {X : Matrix r rPlus ℝ}
    (hQ : X ∈ rowOrthonormalSet r rPlus) (hP : X ∈ nonnegImageSet rPlus W)
    {Xtilde : Matrix r rPlus ℝ} (hmem : Xtilde ∈ signPreservingSet W X) :
    let Δ := Xtilde - X
    epmObj W lam Xtilde = (1 / 2 : ℝ) * ⟪epmGrad W lam Xtilde, Δ⟫_ℝ -
      (1 / 4 : ℝ) * ⟪Xtilde * Xtildeᵀ - 1, Δ * Δᵀ⟫_ℝ := by
  intro Δ
  have hstat : IsStationaryPoint W lam X := by
    rw [isStationaryPoint_iff, mem_rowOrthonormalSet_iff.mp hQ, sub_self, Matrix.zero_mul,
      negPart_eq_zero_iff.mpr (mem_nonnegImageSet_iff.mp hP), Matrix.mul_zero, smul_zero,
      add_zero]
  have hf := epmObj_eq_on_signPreservingSet_of_isStationaryPoint hstat hmem
  dsimp only at hf
  rw [epmObj_eq_zero_of_mem_inter hQ hP, zero_add] at hf
  have hXtilde : Xtilde = X + Δ := (add_sub_cancel X Xtilde).symm
  have hM : Xtilde * Xtildeᵀ - 1 = X * Δᵀ + Δ * Xᵀ + Δ * Δᵀ := by
    rw [hXtilde, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      mem_rowOrthonormalSet_iff.mp hQ]
    abel
  have hSym2 : (Δ * Δᵀ)ᵀ = Δ * Δᵀ := by simp [Matrix.transpose_mul]
  have h1 : ⟪X * Δᵀ, Δ * Δᵀ⟫_ℝ = ⟪Δ * Δᵀ * X, Δ⟫_ℝ := by
    rw [real_inner_comm, frob_inner_mul_tr_sub_one_symm _ hSym2, frob_mul_tr_right]
  have h2 : ⟪Δ * Xᵀ, Δ * Δᵀ⟫_ℝ = ⟪Δ * Δᵀ * X, Δ⟫_ℝ := by
    rw [real_inner_comm, frob_mul_tr_right]
  have hinner : ⟪Xtilde * Xtildeᵀ - 1, Δ * Δᵀ⟫_ℝ = 2 * ⟪Δ * Δᵀ * X, Δ⟫_ℝ + ‖Δ * Δᵀ‖ ^ 2 := by
    rw [hM, inner_add_left, inner_add_left, real_inner_self_eq_norm_sq, h1, h2]
    ring
  rw [hf, hinner]
  ring

private lemma epmObj_le_dist_pow_four_of_grad_le {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {X Xtilde : Matrix r rPlus ℝ} (hQ : X ∈ rowOrthonormalSet r rPlus)
    (hP : X ∈ nonnegImageSet rPlus W) (hmem : Xtilde ∈ signPreservingSet W X)
    (hpos : 0 < epmObj W lam Xtilde)
    (hbad : ‖epmGrad W lam Xtilde‖ * ‖Xtilde - X‖ ≤ epmObj W lam Xtilde) :
    epmObj W lam Xtilde ≤ ‖Xtilde - X‖ ^ 4 := by
  let Δ := Xtilde - X
  let M := Xtilde * Xtildeᵀ - 1
  have hM_nonneg : 0 ≤ ‖M‖ := norm_nonneg M
  have hfid := epmObj_eq_on_signPreservingSet_of_mem_inter lam hQ hP hmem
  have hcs1 : ⟪epmGrad W lam Xtilde, Δ⟫_ℝ ≤ epmObj W lam Xtilde :=
    (real_inner_le_norm (epmGrad W lam Xtilde) Δ).trans hbad
  have hdd_le : ‖Δ * Δᵀ‖ ≤ ‖Δ‖ ^ 2 :=
    (Matrix.frobenius_norm_mul Δ Δᵀ).trans_eq (by rw [Matrix.frobenius_norm_transpose, sq])
  have hcs2 : -⟪M, Δ * Δᵀ⟫_ℝ ≤ ‖M‖ * ‖Δ‖ ^ 2 := by
    have h1 := neg_le_abs ⟪M, Δ * Δᵀ⟫_ℝ
    have h2 := (abs_real_inner_le_norm M (Δ * Δᵀ)).trans
      (mul_le_mul_of_nonneg_left hdd_le hM_nonneg)
    exact h1.trans h2
  have hf_le_M : (1 / 2 : ℝ) * epmObj W lam Xtilde ≤ (1 / 4 : ℝ) * ‖M‖ * ‖Δ‖ ^ 2 := by
    nlinarith
  have hM_sq_le : (1 / 4 : ℝ) * ‖M‖ ^ 2 ≤ epmObj W lam Xtilde := by
    rw [epmObj_def]
    have hpen : 0 ≤ (lam / 2) * ‖negPart (W * Xtilde)‖ ^ 2 := by positivity
    linarith
  have hM_pos : 0 < ‖M‖ := by
    by_contra h0
    have hM0 : ‖M‖ = 0 := le_antisymm (not_lt.mp h0) hM_nonneg
    rw [hM0, mul_zero, zero_mul] at hf_le_M
    linarith
  have hM_le : ‖M‖ ≤ 2 * ‖Δ‖ ^ 2 := by nlinarith
  have hgoal : (1 / 2 : ℝ) * epmObj W lam Xtilde ≤ (1 / 2 : ℝ) * ‖Δ‖ ^ 4 := by
    have hmul : (1 / 4 : ℝ) * ‖M‖ * ‖Δ‖ ^ 2 ≤ (1 / 4 : ℝ) * (2 * ‖Δ‖ ^ 2) * ‖Δ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (by norm_num)) (sq_nonneg _)
    nlinarith [show (1 / 4 : ℝ) * (2 * ‖Δ‖ ^ 2) * ‖Δ‖ ^ 2 = (1 / 2 : ℝ) * ‖Δ‖ ^ 4 by ring]
  linarith

end LocalIdentities

/-! ### 2. Semialgebraic Curve Selection and Puiseux-Order Contraction for Theorem 4 -/

section Theorem4CurveSelection

private noncomputable def boolIndicator {n rPlus : Type*} (b : n × rPlus → Bool) :
    Matrix n rPlus ℝ :=
  Matrix.of fun i j ↦ if b (i, j) then 1 else 0

private noncomputable def vecToMat {r rPlus : Type*} (v : r × rPlus → ℝ) : Matrix r rPlus ℝ :=
  Matrix.of fun i j ↦ v (i, j)

private noncomputable def uncurryCLE (r rPlus : Type*) :
    Matrix r rPlus ℝ ≃L[ℝ] (r × rPlus → ℝ) :=
  { toFun := Function.uncurry
    invFun := vecToMat
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := fun X ↦ by ext i j; rfl
    right_inv := fun v ↦ by ext ⟨i, j⟩; rfl
    continuous_toFun := continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)
    continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j) }

private noncomputable def wxEntryPoly {n r rPlus : Type*} [Fintype r] (W : Matrix n r ℝ)
    (i : n) (j : rPlus) : MvPolynomial (r × rPlus) ℝ :=
  ∑ k : r, MvPolynomial.C (W i k) * MvPolynomial.X (k, j)

private lemma eval_wxEntryPoly {n r rPlus : Type*} [Fintype r] (W : Matrix n r ℝ)
    (i : n) (j : rPlus) (v : r × rPlus → ℝ) :
    MvPolynomial.eval v (wxEntryPoly W i j) = (W * vecToMat v) i j := by
  simp [wxEntryPoly, Matrix.mul_apply, vecToMat]

private noncomputable def gradEntryPoly {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) (T : Matrix n rPlus ℝ)
    (i : r) (j : rPlus) : MvPolynomial (r × rPlus) ℝ :=
  (∑ l : r, ((∑ k : rPlus, MvPolynomial.X (i, k) * MvPolynomial.X (l, k)) -
      MvPolynomial.C ((1 : Matrix r r ℝ) i l)) * MvPolynomial.X (l, j)) +
    MvPolynomial.C lam * ∑ s : n, MvPolynomial.C (W s i) *
      (wxEntryPoly W s j * MvPolynomial.C (T s j) * MvPolynomial.C (T s j))

private lemma eval_gradEntryPoly {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) (T : Matrix n rPlus ℝ) (i : r) (j : rPlus)
    (v : r × rPlus → ℝ) :
    MvPolynomial.eval v (gradEntryPoly W lam T i j) =
      polyPieceGrad W lam T (vecToMat v) i j := by
  unfold gradEntryPoly
  simp only [map_add, map_mul, map_sum, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
    eval_wxEntryPoly, polyPieceGrad_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply, Matrix.hadamard_apply]
  rfl

private noncomputable def polyPieceGradSqMvPoly {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) (T : Matrix n rPlus ℝ) :
    MvPolynomial (r × rPlus) ℝ :=
  ∑ i : r, ∑ j : rPlus, gradEntryPoly W lam T i j ^ 2

private lemma eval_polyPieceGradSqMvPoly {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) (T : Matrix n rPlus ℝ)
    (v : r × rPlus → ℝ) :
    MvPolynomial.eval v (polyPieceGradSqMvPoly W lam T) =
      ‖polyPieceGrad W lam T (vecToMat v)‖ ^ 2 := by
  rw [polyPieceGradSqMvPoly, frobenius_norm_sq_eq_sum_sq]
  simp only [map_sum, map_pow, eval_gradEntryPoly]

private noncomputable def distSqMvPoly {r rPlus : Type*} [Fintype r] [Fintype rPlus]
    (X : Matrix r rPlus ℝ) : MvPolynomial (r × rPlus) ℝ :=
  ∑ p : r × rPlus, (MvPolynomial.X p - MvPolynomial.C (X p.1 p.2)) ^ 2

private lemma eval_distSqMvPoly {r rPlus : Type*} [Fintype r] [Fintype rPlus]
    (X : Matrix r rPlus ℝ) (v : r × rPlus → ℝ) :
    MvPolynomial.eval v (distSqMvPoly X) = ‖vecToMat v - X‖ ^ 2 := by
  rw [distSqMvPoly, frobenius_norm_sq_eq_sum_sq, ← Fintype.sum_prod_type']
  simp only [map_sum, map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.sub_apply, vecToMat, Matrix.of_apply]

private lemma isSemialgebraic_badVec {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) (X : Matrix r rPlus ℝ) :
    TauCeti.IsSemialgebraic {v : r × rPlus → ℝ |
      vecToMat v ∈ signPreservingSet W X ∧ 0 < epmObj W lam (vecToMat v) ∧
        ‖epmGrad W lam (vecToMat v)‖ * ‖vecToMat v - X‖ ≤ epmObj W lam (vecToMat v)} := by
  let signSet : Set (r × rPlus → ℝ) :=
    ⋂ i : n, ⋂ j : rPlus,
      {v | (W * X) i j < 0 → MvPolynomial.eval v (wxEntryPoly W i j) < 0} ∩
        {v | 0 < (W * X) i j → 0 < MvPolynomial.eval v (wxEntryPoly W i j)}
  have hsign_sa : TauCeti.IsSemialgebraic signSet := by
    refine TauCeti.IsSemialgebraic.iInter fun i ↦ TauCeti.IsSemialgebraic.iInter fun j ↦
      TauCeti.IsSemialgebraic.inter ?_ ?_
    · by_cases h : (W * X) i j < 0
      · simpa [h] using TauCeti.isSemialgebraic_eval_neg (wxEntryPoly W i j)
      · simp [h]
    · by_cases h : 0 < (W * X) i j
      · simpa [h] using TauCeti.isSemialgebraic_eval_pos (wxEntryPoly W i j)
      · simp [h]
  let cell : (n × rPlus → Bool) → Set (r × rPlus → ℝ) := fun b ↦
    ⋂ i : n, ⋂ j : rPlus, {v | if b (i, j) then MvPolynomial.eval v (wxEntryPoly W i j) < 0
      else 0 ≤ MvPolynomial.eval v (wxEntryPoly W i j)}
  have hcell_sa : ∀ b, TauCeti.IsSemialgebraic (cell b) := fun b ↦
    TauCeti.IsSemialgebraic.iInter fun i ↦ TauCeti.IsSemialgebraic.iInter fun j ↦ by
      cases hb : b (i, j)
      · simpa [hb] using TauCeti.isSemialgebraic_eval_nonneg (wxEntryPoly W i j)
      · simpa [hb] using TauCeti.isSemialgebraic_eval_neg (wxEntryPoly W i j)
  have heq_set : {v : r × rPlus → ℝ |
      vecToMat v ∈ signPreservingSet W X ∧ 0 < epmObj W lam (vecToMat v) ∧
        ‖epmGrad W lam (vecToMat v)‖ * ‖vecToMat v - X‖ ≤ epmObj W lam (vecToMat v)} =
      ⋃ b : n × rPlus → Bool, signSet ∩ cell b ∩
        {v | 0 < MvPolynomial.eval v (polyPieceMvPoly W lam (boolIndicator b))} ∩
        {v | MvPolynomial.eval v (polyPieceGradSqMvPoly W lam (boolIndicator b) *
            distSqMvPoly X) ≤
          MvPolynomial.eval v ((polyPieceMvPoly W lam (boolIndicator b)) ^ 2)} := by
    ext v
    have hsign_iff : vecToMat v ∈ signPreservingSet W X ↔ v ∈ signSet := by
      simp [signSet, mem_signPreservingSet_iff, eval_wxEntryPoly]
    have hcell_match : ∀ b, v ∈ cell b → negIndicator (W * vecToMat v) = boolIndicator b :=
      fun b hvb ↦ by
        ext i j
        have hmem := (Set.mem_iInter.mp ((Set.mem_iInter.mp hvb) i) j)
        simp only [Set.mem_ofPred_eq, eval_wxEntryPoly] at hmem
        cases hb : b (i, j)
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hmem
          simp [negIndicator_apply, boolIndicator, hb, not_lt.mpr hmem]
        · simp only [hb, ↓reduceIte] at hmem
          simp [negIndicator_apply, boolIndicator, hb, hmem]
    have heval_fg : ∀ b, v ∈ cell b →
        MvPolynomial.eval v (polyPieceMvPoly W lam (boolIndicator b)) =
          epmObj W lam (vecToMat v) ∧
        MvPolynomial.eval v (polyPieceGradSqMvPoly W lam (boolIndicator b)) =
          ‖epmGrad W lam (vecToMat v)‖ ^ 2 := fun b hvb ↦ by
      have hind := hcell_match b hvb
      refine ⟨?_, by rw [eval_polyPieceGradSqMvPoly, ← hind, polyPieceGrad_negIndicator_self]⟩
      rw [← hind, ← polyPieceObj_negIndicator_self W lam (vecToMat v)]
      exact eval_polyPieceMvPoly W lam (negIndicator (W * vecToMat v)) (vecToMat v)
    constructor
    · rintro ⟨hs, hpos, hle⟩
      let b : n × rPlus → Bool := fun p ↦ decide ((W * vecToMat v) p.1 p.2 < 0)
      have hvb : v ∈ cell b := Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun j ↦ by
        simp only [Set.mem_ofPred_eq, eval_wxEntryPoly]
        by_cases h : (W * vecToMat v) i j < 0
        · simp only [b, h, decide_true, ↓reduceIte]
        · simp only [b, h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact not_lt.mp h
      obtain ⟨heval_f, heval_g⟩ := heval_fg b hvb
      refine Set.mem_iUnion.mpr ⟨b, ⟨⟨⟨hsign_iff.mp hs, hvb⟩, ?_⟩, ?_⟩⟩
      · simpa [heval_f] using hpos
      · simp only [Set.mem_ofPred_eq, map_mul, map_pow, heval_f, heval_g, eval_distSqMvPoly]
        have hsq : (‖epmGrad W lam (vecToMat v)‖ * ‖vecToMat v - X‖) ^ 2 ≤
            epmObj W lam (vecToMat v) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hle 2
        linarith [show (‖epmGrad W lam (vecToMat v)‖ * ‖vecToMat v - X‖) ^ 2 =
          ‖epmGrad W lam (vecToMat v)‖ ^ 2 * ‖vecToMat v - X‖ ^ 2 by ring]
    · intro hv
      rcases Set.mem_iUnion.mp hv with ⟨b, ⟨⟨⟨hs, hvb⟩, hpos⟩, hle⟩⟩
      obtain ⟨heval_f, heval_g⟩ := heval_fg b hvb
      have hpos' : 0 < epmObj W lam (vecToMat v) := by simpa [heval_f] using hpos
      have hle' : (‖epmGrad W lam (vecToMat v)‖ * ‖vecToMat v - X‖) ^ 2 ≤
          epmObj W lam (vecToMat v) ^ 2 := by
        simp only [Set.mem_ofPred_eq, map_mul, map_pow, heval_f, heval_g, eval_distSqMvPoly] at hle
        linarith [show (‖epmGrad W lam (vecToMat v)‖ * ‖vecToMat v - X‖) ^ 2 =
          ‖epmGrad W lam (vecToMat v)‖ ^ 2 * ‖vecToMat v - X‖ ^ 2 by ring]
      exact ⟨hsign_iff.mpr hs, hpos',
        (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hpos'.le).mp hle'⟩
  rw [heq_set]
  exact TauCeti.IsSemialgebraic.iUnion fun b ↦
    ((hsign_sa.inter (hcell_sa b)).inter
      (TauCeti.isSemialgebraic_eval_pos _)).inter (TauCeti.isSemialgebraic_eval_le _ _)

private lemma isSemialgebraic_fin1_Ioo (δ : ℝ) :
    TauCeti.IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ Ioo 0 δ} := by
  have heq : {x : Fin 1 → ℝ | x 0 ∈ Ioo 0 δ} =
      {x : Fin 1 → ℝ | 0 < MvPolynomial.eval x (MvPolynomial.X 0)} ∩
        {x : Fin 1 → ℝ | MvPolynomial.eval x (MvPolynomial.X 0) <
          MvPolynomial.eval x (MvPolynomial.C δ)} := by
    ext x; simp [Set.mem_Ioo]
  rw [heq]
  exact (TauCeti.isSemialgebraic_eval_pos (MvPolynomial.X 0)).inter
    (TauCeti.isSemialgebraic_eval_lt (MvPolynomial.X 0) (MvPolynomial.C δ))

private lemma isUnarySemialgebraic_of_definableFun {f : ℝ → ℝ}
    (hf : let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
          let _ := FirstOrder.Language.orderStructure ℝ
          (Set.univ : Set ℝ).DefinableFun
            (FirstOrder.Language.ring.sum FirstOrder.Language.order)
            (fun v : Fin 1 → ℝ ↦ f (v 0))) :
    TauCeti.IsUnarySemialgebraic f := by
  have hsa_tuple : TauCeti.IsSemialgebraic
      (Function.tupleGraph (fun v : Fin 1 → ℝ ↦ f (v 0))) := by
    let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
    let _ := FirstOrder.Language.orderStructure ℝ
    exact TauCeti.isSemialgebraic_iff_definable_real.mpr hf
  let e : Fin 1 ⊕ Unit ≃ Option (Fin 1) :=
    { toFun := fun | Sum.inl i => some i | Sum.inr _ => none
      invFun := fun | some i => Sum.inl i | none => Sum.inr ()
      left_inv := fun | Sum.inl _ => rfl | Sum.inr () => rfl
      right_inv := fun | some _ => rfl | none => rfl }
  have hgraph : TauCeti.IsSemialgebraic
      (Equiv.sumArrowEquivProdArrow (Fin 1) Unit ℝ ⁻¹'
        (Set.univ : Set (Fin 1 → ℝ)).graphOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ f (x 0))) := by
    have heq : (Equiv.sumArrowEquivProdArrow (Fin 1) Unit ℝ ⁻¹'
        (Set.univ : Set (Fin 1 → ℝ)).graphOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ f (x 0))) =
        ((fun z : Fin 1 ⊕ Unit → ℝ ↦ z ∘ e.symm) ⁻¹'
          Function.tupleGraph (fun v : Fin 1 → ℝ ↦ f (v 0))) := by
      ext z
      rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
      simp [Function.tupleGraph, e]
    rw [heq]
    exact hsa_tuple.preimage_comp e.symm
  exact TauCeti.isUnarySemialgebraic_iff.mpr (TauCeti.isSemialgebraicOn_iff_graph.mpr hgraph)

private lemma exists_pos_forall_Ioo {ι : Type*} [Finite ι] {P : ι → ℝ → Prop}
    (hmono : ∀ i δ₁ δ₂, 0 < δ₁ → δ₁ ≤ δ₂ → P i δ₂ → P i δ₁)
    (h : ∀ i, ∃ δ > 0, P i δ) : ∃ δ > 0, ∀ i, P i δ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfin : ∀ s : Finset ι, ∃ δ > 0, ∀ i ∈ s, P i δ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert a s has ih =>
      obtain ⟨δ₁, hδ₁, hs⟩ := ih
      obtain ⟨δ₂, hδ₂, ha⟩ := h a
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hmono i _ _ (lt_min hδ₁ hδ₂) (min_le_right _ _) ha
      · exact hmono i _ _ (lt_min hδ₁ hδ₂) (min_le_left _ _) (hs i his)
  obtain ⟨δ, hδ, hs⟩ := hfin Finset.univ
  exact ⟨δ, hδ, fun i ↦ hs i (Finset.mem_univ i)⟩

private lemma tendsto_rpow_nhdsGT_zero_of_pos {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℝ ↦ t ^ α) 0 := continuousAt_id.rpow_const (Or.inr hα.le)
  simpa [Real.zero_rpow hα.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_mul_deriv_div_self_of_isUnaryNashOn {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : TauCeti.IsUnaryNashOn f (Ioo 0 δ)) (hf0 : ¬ f =ᶠ[𝓝[>] 0] 0) :
    Tendsto (fun t : ℝ ↦ t * _root_.deriv f t / f t) (𝓝[>] 0)
      (𝓝 (TauCeti.semialgebraicOrderRight
        hf.isUnarySemialgebraicOn (Ioo_mem_nhdsGT hδ) hf0 : ℝ)) := by
  have hD : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  obtain ⟨p, k, ρ, u, hp, hρ, hu_an, hu0, hfac, hord⟩ :=
    hf.isUnarySemialgebraicOn.exists_puiseux_factorization_of_ne_zero hD hf0
  let q : ℝ := (TauCeti.semialgebraicOrderRight hf.isUnarySemialgebraicOn hD hf0 : ℝ)
  have hq_eq : q = (k : ℝ) / (p : ℝ) := by
    simpa [q] using (congrArg (fun r : ℚ ↦ (r : ℝ)) hord).symm
  have hp_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp)
  have hpow_inv : ∀ {t : ℝ}, 0 ≤ t → (t ^ p) ^ ((p : ℝ)⁻¹) = t := fun ht ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'), Real.rpow_one]
  have hf_eq : ∀ t ∈ Ioo 0 (ρ ^ p), f t = t ^ q * u (t ^ ((p : ℝ)⁻¹)) := fun t ht ↦ by
    have hmem : t ^ ((p : ℝ)⁻¹) ∈ Ioo 0 ρ :=
      ⟨Real.rpow_pos_of_pos ht.1 _,
        (Real.rpow_lt_rpow ht.1.le ht.2 hp_pos).trans_eq (hpow_inv hρ.le)⟩
    have hpow : (t ^ ((p : ℝ)⁻¹)) ^ p = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'), Real.rpow_one]
    have hzpow : (t ^ ((p : ℝ)⁻¹)) ^ k = t ^ q := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul ht.1.le, hq_eq]
      congr 1; ring
    have heq := hfac (t ^ ((p : ℝ)⁻¹)) hmem
    rwa [hpow, hzpow] at heq
  have hu_cont : ContinuousAt u 0 := (hu_an 0 (by simp [hρ])).continuousAt
  have hdu_cont : ContinuousAt (_root_.deriv u) 0 := (hu_an 0 (by simp [hρ])).deriv.continuousAt
  have hs_tend : Tendsto (fun t : ℝ ↦ t ^ ((p : ℝ)⁻¹)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_rpow_nhdsGT_zero_of_pos hp_pos
  have hu_lim : Tendsto (fun t : ℝ ↦ u (t ^ ((p : ℝ)⁻¹))) (𝓝[>] 0) (𝓝 (u 0)) :=
    hu_cont.tendsto.comp hs_tend
  have hdu_lim : Tendsto (fun t : ℝ ↦ _root_.deriv u (t ^ ((p : ℝ)⁻¹))) (𝓝[>] 0)
      (𝓝 (_root_.deriv u 0)) :=
    hdu_cont.tendsto.comp hs_tend
  have hlim_rat : Tendsto (fun t : ℝ ↦
      (q * u (t ^ ((p : ℝ)⁻¹)) + (p : ℝ)⁻¹ * t ^ ((p : ℝ)⁻¹) *
        _root_.deriv u (t ^ ((p : ℝ)⁻¹))) / u (t ^ ((p : ℝ)⁻¹))) (𝓝[>] 0) (𝓝 q) := by
    have hnum := ((tendsto_const_nhds (x := q)).mul hu_lim).add
      (((tendsto_const_nhds (x := (p : ℝ)⁻¹)).mul hs_tend).mul hdu_lim)
    have hdiv : Tendsto (fun t : ℝ ↦
        (q * u (t ^ ((p : ℝ)⁻¹)) + (p : ℝ)⁻¹ * t ^ ((p : ℝ)⁻¹) *
          _root_.deriv u (t ^ ((p : ℝ)⁻¹))) / u (t ^ ((p : ℝ)⁻¹))) (𝓝[>] 0)
        (𝓝 ((q * u 0 + (p : ℝ)⁻¹ * 0 * _root_.deriv u 0) / u 0)) := hnum.div hu_lim hu0
    simpa only [mul_zero, zero_mul, add_zero, mul_div_cancel_right₀ _ hu0] using hdiv
  refine hlim_rat.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (pow_pos hρ p), hu_lim.eventually_ne hu0] with t ht hne
  have hmem : t ^ ((p : ℝ)⁻¹) ∈ Ioo 0 ρ :=
    ⟨Real.rpow_pos_of_pos ht.1 _,
      (Real.rpow_lt_rpow ht.1.le ht.2 hp_pos).trans_eq (hpow_inv hρ.le)⟩
  have hev_eq : f =ᶠ[𝓝 t] fun y : ℝ ↦ y ^ q * u (y ^ ((p : ℝ)⁻¹)) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun y hy ↦ hf_eq y hy
  have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ q) (q * t ^ (q - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
  have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ ((p : ℝ)⁻¹)) ((p : ℝ)⁻¹ * t ^ ((p : ℝ)⁻¹ - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
  have hd_u : HasDerivAt (fun y : ℝ ↦ u (y ^ ((p : ℝ)⁻¹)))
      (_root_.deriv u (t ^ ((p : ℝ)⁻¹)) * ((p : ℝ)⁻¹ * t ^ ((p : ℝ)⁻¹ - 1))) t :=
    (hu_an _ ⟨by linarith [hmem.1], hmem.2⟩).differentiableAt.hasDerivAt.comp t hd2
  have hderiv : _root_.deriv f t =
      (q * t ^ (q - 1)) * u (t ^ ((p : ℝ)⁻¹)) +
        t ^ q * (_root_.deriv u (t ^ ((p : ℝ)⁻¹)) * ((p : ℝ)⁻¹ * t ^ ((p : ℝ)⁻¹ - 1))) := by
    rw [hev_eq.deriv_eq, (hd1.fun_mul hd_u).deriv]
  have hpow_mul : ∀ a : ℝ, t * t ^ (a - 1) = t ^ a := fun a ↦ by
    conv_lhs => arg 1; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht.1, add_sub_cancel]
  have hnum_eq : t * _root_.deriv f t = t ^ q * (q * u (t ^ ((p : ℝ)⁻¹)) +
      (p : ℝ)⁻¹ * t ^ ((p : ℝ)⁻¹) * _root_.deriv u (t ^ ((p : ℝ)⁻¹))) := by
    rw [hderiv, mul_add]
    calc
      t * (q * t ^ (q - 1) * u (t ^ ((p : ℝ)⁻¹))) +
          t * (t ^ q * (_root_.deriv u (t ^ ((p : ℝ)⁻¹)) * ((p : ℝ)⁻¹ * t ^ ((p : ℝ)⁻¹ - 1))))
        = q * (t * t ^ (q - 1)) * u (t ^ ((p : ℝ)⁻¹)) +
          t ^ q * ((p : ℝ)⁻¹ * (t * t ^ ((p : ℝ)⁻¹ - 1)) * _root_.deriv u (t ^ ((p : ℝ)⁻¹))) := by
            ring
      _ = t ^ q * (q * u (t ^ ((p : ℝ)⁻¹)) +
          (p : ℝ)⁻¹ * t ^ ((p : ℝ)⁻¹) * _root_.deriv u (t ^ ((p : ℝ)⁻¹))) := by
            rw [hpow_mul q, hpow_mul (p : ℝ)⁻¹]; ring
  rw [hnum_eq, hf_eq t ht, mul_div_mul_left _ _ (Real.rpow_pos_of_pos ht.1 q).ne']

private lemma semialgebraicOrderRight_pos_of_tendsto_zero {f : ℝ → ℝ} {D : Set ℝ}
    (hf : TauCeti.IsUnarySemialgebraicOn f D) (hD : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ D)
    (hf0 : ¬ f =ᶠ[𝓝[>] 0] 0) (htend : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    0 < TauCeti.semialgebraicOrderRight hf hD hf0 := by
  by_contra hle
  push Not at hle
  obtain ⟨c, hc, hdiv⟩ := TauCeti.semialgebraicOrderRight_spec hf hD hf0
  let q : ℚ := TauCeti.semialgebraicOrderRight hf hD hf0
  rcases eq_or_lt_of_le hle with hq0 | hq_lt
  · have hprod : Tendsto (fun t : ℝ ↦ f t / t ^ (q : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      refine htend.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t _
      simp [q, hq0]
    exact hc (tendsto_nhds_unique hdiv hprod)
  · have hneg : (0 : ℝ) < -(q : ℝ) := neg_pos.mpr (Rat.cast_lt_zero.mpr hq_lt)
    have hpow : Tendsto (fun t : ℝ ↦ t ^ (-(q : ℝ))) (𝓝[>] 0) (𝓝 0) :=
      tendsto_rpow_nhdsGT_zero_of_pos hneg
    have hprod : Tendsto (fun t : ℝ ↦ f t / t ^ (q : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hmul := htend.mul hpow
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [div_eq_mul_inv, Real.rpow_neg ht.1.le]
    exact hc (tendsto_nhds_unique hdiv hprod)

private lemma vecToMat_eq_sum {r rPlus : Type*} [Fintype r] [Fintype rPlus] [DecidableEq r]
    [DecidableEq rPlus] (f : r × rPlus → ℝ) :
    vecToMat f = ∑ p : r × rPlus, f p • Matrix.single p.1 p.2 (1 : ℝ) := by
  ext i j
  simp only [vecToMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (i, j)]
  · simp
  · intro p _ hp
    simp only [Matrix.single_apply]
    split_ifs with h
    · exact absurd (by ext <;> simp [h]) hp
    · simp
  · simp

private lemma deriv_epmObj_comp_curve {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) (X : Matrix r rPlus ℝ)
    (η : r × rPlus → ℝ → ℝ) {δ : ℝ} (hη_diff : ∀ p, DifferentiableOn ℝ (η p) (Ioo 0 δ))
    {t : ℝ} (ht : t ∈ Ioo 0 δ) :
    let Y : ℝ → Matrix r rPlus ℝ := fun s ↦ X + vecToMat (fun p ↦ η p s)
    _root_.deriv (fun s ↦ epmObj W lam (Y s)) t =
      ⟪epmGrad W lam (Y t), vecToMat (fun p ↦ _root_.deriv (η p) t)⟫_ℝ := by
  intro Y
  classical
  have hY_deriv : HasDerivAt Y (vecToMat (fun p ↦ _root_.deriv (η p) t)) t := by
    rw [show Y = fun s ↦ X + ∑ p : r × rPlus, η p s • Matrix.single p.1 p.2 (1 : ℝ) from
      funext fun s ↦ congrArg (X + ·) (vecToMat_eq_sum _), vecToMat_eq_sum]
    refine (HasDerivAt.fun_sum fun p _ ↦ ?_).const_add X
    exact ((hη_diff p t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt.smul_const
      (Matrix.single p.1 p.2 (1 : ℝ))
  have hd := ((hasFDerivAt_epmObj W lam (Y t)).comp_hasDerivAt t hY_deriv).deriv
  erw [frobeniusInnerCLM_apply] at hd
  exact hd

private lemma bad_curve_puiseux_contradiction {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {X : Matrix r rPlus ℝ} (hQ : X ∈ rowOrthonormalSet r rPlus)
    (hP : X ∈ nonnegImageSet rPlus W)
    {δ : ℝ} (hδ : 0 < δ) {η : r × rPlus → ℝ → ℝ}
    (hη_nash : ∀ p, TauCeti.IsUnaryNashOn (η p) (Ioo 0 δ))
    (hη_sign : ∀ p, (∀ t ∈ Ioo 0 δ, 0 < η p t) ∨ (∀ t ∈ Ioo 0 δ, η p t < 0) ∨
      (∀ t ∈ Ioo 0 δ, η p t = 0))
    (hη_lim : ∀ p, Tendsto (η p) (𝓝[>] 0) (𝓝 0))
    (hWX_sign : ∀ p : n × rPlus,
      (∀ t ∈ Ioo 0 δ, 0 < (W * (X + vecToMat (fun q ↦ η q t))) p.1 p.2) ∨
      (∀ t ∈ Ioo 0 δ, (W * (X + vecToMat (fun q ↦ η q t))) p.1 p.2 < 0) ∨
      (∀ t ∈ Ioo 0 δ, (W * (X + vecToMat (fun q ↦ η q t))) p.1 p.2 = 0))
    (hY_bad : ∀ t ∈ Ioo 0 δ,
      (X + vecToMat (fun p ↦ η p t)) ∈ signPreservingSet W X ∧
      0 < epmObj W lam (X + vecToMat (fun p ↦ η p t)) ∧
      ‖epmGrad W lam (X + vecToMat (fun p ↦ η p t))‖ *
        ‖(X + vecToMat (fun p ↦ η p t)) - X‖ ≤
        epmObj W lam (X + vecToMat (fun p ↦ η p t))) :
    False := by
  classical
  let Y : ℝ → Matrix r rPlus ℝ := fun t ↦ X + vecToMat (fun p ↦ η p t)
  let T : Matrix n rPlus ℝ := negIndicator (W * Y (δ / 2))
  let h : ℝ → ℝ := fun t ↦ polyPieceObj W lam T (Y t)
  let r2 : ℝ → ℝ := fun t ↦ ∑ p : r × rPlus, η p t ^ 2
  have hI_sa : TauCeti.IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ Ioo 0 δ} := isSemialgebraic_fin1_Ioo δ
  have hhalf : δ / 2 ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  have hind_eq : ∀ t ∈ Ioo 0 δ, negIndicator (W * Y t) = T := fun t ht ↦ by
    ext i j
    simp only [T, negIndicator_apply]
    rcases hWX_sign (i, j) with hp | hn | hz
    · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr (hp t ht).le),
        ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr (hp (δ / 2) hhalf).le)]
    · rw [ite_eq_left_iff.mpr fun hlt ↦ absurd (hn t ht) hlt,
        ite_eq_left_iff.mpr fun hlt ↦ absurd (hn (δ / 2) hhalf) hlt]
    · have hzt : (W * Y t) i j = 0 := hz t ht
      have hzh : (W * Y (δ / 2)) i j = 0 := hz (δ / 2) hhalf
      rw [hzt, hzh]
  have hh_eq : ∀ t ∈ Ioo 0 δ, h t = epmObj W lam (Y t) := fun t ht ↦ by
    dsimp only [h]
    rw [← hind_eq t ht, polyPieceObj_negIndicator_self]
  have hr2_eq : ∀ t : ℝ, r2 t = ‖Y t - X‖ ^ 2 := fun t ↦ by
    dsimp only [r2, Y]
    rw [add_sub_cancel_left, frobenius_norm_sq_eq_sum_sq, ← Fintype.sum_prod_type']
    simp [vecToMat]
  have hY_entry_nash : ∀ (i : r) (j : rPlus),
      TauCeti.IsUnaryNashOn (fun t ↦ Y t i j) (Ioo 0 δ) := fun i j ↦ by
    simpa [Y, vecToMat, add_comm] using
      (TauCeti.isUnaryNashOn_const (X i j) hI_sa).add (hη_nash (i, j))
  have hh_nash : TauCeti.IsUnaryNashOn h (Ioo 0 δ) := by
    have hpoly_eq : h = fun t ↦
        (1 / 4 : ℝ) * ∑ a : r, ∑ b : r,
          ((∑ k : rPlus, Y t a k * Y t b k) - (1 : Matrix r r ℝ) a b) ^ 2 +
        (lam / 2) * ∑ i : n, ∑ j : rPlus,
          ((∑ k : r, W i k * Y t k j) * T i j) ^ 2 := by
      ext t
      dsimp only [h]
      rw [polyPieceObj_def, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.hadamard_apply]
    rw [hpoly_eq]
    refine (TauCeti.IsUnaryNashOn.smul (1 / 4) (TauCeti.isUnaryNashOn_finset_sum _ hI_sa fun a _ ↦
      TauCeti.isUnaryNashOn_finset_sum _ hI_sa fun b _ ↦ ((TauCeti.isUnaryNashOn_finset_sum _
        hI_sa fun k _ ↦ (hY_entry_nash a k).mul (hY_entry_nash b k)).sub
        (TauCeti.isUnaryNashOn_const _ hI_sa)).pow 2)).add
      (TauCeti.IsUnaryNashOn.smul (lam / 2) (TauCeti.isUnaryNashOn_finset_sum _ hI_sa fun i _ ↦
        TauCeti.isUnaryNashOn_finset_sum _ hI_sa fun j _ ↦ ((TauCeti.isUnaryNashOn_finset_sum _
          hI_sa fun k _ ↦ (hY_entry_nash k j).smul (W i k)).mul
          (TauCeti.isUnaryNashOn_const _ hI_sa)).pow 2))
  have hr2_nash : TauCeti.IsUnaryNashOn r2 (Ioo 0 δ) :=
    TauCeti.isUnaryNashOn_finset_sum _ hI_sa fun p _ ↦ (hη_nash p).pow 2
  have hh_pos : ∀ t ∈ Ioo 0 δ, 0 < h t := fun t ht ↦ by
    rw [hh_eq t ht]; exact (hY_bad t ht).2.1
  have hr2_pos : ∀ t ∈ Ioo 0 δ, 0 < r2 t := fun t ht ↦ by
    rw [hr2_eq t]
    have hne : Y t - X ≠ 0 := fun h0 ↦ by
      have hYeq : Y t = X := sub_eq_zero.mp h0
      have hp0 := hh_pos t ht
      rw [hh_eq t ht, hYeq, epmObj_eq_zero_of_mem_inter hQ hP] at hp0
      exact lt_irrefl 0 hp0
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hh_le_r2 : ∀ t ∈ Ioo 0 δ, h t ≤ r2 t ^ 2 := fun t ht ↦ by
    rw [hh_eq t ht, hr2_eq t]
    have h4 := epmObj_le_dist_pow_four_of_grad_le hlam hQ hP (hY_bad t ht).1
      (hY_bad t ht).2.1 (hY_bad t ht).2.2
    linarith [show (‖Y t - X‖ ^ 2) ^ 2 = ‖Y t - X‖ ^ 4 by ring]
  have hh_ne0 : ¬ h =ᶠ[𝓝[>] 0] 0 := fun h0 ↦ by
    obtain ⟨t, ht1, ht2⟩ := (h0.and (Ioo_mem_nhdsGT hδ)).exists
    exact (hh_pos t ht2).ne' ht1
  have hr2_ne0 : ¬ r2 =ᶠ[𝓝[>] 0] 0 := fun h0 ↦ by
    obtain ⟨t, ht1, ht2⟩ := (h0.and (Ioo_mem_nhdsGT hδ)).exists
    exact (hr2_pos t ht2).ne' ht1
  have hr2_lim : Tendsto r2 (𝓝[>] 0) (𝓝 0) := by
    have hsum0 : Tendsto (fun t ↦ ∑ p : r × rPlus, η p t ^ 2) (𝓝[>] 0)
        (𝓝 (∑ _p : r × rPlus, (0 : ℝ))) :=
      tendsto_finsetSum Finset.univ fun p _ ↦ by simpa using (hη_lim p).pow 2
    rw [Finset.sum_const_zero] at hsum0
    exact hsum0
  let hD : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  let q_r : ℚ := TauCeti.semialgebraicOrderRight hr2_nash.isUnarySemialgebraicOn hD hr2_ne0
  let q_h : ℚ := TauCeti.semialgebraicOrderRight hh_nash.isUnarySemialgebraicOn hD hh_ne0
  have hqr_pos : 0 < q_r :=
    semialgebraicOrderRight_pos_of_tendsto_zero hr2_nash.isUnarySemialgebraicOn hD hr2_ne0 hr2_lim
  obtain ⟨c_r, hc_r, hr2_div⟩ :=
    TauCeti.semialgebraicOrderRight_spec hr2_nash.isUnarySemialgebraicOn hD hr2_ne0
  have h2qr_le_qh : (2 : ℝ) * (q_r : ℝ) ≤ (q_h : ℝ) := by
    refine TauCeti.le_semialgebraicOrderRight_of_rpow_bound hh_nash.isUnarySemialgebraicOn hD hh_ne0
      (C := (|c_r| + 1) ^ 2) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ,
      hr2_div.abs.eventually (ge_mem_nhds (lt_add_one |c_r|))] with t ht hbd
    have htp : 0 < t ^ (q_r : ℝ) := Real.rpow_pos_of_pos ht.1 _
    rw [abs_div, abs_of_pos htp, div_le_iff₀ htp] at hbd
    have hrt : r2 t ≤ (|c_r| + 1) * t ^ (q_r : ℝ) := (le_abs_self _).trans hbd
    have hsq : r2 t ^ 2 ≤ ((|c_r| + 1) * t ^ (q_r : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (hr2_pos t ht).le hrt 2
    rw [abs_of_pos (hh_pos t ht)]
    calc
      h t ≤ r2 t ^ 2 := hh_le_r2 t ht
      _ ≤ ((|c_r| + 1) * t ^ (q_r : ℝ)) ^ 2 := hsq
      _ = (|c_r| + 1) ^ 2 * t ^ ((2 : ℝ) * (q_r : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast (t ^ (q_r : ℝ)) 2, ← Real.rpow_mul ht.1.le,
          mul_comm (q_r : ℝ), Nat.cast_ofNat]
  have hineq : ∀ t ∈ Ioo 0 δ,
      (t * _root_.deriv h t / h t) ^ 2 ≤
        ∑ p : r × rPlus, (t * _root_.deriv (η p) t) ^ 2 / r2 t := by
    intro t ht
    have hderiv_eq : _root_.deriv h t =
        ⟪epmGrad W lam (Y t), vecToMat (fun p ↦ _root_.deriv (η p) t)⟫_ℝ := by
      have hev : h =ᶠ[𝓝 t] fun s ↦ epmObj W lam (Y s) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hh_eq s hs
      rw [hev.deriv_eq]
      exact deriv_epmObj_comp_curve W lam X η (fun p ↦ (hη_nash p).differentiableOn) ht
    have hcs : (t * _root_.deriv h t) ^ 2 ≤
        ‖epmGrad W lam (Y t)‖ ^ 2 * ∑ p : r × rPlus, (t * _root_.deriv (η p) t) ^ 2 := by
      rw [hderiv_eq]
      have habs : |⟪epmGrad W lam (Y t), vecToMat (fun p ↦ _root_.deriv (η p) t)⟫_ℝ| ≤
          ‖epmGrad W lam (Y t)‖ * ‖vecToMat (fun p ↦ _root_.deriv (η p) t)‖ :=
        abs_real_inner_le_norm _ _
      have hsq : ⟪epmGrad W lam (Y t), vecToMat (fun p ↦ _root_.deriv (η p) t)⟫_ℝ ^ 2 ≤
          ‖epmGrad W lam (Y t)‖ ^ 2 * ‖vecToMat (fun p ↦ _root_.deriv (η p) t)‖ ^ 2 := by
        simpa [sq_abs, mul_pow] using
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hvec_norm : ‖vecToMat (fun p ↦ _root_.deriv (η p) t)‖ ^ 2 =
          ∑ p : r × rPlus, _root_.deriv (η p) t ^ 2 := by
        rw [frobenius_norm_sq_eq_sum_sq, ← Fintype.sum_prod_type']; simp [vecToMat]
      calc
        (t * ⟪epmGrad W lam (Y t), vecToMat (fun p ↦ _root_.deriv (η p) t)⟫_ℝ) ^ 2
          = t ^ 2 * ⟪epmGrad W lam (Y t), vecToMat (fun p ↦ _root_.deriv (η p) t)⟫_ℝ ^ 2 := by ring
        _ ≤ t ^ 2 * (‖epmGrad W lam (Y t)‖ ^ 2 *
            ∑ p : r × rPlus, _root_.deriv (η p) t ^ 2) := by
          rw [← hvec_norm]
          exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = ‖epmGrad W lam (Y t)‖ ^ 2 * ∑ p : r × rPlus, (t * _root_.deriv (η p) t) ^ 2 := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hbad_sq : ‖epmGrad W lam (Y t)‖ ^ 2 * r2 t ≤ h t ^ 2 := by
      have hbd := (hY_bad t ht).2.2
      rw [← hh_eq t ht] at hbd
      have hsq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hbd 2
      simpa [hr2_eq t, mul_pow, Y] using hsq
    have hht : 0 < h t := hh_pos t ht
    have hr2t : 0 < r2 t := hr2_pos t ht
    rw [div_pow, ← Finset.sum_div, div_le_div_iff₀ (sq_pos_of_pos hht) hr2t]
    calc
      (t * _root_.deriv h t) ^ 2 * r2 t
        ≤ (‖epmGrad W lam (Y t)‖ ^ 2 * ∑ p : r × rPlus, (t * _root_.deriv (η p) t) ^ 2) *
            r2 t := mul_le_mul_of_nonneg_right hcs hr2t.le
      _ = (‖epmGrad W lam (Y t)‖ ^ 2 * r2 t) * ∑ p : r × rPlus, (t * _root_.deriv (η p) t) ^ 2 := by
            ring
      _ ≤ h t ^ 2 * ∑ p : r × rPlus, (t * _root_.deriv (η p) t) ^ 2 :=
            mul_le_mul_of_nonneg_right hbad_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (∑ p : r × rPlus, (t * _root_.deriv (η p) t) ^ 2) * h t ^ 2 := mul_comm _ _
  let S₁ : Finset (r × rPlus) := Finset.univ.filter fun p ↦
    ∃ hη0 : ¬ η p =ᶠ[𝓝[>] 0] 0,
      2 * TauCeti.semialgebraicOrderRight (hη_nash p).isUnarySemialgebraicOn hD hη0 = q_r
  have hS₁_bound : ∀ p ∈ S₁, ∀ᶠ t : ℝ in 𝓝[>] 0,
      (t * _root_.deriv (η p) t) ^ 2 / r2 t ≤ ((q_r : ℝ) ^ 2 / 2) * (η p t ^ 2 / r2 t) := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hη0, hq_eq⟩
    have hlog := tendsto_mul_deriv_div_self_of_isUnaryNashOn hδ (hη_nash p) hη0
    have hq_val : (TauCeti.semialgebraicOrderRight (hη_nash p).isUnarySemialgebraicOn hD hη0 : ℝ) =
        (q_r : ℝ) / 2 := by
      have hq2 : (2 : ℝ) *
          (TauCeti.semialgebraicOrderRight (hη_nash p).isUnarySemialgebraicOn hD hη0 : ℝ) =
          (q_r : ℝ) := by exact_mod_cast hq_eq
      linarith
    have hsq_tend : Tendsto (fun t : ℝ ↦ (t * _root_.deriv (η p) t / η p t) ^ 2)
        (𝓝[>] 0) (𝓝 ((q_r : ℝ) ^ 2 / 4)) := by
      simpa [hq_val, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using (hlog.pow 2)
    have hlt_lim : (q_r : ℝ) ^ 2 / 4 < (q_r : ℝ) ^ 2 / 2 := by
      have : (0 : ℝ) < (q_r : ℝ) ^ 2 := sq_pos_of_pos (Rat.cast_pos.mpr hqr_pos)
      linarith
    have hη_ne_on : ∀ t ∈ Ioo 0 δ, η p t ≠ 0 := fun t ht h0 ↦ by
      rcases hη_sign p with hpos | hneg | hz
      · exact (hpos t ht).ne' h0
      · exact (hneg t ht).ne h0
      · exact hη0 (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) hz)
    filter_upwards [Ioo_mem_nhdsGT hδ, hsq_tend.eventually (gt_mem_nhds hlt_lim)]
      with t ht hle
    have hr2t : 0 ≤ r2 t := (hr2_pos t ht).le
    have hmul : (t * _root_.deriv (η p) t / η p t) ^ 2 * (η p t ^ 2 / r2 t) ≤
        ((q_r : ℝ) ^ 2 / 2) * (η p t ^ 2 / r2 t) :=
      mul_le_mul_of_nonneg_right hle.le (div_nonneg (sq_nonneg _) hr2t)
    rwa [div_pow, div_mul_div_cancel₀ (pow_ne_zero 2 (hη_ne_on t ht))] at hmul
  have hS₂_zero : ∀ p ∈ (Finset.univ \ S₁),
      Tendsto (fun t : ℝ ↦ (t * _root_.deriv (η p) t) ^ 2 / r2 t) (𝓝[>] 0) (𝓝 0) := by
    intro p hp
    have hp_not : p ∉ S₁ := (Finset.mem_sdiff.mp hp).2
    by_cases hη0 : η p =ᶠ[𝓝[>] 0] 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      rcases hη_sign p with hpos | hneg | hz
      · exact absurd (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) hpos) fun hpos' ↦ by
          obtain ⟨s, hs1, hs2⟩ := (hpos'.and hη0).exists
          exact hs1.ne' hs2
      · exact absurd (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) hneg) fun hneg' ↦ by
          obtain ⟨s, hs1, hs2⟩ := (hneg'.and hη0).exists
          exact hs1.ne hs2
      · have hev : η p =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hz
        have hdt : _root_.deriv (η p) t = 0 := by simpa using hev.deriv_eq
        simp [hdt]
    · let q_p := TauCeti.semialgebraicOrderRight (hη_nash p).isUnarySemialgebraicOn hD hη0
      have hq_ne : 2 * q_p ≠ q_r := fun heq ↦
        hp_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hη0, heq⟩)
      have hqr_le : (q_r : ℝ) / 2 ≤ (q_p : ℝ) := by
        refine TauCeti.le_semialgebraicOrderRight_of_rpow_bound
          (hη_nash p).isUnarySemialgebraicOn hD hη0 (C := Real.sqrt (|c_r| + 1)) ?_
        filter_upwards [Ioo_mem_nhdsGT hδ,
          hr2_div.abs.eventually (ge_mem_nhds (lt_add_one |c_r|))] with t ht hbd
        have htp : 0 < t ^ (q_r : ℝ) := Real.rpow_pos_of_pos ht.1 _
        rw [abs_div, abs_of_pos htp, div_le_iff₀ htp] at hbd
        have hη2 : η p t ^ 2 ≤ (|c_r| + 1) * t ^ (q_r : ℝ) := by
          have hsum_le : η p t ^ 2 ≤ r2 t := by
            dsimp only [r2]
            exact Finset.single_le_sum (f := fun q ↦ η q t ^ 2) (fun q _ ↦ sq_nonneg (η q t))
              (Finset.mem_univ p)
          exact hsum_le.trans ((le_abs_self _).trans hbd)
        have hsq_rt : η p t ^ 2 ≤ (Real.sqrt (|c_r| + 1) * t ^ ((q_r : ℝ) / 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (t ^ ((q_r : ℝ) / 2)) 2,
            ← Real.rpow_mul ht.1.le]
          simpa [div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hη2
        rw [← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt hsq_rt).trans_eq
          (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ht.1.le _)))
      have hqr_lt : (0 : ℝ) < 2 * (q_p : ℝ) - (q_r : ℝ) := by
        have hq_le_rat : q_r ≤ 2 * q_p := by
          exact_mod_cast (by linarith : (q_r : ℝ) ≤ 2 * (q_p : ℝ))
        have hq_lt_rat : q_r < 2 * q_p := lt_of_le_of_ne hq_le_rat hq_ne.symm
        exact sub_pos.mpr (by exact_mod_cast hq_lt_rat)
      obtain ⟨c_p, _, hη_div⟩ := TauCeti.semialgebraicOrderRight_spec
        (hη_nash p).isUnarySemialgebraicOn hD hη0
      have hlog := tendsto_mul_deriv_div_self_of_isUnaryNashOn hδ (hη_nash p) hη0
      have hratio_tend : Tendsto (fun t : ℝ ↦ η p t ^ 2 / r2 t) (𝓝[>] 0) (𝓝 0) := by
        have hlim := ((hη_div.pow 2).div hr2_div hc_r).mul
          (tendsto_rpow_nhdsGT_zero_of_pos hqr_lt)
        rw [mul_zero] at hlim
        refine hlim.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
        change ((η p t / t ^ (q_p : ℝ)) ^ 2 / (r2 t / t ^ (q_r : ℝ))) *
            t ^ (2 * (q_p : ℝ) - (q_r : ℝ)) = η p t ^ 2 / r2 t
        have hp_p : 0 < t ^ (q_p : ℝ) := Real.rpow_pos_of_pos ht.1 _
        have hp_r : 0 < t ^ (q_r : ℝ) := Real.rpow_pos_of_pos ht.1 _
        have hsub : t ^ (2 * (q_p : ℝ) - (q_r : ℝ)) = t ^ (2 * (q_p : ℝ)) / t ^ (q_r : ℝ) :=
          Real.rpow_sub ht.1 (2 * (q_p : ℝ)) (q_r : ℝ)
        have h2 : (t ^ (q_p : ℝ)) ^ 2 = t ^ (2 * (q_p : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le, mul_comm, Nat.cast_ofNat]
        rw [div_pow, hsub, ← h2]
        field_simp [hp_p.ne', hp_r.ne', (hr2_pos t ht).ne']
      have hterm_tend : Tendsto (fun t : ℝ ↦
          (t * _root_.deriv (η p) t / η p t) ^ 2 * (η p t ^ 2 / r2 t)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hlog.pow 2).mul hratio_tend
      have hη_ne_on : ∀ t ∈ Ioo 0 δ, η p t ≠ 0 := fun t ht h0 ↦ by
        rcases hη_sign p with hpos | hneg | hz
        · exact (hpos t ht).ne' h0
        · exact (hneg t ht).ne h0
        · exact hη0 (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) hz)
      refine hterm_tend.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero 2 (hη_ne_on t ht))]
  have hS₂_sum_zero : Tendsto (fun t : ℝ ↦
      ∑ p ∈ Finset.univ \ S₁, (t * _root_.deriv (η p) t) ^ 2 / r2 t) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ \ S₁) hS₂_zero
  have hS₁_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∑ p ∈ S₁, (t * _root_.deriv (η p) t) ^ 2 / r2 t ≤ (q_r : ℝ) ^ 2 / 2 := by
    have hall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ p ∈ S₁,
        (t * _root_.deriv (η p) t) ^ 2 / r2 t ≤ ((q_r : ℝ) ^ 2 / 2) * (η p t ^ 2 / r2 t) :=
      (Filter.eventually_all_finset S₁).mpr hS₁_bound
    filter_upwards [Ioo_mem_nhdsGT hδ, hall] with t ht hsum
    calc
      ∑ p ∈ S₁, (t * _root_.deriv (η p) t) ^ 2 / r2 t
        ≤ ∑ p ∈ S₁, ((q_r : ℝ) ^ 2 / 2) * (η p t ^ 2 / r2 t) := Finset.sum_le_sum hsum
      _ = ((q_r : ℝ) ^ 2 / 2) * ((∑ p ∈ S₁, η p t ^ 2) / r2 t) := by
        rw [← Finset.mul_sum, ← Finset.sum_div]
      _ ≤ ((q_r : ℝ) ^ 2 / 2) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one (hr2_pos t ht)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ sq_nonneg _
      _ = (q_r : ℝ) ^ 2 / 2 := mul_one _
  have hS₂_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∑ p ∈ Finset.univ \ S₁, (t * _root_.deriv (η p) t) ^ 2 / r2 t < (q_r : ℝ) ^ 2 / 4 :=
    hS₂_sum_zero.eventually (gt_mem_nhds (by
      have : (0 : ℝ) < (q_r : ℝ) ^ 2 := sq_pos_of_pos (Rat.cast_pos.mpr hqr_pos)
      positivity))
  have hh_log_sq : Tendsto (fun t : ℝ ↦ (t * _root_.deriv h t / h t) ^ 2)
      (𝓝[>] 0) (𝓝 ((q_h : ℝ) ^ 2)) :=
    (tendsto_mul_deriv_div_self_of_isUnaryNashOn hδ hh_nash hh_ne0).pow 2
  have h3qr_lt : 3 * (q_r : ℝ) ^ 2 < (q_h : ℝ) ^ 2 := by
    have hqr_pos_real : (0 : ℝ) < (q_r : ℝ) := Rat.cast_pos.mpr hqr_pos
    have h4 : 4 * (q_r : ℝ) ^ 2 ≤ (q_h : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hqr_pos_real]
  have hh_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 3 * (q_r : ℝ) ^ 2 < (t * _root_.deriv h t / h t) ^ 2 :=
    hh_log_sq.eventually (lt_mem_nhds h3qr_lt)
  have hI_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  obtain ⟨t, ht, h3, h1, h2⟩ := (hI_ev.and (hh_ev.and (hS₁_ev.and hS₂_ev))).exists
  have hsplit : ∑ p : r × rPlus, (t * _root_.deriv (η p) t) ^ 2 / r2 t =
      (∑ p ∈ S₁, (t * _root_.deriv (η p) t) ^ 2 / r2 t) +
        (∑ p ∈ Finset.univ \ S₁, (t * _root_.deriv (η p) t) ^ 2 / r2 t) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S₁), add_comm]
  have hle := hineq t ht
  rw [hsplit] at hle
  linarith [sq_nonneg (q_r : ℝ)]

private lemma not_mem_closure_bad {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 ≤ lam) {X : Matrix r rPlus ℝ}
    (hQ : X ∈ rowOrthonormalSet r rPlus) (hP : X ∈ nonnegImageSet rPlus W) :
    X ∉ closure {Xtilde : Matrix r rPlus ℝ | Xtilde ∈ signPreservingSet W X ∧
      0 < epmObj W lam Xtilde ∧ ‖epmGrad W lam Xtilde‖ * ‖Xtilde - X‖ ≤ epmObj W lam Xtilde} := by
  intro hclo
  let Bad : Set (Matrix r rPlus ℝ) := {Xtilde : Matrix r rPlus ℝ |
    Xtilde ∈ signPreservingSet W X ∧ 0 < epmObj W lam Xtilde ∧
      ‖epmGrad W lam Xtilde‖ * ‖Xtilde - X‖ ≤ epmObj W lam Xtilde}
  let e := uncurryCLE r rPlus
  let BadVec : Set (r × rPlus → ℝ) := {v | vecToMat v ∈ Bad}
  have hvt : ∀ Z : Matrix r rPlus ℝ, vecToMat (e Z) = Z := fun Z ↦ e.left_inv Z
  have hBadVec_eq : BadVec = ⇑e '' Bad := by
    ext v
    refine ⟨fun hv ↦ ⟨vecToMat v, hv, e.right_inv v⟩, ?_⟩
    rintro ⟨Y, hY, rfl⟩
    simpa [BadVec, hvt Y] using hY
  have hx₀ : e X ∈ closure BadVec \ BadVec := by
    refine ⟨?_, fun hmem ↦ ?_⟩
    · rw [hBadVec_eq, show (⇑e '' Bad) = (⇑e.toHomeomorph '' Bad) from rfl,
        ← e.toHomeomorph.image_closure Bad]
      exact ⟨X, hclo, rfl⟩
    · have hXbad : X ∈ Bad := by simpa [BadVec, hvt X] using hmem
      have hpos := hXbad.2.1
      rw [epmObj_eq_zero_of_mem_inter hQ hP] at hpos
      exact lt_irrefl 0 hpos
  let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ := FirstOrder.Language.orderStructure ℝ
  have _ : (FirstOrder.Language.ring.sum FirstOrder.Language.order).IsOMinimal ℝ :=
    FirstOrder.Language.isOMinimal_real_orderedRing
  have hBadVec_def := TauCeti.isSemialgebraic_iff_definable_real.mp (isSemialgebraic_badVec W lam X)
  obtain ⟨δ₀, γ, hδ₀, hγ_def, _, hγ_mem, hγ_lim⟩ :=
    FirstOrder.Language.exists_continuousOn_definable_curve_selection_orderedField hBadVec_def hx₀
  let η : r × rPlus → ℝ → ℝ := fun p t ↦ γ t p - X p.1 p.2
  have hη_sa : ∀ p, TauCeti.IsUnarySemialgebraic (η p) := fun p ↦
    (isUnarySemialgebraic_of_definableFun (hγ_def p)).sub
      (TauCeti.isUnarySemialgebraic_const (X p.1 p.2))
  have hWX_sa : ∀ q : n × rPlus,
      TauCeti.IsUnarySemialgebraic (fun t ↦ (W * (X + vecToMat (fun p ↦ η p t))) q.1 q.2) :=
    fun q ↦ by
      have heq : (fun t ↦ (W * (X + vecToMat (fun p ↦ η p t))) q.1 q.2) =
          fun t ↦ ∑ k : r, W q.1 k * γ t (k, q.2) := by
        ext t
        simp only [Matrix.mul_apply, Matrix.add_apply, vecToMat, Matrix.of_apply, η, add_sub_cancel]
      rw [heq]
      exact TauCeti.isUnarySemialgebraicOn_finset_sum Finset.univ (by simp) fun k _ ↦
        (isUnarySemialgebraic_of_definableFun (hγ_def (k, q.2))).smul (W q.1 k)
  obtain ⟨δ₁, hδ₁, hη_nash_all⟩ := exists_pos_forall_Ioo (ι := r × rPlus)
    (P := fun p d ↦ TauCeti.IsUnaryNashOn (η p) (Ioo 0 d) ∧
      ((∀ t ∈ Ioo 0 d, 0 < η p t) ∨ (∀ t ∈ Ioo 0 d, η p t < 0) ∨ (∀ t ∈ Ioo 0 d, η p t = 0)))
    (fun p d₁ d₂ hd₁ hle ⟨hn, hs⟩ ↦
      ⟨hn.mono (isSemialgebraic_fin1_Ioo d₁) (Ioo_subset_Ioo_right hle),
        hs.imp (fun h t ht ↦ h t ⟨ht.1, ht.2.trans_le hle⟩)
          (fun hs' ↦ hs'.imp (fun h t ht ↦ h t ⟨ht.1, ht.2.trans_le hle⟩)
            (fun h t ht ↦ h t ⟨ht.1, ht.2.trans_le hle⟩))⟩)
    fun p ↦ (hη_sa p).exists_nash_and_const_sign_eventually
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
  obtain ⟨δ₂, hδ₂, hWX_sign_all⟩ := exists_pos_forall_Ioo (ι := n × rPlus)
    (P := fun q d ↦
      (∀ t ∈ Ioo 0 d, 0 < (W * (X + vecToMat (fun p ↦ η p t))) q.1 q.2) ∨
      (∀ t ∈ Ioo 0 d, (W * (X + vecToMat (fun p ↦ η p t))) q.1 q.2 < 0) ∨
      (∀ t ∈ Ioo 0 d, (W * (X + vecToMat (fun p ↦ η p t))) q.1 q.2 = 0))
    (fun q d₁ d₂ _ hle hs ↦
      hs.imp (fun h t ht ↦ h t ⟨ht.1, ht.2.trans_le hle⟩)
        (fun hs' ↦ hs'.imp (fun h t ht ↦ h t ⟨ht.1, ht.2.trans_le hle⟩)
          (fun h t ht ↦ h t ⟨ht.1, ht.2.trans_le hle⟩)))
    fun q ↦ by
      obtain ⟨d, hd, _, hs⟩ := (hWX_sa q).exists_nash_and_const_sign_eventually
        (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
      exact ⟨d, hd, hs⟩
  let δ := min δ₀ (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
  have hδ_le1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hη_lim_all : ∀ p, Tendsto (η p) (𝓝[>] 0) (𝓝 0) := fun p ↦ by
    have heX : e X p = X p.1 p.2 := rfl
    have hcoord : Tendsto (fun t ↦ γ t p) (𝓝[>] 0) (𝓝 (X p.1 p.2)) :=
      heX ▸ (continuous_apply p).continuousAt.tendsto.comp hγ_lim
    simpa [η] using hcoord.sub_const (X p.1 p.2)
  refine bad_curve_puiseux_contradiction hlam hQ hP hδ
    (fun p ↦ (hη_nash_all p).1.mono (isSemialgebraic_fin1_Ioo δ) (Ioo_subset_Ioo_right hδ_le1))
    (fun p ↦ (hη_nash_all p).2.imp (fun h t ht ↦ h t ⟨ht.1, ht.2.trans_le hδ_le1⟩)
      (fun hs' ↦ hs'.imp (fun h t ht ↦ h t ⟨ht.1, ht.2.trans_le hδ_le1⟩)
        (fun h t ht ↦ h t ⟨ht.1, ht.2.trans_le hδ_le1⟩)))
    hη_lim_all
    (fun q ↦ (hWX_sign_all q).imp (fun h t ht ↦ h t ⟨ht.1, ht.2.trans_le hδ_le2⟩)
      (fun hs' ↦ hs'.imp (fun h t ht ↦ h t ⟨ht.1, ht.2.trans_le hδ_le2⟩)
        (fun h t ht ↦ h t ⟨ht.1, ht.2.trans_le hδ_le2⟩)))
    (fun t ht ↦ by
      have hbadt : vecToMat (γ t) ∈ Bad := hγ_mem t ⟨ht.1, ht.2.trans_le hδ_le0⟩
      have hYeq : X + vecToMat (fun p ↦ η p t) = vecToMat (γ t) := by
        ext i j; simp [η, vecToMat]
      rwa [hYeq])

end Theorem4CurveSelection

/-! ### 3. Theorem 4 (`\label{thm:fdf}`), Counterexamples, Eq. `\label{dff}`, and REPM Stopping -/

section DichotomyAndREPM

/-- Weak local inequality of Theorem 4 (`\label{thm:fdf}`): near any global minimizer
`X ∈ Q ∩ P` (`0 ≤ lam`), `f(Xtilde) ≤ ‖∇f(Xtilde)‖_F ‖Xtilde - X‖_F`. -/
theorem epmObj_le_norm_grad_mul_dist_near {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {X : Matrix r rPlus ℝ} (hQ : X ∈ rowOrthonormalSet r rPlus) (hP : X ∈ nonnegImageSet rPlus W) :
    ∀ᶠ Xtilde in 𝓝 X, epmObj W lam Xtilde ≤ ‖epmGrad W lam Xtilde‖ * ‖Xtilde - X‖ := by
  have hnot_clo : (closure {Xtilde : Matrix r rPlus ℝ | Xtilde ∈ signPreservingSet W X ∧
      0 < epmObj W lam Xtilde ∧
      ‖epmGrad W lam Xtilde‖ * ‖Xtilde - X‖ ≤ epmObj W lam Xtilde})ᶜ ∈ 𝓝 X :=
    isClosed_closure.isOpen_compl.mem_nhds (not_mem_closure_bad hlam hQ hP)
  filter_upwards [signPreservingSet_mem_nhds W X, hnot_clo] with Xtilde hmem hnot
  rcases eq_or_lt_of_le (epmObj_nonneg (W := W) hlam Xtilde) with h0 | hpos
  · rw [← h0]; positivity
  · by_contra hgt
    push Not at hgt
    exact hnot (subset_closure ⟨hmem, hpos, hgt.le⟩)

/-- **Theorem 4 (`\label{thm:fdf}`, guarded strict form)**: near any global minimizer `X ∈ Q ∩ P`
(`0 ≤ lam`), every `Xtilde` with `0 < f(Xtilde)` satisfies
`f(Xtilde) < ‖∇f(Xtilde)‖_F ‖Xtilde - X‖_F`. -/
theorem epmObj_lt_norm_grad_mul_dist_of_pos_near {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {X : Matrix r rPlus ℝ} (hQ : X ∈ rowOrthonormalSet r rPlus) (hP : X ∈ nonnegImageSet rPlus W) :
    ∃ U ∈ 𝓝 X, ∀ Xtilde ∈ U, 0 < epmObj W lam Xtilde →
      epmObj W lam Xtilde < ‖epmGrad W lam Xtilde‖ * ‖Xtilde - X‖ := by
  have hnot_clo : (closure {Xtilde : Matrix r rPlus ℝ | Xtilde ∈ signPreservingSet W X ∧
      0 < epmObj W lam Xtilde ∧
      ‖epmGrad W lam Xtilde‖ * ‖Xtilde - X‖ ≤ epmObj W lam Xtilde})ᶜ ∈ 𝓝 X :=
    isClosed_closure.isOpen_compl.mem_nhds (not_mem_closure_bad hlam hQ hP)
  refine ⟨signPreservingSet W X ∩ (closure {Xtilde : Matrix r rPlus ℝ |
      Xtilde ∈ signPreservingSet W X ∧ 0 < epmObj W lam Xtilde ∧
      ‖epmGrad W lam Xtilde‖ * ‖Xtilde - X‖ ≤ epmObj W lam Xtilde})ᶜ,
    Filter.inter_mem (signPreservingSet_mem_nhds W X) hnot_clo, fun Xtilde ⟨hmem, hnot⟩ hpos ↦ ?_⟩
  by_contra hle
  push Not at hle
  exact hnot (subset_closure ⟨hmem, hpos, hle⟩)

private noncomputable def cayleyRot (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let c := (1 - t ^ 2) / (1 + t ^ 2)
  let s := 2 * t / (1 + t ^ 2)
  Matrix.of fun i j : Fin 2 ↦
    match i.1, j.1 with
    | 0, 0 => c
    | 0, 1 => -s
    | 1, 0 => s
    | _, _ => c

/-- Counterexample showing why `0 < epmObj W lam Xtilde` is necessary in Theorem 4
(`\label{thm:fdf}`): for `W = [[2, 1], [1, 2]]` and `X = 1 ∈ Q ∩ P`, arbitrarily close Cayley
rotations `cayleyRot t ≠ X` stay inside `Q ∩ P`, giving `0 < 0` if `0 < f(Xtilde)` is dropped. -/
theorem not_strict_lt_of_globalMin_near_cayley {lam : ℝ} :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    X ∈ rowOrthonormalSet (Fin 2) (Fin 2) ∩ nonnegImageSet (Fin 2) W ∧
      ∀ U ∈ 𝓝 X, ∃ Xtilde ∈ U, Xtilde ≠ X ∧
        ¬ (epmObj W lam Xtilde < ‖epmGrad W lam Xtilde‖ * ‖Xtilde - X‖) := by
  intro W X
  have hQ : X ∈ rowOrthonormalSet (Fin 2) (Fin 2) := by simp [mem_rowOrthonormalSet_iff, X]
  have hP : X ∈ nonnegImageSet (Fin 2) W := by
    rw [mem_nonnegImageSet_iff]; intro i j; simp [X, W]; split_ifs <;> norm_num
  refine ⟨⟨hQ, hP⟩, fun U hU ↦ ?_⟩
  have hden_ne : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t ↦ by positivity
  have hcont : Continuous (cayleyRot : ℝ → Matrix (Fin 2) (Fin 2) ℝ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [cayleyRot, Matrix.of_apply]
    · exact (continuous_const.sub (continuous_id.pow 2)).div
        (continuous_const.add (continuous_id.pow 2)) hden_ne
    · exact ((continuous_const.mul continuous_id).div
        (continuous_const.add (continuous_id.pow 2)) hden_ne).neg
    · exact (continuous_const.mul continuous_id).div
        (continuous_const.add (continuous_id.pow 2)) hden_ne
    · exact (continuous_const.sub (continuous_id.pow 2)).div
        (continuous_const.add (continuous_id.pow 2)) hden_ne
  have h0 : cayleyRot 0 = X := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [cayleyRot, X]
  have hU' : cayleyRot ⁻¹' U ∈ 𝓝 (0 : ℝ) := hcont.continuousAt.preimage_mem_nhds (h0 ▸ hU)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU'
  let t : ℝ := min (1 / 8) (r / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hr)
  have ht_le : t ≤ 1 / 8 := min_le_left _ _
  have ht_mem : t ∈ cayleyRot ⁻¹' U :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
              exact (min_le_right _ _).trans_lt (half_lt_self hr))
  refine ⟨cayleyRot t, ht_mem, fun heq ↦ ?_, ?_⟩
  · have h01 : cayleyRot t 0 1 = X 0 1 := congr_fun (congr_fun heq 0) 1
    simp only [cayleyRot, Matrix.of_apply, Fin.val_zero, Fin.val_one, X, Matrix.one_apply_ne
      (by decide : (0 : Fin 2) ≠ 1)] at h01
    have : 0 < 2 * t / (1 + t ^ 2) := by positivity
    linarith
  · have hQt : cayleyRot t ∈ rowOrthonormalSet (Fin 2) (Fin 2) := by
      rw [mem_rowOrthonormalSet_iff]
      have hden0 : 1 + t ^ 2 ≠ 0 := by positivity
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, cayleyRot, Function.swap] <;>
        field_simp [hden0] <;> ring
    have hPt : cayleyRot t ∈ nonnegImageSet (Fin 2) W := by
      rw [mem_nonnegImageSet_iff]
      intro i j
      have hden : 0 < 1 + t ^ 2 := by positivity
      have ha : 0 ≤ (2 * (1 - t ^ 2) + 2 * t) / (1 + t ^ 2) :=
        div_nonneg (by nlinarith) hden.le
      have hb : 0 ≤ ((1 - t ^ 2) - 4 * t) / (1 + t ^ 2) :=
        div_nonneg (by nlinarith) hden.le
      have hc : 0 ≤ ((1 - t ^ 2) + 4 * t) / (1 + t ^ 2) :=
        div_nonneg (by nlinarith) hden.le
      have hd : 0 ≤ (2 * (1 - t ^ 2) - 2 * t) / (1 + t ^ 2) :=
        div_nonneg (by nlinarith) hden.le
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, W, cayleyRot]
      · linarith [show 2 * ((1 - t ^ 2) / (1 + t ^ 2)) + 2 * t / (1 + t ^ 2) =
            (2 * (1 - t ^ 2) + 2 * t) / (1 + t ^ 2) by ring]
      · linarith [show 2 * -(2 * t / (1 + t ^ 2)) + (1 - t ^ 2) / (1 + t ^ 2) =
            ((1 - t ^ 2) - 4 * t) / (1 + t ^ 2) by ring]
      · linarith [show 2 * (2 * t / (1 + t ^ 2)) + (1 - t ^ 2) / (1 + t ^ 2) =
            ((1 - t ^ 2) + 4 * t) / (1 + t ^ 2) by ring]
      · linarith [show 2 * ((1 - t ^ 2) / (1 + t ^ 2)) + -(2 * t / (1 + t ^ 2)) =
            (2 * (1 - t ^ 2) - 2 * t) / (1 + t ^ 2) by ring]
    have hf0 : epmObj W lam (cayleyRot t) = 0 := epmObj_eq_zero_of_mem_inter hQt hPt
    have hg0 : epmGrad W lam (cayleyRot t) = 0 := by
      rw [epmGrad_def, mem_rowOrthonormalSet_iff.mp hQt, sub_self, Matrix.zero_mul,
        negPart_eq_zero_iff.mpr (mem_nonnegImageSet_iff.mp hPt), Matrix.mul_zero, smul_zero,
        add_zero]
    rw [hf0, hg0, norm_zero, zero_mul]
    exact lt_irrefl 0

private noncomputable def nMinusDelta (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i.1, j.1 with
    | 0, 0 => -t ^ 2
    | 0, 1 => -t
    | 1, 0 => t
    | _, _ => -t ^ 2

/-- Counterexample refuting the source proof's lower bound `‖ℓ(Δ)‖_F ≥ c‖Δ‖_F` on `N_-`
(`line 583` of `EPM_CPF.tex`): for full-rank positive `W = [[2, 1], [1, 2]]`, `X = 1 ∈ Q ∩ P`,
`lam = 1`, and `Δ(t) = [[-t^2, -t], [t, -t^2]]`, `X + Δ(t) ∈ N_-` for `0 < t < 1/4`, while
`‖ℓ(Δ(t))‖_F / ‖Δ(t)‖_F = O(t) → 0`. -/
theorem not_ell_lower_bound_on_N_minus :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let g := fun Δ : Matrix (Fin 2) (Fin 2) ℝ ↦
      2 * ⟪Δᵀ * X, Δᵀ * Δ⟫_ℝ + ‖Δ * Δᵀ‖ ^ 2
    let ell := fun Δ : Matrix (Fin 2) (Fin 2) ℝ ↦
      X * Δᵀ * X + Δ * Xᵀ * X + (1 : ℝ) • (Wᵀ * ((W * Δ) ⊙ (negIndicator (W * X) +
        zeroIndicator (W * X))))
    ∀ c : ℝ, 0 < c → ∃ Δ : Matrix (Fin 2) (Fin 2) ℝ,
      X + Δ ∈ signPreservingSet W X ∧ g Δ < 0 ∧ Δ ≠ 0 ∧ ‖ell Δ‖ < c * ‖Δ‖ := by
  intro W X g ell c hc
  let t : ℝ := min (1 / 8) (c / 4)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le1 : t ≤ 1 / 8 := min_le_left _ _
  have ht_le2 : t ≤ c / 4 := min_le_right _ _
  refine ⟨nMinusDelta t, ?_, ?_, ?_, ?_⟩
  · rw [mem_signPreservingSet_iff]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, W, X, nMinusDelta] <;>
      nlinarith
  · have hg_eq : g (nMinusDelta t) = 2 * t ^ 4 * (t ^ 2 + 1) * (t ^ 2 - 1) := by
      dsimp only [g]
      rw [Matrix.frobenius_real_inner_eq_sum_mul, frobenius_norm_sq_eq_sum_sq]
      simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply, X, Matrix.one_apply,
        nMinusDelta, Matrix.of_apply, Fin.val_zero, Fin.val_one,
        (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte]
      ring
    rw [hg_eq]
    have hfac1 : 0 < 2 * t ^ 4 * (t ^ 2 + 1) := by positivity
    have hfac2 : t ^ 2 - 1 < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg hfac1 hfac2
  · intro h0
    have h01 := congr_fun (congr_fun h0 1) 0
    simp [nMinusDelta] at h01
    linarith
  · have hind0 : negIndicator (W * X) + zeroIndicator (W * X) = 0 := by
      ext i j
      have hpos_WX : 0 < (W * X) i j := by
        fin_cases i <;> fin_cases j <;> simp [W, X, Matrix.mul_apply, Fin.sum_univ_two]
      simp [negIndicator_apply, zeroIndicator_apply, not_lt.mpr hpos_WX.le, hpos_WX.ne']
    have hell_norm : ‖ell (nMinusDelta t)‖ ≤ 3 * t ^ 2 := by
      have hell_sq : ‖ell (nMinusDelta t)‖ ^ 2 = 8 * t ^ 4 := by
        dsimp only [ell]
        rw [hind0, Matrix.hadamard_zero, Matrix.mul_zero, smul_zero, add_zero,
          frobenius_norm_sq_eq_sum_sq]
        simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          X, Matrix.one_apply, nMinusDelta, Matrix.of_apply, Fin.val_zero, Fin.val_one,
          (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte]
        ring
      have hsq : ‖ell (nMinusDelta t)‖ ^ 2 ≤ (3 * t ^ 2) ^ 2 := by linarith [sq_nonneg (t ^ 2)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hdelta_norm : t ≤ ‖nMinusDelta t‖ := by
      have hsq : t ^ 2 ≤ ‖nMinusDelta t‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_sum_sq]
        simp only [Fin.sum_univ_two, nMinusDelta, Matrix.of_apply, Fin.val_zero, Fin.val_one]
        nlinarith [sq_nonneg t]
      exact (sq_le_sq₀ ht_pos.le (norm_nonneg _)).mp hsq
    calc
      ‖ell (nMinusDelta t)‖ ≤ 3 * t ^ 2 := hell_norm
      _ = (3 * t) * t := by ring
      _ < c * t := mul_lt_mul_of_pos_right (by linarith) ht_pos
      _ ≤ c * ‖nMinusDelta t‖ := mul_le_mul_of_nonneg_left hdelta_norm hc.le

private lemma continuous_epmGrad_gd {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) : Continuous (epmGrad (rPlus := rPlus) W lam) := by
  have hentry : ∀ i j, Continuous (fun X : Matrix r rPlus ℝ ↦ X i j) := fun i j ↦
    (continuous_apply j).comp ((continuous_apply i).comp continuous_id)
  have hneg : Continuous (fun X : Matrix r rPlus ℝ ↦ negPart (W * X)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simpa [negPart_apply, Matrix.mul_apply] using (continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (hentry k j)).min continuous_const
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  rw [show (fun X : Matrix r rPlus ℝ ↦ epmGrad W lam X i j) = fun X ↦
      (∑ l : r, ((∑ k : rPlus, X i k * X l k) - (1 : Matrix r r ℝ) i l) * X l j) +
        lam * (∑ s : n, W s i * negPart (W * X) s j) by ext X; simp [epmGrad_def, Matrix.mul_apply]]
  exact (continuous_finsetSum _ fun l _ ↦ ((continuous_finsetSum _ fun k _ ↦
    (hentry i k).mul (hentry l k)).sub continuous_const).mul (hentry l j)).add
      (continuous_const.mul (continuous_finsetSum _ fun s _ ↦
        continuous_const.mul ((continuous_apply j).comp ((continuous_apply s).comp hneg))))

/-- Eq. (`\label{dff}`, non-global stationary case): at any stationary point `X` with
`0 < epmObj W lam X`, `‖∇f(Xtilde)‖_F / f(Xtilde) → 0` as `Xtilde → X`. -/
theorem tendsto_norm_epmGrad_div_epmObj_zero {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} {X : Matrix r rPlus ℝ}
    (hstat : IsStationaryPoint W lam X) (hpos : 0 < epmObj W lam X) :
    Tendsto (fun Xtilde : Matrix r rPlus ℝ ↦ ‖epmGrad W lam Xtilde‖ / epmObj W lam Xtilde)
      (𝓝 X) (𝓝 0) := by
  have hgrad : Tendsto (fun Xtilde : Matrix r rPlus ℝ ↦ ‖epmGrad W lam Xtilde‖) (𝓝 X) (𝓝 0) := by
    rw [isStationaryPoint_def] at hstat
    simpa [hstat] using (continuous_epmGrad_gd W lam).norm.tendsto X
  have hobj : Tendsto (fun Xtilde : Matrix r rPlus ℝ ↦ epmObj W lam Xtilde)
      (𝓝 X) (𝓝 (epmObj W lam X)) :=
    (contDiff_epmObj W lam).continuous.tendsto X
  have hdiv := hgrad.div hobj hpos.ne'
  simp only [zero_div] at hdiv
  exact hdiv

/-- Eq. (`\label{dff}`, non-global stationary case with `0 < lam` and `X ∉ Q ∩ P`). -/
theorem tendsto_norm_epmGrad_div_epmObj_zero_of_not_mem_inter {n r rPlus : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 < lam)
    {X : Matrix r rPlus ℝ} (hstat : IsStationaryPoint W lam X)
    (hnot : X ∉ rowOrthonormalSet r rPlus ∩ nonnegImageSet rPlus W) :
    Tendsto (fun Xtilde : Matrix r rPlus ℝ ↦ ‖epmGrad W lam Xtilde‖ / epmObj W lam Xtilde)
      (𝓝 X) (𝓝 0) := by
  have hpos : 0 < epmObj W lam X :=
    lt_of_le_of_ne (epmObj_nonneg hlam.le X) fun h0 ↦
      hnot ((epmObj_eq_zero_iff hlam X).mp h0.symm)
  exact tendsto_norm_epmGrad_div_epmObj_zero hstat hpos

/-- Eq. (`\label{dff}`, global-optimum case): at any global minimizer `X ∈ Q ∩ P` (`0 ≤ lam`),
`‖∇f(Xtilde)‖_F / f(Xtilde) → +∞` as `Xtilde → X` along `{Xtilde | 0 < f(Xtilde)}`. -/
theorem tendsto_norm_epmGrad_div_epmObj_atTop {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {X : Matrix r rPlus ℝ} (hQ : X ∈ rowOrthonormalSet r rPlus) (hP : X ∈ nonnegImageSet rPlus W) :
    Tendsto (fun Xtilde : Matrix r rPlus ℝ ↦ ‖epmGrad W lam Xtilde‖ / epmObj W lam Xtilde)
      (𝓝[{Xtilde : Matrix r rPlus ℝ | 0 < epmObj W lam Xtilde}] X) atTop := by
  obtain ⟨U, hU, hlt⟩ := epmObj_lt_norm_grad_mul_dist_of_pos_near hlam hQ hP
  have hinv_tend : Tendsto (fun Xtilde : Matrix r rPlus ℝ ↦ (‖Xtilde - X‖)⁻¹)
      (𝓝[{Xtilde : Matrix r rPlus ℝ | 0 < epmObj W lam Xtilde}] X) atTop := by
    refine Filter.Tendsto.inv_tendsto_nhdsGT_zero ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hnorm : Tendsto (fun Xtilde : Matrix r rPlus ℝ ↦ ‖Xtilde - X‖) (𝓝 X) (𝓝 0) := by
        simpa [dist_eq_norm] using (continuous_id.tendsto X).dist (tendsto_const_nhds (x := X))
      exact hnorm.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with Xtilde (hpos : 0 < epmObj W lam Xtilde)
      have hne : Xtilde ≠ X := fun heq ↦ by
        rw [heq, epmObj_eq_zero_of_mem_inter hQ hP] at hpos
        exact lt_irrefl 0 hpos
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  refine tendsto_atTop_mono' _ ?_ hinv_tend
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with Xtilde hXU
    (hpos : 0 < epmObj W lam Xtilde)
  have hne : Xtilde ≠ X := fun heq ↦ by
    rw [heq, epmObj_eq_zero_of_mem_inter hQ hP] at hpos
    exact lt_irrefl 0 hpos
  have hd_pos : 0 < ‖Xtilde - X‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hstrict := hlt Xtilde hXU hpos
  rw [inv_le_iff_one_le_mul₀ hd_pos, div_mul_eq_mul_div, le_div_iff₀ hpos, one_mul]
  exact hstrict.le

/-- Section 5.2 REPM local-minimum restart criterion (`\label{opt_local}`, `line 1214`):
`‖∇f(X)‖_F < ε_1` and `‖∇f(X)‖_F < f(X)`. -/
def SatisfiesREPMStopLocal {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam eps1 : ℝ) (X : Matrix r rPlus ℝ) : Prop :=
  ‖epmGrad W lam X‖ < eps1 ∧ ‖epmGrad W lam X‖ < epmObj W lam X

theorem satisfiesREPMStopLocal_def {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam eps1 : ℝ) (X : Matrix r rPlus ℝ) :
    SatisfiesREPMStopLocal W lam eps1 X =
      (‖epmGrad W lam X‖ < eps1 ∧ ‖epmGrad W lam X‖ < epmObj W lam X) := by
  rfl

@[simp, grind =]
theorem satisfiesREPMStopLocal_iff {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] {W : Matrix n r ℝ} {lam eps1 : ℝ} {X : Matrix r rPlus ℝ} :
    SatisfiesREPMStopLocal W lam eps1 X ↔
      ‖epmGrad W lam X‖ < eps1 ∧ ‖epmGrad W lam X‖ < epmObj W lam X := by
  exact Iff.rfl

/-- Section 5.2 REPM global-minimum acceptance criterion (`\label{opt_global}`, `line 1219`):
`‖∇f(X)‖_F < ε_2` and `f(X) < ε_f`. -/
def SatisfiesREPMStopGlobal {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam eps2 epsf : ℝ) (X : Matrix r rPlus ℝ) : Prop :=
  ‖epmGrad W lam X‖ < eps2 ∧ epmObj W lam X < epsf

theorem satisfiesREPMStopGlobal_def {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam eps2 epsf : ℝ) (X : Matrix r rPlus ℝ) :
    SatisfiesREPMStopGlobal W lam eps2 epsf X =
      (‖epmGrad W lam X‖ < eps2 ∧ epmObj W lam X < epsf) := by
  rfl

@[simp, grind =]
theorem satisfiesREPMStopGlobal_iff {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] {W : Matrix n r ℝ} {lam eps2 epsf : ℝ} {X : Matrix r rPlus ℝ} :
    SatisfiesREPMStopGlobal W lam eps2 epsf X ↔
      ‖epmGrad W lam X‖ < eps2 ∧ epmObj W lam X < epsf := by
  exact Iff.rfl

/-- Any point triggering `SatisfiesREPMStopLocal` lies strictly outside `Q ∩ P` and has
`‖∇f(X)‖_F / f(X) < 1`. -/
theorem not_mem_inter_of_satisfiesREPMStopLocal {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam eps1 : ℝ} {X : Matrix r rPlus ℝ}
    (hloc : SatisfiesREPMStopLocal W lam eps1 X) :
    X ∉ rowOrthonormalSet r rPlus ∩ nonnegImageSet rPlus W ∧
      0 < epmObj W lam X ∧ ‖epmGrad W lam X‖ / epmObj W lam X < 1 := by
  have hpos : 0 < epmObj W lam X := lt_of_le_of_lt (norm_nonneg _) hloc.2
  have hnot : X ∉ rowOrthonormalSet r rPlus ∩ nonnegImageSet rPlus W := fun ⟨hQ, hP⟩ ↦ by
    rw [epmObj_eq_zero_of_mem_inter hQ hP] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨hnot, hpos, (div_lt_one hpos).mpr hloc.2⟩

/-- Around any global minimizer `X₀ ∈ Q ∩ P` (`0 ≤ lam`), there is a neighborhood inside which no
point satisfies `SatisfiesREPMStopLocal`. -/
theorem disjoint_nhds_globalMin_of_satisfiesREPMStopLocal {n r rPlus : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {X₀ : Matrix r rPlus ℝ} (hQ : X₀ ∈ rowOrthonormalSet r rPlus)
    (hP : X₀ ∈ nonnegImageSet rPlus W) (eps1 : ℝ) :
    ∃ U ∈ 𝓝 X₀, ∀ X ∈ U, ¬ SatisfiesREPMStopLocal W lam eps1 X := by
  obtain ⟨V, hV, hlt⟩ := epmObj_lt_norm_grad_mul_dist_of_pos_near hlam hQ hP
  refine ⟨V ∩ Metric.ball X₀ 1, Filter.inter_mem hV (Metric.ball_mem_nhds X₀ one_pos),
    fun X ⟨hXV, hXball⟩ hloc ↦ ?_⟩
  have hpos : 0 < epmObj W lam X := lt_of_le_of_lt (norm_nonneg _) hloc.2
  have hdist : ‖X - X₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hXball
  have h1 := hlt X hXV hpos
  have h2 : ‖epmGrad W lam X‖ * ‖X - X₀‖ ≤ ‖epmGrad W lam X‖ :=
    mul_le_of_le_one_right (norm_nonneg _) hdist.le
  linarith [hloc.2]

/-- Soundness of `SatisfiesREPMStopGlobal`: if `0 ≤ lam` and `epsf ≤ 1 / 4`, then any accepted point
has full row rank; if additionally `epsf ≤ sInf (epmPosCriticalValues W lam)`, its objective lies
strictly below every strictly positive critical value `f_min`. -/
theorem rank_eq_card_and_lt_posCrit_of_satisfiesREPMStopGlobal {n r rPlus : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam eps2 epsf : ℝ}
    (hlam : 0 ≤ lam) (hepsf_quarter : epsf ≤ 1 / 4)
    {X : Matrix r rPlus ℝ} (hglob : SatisfiesREPMStopGlobal W lam eps2 epsf X) :
    X.rank = Fintype.card r ∧
      (∀ v ∈ epmPosCriticalValues (rPlus := rPlus) W lam, epsf ≤ v → epmObj W lam X < v) :=
  ⟨rank_eq_card_of_epmObj_lt_quarter hlam (hglob.2.trans_le hepsf_quarter),
    fun _ _ hle ↦ hglob.2.trans_le hle⟩

/-- Section 5.2 multi-start success probability (`line 1205`): within at most `k` independent
restarts of single-run success probability `p`, the cumulative success probability is
`1 - (1 - p)^k`. -/
def repmSuccessProb (p : ℝ) (k : ℕ) : ℝ := 1 - (1 - p) ^ k

theorem repmSuccessProb_def (p : ℝ) (k : ℕ) : repmSuccessProb p k = 1 - (1 - p) ^ k := by
  rfl

@[simp]
theorem repmSuccessProb_zero (p : ℝ) : repmSuccessProb p 0 = 0 := by simp [repmSuccessProb]

@[simp]
theorem repmSuccessProb_one (p : ℝ) : repmSuccessProb p 1 = p := by simp [repmSuccessProb]

theorem repmSuccessProb_two (p : ℝ) : repmSuccessProb p 2 = p + (1 - p) * p := by
  rw [repmSuccessProb_def]; ring

theorem repmSuccessProb_succ (p : ℝ) (k : ℕ) :
    repmSuccessProb p (k + 1) = repmSuccessProb p k + (1 - repmSuccessProb p k) * p := by
  simp only [repmSuccessProb_def, pow_succ]; ring

theorem repmSuccessProb_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc 0 1) (k : ℕ) :
    repmSuccessProb p k ∈ Set.Icc 0 1 := by
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have h1p1 : 1 - p ≤ 1 := sub_le_self 1 hp.1
  have hpow0 : 0 ≤ (1 - p) ^ k := pow_nonneg h1p0 k
  have hpow1 : (1 - p) ^ k ≤ 1 := pow_le_one₀ h1p0 h1p1
  exact ⟨by rw [repmSuccessProb_def]; linarith, by rw [repmSuccessProb_def]; linarith⟩

theorem monotone_repmSuccessProb {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    Monotone (repmSuccessProb p) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [repmSuccessProb_succ]
  have hle1 : repmSuccessProb p k ≤ 1 := (repmSuccessProb_mem_Icc hp k).2
  linarith [mul_nonneg (sub_nonneg.mpr hle1) hp.1]

theorem tendsto_repmSuccessProb_one {p : ℝ} (hp : p ∈ Set.Ioc 0 1) :
    Tendsto (repmSuccessProb p) atTop (𝓝 1) := by
  have hpow : Tendsto (fun k : ℕ ↦ (1 - p) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp.2) (sub_lt_self 1 hp.1)
  simpa using (tendsto_const_nhds.sub hpow).congr fun k ↦ (repmSuccessProb_def p k).symm

end DichotomyAndREPM

end Papers.arxiv_2102_08048
