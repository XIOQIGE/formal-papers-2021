module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park, "An
   algebraic approach for the weak coupling of multiple Lohe tensor models", arXiv:2112.14272
   (v1), https://arxiv.org/abs/2112.14272. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2112_14272.DoubleMatrix
public import Papers.arxiv_2112_14272.LowRankReductions
public import Papers.arxiv_2112_14272.MatrixComparison

import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Weakly Coupled Swarm Sphere and Lohe Matrix Model: Equations, Invariance, and Well-Posedness

This module formalizes the Section 6.0 model equations, manifold invariance, and global
well-posedness from Seung-Yeal Ha, Dohyun Kim, and Hansol Park, *An algebraic approach for the
weak coupling of multiple Lohe tensor models* (`arXiv:2112.14272v1`,
`main.tex` lines 1940–1996):

- The complex unitary weakly coupled model `\eqref{F-1-1}` on $\mathbb{S}^{d-1} \times U(n)$ and
  the real special-orthogonal system `\eqref{F-3}` on $\mathbb{S}^{d-1} \times SO(n)$.
- Real matrix calculus helpers (`hasDerivAt_realMat_entry`, `hasDerivAt_realMat_of_entries`,
  `hasDerivAt_transpose_realMat`, `hasDerivAt_mul_realMat`, `hasDerivAt_trace_realMat`).
- Manifold invariance (`‖x t j‖ = 1`, `U t j ∈ Matrix.orthogonalGroup (Fin n) ℝ`, and
  `U t j ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ`) and global existence and uniqueness on `ℝ`.

The rank-3 Lohe tensor reduction `\eqref{F-1}`, Definition 6.1, ensemble
functionals, and derivative identities are formalized in `SphereMatrixFunctionals.lean`.

## Main declarations

- `Papers.arxiv_2112_14272.IsUnitarySphereMatrixSol`:
  global solution predicate for `\eqref{F-1-1}` on $\mathbb{S}^{d-1} \times U(n)$.
- `Papers.arxiv_2112_14272.sphereMatrixFieldX`,
  `Papers.arxiv_2112_14272.sphereMatrixFieldU`,
  `Papers.arxiv_2112_14272.IsSphereMatrixODE`,
  `Papers.arxiv_2112_14272.IsSphereMatrixSol`:
  vector fields and Cauchy-problem predicates for `\eqref{F-3}` on
  $\mathbb{S}^{d-1} \times SO(n)$.
- `Papers.arxiv_2112_14272.IsSphereMatrixSol.norm_eq_one`,
  `Papers.arxiv_2112_14272.IsSphereMatrixSol.mem_orthogonalGroup`,
  `Papers.arxiv_2112_14272.IsSphereMatrixSol.mem_specialOrthogonalGroup`,
  `Papers.arxiv_2112_14272.existsUnique_sphereMatrixSol`:
  manifold invariance and global well-posedness on `ℝ`.

## Source correspondence

- `main.tex`:
  - Section 6.0 (`\label{sec:6}`, lines 1940–1996): Eqs. `\eqref{F-1-1}` and `\eqref{F-3}`.

## Source discrepancy notes

None (rank-3 reduction and functional discrepancy notes are recorded in
`SphereMatrixFunctionals.lean`).
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

noncomputable section

namespace Papers.arxiv_2112_14272

/-! ### 1. Matrix Derivative Helpers -/

section Helpers

private def realMatEntryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    (fun M ↦ by dsimp; rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M i j)

private def realPiToMatCLM {m n : Type*} [Fintype m] [Fintype n] :
    (m → n → ℝ) →L[ℝ] Matrix m n ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (Fintype.card m * Fintype.card n : ℕ)
    (fun M ↦ by
      change ‖Matrix.of M‖ ≤ ((Fintype.card m * Fintype.card n : ℕ) : ℝ) * ‖M‖
      have hsq : ‖Matrix.of M‖ ^ 2 ≤
          ((Fintype.card m * Fintype.card n : ℕ) : ℝ) ^ 2 * ‖M‖ ^ 2 := by
        rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
        simp only [Real.rpow_two, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
        calc ∑ i : m, ∑ j : n, M i j ^ 2
            ≤ ∑ _i : m, ∑ _j : n, ‖M‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [← sq_abs (M i j)]; gcongr
              exact (Real.norm_eq_abs (M i j) ▸ (norm_le_pi_norm (M i) j).trans
                (norm_le_pi_norm M i))
          _ = (Fintype.card m * Fintype.card n : ℕ) * ‖M‖ ^ 2 := by simp [mul_assoc]
          _ ≤ ((Fintype.card m * Fintype.card n : ℕ) : ℝ) ^ 2 * ‖M‖ ^ 2 := by
              gcongr; norm_cast; exact Nat.le_self_pow (by decide : 2 ≠ 0) _
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (by simpa [mul_pow] using hsq))

/-- Entrywise derivative of a real matrix-valued curve. -/
theorem hasDerivAt_realMat_entry {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t : ℝ} (hf : HasDerivAt f f' t)
    (i : m) (j : n) :
    HasDerivAt (fun s ↦ f s i j) (f' i j) t :=
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  (realMatEntryCLM i j).hasFDerivAt.comp_hasDerivAt t hf

/-- Derivative of a real matrix-valued curve from entrywise derivatives. -/
theorem hasDerivAt_realMat_of_entries {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t : ℝ}
    (hf : ∀ i j, HasDerivAt (fun s ↦ f s i j) (f' i j) t) :
    HasDerivAt f f' t :=
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  (realPiToMatCLM (m := m) (n := n)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ hf i j)

/-- Derivative of the transpose of a real matrix-valued curve. -/
theorem hasDerivAt_transpose_realMat {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s)ᵀ) f'ᵀ t :=
  hasDerivAt_realMat_of_entries fun i j ↦ hasDerivAt_realMat_entry hf j i

/-- Product rule for real matrix-valued curves. -/
theorem hasDerivAt_mul_realMat {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {f : ℝ → Matrix l m ℝ} {g : ℝ → Matrix m n ℝ} {f' : Matrix l m ℝ} {g' : Matrix m n ℝ}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t :=
  hasDerivAt_realMat_of_entries fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_realMat_entry hf i k).mul (hasDerivAt_realMat_entry hg k j)

/-- Derivative of the trace of a real square matrix-valued curve. -/
theorem hasDerivAt_trace_realMat {m : Type*} [Fintype m]
    {f : ℝ → Matrix m m ℝ} {f' : Matrix m m ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s).trace) f'.trace t := by
  simp_rw [Matrix.trace, Matrix.diag_apply]
  exact HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_realMat_entry hf i i

private lemma eq_one_on_Icc_of_hasDerivAt_mul_sub_one {T : ℝ} {g α : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 T)) (hg0 : g 0 = 1)
    (hg_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt g (α t * (g t - 1)) t)
    (hα_cont : ContinuousOn α (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, g t = 1 := by
  let E : ℝ → ℝ := fun t ↦ (g t - 1) ^ 2
  have hE_cont : ContinuousOn E (Icc 0 T) := (hg_cont.sub continuousOn_const).pow 2
  have hE_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt E (2 * α t * E t) t := fun t ht ↦ by
    refine (((hg_deriv t ht).sub_const 1).fun_pow 2).congr_deriv ?_
    simp only [E, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn
    (continuousOn_const.mul hα_cont)).bddAbove
  have hE_le : ∀ t ∈ Ioo 0 T, deriv E t ≤ C * E t := fun t ht ↦ by
    rw [(hE_deriv t ht).deriv]
    exact mul_le_mul_of_nonneg_right (hC ⟨t, Ioo_subset_Icc_self ht, rfl⟩) (sq_nonneg _)
  have hzero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun t ht ↦ (hE_deriv t ht).differentiableAt) (by simp [E, hg0]) (fun _ _ ↦ sq_nonneg _) hE_le
  intro t ht
  linarith [sq_eq_zero_iff.1 (hzero ht)]

end Helpers

/-! ### 2. Weakly Coupled Swarm Sphere + Lohe Matrix Models (`\eqref{F-1-1}`, `\eqref{F-3}`) -/

section Models

/-- Global Cauchy-problem solution predicate for the complex unitary weakly coupled model
`\eqref{F-1-1}` on $\mathbb{S}^{d-1} \times U(n)$. -/
def IsUnitarySphereMatrixSol {N d n : ℕ} (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (H : Fin N → Matrix (Fin n) (Fin n) ℂ)
    (x₀ : Fin N → EuclideanSpace ℂ (Fin d)) (U₀ : Fin N → Matrix (Fin n) (Fin n) ℂ)
    (x : ℝ → Fin N → EuclideanSpace ℂ (Fin d)) (U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℂ) :
    Prop :=
  (∀ j, (Ω j)ᵀ = -Ω j) ∧ (∀ j, (H j).IsHermitian) ∧
  (∀ j, ‖x₀ j‖ = 1) ∧ (∀ j, U₀ j ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
  (∀ j, x 0 j = x₀ j) ∧ (∀ j, U 0 j = U₀ j) ∧
  (∀ t j, HasDerivAt (fun s ↦ x s j)
    (WithLp.toLp 2 (((Ω j).map ((↑) : ℝ → ℂ)) *ᵥ (x t j).ofLp) +
      ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N,
        (⟪U t j, U t k⟫_ℂ • x t k -
          (⟪U t k, U t j⟫_ℂ * ⟪x t k, x t j⟫_ℂ) • x t j)) t) ∧
  (∀ t j, HasDerivAt (fun s ↦ U s j)
    ((-Complex.I) • (H j * U t j) + (κ / (2 * (N : ℝ)) : ℝ) • ∑ k : Fin N,
      ⟪x t j, x t k⟫_ℂ • (U t k - U t j * (U t k)ᴴ * U t j)) t)

/-- Definitional characterization of `IsUnitarySphereMatrixSol`. -/
@[simp, grind =]
theorem isUnitarySphereMatrixSol_iff {N d n : ℕ} (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (H : Fin N → Matrix (Fin n) (Fin n) ℂ)
    (x₀ : Fin N → EuclideanSpace ℂ (Fin d)) (U₀ : Fin N → Matrix (Fin n) (Fin n) ℂ)
    (x : ℝ → Fin N → EuclideanSpace ℂ (Fin d)) (U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℂ) :
    IsUnitarySphereMatrixSol κ Ω H x₀ U₀ x U ↔
      (∀ j, (Ω j)ᵀ = -Ω j) ∧ (∀ j, (H j).IsHermitian) ∧
      (∀ j, ‖x₀ j‖ = 1) ∧ (∀ j, U₀ j ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      (∀ j, x 0 j = x₀ j) ∧ (∀ j, U 0 j = U₀ j) ∧
      (∀ t j, HasDerivAt (fun s ↦ x s j)
        (WithLp.toLp 2 (((Ω j).map ((↑) : ℝ → ℂ)) *ᵥ (x t j).ofLp) +
          ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N,
            (⟪U t j, U t k⟫_ℂ • x t k -
              (⟪U t k, U t j⟫_ℂ * ⟪x t k, x t j⟫_ℂ) • x t j)) t) ∧
      (∀ t j, HasDerivAt (fun s ↦ U s j)
        ((-Complex.I) • (H j * U t j) + (κ / (2 * (N : ℝ)) : ℝ) • ∑ k : Fin N,
          ⟪x t j, x t k⟫_ℂ • (U t k - U t j * (U t k)ᴴ * U t j)) t) :=
  Iff.rfl

private lemma re_inner_realSkew_mulVec_complex {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ωᵀ = -Ω) (z : EuclideanSpace ℂ (Fin d)) :
    (⟪z, WithLp.toLp 2 ((Ω.map ((↑) : ℝ → ℂ)) *ᵥ z.ofLp)⟫_ℂ).re = 0 := by
  have hconj : star ⟪z, WithLp.toLp 2 ((Ω.map ((↑) : ℝ → ℂ)) *ᵥ z.ofLp)⟫_ℂ =
      -⟪z, WithLp.toLp 2 ((Ω.map ((↑) : ℝ → ℂ)) *ᵥ z.ofLp)⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', Matrix.mulVec, dotProduct, Matrix.map_apply,
      Finset.mul_sum, Complex.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, Complex.conj_ofReal]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsk : Ω k i = -Ω i k := congr_fun (congr_fun hΩ i) k
    rw [hsk]; push_cast; ring
  have hre := congrArg Complex.re hconj
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

/-- Conservation of unit norm `‖x t j‖ = 1` along any complex unitary sphere–matrix solution
`\eqref{F-1-1}`. -/
theorem IsUnitarySphereMatrixSol.norm_eq_one {N d n : ℕ} {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {H : Fin N → Matrix (Fin n) (Fin n) ℂ}
    {x₀ : Fin N → EuclideanSpace ℂ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℂ}
    {x : ℝ → Fin N → EuclideanSpace ℂ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℂ}
    (hsol : IsUnitarySphereMatrixSol κ Ω H x₀ U₀ x U) (t : ℝ) (j : Fin N) : ‖x t j‖ = 1 := by
  have hΩ := hsol.1
  have hx₀ := hsol.2.2.1
  have hx_init := hsol.2.2.2.2.1
  have hx_deriv := hsol.2.2.2.2.2.2.1
  have hU_deriv := hsol.2.2.2.2.2.2.2
  have hcont_x : ∀ k, Continuous (fun s ↦ x s k) := fun k ↦
    continuous_iff_continuousAt.2 fun s ↦ (hx_deriv s k).continuousAt
  have hcont_U : ∀ k, Continuous (fun s ↦ U s k) := fun k ↦
    continuous_iff_continuousAt.2 fun s ↦ (hU_deriv s k).continuousAt
  let r : ℝ → ℝ := fun s ↦ (κ / (N : ℝ)) * ∑ k : Fin N, (⟪U s j, U s k⟫_ℂ * ⟪x s j, x s k⟫_ℂ).re
  have hdu : ∀ s, HasDerivAt (fun τ ↦ ‖x τ j‖ ^ 2) (2 * r s * (1 - ‖x s j‖ ^ 2)) s := fun s ↦ by
    have hre : (⟪x s j, WithLp.toLp 2 (((Ω j).map ((↑) : ℝ → ℂ)) *ᵥ (x s j).ofLp) +
          ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N,
            (⟪U s j, U s k⟫_ℂ • x s k -
              (⟪U s k, U s j⟫_ℂ * ⟪x s k, x s j⟫_ℂ) • x s j)⟫_ℂ).re =
        r s * (1 - ‖x s j‖ ^ 2) := by
      rw [inner_add_right, Complex.add_re, re_inner_realSkew_mulVec_complex (hΩ j), zero_add,
        inner_smul_right_eq_smul, Complex.real_smul, Complex.re_ofReal_mul, inner_sum,
        Complex.re_sum, mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hn : ⟪x s j, x s j⟫_ℂ = ((‖x s j‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
      rw [inner_sub_right, inner_smul_right, inner_smul_right, Complex.sub_re,
        ← inner_conj_symm (U s k) (U s j), ← inner_conj_symm (x s k) (x s j), hn]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hnsq : HasDerivAt (fun τ ↦ (⟪x τ j, x τ j⟫_ℂ).re)
        ((⟪x s j, WithLp.toLp 2 (((Ω j).map ((↑) : ℝ → ℂ)) *ᵥ (x s j).ofLp) +
          ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N,
            (⟪U s j, U s k⟫_ℂ • x s k -
              (⟪U s k, U s j⟫_ℂ * ⟪x s k, x s j⟫_ℂ) • x s j)⟫_ℂ +
          ⟪WithLp.toLp 2 (((Ω j).map ((↑) : ℝ → ℂ)) *ᵥ (x s j).ofLp) +
          ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N,
            (⟪U s j, U s k⟫_ℂ • x s k -
              (⟪U s k, U s j⟫_ℂ * ⟪x s k, x s j⟫_ℂ) • x s j), x s j⟫_ℂ).re) s := by
      simpa only [Function.comp_def, Complex.reCLM_apply] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((hx_deriv s j).inner ℂ (hx_deriv s j))
    refine (hnsq.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
    · dsimp only; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
    · set v := WithLp.toLp 2 (((Ω j).map ((↑) : ℝ → ℂ)) *ᵥ (x s j).ofLp) +
        ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N,
          (⟪U s j, U s k⟫_ℂ • x s k - (⟪U s k, U s j⟫_ℂ * ⟪x s k, x s j⟫_ℂ) • x s j)
      have hsymm : (⟪v, x s j⟫_ℂ).re = (⟪x s j, v⟫_ℂ).re := by
        rw [← inner_conj_symm (x s j) v, Complex.conj_re]
      rw [Complex.add_re, hsymm, ← two_mul, hre]; ring
  have hcont_r : Continuous r := by fun_prop
  have h_eq1 : ∀ s, ‖x s j‖ ^ 2 = 1 := fun s ↦ by
    by_contra hne
    let E : ℝ → ℝ := fun τ ↦ (‖x τ j‖ ^ 2 - 1) ^ 2
    have hE_cont : Continuous E := ((hcont_x j).norm.pow 2).sub continuous_const |>.pow 2
    have hE_deriv : ∀ τ, HasDerivAt E (-4 * r τ * E τ) τ := fun τ ↦ by
      refine (((hdu τ).sub_const 1).pow 2).congr_deriv ?_
      dsimp only [E]; norm_num; ring
    have hE0 : E 0 = 0 := by simp [E, hx_init j, hx₀ j]
    rcases le_total 0 s with hs | hs
    · obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn
        (continuous_const.mul hcont_r).continuousOn).bddAbove
      have hzero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont.continuousOn
        (fun τ _ ↦ (hE_deriv τ).differentiableAt) hE0 (fun _ _ ↦ sq_nonneg _)
        (fun τ hτ ↦ by
          rw [(hE_deriv τ).deriv]
          exact mul_le_mul_of_nonneg_right (hC ⟨τ, Ioo_subset_Icc_self hτ, rfl⟩) (sq_nonneg _))
        ⟨hs, le_rfl⟩
      exact hne (sub_eq_zero.1 (sq_eq_zero_iff.1 hzero))
    · let E_bwd : ℝ → ℝ := fun τ ↦ E (-τ)
      have hEb_cont : Continuous E_bwd := hE_cont.comp continuous_neg
      have hEb_deriv : ∀ τ, HasDerivAt E_bwd (4 * r (-τ) * E_bwd τ) τ := fun τ ↦ by
        refine ((hE_deriv (-τ)).scomp τ (hasDerivAt_neg τ)).congr_deriv ?_
        dsimp only [E_bwd]; ring
      obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn
        ((continuous_const.mul (hcont_r.comp continuous_neg)).continuousOn)).bddAbove
      have hzero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hEb_cont.continuousOn
        (fun τ _ ↦ (hEb_deriv τ).differentiableAt) (by simp [E_bwd, hE0]) (fun _ _ ↦ sq_nonneg _)
        (fun τ hτ ↦ by
          rw [(hEb_deriv τ).deriv]
          exact mul_le_mul_of_nonneg_right (hC ⟨τ, Ioo_subset_Icc_self hτ, rfl⟩) (sq_nonneg _))
        ⟨neg_nonneg.2 hs, le_rfl⟩
      simp only [E_bwd, neg_neg] at hzero
      exact hne (sub_eq_zero.1 (sq_eq_zero_iff.1 hzero))
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using h_eq1 t)


/-- Sphere-component vector field of `\eqref{F-3}` on $\mathbb{S}^{d-1} \times SO(n)$. -/
def sphereMatrixFieldX {N d n : ℕ} (κ : ℝ) (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (U : Fin N → Matrix (Fin n) (Fin n) ℝ) (j : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  (Ω j).toEuclideanLin (x j) +
    (κ / (N : ℝ)) • ∑ k : Fin N, ⟪U j, U k⟫_ℝ • (x k - ⟪x k, x j⟫_ℝ • x j)

/-- Definitional formula for `sphereMatrixFieldX`. -/
theorem sphereMatrixFieldX_def {N d n : ℕ} (κ : ℝ) (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (U : Fin N → Matrix (Fin n) (Fin n) ℝ) (j : Fin N) :
    sphereMatrixFieldX κ Ω x U j = (Ω j).toEuclideanLin (x j) +
      (κ / (N : ℝ)) • ∑ k : Fin N, ⟪U j, U k⟫_ℝ • (x k - ⟪x k, x j⟫_ℝ • x j) := by rfl

/-- Matrix-component vector field of `\eqref{F-3}` on $\mathbb{S}^{d-1} \times SO(n)$. -/
def sphereMatrixFieldU {N d n : ℕ} (κ : ℝ) (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (U : Fin N → Matrix (Fin n) (Fin n) ℝ) (j : Fin N) :
    Matrix (Fin n) (Fin n) ℝ :=
  A j * U j +
    (κ / (2 * (N : ℝ))) • ∑ k : Fin N, ⟪x j, x k⟫_ℝ • (U k - U j * (U k)ᵀ * U j)

/-- Definitional formula for `sphereMatrixFieldU`. -/
theorem sphereMatrixFieldU_def {N d n : ℕ} (κ : ℝ) (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (U : Fin N → Matrix (Fin n) (Fin n) ℝ) (j : Fin N) :
    sphereMatrixFieldU κ A x U j = A j * U j +
      (κ / (2 * (N : ℝ))) • ∑ k : Fin N, ⟪x j, x k⟫_ℝ • (U k - U j * (U k)ᵀ * U j) := by rfl

/-- Unconstrained ODE predicate for `\eqref{F-3}` without initial manifold constraints. -/
def IsSphereMatrixODE {N d n : ℕ} (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  (∀ j, x 0 j = x₀ j) ∧ (∀ j, U 0 j = U₀ j) ∧
  (∀ t j, HasDerivAt (fun s ↦ x s j) (sphereMatrixFieldX κ Ω (x t) (U t) j) t) ∧
  (∀ t j, HasDerivAt (fun s ↦ U s j) (sphereMatrixFieldU κ A (x t) (U t) j) t)

/-- Definitional characterization of `IsSphereMatrixODE`. -/
@[simp, grind =]
theorem isSphereMatrixODE_iff {N d n : ℕ} (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ) :
    IsSphereMatrixODE κ Ω A x₀ U₀ x U ↔
      (∀ j, x 0 j = x₀ j) ∧ (∀ j, U 0 j = U₀ j) ∧
      (∀ t j, HasDerivAt (fun s ↦ x s j) (sphereMatrixFieldX κ Ω (x t) (U t) j) t) ∧
      (∀ t j, HasDerivAt (fun s ↦ U s j) (sphereMatrixFieldU κ A (x t) (U t) j) t) :=
  Iff.rfl

/-- Global Cauchy-problem solution predicate for `\eqref{F-3}` on
$\mathbb{S}^{d-1} \times SO(n)$. -/
def IsSphereMatrixSol {N d n : ℕ} (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  (∀ j, (Ω j)ᵀ = -Ω j) ∧ (∀ j, (A j)ᵀ = -A j) ∧
  (∀ j, ‖x₀ j‖ = 1) ∧ (∀ j, U₀ j ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
  IsSphereMatrixODE κ Ω A x₀ U₀ x U

/-- Definitional characterization of `IsSphereMatrixSol`. -/
@[simp, grind =]
theorem isSphereMatrixSol_iff {N d n : ℕ} (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ) :
    IsSphereMatrixSol κ Ω A x₀ U₀ x U ↔
      (∀ j, (Ω j)ᵀ = -Ω j) ∧ (∀ j, (A j)ᵀ = -A j) ∧
      (∀ j, ‖x₀ j‖ = 1) ∧ (∀ j, U₀ j ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
      IsSphereMatrixODE κ Ω A x₀ U₀ x U :=
  Iff.rfl

section Accessors

variable {N d n : ℕ} {κ : ℝ}
  {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
  {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
  {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}

/-- Skew-symmetry of the sphere natural frequency matrix `Ω j`. -/
theorem IsSphereMatrixSol.skew_omega (h : IsSphereMatrixSol κ Ω A x₀ U₀ x U) (j : Fin N) :
    (Ω j)ᵀ = -Ω j := h.1 j

/-- Skew-symmetry of the matrix natural frequency `A j`. -/
theorem IsSphereMatrixSol.skew_A (h : IsSphereMatrixSol κ Ω A x₀ U₀ x U) (j : Fin N) :
    (A j)ᵀ = -A j := h.2.1 j

/-- Initial unit-sphere norm `‖x₀ j‖ = 1`. -/
theorem IsSphereMatrixSol.norm_init (h : IsSphereMatrixSol κ Ω A x₀ U₀ x U) (j : Fin N) :
    ‖x₀ j‖ = 1 := h.2.2.1 j

/-- Initial membership `U₀ j ∈ SO(n)`. -/
theorem IsSphereMatrixSol.init_mem_SO (h : IsSphereMatrixSol κ Ω A x₀ U₀ x U) (j : Fin N) :
    U₀ j ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := h.2.2.2.1 j

/-- Initial condition `x 0 j = x₀ j`. -/
theorem IsSphereMatrixSol.init_x (h : IsSphereMatrixSol κ Ω A x₀ U₀ x U) (j : Fin N) :
    x 0 j = x₀ j := h.2.2.2.2.1 j

/-- Initial condition `U 0 j = U₀ j`. -/
theorem IsSphereMatrixSol.init_U (h : IsSphereMatrixSol κ Ω A x₀ U₀ x U) (j : Fin N) :
    U 0 j = U₀ j := h.2.2.2.2.2.1 j

/-- Time-derivative equation for the sphere trajectory `x`. -/
theorem IsSphereMatrixSol.hasDerivAt_x (h : IsSphereMatrixSol κ Ω A x₀ U₀ x U) (t : ℝ)
    (j : Fin N) : HasDerivAt (fun s ↦ x s j) (sphereMatrixFieldX κ Ω (x t) (U t) j) t :=
  h.2.2.2.2.2.2.1 t j

/-- Time-derivative equation for the matrix trajectory `U`. -/
theorem IsSphereMatrixSol.hasDerivAt_U (h : IsSphereMatrixSol κ Ω A x₀ U₀ x U) (t : ℝ)
    (j : Fin N) : HasDerivAt (fun s ↦ U s j) (sphereMatrixFieldU κ A (x t) (U t) j) t :=
  h.2.2.2.2.2.2.2 t j

private lemma neg_sphereMatrixFieldX {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ}
    {x' : Fin N → EuclideanSpace ℝ (Fin d)} {U' : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {j : Fin N} :
    -sphereMatrixFieldX κ Ω x' U' j = sphereMatrixFieldX (-κ) (-Ω) x' U' j := by
  ext a
  simp only [sphereMatrixFieldX_def, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
    Pi.neg_apply, map_neg, LinearMap.neg_apply, smul_eq_mul, neg_add_rev, neg_mul, neg_div]
  ring

private lemma neg_sphereMatrixFieldU {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x' : Fin N → EuclideanSpace ℝ (Fin d)} {U' : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {j : Fin N} :
    -sphereMatrixFieldU κ A x' U' j = sphereMatrixFieldU (-κ) (-A) x' U' j := by
  ext a b
  simp only [sphereMatrixFieldU_def, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
    Pi.neg_apply, Matrix.sum_apply, smul_eq_mul, neg_add_rev, neg_mul, neg_div]
  ring

/-- Time-reversal symmetry for solutions of `\eqref{F-3}`. -/
theorem IsSphereMatrixSol.neg_time (h : IsSphereMatrixSol κ Ω A x₀ U₀ x U) :
    IsSphereMatrixSol (-κ) (-Ω) (-A) x₀ U₀ (fun s ↦ x (-s)) (fun s ↦ U (-s)) := by
  refine ⟨fun j ↦ by rw [Pi.neg_apply, Matrix.transpose_neg, h.skew_omega j, neg_neg],
    fun j ↦ by rw [Pi.neg_apply, Matrix.transpose_neg, h.skew_A j, neg_neg],
    h.norm_init, h.init_mem_SO, fun j ↦ by simpa using h.init_x j,
    fun j ↦ by simpa using h.init_U j, fun t j ↦ ?_, fun t j ↦ ?_⟩
  · have hc := (h.hasDerivAt_x (-t) j).scomp t (hasDerivAt_neg t)
    rw [neg_one_smul, neg_sphereMatrixFieldX] at hc; exact hc
  · have hc := (h.hasDerivAt_U (-t) j).scomp t (hasDerivAt_neg t)
    rw [neg_one_smul, neg_sphereMatrixFieldU] at hc; exact hc

end Accessors

end Models

/-! ### 3. Manifold Invariance and Global Well-Posedness -/

section WellPosedness

private lemma inner_sphereMatrixFieldX_self {N d n : ℕ} (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ)
    {j : Fin N} (hΩ : (Ω j)ᵀ = -Ω j) (κ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (U : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    ⟪x j, sphereMatrixFieldX κ Ω x U j⟫_ℝ =
      ((κ / (N : ℝ)) * ∑ k : Fin N, ⟪U j, U k⟫_ℝ * ⟪x k, x j⟫_ℝ) * (1 - ‖x j‖ ^ 2) := by
  rw [sphereMatrixFieldX_def, inner_add_right, inner_toEuclideanLin_skew_self hΩ, zero_add,
    inner_smul_right, inner_sum, mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (x j) (x k)]
  ring

private lemma sphere_norm_on_Icc_of_deriv {N d n : ℕ} {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} (hΩ : ∀ j, (Ω j)ᵀ = -Ω j)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : ∀ j, ‖x₀ j‖ = 1)
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hinit : ∀ j, x 0 j = x₀ j) {T : ℝ}
    (hx_cont : ∀ j, ContinuousOn (fun s ↦ x s j) (Icc 0 T))
    (hU_cont : ∀ j, ContinuousOn (fun s ↦ U s j) (Icc 0 T))
    (hx_deriv : ∀ t ∈ Ioo 0 T, ∀ j, HasDerivAt (fun s ↦ x s j)
      (sphereMatrixFieldX κ Ω (x t) (U t) j) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) (j : Fin N) : ‖x t j‖ = 1 := by
  let g : ℝ → ℝ := fun s ↦ ‖x s j‖ ^ 2
  let α : ℝ → ℝ := fun s ↦
    -2 * ((κ / (N : ℝ)) * ∑ k : Fin N, ⟪U s j, U s k⟫_ℝ * ⟪x s k, x s j⟫_ℝ)
  have hα_cont : ContinuousOn α (Icc 0 T) := fun s hs ↦
    tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_finsetSum _ fun k _ ↦
      (((hU_cont j).inner (hU_cont k)) s hs).mul (((hx_cont k).inner (hx_cont j)) s hs)))
  have hg_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt g (α s * (g s - 1)) s := fun s hs ↦ by
    refine ((hx_deriv s hs j).norm_sq).congr_deriv ?_
    rw [inner_sphereMatrixFieldX_self Ω (hΩ j)]
    simp only [g, α]; ring
  have h1 := eq_one_on_Icc_of_hasDerivAt_mul_sub_one ((hx_cont j).norm.pow 2)
    (by simp [hinit j, hx₀ j]) hg_deriv hα_cont t ht
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa [g] using h1)

private lemma orthogonalGroup_on_Icc_of_deriv {N d n : ℕ} {κ : ℝ}
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ j, (A j)ᵀ = -A j)
    {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hU₀ : ∀ j, U₀ j ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hinit : ∀ j, U 0 j = U₀ j) {T : ℝ}
    (hx_cont : ∀ j, ContinuousOn (fun s ↦ x s j) (Icc 0 T))
    (hU_cont : ∀ j, ContinuousOn (fun s ↦ U s j) (Icc 0 T))
    (hU_deriv : ∀ t ∈ Ioo 0 T, ∀ j, HasDerivAt (fun s ↦ U s j)
      (sphereMatrixFieldU κ A (x t) (U t) j) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) (j : Fin N) :
    U t j ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  let G : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ (U s j)ᵀ * U s j - 1
  let P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦
    (κ / (2 * (N : ℝ))) • ∑ k : Fin N, ⟪x s j, x s k⟫_ℝ • ((U s k)ᵀ * U s j)
  let G' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ -(G s * P s + (P s)ᵀ * G s)
  have hUt_cont : ∀ k, ContinuousOn (fun s ↦ (U s k)ᵀ) (Icc 0 T) := fun k ↦
    continuousOn_pi.2 fun a ↦ continuousOn_pi.2 fun b ↦
      (continuous_apply a).comp_continuousOn ((continuous_apply b).comp_continuousOn (hU_cont k))
  have hG_cont : ContinuousOn (fun s ↦ ‖G s‖ ^ 2) (Icc 0 T) :=
    (((hUt_cont j).mul (hU_cont j)).sub continuousOn_const).norm.pow 2
  have hsum_cont : ContinuousOn (fun s ↦ ∑ k : Fin N, ⟪x s j, x s k⟫_ℝ •
      ((U s k)ᵀ * U s j)) (Icc 0 T) := fun s hs ↦
    tendsto_finsetSum _ fun k _ ↦ Tendsto.smul (((hx_cont j).inner (hx_cont k)) s hs)
      (((hUt_cont k).mul (hU_cont j)) s hs)
  have hP' : ContinuousOn P (Icc 0 T) := fun s hs ↦ tendsto_const_nhds.smul (hsum_cont s hs)
  have hP_cont : ContinuousOn (fun s ↦ 4 * ‖P s‖) (Icc 0 T) := continuousOn_const.mul hP'.norm
  have hG_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt G (G' s) s := fun s hs ↦ by
    refine (((hasDerivAt_transpose_realMat (hU_deriv s hs j)).mul
      (hU_deriv s hs j)).sub_const 1).congr_deriv ?_
    rw [sphereMatrixFieldU_def]
    have hfree : (A j * U s j)ᵀ * U s j + (U s j)ᵀ * (A j * U s j) = 0 := by
      rw [Matrix.transpose_mul, hA j, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
        neg_add_cancel]
    have hsum : (∑ k : Fin N, ⟪x s j, x s k⟫_ℝ • (U s k - U s j * (U s k)ᵀ * U s j))ᵀ * U s j +
        (U s j)ᵀ * (∑ k : Fin N, ⟪x s j, x s k⟫_ℝ • (U s k - U s j * (U s k)ᵀ * U s j)) =
        ∑ k : Fin N, ⟪x s j, x s k⟫_ℝ •
          (-(G s * ((U s k)ᵀ * U s j) + ((U s j)ᵀ * U s k) * G s)) := by
      rw [Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
      congr 1
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, G, Matrix.one_mul, Matrix.mul_one]
      abel
    have hsmul : ((κ / (2 * (N : ℝ))) •
          ∑ k : Fin N, ⟪x s j, x s k⟫_ℝ • (U s k - U s j * (U s k)ᵀ * U s j))ᵀ * U s j +
        (U s j)ᵀ * ((κ / (2 * (N : ℝ))) •
          ∑ k : Fin N, ⟪x s j, x s k⟫_ℝ • (U s k - U s j * (U s k)ᵀ * U s j)) = G' s := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hsum]
      simp only [G', P, Matrix.transpose_smul, Matrix.transpose_sum, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
        Finset.sum_mul]
      rw [← smul_add, ← Finset.sum_add_distrib, ← smul_neg, ← Finset.sum_neg_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [← smul_add, ← smul_neg]
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    have hassoc : ((A j * U s j)ᵀ * U s j +
        ((κ / (2 * (N : ℝ))) • ∑ k : Fin N, ⟪x s j, x s k⟫_ℝ •
          (U s k - U s j * (U s k)ᵀ * U s j))ᵀ * U s j) +
        ((U s j)ᵀ * (A j * U s j) + (U s j)ᵀ * ((κ / (2 * (N : ℝ))) •
          ∑ k : Fin N, ⟪x s j, x s k⟫_ℝ • (U s k - U s j * (U s k)ᵀ * U s j))) =
        ((A j * U s j)ᵀ * U s j + (U s j)ᵀ * (A j * U s j)) +
        (((κ / (2 * (N : ℝ))) • ∑ k : Fin N, ⟪x s j, x s k⟫_ℝ •
          (U s k - U s j * (U s k)ᵀ * U s j))ᵀ * U s j +
          (U s j)ᵀ * ((κ / (2 * (N : ℝ))) • ∑ k : Fin N, ⟪x s j, x s k⟫_ℝ •
            (U s k - U s j * (U s k)ᵀ * U s j))) := by abel
    rw [hassoc, hfree, zero_add, hsmul]
  have hnorm_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt (fun r ↦ ‖G r‖ ^ 2) (2 * ⟪G s, G' s⟫_ℝ) s :=
    fun s hs ↦ by
      refine ((hasDerivAt_trace_realMat ((hasDerivAt_transpose_realMat (hG_deriv s hs)).mul
        (hG_deriv s hs))).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
      · dsimp
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
          Matrix.conjTranspose_eq_transpose_of_trivial]
      · have htr : ((G' s)ᵀ * G s).trace = ((G s)ᵀ * G' s).trace := by
          rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
        rw [Matrix.trace_add, htr, ← two_mul, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
          Matrix.conjTranspose_eq_transpose_of_trivial]
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hP_cont).bddAbove
  have hle : ∀ s ∈ Ioo 0 T, deriv (fun r ↦ ‖G r‖ ^ 2) s ≤ C * ‖G s‖ ^ 2 := fun s hs ↦ by
    rw [(hnorm_deriv s hs).deriv]
    have hG'le : ‖G' s‖ ≤ 2 * ‖P s‖ * ‖G s‖ := by
      calc ‖-(G s * P s + (P s)ᵀ * G s)‖ = ‖G s * P s + (P s)ᵀ * G s‖ := norm_neg _
        _ ≤ ‖G s * P s‖ + ‖(P s)ᵀ * G s‖ := norm_add_le _ _
        _ ≤ ‖G s‖ * ‖P s‖ + ‖(P s)ᵀ‖ * ‖G s‖ :=
            add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
        _ = 2 * ‖P s‖ * ‖G s‖ := by rw [Matrix.frobenius_norm_transpose]; ring
    calc 2 * ⟪G s, G' s⟫_ℝ ≤ 2 * (‖G s‖ * ‖G' s‖) := by gcongr; exact real_inner_le_norm _ _
      _ ≤ 2 * (‖G s‖ * (2 * ‖P s‖ * ‖G s‖)) := by gcongr
      _ = (4 * ‖P s‖) * ‖G s‖ ^ 2 := by ring
      _ ≤ C * ‖G s‖ ^ 2 := mul_le_mul_of_nonneg_right (hC ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
          (sq_nonneg _)
  have hG0 : ‖G 0‖ ^ 2 = 0 := by
    have hu := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (hU₀ j)
    simp only [G, hinit j]
    rw [hu, sub_self, norm_zero, sq, mul_zero]
  have hzero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hG_cont
    (fun s hs ↦ (hnorm_deriv s hs).differentiableAt) hG0 (fun _ _ ↦ sq_nonneg _) hle ht
  exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).2 (by
    simpa [G] using sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hzero)))

/-- Unit-sphere invariance `‖x t j‖ = 1` for all `t : ℝ` and `j : Fin N` along any solution of
`\eqref{F-3}`. -/
theorem IsSphereMatrixSol.norm_eq_one {N d n : ℕ} {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSphereMatrixSol κ Ω A x₀ U₀ x U) (t : ℝ) (j : Fin N) : ‖x t j‖ = 1 := by
  have hfwd : ∀ {κ' Ω' A' x' U'}, IsSphereMatrixSol κ' Ω' A' x₀ U₀ x' U' → ∀ s ≥ 0,
      ‖x' s j‖ = 1 := fun {κ' Ω' A' x' U'} h' s hs ↦ by
    have hxc : ∀ k, Continuous (fun r ↦ x' r k) := fun k ↦
      continuous_iff_continuousAt.2 fun r ↦ (h'.hasDerivAt_x r k).continuousAt
    have hUc : ∀ k, Continuous (fun r ↦ U' r k) := fun k ↦
      continuous_iff_continuousAt.2 fun r ↦ (h'.hasDerivAt_U r k).continuousAt
    exact sphere_norm_on_Icc_of_deriv h'.skew_omega h'.norm_init h'.init_x
      (fun k ↦ (hxc k).continuousOn) (fun k ↦ (hUc k).continuousOn)
      (fun r _ k ↦ h'.hasDerivAt_x r k) s ⟨hs, le_rfl⟩ j
  rcases le_total 0 t with ht | ht
  · exact hfwd hsol t ht
  · simpa only [neg_neg] using hfwd hsol.neg_time (-t) (neg_nonneg.2 ht)

/-- Orthogonality invariance `U t j ∈ Matrix.orthogonalGroup (Fin n) ℝ` for all `t : ℝ` and
`j : Fin N` along any solution of `\eqref{F-3}`. -/
theorem IsSphereMatrixSol.mem_orthogonalGroup {N d n : ℕ} {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSphereMatrixSol κ Ω A x₀ U₀ x U) (t : ℝ) (j : Fin N) :
    U t j ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  have hfwd : ∀ {κ' Ω' A' x' U'}, IsSphereMatrixSol κ' Ω' A' x₀ U₀ x' U' → ∀ s ≥ 0,
      U' s j ∈ Matrix.orthogonalGroup (Fin n) ℝ := fun {κ' Ω' A' x' U'} h' s hs ↦ by
    have hxc : ∀ k, Continuous (fun r ↦ x' r k) := fun k ↦
      continuous_iff_continuousAt.2 fun r ↦ (h'.hasDerivAt_x r k).continuousAt
    have hUc : ∀ k, Continuous (fun r ↦ U' r k) := fun k ↦
      continuous_iff_continuousAt.2 fun r ↦ (h'.hasDerivAt_U r k).continuousAt
    exact orthogonalGroup_on_Icc_of_deriv h'.skew_A (fun k ↦ (h'.init_mem_SO k).1) h'.init_U
      (fun k ↦ (hxc k).continuousOn) (fun k ↦ (hUc k).continuousOn)
      (fun r _ k ↦ h'.hasDerivAt_U r k) s ⟨hs, le_rfl⟩ j
  rcases le_total 0 t with ht | ht
  · exact hfwd hsol t ht
  · simpa only [neg_neg] using hfwd hsol.neg_time (-t) (neg_nonneg.2 ht)

/-- Special-orthogonal group invariance `U t j ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ` for all
`t : ℝ` and `j : Fin N` along any solution of `\eqref{F-3}`. -/
theorem IsSphereMatrixSol.mem_specialOrthogonalGroup {N d n : ℕ} {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSphereMatrixSol κ Ω A x₀ U₀ x U) (t : ℝ) (j : Fin N) :
    U t j ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  have hO : ∀ s, U s j ∈ Matrix.orthogonalGroup (Fin n) ℝ := fun s ↦ hsol.mem_orthogonalGroup s j
  have hdet_sq : ∀ s, (U s j).det = 1 ∨ (U s j).det = -1 := fun s ↦ by
    have hmul : (U s j) * (U s j)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 (hO s)
    have hd : (U s j).det * (U s j).det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hmul
    exact mul_self_eq_one_iff.1 hd
  have hcont : Continuous (fun s ↦ (U s j).det) :=
    Continuous.matrix_det
      (continuous_iff_continuousAt.2 fun s ↦ (hsol.hasDerivAt_U s j).continuousAt)
  have h0_eq : (U 0 j).det = 1 := by
    rw [hsol.init_U j]; exact (Matrix.mem_specialOrthogonalGroup_iff.1 (hsol.init_mem_SO j)).2
  have hdet_eq : (U t j).det = 1 := by
    rcases hdet_sq t with h1 | hm1
    · exact h1
    · exfalso
      obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hcont.continuousOn
        (show (0 : ℝ) ∈ Set.uIcc ((U 0 j).det) ((U t j).det) by
          rw [h0_eq, hm1, Set.mem_uIcc]; right; constructor <;> norm_num)
      rcases hdet_sq s with hs1 | hs1 <;> linarith
  exact Matrix.mem_specialOrthogonalGroup_iff.2 ⟨hO t, hdet_eq⟩

private abbrev SphereMatrixState (N d n : ℕ) :=
  (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → Matrix (Fin n) (Fin n) ℝ)

private lemma abs_inner_diff_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) {a a' b b' : E} (ha : ‖a‖ ≤ R) (hb' : ‖b'‖ ≤ R) {δ : ℝ}
    (hδ : 0 ≤ δ) (hda : ‖a - a'‖ ≤ δ) (hdb : ‖b - b'‖ ≤ δ) :
    |⟪a, b⟫_ℝ - ⟪a', b'⟫_ℝ| ≤ 2 * R * δ := by
  have heq : ⟪a, b⟫_ℝ - ⟪a', b'⟫_ℝ = ⟪a, b - b'⟫_ℝ + ⟪a - a', b'⟫_ℝ := by
    rw [inner_sub_right, inner_sub_left]; ring
  calc |⟪a, b⟫_ℝ - ⟪a', b'⟫_ℝ| ≤ |⟪a, b - b'⟫_ℝ| + |⟪a - a', b'⟫_ℝ| := heq ▸ abs_add_le _ _
    _ ≤ ‖a‖ * ‖b - b'‖ + ‖a - a'‖ * ‖b'‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ R * δ + δ * R := by gcongr
    _ = 2 * R * δ := by ring

private lemma norm_sphereMatrixFieldX_sub_le {N d n : ℕ} (hN : 0 < N) (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) {R : ℝ} (hR : 1 ≤ R)
    {x x' : Fin N → EuclideanSpace ℝ (Fin d)} {U U' : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hx : ∀ k, ‖x k‖ ≤ R) (hx' : ∀ k, ‖x' k‖ ≤ R)
    (hU : ∀ k, ‖U k‖ ≤ R) (hU' : ∀ k, ‖U' k‖ ≤ R)
    {δ : ℝ} (hdx : ∀ k, ‖x k - x' k‖ ≤ δ) (hdU : ∀ k, ‖U k - U' k‖ ≤ δ) (j : Fin N) :
    ‖sphereMatrixFieldX κ Ω x U j - sphereMatrixFieldX κ Ω x' U' j‖ ≤
      (((Finset.univ.sup fun k ↦ ‖Ω k‖₊ : ℝ≥0) : ℝ) + 10 * |κ| * R ^ 4) * δ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hdx j)
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hR2 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR (by decide)
  have hlin : ‖(Ω j).toEuclideanLin (x j) - (Ω j).toEuclideanLin (x' j)‖ ≤
      ((Finset.univ.sup fun k ↦ ‖Ω k‖₊ : ℝ≥0) : ℝ) * δ := by
    rw [← map_sub]
    exact (norm_toEuclideanLin_le_frobenius_mul (Ω j) (x j - x' j)).trans (mul_le_mul
      (by exact_mod_cast Finset.le_sup (f := fun k ↦ ‖Ω k‖₊) (Finset.mem_univ j))
      (hdx j) (norm_nonneg _) (NNReal.coe_nonneg _))
  have hterm : ∀ k : Fin N,
      ‖⟪U j, U k⟫_ℝ • (x k - ⟪x k, x j⟫_ℝ • x j) -
        ⟪U' j, U' k⟫_ℝ • (x' k - ⟪x' k, x' j⟫_ℝ • x' j)‖ ≤ 10 * R ^ 4 * δ := fun k ↦ by
    have hUU := abs_inner_diff_le hR0 (hU j) (hU' k) hδ (hdU j) (hdU k)
    have hU'jk : |⟪U' j, U' k⟫_ℝ| ≤ R ^ 2 := (abs_real_inner_le_norm (U' j) (U' k)).trans
      ((mul_le_mul (hU' j) (hU' k) (norm_nonneg _) hR0).trans_eq (sq R).symm)
    have hxx := abs_inner_diff_le hR0 (hx k) (hx' j) hδ (hdx k) (hdx j)
    have hx'kj : |⟪x' k, x' j⟫_ℝ| ≤ R ^ 2 := (abs_real_inner_le_norm (x' k) (x' j)).trans
      ((mul_le_mul (hx' k) (hx' j) (norm_nonneg _) hR0).trans_eq (sq R).symm)
    have hdiff_x : ‖(x k - ⟪x k, x j⟫_ℝ • x j) - (x' k - ⟪x' k, x' j⟫_ℝ • x' j)‖ ≤
        (1 + 3 * R ^ 2) * δ := by
      have h1 : (x k - ⟪x k, x j⟫_ℝ • x j) - (x' k - ⟪x' k, x' j⟫_ℝ • x' j) =
          (x k - x' k) - ((⟪x k, x j⟫_ℝ - ⟪x' k, x' j⟫_ℝ) • x j +
            ⟪x' k, x' j⟫_ℝ • (x j - x' j)) := by module
      calc ‖(x k - ⟪x k, x j⟫_ℝ • x j) - (x' k - ⟪x' k, x' j⟫_ℝ • x' j)‖
          ≤ ‖x k - x' k‖ + (‖(⟪x k, x j⟫_ℝ - ⟪x' k, x' j⟫_ℝ) • x j‖ +
              ‖⟪x' k, x' j⟫_ℝ • (x j - x' j)‖) :=
            h1 ▸ (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        _ = ‖x k - x' k‖ + (|⟪x k, x j⟫_ℝ - ⟪x' k, x' j⟫_ℝ| * ‖x j‖ +
              |⟪x' k, x' j⟫_ℝ| * ‖x j - x' j‖) := by simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ δ + (2 * R * δ * R + R ^ 2 * δ) := by
            gcongr <;> first | exact hdx k | exact hx j | exact hdx j
        _ = (1 + 3 * R ^ 2) * δ := by ring
    have hnorm_v : ‖x k - ⟪x k, x j⟫_ℝ • x j‖ ≤ R + R ^ 3 := by
      have hkj : |⟪x k, x j⟫_ℝ| ≤ R ^ 2 := (abs_real_inner_le_norm (x k) (x j)).trans
        ((mul_le_mul (hx k) (hx j) (norm_nonneg _) hR0).trans_eq (sq R).symm)
      calc ‖x k - ⟪x k, x j⟫_ℝ • x j‖ ≤ ‖x k‖ + |⟪x k, x j⟫_ℝ| * ‖x j‖ := by
            simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le (x k) (⟪x k, x j⟫_ℝ • x j)
        _ ≤ R + R ^ 2 * R := by gcongr <;> first | exact hx k | exact hx j
        _ = R + R ^ 3 := by ring
    have hsp : ⟪U j, U k⟫_ℝ • (x k - ⟪x k, x j⟫_ℝ • x j) -
        ⟪U' j, U' k⟫_ℝ • (x' k - ⟪x' k, x' j⟫_ℝ • x' j) =
        (⟪U j, U k⟫_ℝ - ⟪U' j, U' k⟫_ℝ) • (x k - ⟪x k, x j⟫_ℝ • x j) +
        ⟪U' j, U' k⟫_ℝ • ((x k - ⟪x k, x j⟫_ℝ • x j) - (x' k - ⟪x' k, x' j⟫_ℝ • x' j)) := by
      module
    calc ‖⟪U j, U k⟫_ℝ • (x k - ⟪x k, x j⟫_ℝ • x j) -
          ⟪U' j, U' k⟫_ℝ • (x' k - ⟪x' k, x' j⟫_ℝ • x' j)‖
        ≤ ‖(⟪U j, U k⟫_ℝ - ⟪U' j, U' k⟫_ℝ) • (x k - ⟪x k, x j⟫_ℝ • x j)‖ +
            ‖⟪U' j, U' k⟫_ℝ • ((x k - ⟪x k, x j⟫_ℝ • x j) -
              (x' k - ⟪x' k, x' j⟫_ℝ • x' j))‖ := hsp ▸ norm_add_le _ _
      _ = |⟪U j, U k⟫_ℝ - ⟪U' j, U' k⟫_ℝ| * ‖x k - ⟪x k, x j⟫_ℝ • x j‖ +
            |⟪U' j, U' k⟫_ℝ| * ‖(x k - ⟪x k, x j⟫_ℝ • x j) -
              (x' k - ⟪x' k, x' j⟫_ℝ • x' j)‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ (2 * R * δ) * (R + R ^ 3) + R ^ 2 * ((1 + 3 * R ^ 2) * δ) := by gcongr
      _ = (3 * R ^ 2 + 5 * R ^ 4) * δ := by ring
      _ ≤ 10 * R ^ 4 * δ := by nlinarith
  have hsum : ‖(κ / (N : ℝ)) • ∑ k : Fin N, ⟪U j, U k⟫_ℝ • (x k - ⟪x k, x j⟫_ℝ • x j) -
      (κ / (N : ℝ)) • ∑ k : Fin N, ⟪U' j, U' k⟫_ℝ • (x' k - ⟪x' k, x' j⟫_ℝ • x' j)‖ ≤
      10 * |κ| * R ^ 4 * δ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, ← Finset.sum_sub_distrib, abs_div, Nat.abs_cast]
    calc (|κ| / (N : ℝ)) * ‖∑ k : Fin N, _‖
        ≤ (|κ| / (N : ℝ)) * ∑ k : Fin N, ‖⟪U j, U k⟫_ℝ • (x k - ⟪x k, x j⟫_ℝ • x j) -
            ⟪U' j, U' k⟫_ℝ • (x' k - ⟪x' k, x' j⟫_ℝ • x' j)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (|κ| / (N : ℝ)) * ∑ _k : Fin N, (10 * R ^ 4 * δ) := by gcongr with k _; exact hterm k
      _ = 10 * |κ| * R ^ 4 * δ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']
  have hsp : sphereMatrixFieldX κ Ω x U j - sphereMatrixFieldX κ Ω x' U' j =
      ((Ω j).toEuclideanLin (x j) - (Ω j).toEuclideanLin (x' j)) +
      ((κ / (N : ℝ)) • ∑ k : Fin N, ⟪U j, U k⟫_ℝ • (x k - ⟪x k, x j⟫_ℝ • x j) -
       (κ / (N : ℝ)) • ∑ k : Fin N, ⟪U' j, U' k⟫_ℝ • (x' k - ⟪x' k, x' j⟫_ℝ • x' j)) := by
    simp only [sphereMatrixFieldX_def]; abel
  calc ‖sphereMatrixFieldX κ Ω x U j - sphereMatrixFieldX κ Ω x' U' j‖
      ≤ ((Finset.univ.sup fun k ↦ ‖Ω k‖₊ : ℝ≥0) : ℝ) * δ + 10 * |κ| * R ^ 4 * δ :=
        (hsp ▸ norm_add_le _ _).trans (add_le_add hlin hsum)
    _ = (((Finset.univ.sup fun k ↦ ‖Ω k‖₊ : ℝ≥0) : ℝ) + 10 * |κ| * R ^ 4) * δ := by ring

private lemma norm_sphereMatrixFieldU_sub_le {N d n : ℕ} (hN : 0 < N) (κ : ℝ)
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) {R : ℝ} (hR : 1 ≤ R)
    {x x' : Fin N → EuclideanSpace ℝ (Fin d)} {U U' : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hx : ∀ k, ‖x k‖ ≤ R) (hx' : ∀ k, ‖x' k‖ ≤ R)
    (hU : ∀ k, ‖U k‖ ≤ R) (hU' : ∀ k, ‖U' k‖ ≤ R)
    {δ : ℝ} (hdx : ∀ k, ‖x k - x' k‖ ≤ δ) (hdU : ∀ k, ‖U k - U' k‖ ≤ δ) (j : Fin N) :
    ‖sphereMatrixFieldU κ A x U j - sphereMatrixFieldU κ A x' U' j‖ ≤
      (((Finset.univ.sup fun k ↦ ‖A k‖₊ : ℝ≥0) : ℝ) + 10 * |κ| * R ^ 4) * δ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hdx j)
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hR2 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR (by decide)
  have hlin : ‖A j * U j - A j * U' j‖ ≤
      ((Finset.univ.sup fun k ↦ ‖A k‖₊ : ℝ≥0) : ℝ) * δ := by
    rw [← Matrix.mul_sub]
    exact (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul
      (by exact_mod_cast Finset.le_sup (f := fun k ↦ ‖A k‖₊) (Finset.mem_univ j))
      (hdU j) (norm_nonneg _) (NNReal.coe_nonneg _))
  have hterm : ∀ k : Fin N,
      ‖⟪x j, x k⟫_ℝ • (U k - U j * (U k)ᵀ * U j) -
        ⟪x' j, x' k⟫_ℝ • (U' k - U' j * (U' k)ᵀ * U' j)‖ ≤ 10 * R ^ 4 * δ := fun k ↦ by
    have hxx := abs_inner_diff_le hR0 (hx j) (hx' k) hδ (hdx j) (hdx k)
    have hx'jk : |⟪x' j, x' k⟫_ℝ| ≤ R ^ 2 := (abs_real_inner_le_norm (x' j) (x' k)).trans
      ((mul_le_mul (hx' j) (hx' k) (norm_nonneg _) hR0).trans_eq (sq R).symm)
    have hprod_le : ‖U j * (U k)ᵀ * U j - U' j * (U' k)ᵀ * U' j‖ ≤ 3 * R ^ 2 * δ := by
      have heq : U j * (U k)ᵀ * U j - U' j * (U' k)ᵀ * U' j =
          (U j - U' j) * (U k)ᵀ * U j + U' j * (U k - U' k)ᵀ * U j +
            U' j * (U' k)ᵀ * (U j - U' j) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]; abel
      calc ‖U j * (U k)ᵀ * U j - U' j * (U' k)ᵀ * U' j‖
          ≤ (‖(U j - U' j) * (U k)ᵀ * U j‖ + ‖U' j * (U k - U' k)ᵀ * U j‖) +
              ‖U' j * (U' k)ᵀ * (U j - U' j)‖ :=
            heq ▸ (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (‖U j - U' j‖ * ‖(U k)ᵀ‖ * ‖U j‖ + ‖U' j‖ * ‖(U k - U' k)ᵀ‖ * ‖U j‖) +
              ‖U' j‖ * ‖(U' k)ᵀ‖ * ‖U j - U' j‖ := by
            gcongr <;> exact (Matrix.frobenius_norm_mul _ _).trans
              (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
        _ = ‖U j - U' j‖ * ‖U k‖ * ‖U j‖ + ‖U' j‖ * ‖U k - U' k‖ * ‖U j‖ +
              ‖U' j‖ * ‖U' k‖ * ‖U j - U' j‖ := by simp only [Matrix.frobenius_norm_transpose]
        _ ≤ δ * R * R + R * δ * R + R * R * δ := by
            gcongr
            · exact hdU j
            · exact hU k
            · exact hU j
            · exact hU' j
            · exact hdU k
            · exact hU j
            · exact hU' j
            · exact hU' k
            · exact hdU j
        _ = 3 * R ^ 2 * δ := by ring
    have hdiff_U : ‖(U k - U j * (U k)ᵀ * U j) - (U' k - U' j * (U' k)ᵀ * U' j)‖ ≤
        (1 + 3 * R ^ 2) * δ := by
      have heq : (U k - U j * (U k)ᵀ * U j) - (U' k - U' j * (U' k)ᵀ * U' j) =
          (U k - U' k) - (U j * (U k)ᵀ * U j - U' j * (U' k)ᵀ * U' j) := by abel
      calc ‖(U k - U j * (U k)ᵀ * U j) - (U' k - U' j * (U' k)ᵀ * U' j)‖
          ≤ ‖U k - U' k‖ + ‖U j * (U k)ᵀ * U j - U' j * (U' k)ᵀ * U' j‖ :=
            heq ▸ norm_sub_le _ _
        _ ≤ δ + 3 * R ^ 2 * δ := add_le_add (hdU k) hprod_le
        _ = (1 + 3 * R ^ 2) * δ := by ring
    have hnorm_v : ‖U k - U j * (U k)ᵀ * U j‖ ≤ R + R ^ 3 := by
      have hm : ‖U j * (U k)ᵀ * U j‖ ≤ R ^ 3 := by
        calc ‖U j * (U k)ᵀ * U j‖
            ≤ ‖U j‖ * ‖(U k)ᵀ‖ * ‖U j‖ := (Matrix.frobenius_norm_mul _ _).trans
                (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
          _ = ‖U j‖ * ‖U k‖ * ‖U j‖ := by rw [Matrix.frobenius_norm_transpose]
          _ ≤ R * R * R := by
            gcongr
            · exact hU j
            · exact hU k
            · exact hU j
          _ = R ^ 3 := by ring
      exact (norm_sub_le _ _).trans (add_le_add (hU k) hm)
    have hsp : ⟪x j, x k⟫_ℝ • (U k - U j * (U k)ᵀ * U j) -
        ⟪x' j, x' k⟫_ℝ • (U' k - U' j * (U' k)ᵀ * U' j) =
        (⟪x j, x k⟫_ℝ - ⟪x' j, x' k⟫_ℝ) • (U k - U j * (U k)ᵀ * U j) +
        ⟪x' j, x' k⟫_ℝ • ((U k - U j * (U k)ᵀ * U j) - (U' k - U' j * (U' k)ᵀ * U' j)) := by
      module
    calc ‖⟪x j, x k⟫_ℝ • (U k - U j * (U k)ᵀ * U j) -
          ⟪x' j, x' k⟫_ℝ • (U' k - U' j * (U' k)ᵀ * U' j)‖
        ≤ ‖(⟪x j, x k⟫_ℝ - ⟪x' j, x' k⟫_ℝ) • (U k - U j * (U k)ᵀ * U j)‖ +
            ‖⟪x' j, x' k⟫_ℝ • ((U k - U j * (U k)ᵀ * U j) -
              (U' k - U' j * (U' k)ᵀ * U' j))‖ := hsp ▸ norm_add_le _ _
      _ = |⟪x j, x k⟫_ℝ - ⟪x' j, x' k⟫_ℝ| * ‖U k - U j * (U k)ᵀ * U j‖ +
            |⟪x' j, x' k⟫_ℝ| * ‖(U k - U j * (U k)ᵀ * U j) -
              (U' k - U' j * (U' k)ᵀ * U' j)‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ (2 * R * δ) * (R + R ^ 3) + R ^ 2 * ((1 + 3 * R ^ 2) * δ) := by gcongr
      _ = (3 * R ^ 2 + 5 * R ^ 4) * δ := by ring
      _ ≤ 10 * R ^ 4 * δ := by nlinarith
  have hsum : ‖(κ / (2 * (N : ℝ))) • ∑ k : Fin N, ⟪x j, x k⟫_ℝ • (U k - U j * (U k)ᵀ * U j) -
      (κ / (2 * (N : ℝ))) • ∑ k : Fin N, ⟪x' j, x' k⟫_ℝ • (U' k - U' j * (U' k)ᵀ * U' j)‖ ≤
      10 * |κ| * R ^ 4 * δ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, ← Finset.sum_sub_distrib, abs_div, abs_mul,
      Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc (|κ| / (2 * (N : ℝ))) * ‖∑ k : Fin N, _‖
        ≤ (|κ| / (2 * (N : ℝ))) * ∑ k : Fin N, ‖⟪x j, x k⟫_ℝ • (U k - U j * (U k)ᵀ * U j) -
            ⟪x' j, x' k⟫_ℝ • (U' k - U' j * (U' k)ᵀ * U' j)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (|κ| / (2 * (N : ℝ))) * ∑ _k : Fin N, (10 * R ^ 4 * δ) := by
          gcongr with k _; exact hterm k
      _ = 5 * |κ| * R ^ 4 * δ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']; ring
      _ ≤ 10 * |κ| * R ^ 4 * δ := by
          nlinarith [mul_nonneg (abs_nonneg κ) (mul_nonneg (pow_nonneg hR0 4) hδ)]
  have hsp : sphereMatrixFieldU κ A x U j - sphereMatrixFieldU κ A x' U' j =
      (A j * U j - A j * U' j) +
      ((κ / (2 * (N : ℝ))) • ∑ k : Fin N, ⟪x j, x k⟫_ℝ • (U k - U j * (U k)ᵀ * U j) -
       (κ / (2 * (N : ℝ))) • ∑ k : Fin N, ⟪x' j, x' k⟫_ℝ • (U' k - U' j * (U' k)ᵀ * U' j)) := by
    simp only [sphereMatrixFieldU_def]; abel
  calc ‖sphereMatrixFieldU κ A x U j - sphereMatrixFieldU κ A x' U' j‖
      ≤ ((Finset.univ.sup fun k ↦ ‖A k‖₊ : ℝ≥0) : ℝ) * δ + 10 * |κ| * R ^ 4 * δ :=
        (hsp ▸ norm_add_le _ _).trans (add_le_add hlin hsum)
    _ = (((Finset.univ.sup fun k ↦ ‖A k‖₊ : ℝ≥0) : ℝ) + 10 * |κ| * R ^ 4) * δ := by ring

/-- Global existence and uniqueness on `ℝ` for the weakly coupled sphere–matrix Cauchy problem
`\eqref{F-3}` on $\mathbb{S}^{d-1} \times SO(n)$ when `0 < N`. -/
theorem existsUnique_sphereMatrixSol {N d n : ℕ} (hN : 0 < N) (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (hΩ : ∀ j, (Ω j)ᵀ = -Ω j) (hA : ∀ j, (A j)ᵀ = -A j)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hx₀ : ∀ j, ‖x₀ j‖ = 1) (hU₀ : ∀ j, U₀ j ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∃! p : (ℝ → Fin N → EuclideanSpace ℝ (Fin d)) × (ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ),
      IsSphereMatrixSol κ Ω A x₀ U₀ p.1 p.2 := by
  let S := SphereMatrixState N d n
  let F : S → S := fun s ↦ (sphereMatrixFieldX κ Ω s.1 s.2, sphereMatrixFieldU κ A s.1 s.2)
  let R : ℝ := Real.sqrt (max 1 n) + 1
  have hR_ge1 : 1 ≤ R := by dsimp [R]; linarith [Real.sqrt_nonneg (max 1 n)]
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  let cΩ : ℝ≥0 := Finset.univ.sup fun k ↦ ‖Ω k‖₊
  let cA : ℝ≥0 := Finset.univ.sup fun k ↦ ‖A k‖₊
  let L : ℝ≥0 := max cΩ cA + ⟨10 * |κ| * R ^ 4, by positivity⟩
  have hL : LipschitzOnWith L F (Metric.closedBall (0 : S) R) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    rw [mem_closedBall_zero_iff] at ha hb
    have ha1 : ∀ k, ‖a.1 k‖ ≤ R := fun k ↦
      (norm_le_pi_norm a.1 k).trans ((norm_fst_le a).trans ha)
    have ha2 : ∀ k, ‖a.2 k‖ ≤ R := fun k ↦
      (norm_le_pi_norm a.2 k).trans ((norm_snd_le a).trans ha)
    have hb1 : ∀ k, ‖b.1 k‖ ≤ R := fun k ↦
      (norm_le_pi_norm b.1 k).trans ((norm_fst_le b).trans hb)
    have hb2 : ∀ k, ‖b.2 k‖ ≤ R := fun k ↦
      (norm_le_pi_norm b.2 k).trans ((norm_snd_le b).trans hb)
    have hd1 : ∀ k, ‖a.1 k - b.1 k‖ ≤ dist a b := fun k ↦
      dist_eq_norm a b ▸ (norm_le_pi_norm (a.1 - b.1) k).trans (norm_fst_le (a - b))
    have hd2 : ∀ k, ‖a.2 k - b.2 k‖ ≤ dist a b := fun k ↦
      dist_eq_norm a b ▸ (norm_le_pi_norm (a.2 - b.2) k).trans (norm_snd_le (a - b))
    rw [dist_eq_norm, Prod.norm_def, max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (mul_nonneg L.coe_nonneg dist_nonneg)).2 fun j ↦
      (norm_sphereMatrixFieldX_sub_le hN κ Ω hR_ge1 ha1 hb1 ha2 hb2 hd1 hd2 j).trans
        (mul_le_mul_of_nonneg_right (by change (cΩ : ℝ) + _ ≤ max (cΩ : ℝ) (cA : ℝ) + _
                                        gcongr; exact le_max_left _ _) dist_nonneg),
      (pi_norm_le_iff_of_nonneg (mul_nonneg L.coe_nonneg dist_nonneg)).2 fun j ↦
      (norm_sphereMatrixFieldU_sub_le hN κ A hR_ge1 ha1 hb1 ha2 hb2 hd1 hd2 j).trans
        (mul_le_mul_of_nonneg_right (by change (cA : ℝ) + _ ≤ max (cΩ : ℝ) (cA : ℝ) + _
                                        gcongr; exact le_max_right _ _) dist_nonneg)⟩
  let vCut : S → S := F ∘ TauCeti.centeredRadialRetraction 0 R
  have hvCut_eq : ∀ s : S, ‖s‖ ≤ R → vCut s = F s := fun s hs ↦ by
    dsimp [vCut]
    rw [TauCeti.centeredRadialRetraction_of_mem_closedBall (mem_closedBall_zero_iff.2 hs)]
  have hvCut_lip : ∀ s, ∃ r > 0, ∃ L' : ℝ≥0, LipschitzOnWith L' vCut (Metric.ball s r) :=
    fun s ↦ ⟨1, zero_lt_one, L * 2, (hL.comp_centeredRadialRetraction hR_pos.le).lipschitzOnWith⟩
  have hvCut_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s, ‖vCut s‖ ≤ M := by
    refine ⟨(L : ℝ) * R, by positivity, fun s ↦ ?_⟩
    have hmem := TauCeti.centeredRadialRetraction_mem_closedBall (x₀ := (0 : S)) hR_pos.le s
    have hdist := hL.dist_le_mul _ hmem _ (mem_closedBall_self hR_pos.le)
    have hF0 : F 0 = 0 := Prod.ext
      (funext fun j ↦ by simp [F, sphereMatrixFieldX_def])
      (funext fun j ↦ by simp [F, sphereMatrixFieldU_def])
    rw [dist_eq_norm, hF0, sub_zero, dist_zero_right] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hmem) L.coe_nonneg)
  let γ : ℝ → S := ODE.boundedLipschitzFlow vCut hvCut_lip hvCut_bdd (x₀, U₀)
  have hγ0 : γ 0 = (x₀, U₀) := ODE.boundedLipschitzFlow_zero vCut hvCut_lip hvCut_bdd (x₀, U₀)
  have hγ_deriv : ∀ t, HasDerivAt γ (vCut (γ t)) t :=
    ODE.hasDerivAt_boundedLipschitzFlow vCut hvCut_lip hvCut_bdd (x₀, U₀)
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.2 fun t ↦ (hγ_deriv t).continuousAt
  have hO_norm : ∀ {M : Matrix (Fin n) (Fin n) ℝ},
      M ∈ Matrix.orthogonalGroup (Fin n) ℝ → ‖M‖ = Real.sqrt n := fun {M} hM ↦ by
    have hsq : ‖M‖ ^ 2 = (n : ℝ) := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial,
        (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hM, Matrix.trace_one, Fintype.card_fin]
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
      (hsq.trans (Real.sq_sqrt (Nat.cast_nonneg n)).symm)
  let Rmid : ℝ := Real.sqrt (max 1 n) + 1 / 2
  have hnorm_half : ∀ {κ' : ℝ} {Ω' : Fin N → Matrix (Fin d) (Fin d) ℝ}
      {A' : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΩ' : ∀ j, (Ω' j)ᵀ = -Ω' j)
      (hA' : ∀ j, (A' j)ᵀ = -A' j) {η : ℝ → S}, Continuous η → η 0 = (x₀, U₀) →
      (∀ t ≥ 0, ‖η t‖ ≤ R →
        (∀ j, HasDerivAt (fun s ↦ (η s).1 j) (sphereMatrixFieldX κ' Ω' (η t).1 (η t).2 j) t) ∧
        (∀ j, HasDerivAt (fun s ↦ (η s).2 j) (sphereMatrixFieldU κ' A' (η t).1 (η t).2 j) t)) →
      ∀ t ≥ 0, ‖η t‖ ≤ Rmid := by
    intro κ' Ω' A' hΩ' hA' η hη_cont hη0 hη_deriv
    by_contra hnot; push Not at hnot
    obtain ⟨tbad, htbad0, htbad⟩ := hnot
    let ESet : Set ℝ := {t : ℝ | 0 ≤ t ∧ Rmid ≤ ‖η t‖}
    have hE_closed : IsClosed ESet :=
      isClosed_Ici.inter (isClosed_le continuous_const hη_cont.norm)
    let t₁ := sInf ESet
    have ht₁_mem : t₁ ∈ ESet := hE_closed.csInf_mem ⟨tbad, htbad0, htbad.le⟩ ⟨0, fun _ h ↦ h.1⟩
    have hinit_norm : ‖(x₀, U₀)‖ ≤ Real.sqrt (max 1 n) := by
      rw [Prod.norm_def, max_le_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j ↦ ?_,
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j ↦ ?_⟩
      · rw [hx₀ j]
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (max (1 : ℝ) (n : ℝ)) :=
              Real.sqrt_le_sqrt (le_max_left (1 : ℝ) (n : ℝ))
      · rw [hO_norm (hU₀ j).1]
        exact Real.sqrt_le_sqrt (le_max_right (1 : ℝ) (n : ℝ))
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1 (Ne.symm fun h0 ↦ by
      have hge := ht₁_mem.2; rw [h0, hη0] at hge; dsimp [Rmid] at hge; linarith)
    have hbelow : ∀ s ∈ Ico 0 t₁, ‖η s‖ < Rmid := fun s hs ↦ by
      by_contra hge; exact hs.2.not_ge (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hs.1, not_lt.1 hge⟩)
    have hIcc_le : ∀ s ∈ Icc 0 t₁, ‖η s‖ ≤ R := fun s hs ↦ by
      have hle : ‖η s‖ ≤ Rmid := by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact le_of_tendsto (hη_cont.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (Filter.mem_of_superset (Ioo_mem_nhdsLT ht₁_pos) fun r hr ↦
              (hbelow r ⟨hr.1.le, hr.2⟩).le)
        · exact (hbelow s ⟨hs.1, hlt⟩).le
      dsimp [R, Rmid] at *; linarith
    have hcont1 : ∀ k, ContinuousOn (fun s ↦ (η s).1 k) (Icc 0 t₁) := fun k ↦
      ((continuous_apply k).comp (continuous_fst.comp hη_cont)).continuousOn
    have hcont2 : ∀ k, ContinuousOn (fun s ↦ (η s).2 k) (Icc 0 t₁) := fun k ↦
      ((continuous_apply k).comp (continuous_snd.comp hη_cont)).continuousOn
    have hx_t₁ : ∀ j, ‖(η t₁).1 j‖ = 1 := fun j ↦
      sphere_norm_on_Icc_of_deriv hΩ' hx₀ (fun k ↦ by simp [hη0]) hcont1 hcont2
        (fun s hs k ↦ (hη_deriv s hs.1.le (hIcc_le s (Ioo_subset_Icc_self hs))).1 k)
        t₁ ⟨ht₁_mem.1, le_rfl⟩ j
    have hU_t₁ : ∀ j, (η t₁).2 j ∈ Matrix.orthogonalGroup (Fin n) ℝ := fun j ↦
      orthogonalGroup_on_Icc_of_deriv hA' (fun k ↦ (hU₀ k).1) (fun k ↦ by simp [hη0]) hcont1
        hcont2 (fun s hs k ↦ (hη_deriv s hs.1.le (hIcc_le s (Ioo_subset_Icc_self hs))).2 k)
        t₁ ⟨ht₁_mem.1, le_rfl⟩ j
    have hle0 : ‖η t₁‖ ≤ Real.sqrt (max 1 n) := by
      rw [Prod.norm_def, max_le_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j ↦ ?_,
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j ↦ ?_⟩
      · rw [hx_t₁ j]
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (max (1 : ℝ) (n : ℝ)) :=
              Real.sqrt_le_sqrt (le_max_left (1 : ℝ) (n : ℝ))
      · rw [hO_norm (hU_t₁ j)]
        exact Real.sqrt_le_sqrt (le_max_right (1 : ℝ) (n : ℝ))
    have hge := ht₁_mem.2; dsimp [Rmid] at hge; linarith
  have hγ_fwd : ∀ t ≥ 0, ‖γ t‖ ≤ Rmid :=
    hnorm_half hΩ hA hγ_cont hγ0 fun t _ hle ↦ by
      have hd := hγ_deriv t; rw [hvCut_eq (γ t) hle] at hd
      exact ⟨fun j ↦ (hasDerivAt_pi.1 hd.fst) j, fun j ↦ (hasDerivAt_pi.1 hd.snd) j⟩
  have hγ_bwd : ∀ t ≥ 0, ‖γ (-t)‖ ≤ Rmid :=
    hnorm_half (κ' := -κ) (Ω' := -Ω) (A' := -A)
      (fun j ↦ by rw [Pi.neg_apply, Matrix.transpose_neg, hΩ j, neg_neg])
      (fun j ↦ by rw [Pi.neg_apply, Matrix.transpose_neg, hA j, neg_neg])
      (hγ_cont.comp continuous_neg) (by simp [hγ0]) fun t _ hle ↦ by
        have hcomp := (hγ_deriv (-t)).scomp t (hasDerivAt_neg t)
        rw [hvCut_eq (γ (-t)) hle, neg_one_smul] at hcomp
        have hf := hasDerivAt_pi.1 hcomp.fst
        have hs := hasDerivAt_pi.1 hcomp.snd
        exact ⟨fun j ↦ (hf j).congr_deriv neg_sphereMatrixFieldX,
          fun j ↦ (hs j).congr_deriv neg_sphereMatrixFieldU⟩
  have hγ_le : ∀ t : ℝ, ‖γ t‖ ≤ R := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · exact (hγ_fwd t ht).trans (by dsimp [R, Rmid]; linarith)
    · have h := hγ_bwd (-t) (neg_nonneg.2 ht); rw [neg_neg] at h
      exact h.trans (by dsimp [R, Rmid]; linarith)
  have hγ_sol : IsSphereMatrixSol κ Ω A x₀ U₀ (fun t ↦ (γ t).1) (fun t ↦ (γ t).2) := by
    refine ⟨hΩ, hA, hx₀, hU₀, fun j ↦ by simp [hγ0], fun j ↦ by simp [hγ0], ?_, ?_⟩
    · intro t j; have hd := hγ_deriv t; rw [hvCut_eq (γ t) (hγ_le t)] at hd
      exact (hasDerivAt_pi.1 hd.fst) j
    · intro t j; have hd := hγ_deriv t; rw [hvCut_eq (γ t) (hγ_le t)] at hd
      exact (hasDerivAt_pi.1 hd.snd) j
  refine ⟨(fun t ↦ (γ t).1, fun t ↦ (γ t).2), hγ_sol, ?_⟩
  rintro ⟨x', U'⟩ hsol'
  let γ' : ℝ → S := fun t ↦ (x' t, U' t)
  have hγ'0 : γ' 0 = (x₀, U₀) := Prod.ext (funext hsol'.init_x) (funext hsol'.init_U)
  have hγ'_deriv : ∀ t, HasDerivAt γ' (vCut (γ' t)) t := fun t ↦ by
    have hle : ‖γ' t‖ ≤ R := by
      rw [Prod.norm_def, max_le_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg hR_pos.le).2 fun j ↦ ?_,
        (pi_norm_le_iff_of_nonneg hR_pos.le).2 fun j ↦ ?_⟩
      · rw [hsol'.norm_eq_one t j]
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (max (1 : ℝ) (n : ℝ)) :=
              Real.sqrt_le_sqrt (le_max_left (1 : ℝ) (n : ℝ))
          _ ≤ R := by dsimp [R]; linarith
      · rw [hO_norm (hsol'.mem_specialOrthogonalGroup t j).1]
        exact (Real.sqrt_le_sqrt (le_max_right (1 : ℝ) (n : ℝ))).trans
          (by dsimp [R]; linarith)
    rw [hvCut_eq (γ' t) hle]
    exact (hasDerivAt_pi.2 (hsol'.hasDerivAt_x t)).prodMk (hasDerivAt_pi.2 (hsol'.hasDerivAt_U t))
  have heq := ODE.eq_boundedLipschitzFlow vCut hvCut_lip hvCut_bdd hγ'_deriv
  rw [hγ'0] at heq
  exact Prod.ext
    (funext fun t ↦ funext fun j ↦ congrFun (congrArg Prod.fst (congrFun heq t)) j)
    (funext fun t ↦ funext fun j ↦ congrFun (congrArg Prod.snd (congrFun heq t)) j)

/-- Embed a real Euclidean vector into `EuclideanSpace ℂ (Fin d)` via `ℝ → ℂ`. -/
def smRealToComplexVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (x i : ℂ)

private lemma smRealToComplexVec_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖smRealToComplexVec x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [smRealToComplexVec]

private lemma smRealToComplexVec_inner {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪smRealToComplexVec x, smRealToComplexVec y⟫_ℂ = (⟪x, y⟫_ℝ : ℂ) := by
  rw [PiLp.inner_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [smRealToComplexVec, mul_comm]

private lemma smRealToComplexMat_inner {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) :
    ⟪U.map ((↑) : ℝ → ℂ), V.map ((↑) : ℝ → ℂ)⟫_ℂ = (⟪U, V⟫_ℝ : ℂ) := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, star_trivial, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sum,
    Complex.ofReal_mul]

private def smRealVecCLM (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := smRealToComplexVec
      map_add' := fun x y ↦ by
        ext i; simp only [smRealToComplexVec, PiLp.add_apply, Complex.ofReal_add]
      map_smul' := fun r x ↦ by
        ext i; simp only [smRealToComplexVec, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
          Complex.real_smul, Complex.ofReal_mul] }
    1 (fun x ↦ by
      change ‖smRealToComplexVec x‖ ≤ 1 * ‖x‖
      rw [one_mul, smRealToComplexVec_norm])

private lemma smRealToComplexMat_norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M.map ((↑) : ℝ → ℂ)‖ = ‖M‖ := by
  simp only [Matrix.frobenius_norm_def, Matrix.map_apply, Complex.norm_real]

private def smRealMatCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M.map ((↑) : ℝ → ℂ)
      map_add' := fun M N ↦ by ext i j; simp
      map_smul' := fun r M ↦ by ext i j; simp [Complex.real_smul] }
    1 (fun M ↦ by
      change ‖M.map ((↑) : ℝ → ℂ)‖ ≤ 1 * ‖M‖
      rw [one_mul, smRealToComplexMat_norm])

/-- Any real solution `(x, U)` of `\eqref{F-3}` on $\mathbb{S}^{d-1} \times SO(n)$ embeds
faithfully into a complex solution of `\eqref{F-1-1}` on $\mathbb{S}^{d-1} \times U(n)$ with
Hermitian frequency matrices `H j = i • A j`. -/
theorem IsSphereMatrixSol.to_isUnitarySphereMatrixSol {N d n : ℕ} {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSphereMatrixSol κ Ω A x₀ U₀ x U) :
    IsUnitarySphereMatrixSol κ Ω (fun j ↦ Complex.I • (A j).map ((↑) : ℝ → ℂ))
      (fun j ↦ smRealToComplexVec (x₀ j)) (fun j ↦ (U₀ j).map ((↑) : ℝ → ℂ))
      (fun t j ↦ smRealToComplexVec (x t j)) (fun t j ↦ (U t j).map ((↑) : ℝ → ℂ)) := by
  refine ⟨hsol.skew_omega, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_,
    fun t j ↦ ?_, fun t j ↦ ?_⟩
  · ext a b
    have hsk : A j b a = -A j a b := congr_fun (congr_fun (hsol.skew_A j) a) b
    simp [Matrix.conjTranspose_apply, Complex.conj_ofReal, hsk]
  · rw [smRealToComplexVec_norm, hsol.norm_init j]
  · rw [Matrix.mem_unitaryGroup_iff]
    have ho : U₀ j * (U₀ j)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 (hsol.init_mem_SO j).1
    ext a b
    have hoab := congr_fun (congr_fun ho a) b
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hoab
    have hsum : (∑ x_1, (U₀ j a x_1 : ℂ) * (U₀ j b x_1 : ℂ)) =
        ((∑ x_1, U₀ j a x_1 * U₀ j b x_1 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum, hoab]
    split_ifs <;> simp
  · dsimp only; rw [hsol.init_x j]
  · dsimp only; rw [hsol.init_U j]
  · refine ((smRealVecCLM d).hasFDerivAt.comp_hasDerivAt t (hsol.hasDerivAt_x t j)).congr_deriv ?_
    change smRealToComplexVec (sphereMatrixFieldX κ Ω (x t) (U t) j) = _
    rw [sphereMatrixFieldX_def]
    ext a
    have hsumL : (∑ k : Fin N, ⟪U t j, U t k⟫_ℝ • (x t k - ⟪x t k, x t j⟫_ℝ • x t j)).ofLp a =
        ∑ k : Fin N, ⟪U t j, U t k⟫_ℝ * (x t k a - ⟪x t k, x t j⟫_ℝ * x t j a) := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ by
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have hsumR : (∑ k : Fin N,
        (⟪(U t j).map ((↑) : ℝ → ℂ), (U t k).map ((↑) : ℝ → ℂ)⟫_ℂ •
            smRealToComplexVec (x t k) -
          (⟪(U t k).map ((↑) : ℝ → ℂ), (U t j).map ((↑) : ℝ → ℂ)⟫_ℂ *
            ⟪smRealToComplexVec (x t k), smRealToComplexVec (x t j)⟫_ℂ) •
          smRealToComplexVec (x t j))).ofLp a =
        ∑ k : Fin N, ((⟪U t j, U t k⟫_ℝ : ℂ) * (x t k a : ℂ) -
          ((⟪U t k, U t j⟫_ℝ : ℂ) * (⟪x t k, x t j⟫_ℝ : ℂ)) * (x t j a : ℂ)) := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [smRealToComplexMat_inner, smRealToComplexMat_inner, smRealToComplexVec_inner]
        simp only [smRealToComplexVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    change ((((Ω j).toEuclideanLin (x t j) +
        (κ / (N : ℝ)) • ∑ k : Fin N,
          ⟪U t j, U t k⟫_ℝ • (x t k - ⟪x t k, x t j⟫_ℝ • x t j)).ofLp a : ℝ) : ℂ) =
      ((WithLp.toLp 2 (((Ω j).map ((↑) : ℝ → ℂ)) *ᵥ (smRealToComplexVec (x t j)).ofLp) +
        ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N,
          (⟪(U t j).map ((↑) : ℝ → ℂ), (U t k).map ((↑) : ℝ → ℂ)⟫_ℂ •
              smRealToComplexVec (x t k) -
            (⟪(U t k).map ((↑) : ℝ → ℂ), (U t j).map ((↑) : ℝ → ℂ)⟫_ℂ *
              ⟪smRealToComplexVec (x t k), smRealToComplexVec (x t j)⟫_ℂ) •
            smRealToComplexVec (x t j))).ofLp a)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_add,
      Complex.ofReal_mul, hsumL, hsumR]
    congr 1
    · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, smRealToComplexVec]
    · push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [real_inner_comm (U t j) (U t k)]; ring
  · refine ((smRealMatCLM n).hasFDerivAt.comp_hasDerivAt t (hsol.hasDerivAt_U t j)).congr_deriv ?_
    change (sphereMatrixFieldU κ A (x t) (U t) j).map ((↑) : ℝ → ℂ) = _
    rw [sphereMatrixFieldU_def]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.map_apply, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum,
      Complex.real_smul]
    have hi2 : (-Complex.I) * Complex.I = (1 : ℂ) := by
      rw [neg_mul, Complex.I_mul_I, neg_neg]
    have hterm1 : (∑ x_1, (A j a x_1 : ℂ) * (U t j x_1 b : ℂ)) =
        (-Complex.I) * ∑ x_1, (Complex.I * (A j a x_1 : ℂ)) * (U t j x_1 b : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      calc (A j a c : ℂ) * (U t j c b : ℂ)
          = ((-Complex.I) * Complex.I) * ((A j a c : ℂ) * (U t j c b : ℂ)) := by rw [hi2, one_mul]
        _ = (-Complex.I) * ((Complex.I * (A j a c : ℂ)) * (U t j c b : ℂ)) := by ring
    rw [hterm1]
    congr 1
    have hsumL : (∑ k : Fin N, ⟪x t j, x t k⟫_ℝ • (U t k - U t j * (U t k)ᵀ * U t j)) a b =
        ∑ k : Fin N, ⟪x t j, x t k⟫_ℝ * (U t k - U t j * (U t k)ᵀ * U t j) a b := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hsumR : (∑ k : Fin N,
        ⟪smRealToComplexVec (x t j), smRealToComplexVec (x t k)⟫_ℂ •
          ((U t k).map ((↑) : ℝ → ℂ) -
            (U t j).map ((↑) : ℝ → ℂ) * ((U t k).map ((↑) : ℝ → ℂ))ᴴ *
              (U t j).map ((↑) : ℝ → ℂ))) a b =
        ∑ k : Fin N, (⟪x t j, x t k⟫_ℝ : ℂ) *
          ((U t k).map ((↑) : ℝ → ℂ) -
            (U t j).map ((↑) : ℝ → ℂ) * ((U t k).map ((↑) : ℝ → ℂ))ᴴ *
              (U t j).map ((↑) : ℝ → ℂ)) a b := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, smRealToComplexVec_inner]
    rw [hsumL, hsumR]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Non-degenerate witness inhabiting `IsUnitarySphereMatrixSol` with nonzero `Ω`, nonzero `H`,
and distinct initial points on $\mathbb{S}^{d-1} \times U(n)$. -/
theorem unitarySphereMatrix_witness :
    ∃ (Ω : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (x₀ : Fin 2 → EuclideanSpace ℂ (Fin 2)) (U₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (x : ℝ → Fin 2 → EuclideanSpace ℂ (Fin 2)) (U : ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      Ω 0 ≠ 0 ∧ H 0 ≠ 0 ∧ x₀ 0 ≠ x₀ 1 ∧ U₀ 0 ≠ U₀ 1 ∧
      IsUnitarySphereMatrixSol (1 : ℝ) Ω H x₀ U₀ x U := by
  let J : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0
  have hJ : Jᵀ = -J := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  let Ω : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ J
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ J
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  let U₀R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, -1]
  have hx₀ : ∀ j, ‖x₀ j‖ = 1 := fun j ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    fin_cases j <;> simp [x₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hU₀R : ∀ j, U₀R j ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := fun j ↦ by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    fin_cases j <;> simp [U₀R, Matrix.det_fin_two]
  obtain ⟨⟨xR, UR⟩, hsolR, -⟩ := existsUnique_sphereMatrixSol (N := 2) (by decide : 0 < 2) (1 : ℝ)
    Ω A (fun _ ↦ hJ) (fun _ ↦ hJ) hx₀ hU₀R
  dsimp only at hsolR
  refine ⟨Ω, fun j ↦ Complex.I • (A j).map ((↑) : ℝ → ℂ),
    fun j ↦ smRealToComplexVec (x₀ j), fun j ↦ (U₀R j).map ((↑) : ℝ → ℂ),
    fun t j ↦ smRealToComplexVec (xR t j), fun t j ↦ (UR t j).map ((↑) : ℝ → ℂ),
    ?_, ?_, ?_, ?_, hsolR.to_isUnitarySphereMatrixSol⟩
  · intro h0
    have h01 := congr_fun (congr_fun h0 0) 1
    simp [Ω, J] at h01
  · intro h0
    have h01 := congr_fun (congr_fun h0 0) 1
    simp [A, J] at h01
  · intro h0
    have h00 := congrArg (fun v ↦ v 0) h0
    simp [smRealToComplexVec, x₀] at h00
  · intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [U₀R] at h00
    norm_num at h00

end WellPosedness

end Papers.arxiv_2112_14272
