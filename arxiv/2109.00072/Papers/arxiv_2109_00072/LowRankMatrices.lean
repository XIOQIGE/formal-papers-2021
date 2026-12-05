module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Peng, Gianpiero Canessa, David Ek,
   Anders Forsgren, "Quasi-Newton methods for minimizing a quadratic function subject to
   uncertainty", arXiv:2109.00072, https://arxiv.org/abs/2109.00072, DOI:
   https://doi.org/10.1007/s10589-025-00661-4. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00072.BFGSQuadratic

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Low-Rank Quasi-Newton Matrices: Stabilized Family, Memoryless BFGS, and Symmetric CG

Formalization of the second half of Section 2 (`\label{sec-Bk}`, lines 366--427) of Shen Peng,
Gianpiero Canessa, David Ek, and Anders Forsgren, *Quasi-Newton methods for minimizing a quadratic
function subject to uncertainty* (`arXiv:2109.00072`), under standard Lean axioms.

## Main declarations

- **Stabilized quasi-Newton matrix family (`(2.5)`)**: `stabilizedQNMatrix`,
  `isSymm_stabilizedQNMatrix`, `posSemidef_stabilizedQNMatrix`,
  `posDef_stabilizedQNMatrix_of_posDef`,
  `toEuclideanLin_stabilizedQNMatrix_of_isKrylovCorrectDir`,
  `neg_inv_stabilizedQNMatrix_of_isKrylovCorrectDir`.
- **Memoryless BFGS (`(2.6)`--`(2.8)`)**: `memorylessBaseMatrix`, `memorylessBFGSMatrix`,
  `secantRho`, `mlBfgsState`, `memorylessBaseMatrix_mul_self`,
  `toEuclideanLin_memorylessBaseMatrix_eq_zero_iff`,
  `toEuclideanLin_memorylessBaseMatrix_cgNextDir`,
  `memorylessBFGSMatrix_eq_stabilizedQNMatrix`,
  `rank_memorylessBFGSMatrix_sub_one_le_two`, `posDef_memorylessBFGSMatrix_iff`,
  `isUnit_memorylessBFGSMatrix`, `toEuclideanLin_memorylessBaseMatrix_sub_ne_zero`,
  `smul_toEuclideanLin_memorylessBFGSMatrix_secantRho`, `mlBfgsState_posDef`,
  `mlBfgsState_eq_cgState`.
- **Symmetric CG quasi-Newton matrix (`(2.9)`)**: `symCGFactor`, `symCGMatrix`, `symCGState`,
  `isSymm_symCGMatrix`, `posSemidef_symCGMatrix`, `symCGMatrix_eq_stabilizedQNMatrix`,
  `rank_symCGMatrix_sub_one_le_two`, `posDef_symCGMatrix`,
  `toEuclideanLin_symCGMatrix_cgNextDir`, `symCGState_posDef`, `symCGState_eq_cgState`.
- **Concrete `Fin 2` witnesses & erratum counterexample**:
  `exists_fin_two_quasiNewton_witness`, `exists_finTwo_memorylessBFGS_singular_witness`.

## Source correspondence

Anchored to `sqn.tex`, Section 2:
- Stabilized quasi-Newton family `\label{eqn-Bklimmemory}` (`(2.5)`, `lines 366–378`):
  `stabilizedQNMatrix`, `toEuclideanLin_stabilizedQNMatrix_of_isKrylovCorrectDir`,
  `neg_inv_stabilizedQNMatrix_of_isKrylovCorrectDir`.
- Memoryless BFGS `\label{eqn-Vkmemoryless}` (`(2.6)`), `\label{eqn-Bkmemoryless}` (`(2.7)`), and
  exact-linesearch secant scalar `\label{eqn-secant}` (`(2.8)`) (`lines 379–406`):
  `memorylessBaseMatrix`, `memorylessBFGSMatrix`, `secantRho`,
  `toEuclideanLin_memorylessBaseMatrix_eq_zero_iff`,
  `toEuclideanLin_memorylessBaseMatrix_cgNextDir`, `rank_memorylessBFGSMatrix_sub_one_le_two`,
  `posDef_memorylessBFGSMatrix_iff`, `smul_toEuclideanLin_memorylessBFGSMatrix_secantRho`,
  `mlBfgsState_eq_cgState`.
- Symmetric CG quasi-Newton matrix `\label{eqn-BksymCG}` (`(2.9)`, `lines 407–427`):
  `symCGFactor`, `symCGMatrix`, `rank_symCGMatrix_sub_one_le_two`, `posDef_symCGMatrix`,
  `toEuclideanLin_symCGMatrix_cgNextDir`, `symCGState_eq_cgState`.

## Formalization Notes

In `sqn.tex` lines 403--405, nonsingularity of the memoryless BFGS matrix `(2.7)` is stated under
$\rho_{k-1} > 0$ and $(g_k - g_{k-1})^{\mathsf{T}} p_{k-1} \ne 0$. In fact, for $p_{k-1} \ne 0$
and $\rho_{k-1} > 0$, `(2.7)` is positive definite (and invertible) if and only if
$\langle g_k - g_{k-1}, p_{k-1} \rangle \ne 0$ (`posDef_memorylessBFGSMatrix_iff`); whenever
$\langle g_k - g_{k-1}, p_{k-1} \rangle = 0$, $p_{k-1} \ne 0$ lies in the kernel of `B_k` even for
$\rho_{k-1} > 0$ (`exists_finTwo_memorylessBFGS_singular_witness`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix
open Optimization

namespace Papers.arxiv_2109_00072

section Helpers

private lemma inner_euclid_eq_dot {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

private lemma inner_lin_eq_dot {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (u v : EuclideanSpace ℝ ι) : ⟪u, A.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [inner_euclid_eq_dot]; rfl

private lemma inner_lin_left {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ}
    (hH : H.IsSymm) (u v : EuclideanSpace ℝ ι) :
    ⟪H.toEuclideanLin u, v⟫_ℝ = ⟪u, H.toEuclideanLin v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    (Matrix.isHermitian_iff_isSymm.mpr hH).eq]

private lemma inner_lin_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ}
    (hH : H.PosDef) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) : 0 < ⟪v, H.toEuclideanLin v⟫_ℝ := by
  rw [inner_lin_eq_dot]
  simpa only [star_trivial] using hH.dotProduct_mulVec_pos (fun h ↦ hv (WithLp.ofLp_injective 2 h))

private lemma inv_lin_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsUnit A) (v : EuclideanSpace ℝ ι) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧ A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul A hdet, Matrix.toLpLin_one, LinearMap.id_apply],
    by simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv A hdet, Matrix.toLpLin_one, LinearMap.id_apply]⟩

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin v = v := by
  simp [Matrix.toEuclideanLin]

private lemma outerProd_mul_outerProd {ι : Type*} [Fintype ι] (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ ι) :
    outerProd u₁ v₁ * outerProd u₂ v₂ = ⟪v₁, u₂⟫_ℝ • outerProd u₁ v₂ := by
  rw [outerProd_def, outerProd_def, outerProd_def, Matrix.vecMulVec_mul_vecMulVec,
    inner_euclid_eq_dot]; ext i j; simp

private lemma rank_smul_outerProd_le_one {ι : Type*} [Fintype ι] (c : ℝ)
    (u v : EuclideanSpace ℝ ι) : (c • outerProd u v).rank ≤ 1 := by
  rw [show c • outerProd u v = Matrix.vecMulVec (c • u.ofLp) v.ofLp by
    ext i j; simp [outerProd_apply, Matrix.vecMulVec_apply, mul_assoc]]
  exact Matrix.rank_vecMulVec_le (c • u.ofLp) v.ofLp

private lemma posDef_of_inner_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}
    (hB : B.IsSymm) (hpos : ∀ v : EuclideanSpace ℝ ι, v ≠ 0 → 0 < ⟪v, B.toEuclideanLin v⟫_ℝ) :
    B.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hB) fun v hv ↦ ?_
  have h1 := hpos (WithLp.toLp 2 v) (fun h ↦ hv (congrArg WithLp.ofLp h))
  rw [inner_lin_eq_dot] at h1; simpa only [star_trivial] using h1

private lemma posSemidef_sum_outerProd_diff {ι : Type*} (g : ℕ → EuclideanSpace ℝ ι)
    {ρ : ℕ → ℝ} {k : ℕ} (hρ : ∀ i < k, 0 ≤ ρ i) :
    (∑ i ∈ Finset.range k, ρ i • outerProd (g (i + 1) - g i) (g (i + 1) - g i)).PosSemidef := by
  induction k with
  | zero => simp [Matrix.PosSemidef.zero]
  | succ m ih =>
    rw [Finset.sum_range_succ]; exact (ih fun i hi ↦ hρ i (Nat.lt_succ_of_le hi.le)).add
      ((posSemidef_outerProd_self (g (m + 1) - g m)).smul (hρ m (Nat.lt_succ_self m)))

end Helpers

/-! ### Stabilized Quasi-Newton Matrix Family (`(2.5)`) -/

section StabilizedQN

variable {ι : Type*}

/-- Stabilized quasi-Newton matrix family (`\label{eqn-Bklimmemory}`, `(2.5)`):
$B_k = V_k + \sum_{i=0}^{k-1} \rho_i (g_{i+1} - g_i)(g_{i+1} - g_i)^{\mathsf{T}}$. -/
noncomputable def stabilizedQNMatrix (V : Matrix ι ι ℝ)
    (g : ℕ → EuclideanSpace ℝ ι) (ρ : ℕ → ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  V + ∑ i ∈ Finset.range k, ρ i • outerProd (g (i + 1) - g i) (g (i + 1) - g i)

theorem stabilizedQNMatrix_def (V : Matrix ι ι ℝ) (g : ℕ → EuclideanSpace ℝ ι) (ρ : ℕ → ℝ)
    (k : ℕ) : stabilizedQNMatrix V g ρ k =
      V + ∑ i ∈ Finset.range k, ρ i • outerProd (g (i + 1) - g i) (g (i + 1) - g i) := rfl

@[simp, grind =] theorem stabilizedQNMatrix_zero (V : Matrix ι ι ℝ)
    (g : ℕ → EuclideanSpace ℝ ι) (ρ : ℕ → ℝ) :
    stabilizedQNMatrix V g ρ 0 = V := by simp [stabilizedQNMatrix_def]

/-- Inductive step identity for `stabilizedQNMatrix`. -/
theorem stabilizedQNMatrix_succ (V : Matrix ι ι ℝ) (g : ℕ → EuclideanSpace ℝ ι) (ρ : ℕ → ℝ)
    (k : ℕ) : stabilizedQNMatrix V g ρ (k + 1) =
      stabilizedQNMatrix V g ρ k + ρ k • outerProd (g (k + 1) - g k) (g (k + 1) - g k) := by
  rw [stabilizedQNMatrix_def, stabilizedQNMatrix_def, Finset.sum_range_succ]; abel

/-- Symmetry preservation for `stabilizedQNMatrix`. -/
theorem isSymm_stabilizedQNMatrix {V : Matrix ι ι ℝ} (hV : V.IsSymm)
    (g : ℕ → EuclideanSpace ℝ ι) (ρ : ℕ → ℝ) (k : ℕ) : (stabilizedQNMatrix V g ρ k).IsSymm := by
  rw [stabilizedQNMatrix_def]; refine Matrix.IsSymm.add hV (Matrix.IsSymm.ext fun i j ↦ ?_)
  simp only [Matrix.sum_apply, Matrix.smul_apply, outerProd_apply, smul_eq_mul, mul_comm]

/-- Positive semidefiniteness preservation for `stabilizedQNMatrix` with `0 ≤ ρ i`. -/
theorem posSemidef_stabilizedQNMatrix {V : Matrix ι ι ℝ} (hV : V.PosSemidef)
    (g : ℕ → EuclideanSpace ℝ ι) {ρ : ℕ → ℝ} {k : ℕ} (hρ : ∀ i < k, 0 ≤ ρ i) :
    (stabilizedQNMatrix V g ρ k).PosSemidef := hV.add (posSemidef_sum_outerProd_diff g hρ)

/-- Positive definiteness preservation for `stabilizedQNMatrix` when `V.PosDef`. -/
theorem posDef_stabilizedQNMatrix_of_posDef {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (g : ℕ → EuclideanSpace ℝ ι) {ρ : ℕ → ℝ} {k : ℕ} (hρ : ∀ i < k, 0 ≤ ρ i) :
    (stabilizedQNMatrix V g ρ k).PosDef := hV.add_posSemidef (posSemidef_sum_outerProd_diff g hρ)

variable [Fintype ι] [DecidableEq ι]

/-- $\rho$-invariance of `stabilizedQNMatrix` (`(2.5)`): for any Krylov-correct
direction `p_k` satisfying `V p_k = -g k`, `(stabilizedQNMatrix V g ρ k) p_k = -g k`. -/
theorem toEuclideanLin_stabilizedQNMatrix_of_isKrylovCorrectDir {V : Matrix ι ι ℝ}
    {g : ℕ → EuclideanSpace ℝ ι} (ρ : ℕ → ℝ) {k : ℕ} {p_k : EuclideanSpace ℝ ι}
    (hp : IsKrylovCorrectDir g k p_k) (hVp : V.toEuclideanLin p_k = -g k) :
    (stabilizedQNMatrix V g ρ k).toEuclideanLin p_k = -g k := by
  rw [stabilizedQNMatrix_def, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, hVp,
    Finset.sum_eq_zero fun i hi ↦ by
      have h0 : ⟪g (i + 1) - g i, p_k⟫_ℝ = 0 := by
        rw [inner_sub_left, hp.2 (i + 1) (Finset.mem_range.mp hi),
          hp.2 i (Finset.mem_range.mp hi).le, sub_self]
      simp [map_smul, toEuclideanLin_outerProd_apply, h0], add_zero]

/-- Under invertibility of `stabilizedQNMatrix V g ρ k`, solving
`-(stabilizedQNMatrix V g ρ k)⁻¹ (g k)` recovers `p_k` for arbitrary weights `ρ`. -/
theorem neg_inv_stabilizedQNMatrix_of_isKrylovCorrectDir {V : Matrix ι ι ℝ}
    {g : ℕ → EuclideanSpace ℝ ι} (ρ : ℕ → ℝ) {k : ℕ} {p_k : EuclideanSpace ℝ ι}
    (hp : IsKrylovCorrectDir g k p_k) (hVp : V.toEuclideanLin p_k = -g k)
    (hB : IsUnit (stabilizedQNMatrix V g ρ k)) :
    -(stabilizedQNMatrix V g ρ k)⁻¹.toEuclideanLin (g k) = p_k := by
  have h1 := congrArg (stabilizedQNMatrix V g ρ k)⁻¹.toEuclideanLin
    (toEuclideanLin_stabilizedQNMatrix_of_isKrylovCorrectDir ρ hp hVp)
  rw [(inv_lin_apply hB p_k).1, map_neg] at h1; exact h1.symm

end StabilizedQN

/-! ### Memoryless BFGS Quasi-Newton Matrix (`(2.6)`--`(2.8)`) -/

section MemorylessBFGS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Memoryless BFGS singular base matrix (`\label{eqn-Vkmemoryless}`, `(2.6)`). -/
noncomputable def memorylessBaseMatrix (p_prev : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  1 - (1 / ‖p_prev‖ ^ 2) • outerProd p_prev p_prev

theorem memorylessBaseMatrix_def (p_prev : EuclideanSpace ℝ ι) :
    memorylessBaseMatrix p_prev = 1 - (1 / ‖p_prev‖ ^ 2) • outerProd p_prev p_prev := rfl

@[simp, grind =] theorem memorylessBaseMatrix_apply (p_prev : EuclideanSpace ℝ ι) (i j : ι) :
    memorylessBaseMatrix p_prev i j =
      (1 : Matrix ι ι ℝ) i j - (1 / ‖p_prev‖ ^ 2) * (p_prev.ofLp i * p_prev.ofLp j) := rfl

/-- Memoryless BFGS quasi-Newton matrix (`\label{eqn-Bkmemoryless}`, `(2.7)`). -/
noncomputable def memorylessBFGSMatrix (p_prev g_prev g_curr : EuclideanSpace ℝ ι) (ρ : ℝ) :
    Matrix ι ι ℝ := memorylessBaseMatrix p_prev + ρ • outerProd (g_curr - g_prev) (g_curr - g_prev)

theorem memorylessBFGSMatrix_def (p_prev g_prev g_curr : EuclideanSpace ℝ ι) (ρ : ℝ) :
    memorylessBFGSMatrix p_prev g_prev g_curr ρ =
      memorylessBaseMatrix p_prev + ρ • outerProd (g_curr - g_prev) (g_curr - g_prev) := rfl

@[simp, grind =] theorem memorylessBFGSMatrix_apply (p_prev g_prev g_curr : EuclideanSpace ℝ ι)
    (ρ : ℝ) (i j : ι) : memorylessBFGSMatrix p_prev g_prev g_curr ρ i j =
      memorylessBaseMatrix p_prev i j +
        ρ * ((g_curr - g_prev).ofLp i * (g_curr - g_prev).ofLp j) := rfl

omit [DecidableEq ι] in
/-- Exact-linesearch secant scalar (`\label{eqn-secant}`, `(2.8)`). -/
noncomputable def secantRho (α_prev : ℝ) (g_prev p_prev : EuclideanSpace ℝ ι) : ℝ :=
  -1 / (α_prev * ⟪g_prev, p_prev⟫_ℝ)

omit [DecidableEq ι] in
theorem secantRho_def (α_prev : ℝ) (g_prev p_prev : EuclideanSpace ℝ ι) :
    secantRho α_prev g_prev p_prev = -1 / (α_prev * ⟪g_prev, p_prev⟫_ℝ) := rfl

omit [DecidableEq ι] in
/-- Positivity of `secantRho` when `0 < α_prev` and `⟪g_prev, p_prev⟫_ℝ < 0`. -/
theorem secantRho_pos {α_prev : ℝ} {g_prev p_prev : EuclideanSpace ℝ ι}
    (hα : 0 < α_prev) (hgp : ⟪g_prev, p_prev⟫_ℝ < 0) : 0 < secantRho α_prev g_prev p_prev := by
  rw [secantRho_def, neg_div, neg_pos, div_neg_iff]
  exact Or.inl ⟨one_pos, mul_neg_of_pos_of_neg hα hgp⟩

/-- Symmetry of `memorylessBaseMatrix`. -/
theorem isSymm_memorylessBaseMatrix (p_prev : EuclideanSpace ℝ ι) :
    (memorylessBaseMatrix p_prev).IsSymm := Matrix.IsSymm.ext fun i j ↦ by
  simp only [memorylessBaseMatrix_apply, Matrix.one_apply, eq_comm, mul_comm]

/-- Symmetry of `memorylessBFGSMatrix`. -/
theorem isSymm_memorylessBFGSMatrix (p_prev g_prev g_curr : EuclideanSpace ℝ ι) (ρ : ℝ) :
    (memorylessBFGSMatrix p_prev g_prev g_curr ρ).IsSymm := Matrix.IsSymm.ext fun i j ↦ by
  simp only [memorylessBFGSMatrix_apply, (isSymm_memorylessBaseMatrix p_prev).apply]; ring

/-- Symmetry of the perturbation `memorylessBFGSMatrix p_prev g_prev g_curr ρ - 1`. -/
theorem isSymm_memorylessBFGSMatrix_sub_one (p_prev g_prev g_curr : EuclideanSpace ℝ ι) (ρ : ℝ) :
    (memorylessBFGSMatrix p_prev g_prev g_curr ρ - 1).IsSymm :=
  (isSymm_memorylessBFGSMatrix p_prev g_prev g_curr ρ).sub Matrix.isSymm_one

private lemma memorylessBaseMatrix_lin_apply (p_prev u : EuclideanSpace ℝ ι) :
    (memorylessBaseMatrix p_prev).toEuclideanLin u =
      u - (⟪p_prev, u⟫_ℝ / ‖p_prev‖ ^ 2) • p_prev := by
  rw [memorylessBaseMatrix_def, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    toEuclideanLin_one_apply, toEuclideanLin_outerProd_apply, smul_smul, one_div, inv_mul_eq_div]

/-- Positive semidefiniteness of `memorylessBaseMatrix` (`(2.6)`). -/
theorem posSemidef_memorylessBaseMatrix (p_prev : EuclideanSpace ℝ ι) :
    (memorylessBaseMatrix p_prev).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_memorylessBaseMatrix p_prev), fun v ↦ ?_⟩
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  rw [show star v ⬝ᵥ (memorylessBaseMatrix p_prev *ᵥ v) =
      ⟪w, (memorylessBaseMatrix p_prev).toEuclideanLin w⟫_ℝ from by rw [inner_lin_eq_dot]; rfl]
  by_cases hp : p_prev = 0
  · simp [memorylessBaseMatrix_def, hp]
  · rw [show ⟪w, (memorylessBaseMatrix p_prev).toEuclideanLin w⟫_ℝ =
        ‖w‖ ^ 2 - ⟪p_prev, w⟫_ℝ ^ 2 / ‖p_prev‖ ^ 2 from by
      rw [memorylessBaseMatrix_lin_apply, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm w p_prev]; ring,
      sub_nonneg, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hp) 2)]
    linarith [show ⟪p_prev, w⟫_ℝ ^ 2 ≤ ‖p_prev‖ ^ 2 * ‖w‖ ^ 2 by
      rw [← sq_abs ⟪p_prev, w⟫_ℝ, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p_prev w) 2]

/-- Idempotence `V_k * V_k = V_k` of `memorylessBaseMatrix` when `p_prev ≠ 0`. -/
theorem memorylessBaseMatrix_mul_self {p_prev : EuclideanSpace ℝ ι} (hp : p_prev ≠ 0) :
    memorylessBaseMatrix p_prev * memorylessBaseMatrix p_prev = memorylessBaseMatrix p_prev := by
  apply Matrix.toEuclideanLin.injective; ext1 v
  rw [toEuclideanLin_mul_apply, memorylessBaseMatrix_lin_apply, memorylessBaseMatrix_lin_apply,
    inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)), sub_self, zero_div, zero_smul,
    sub_zero]

/-- Exact nullspace of `memorylessBaseMatrix` (`sqn.tex` lines 401--402). -/
theorem toEuclideanLin_memorylessBaseMatrix_eq_zero_iff {p_prev : EuclideanSpace ℝ ι}
    (hp : p_prev ≠ 0) (v : EuclideanSpace ℝ ι) :
    (memorylessBaseMatrix p_prev).toEuclideanLin v = 0 ↔ v ∈ ℝ ∙ p_prev := by
  rw [memorylessBaseMatrix_lin_apply, sub_eq_zero, Submodule.mem_span_singleton]
  exact ⟨fun hv ↦ ⟨⟪p_prev, v⟫_ℝ / ‖p_prev‖ ^ 2, hv.symm⟩, fun ⟨a, ha⟩ ↦ by
    rw [← ha, inner_smul_right, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp))]⟩

/-- Along CG directions (`⟪g_curr, p_prev⟫_ℝ = 0`, `p_prev ≠ 0`), `memorylessBaseMatrix p_prev`
maps `cgNextDir g_prev g_curr p_prev` to `-g_curr` (`sqn.tex` lines 397--398). -/
theorem toEuclideanLin_memorylessBaseMatrix_cgNextDir
    {p_prev g_prev g_curr : EuclideanSpace ℝ ι} (hp : p_prev ≠ 0)
    (horth : ⟪g_curr, p_prev⟫_ℝ = 0) :
    (memorylessBaseMatrix p_prev).toEuclideanLin (cgNextDir g_prev g_curr p_prev) = -g_curr := by
  rw [cgNextDir_def, map_add, map_neg, map_smul, show (memorylessBaseMatrix p_prev).toEuclideanLin
      g_curr = g_curr from by
      have hcomm : ⟪p_prev, g_curr⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth
      rw [memorylessBaseMatrix_lin_apply, hcomm, zero_div, zero_smul, sub_zero],
    (toEuclideanLin_memorylessBaseMatrix_eq_zero_iff hp p_prev).mpr
      (Submodule.mem_span_singleton_self p_prev), smul_zero, add_zero]

/-- Embedding of `memorylessBFGSMatrix` into `stabilizedQNMatrix`. -/
theorem memorylessBFGSMatrix_eq_stabilizedQNMatrix
    (p_prev : EuclideanSpace ℝ ι) (g : ℕ → EuclideanSpace ℝ ι) (ρ₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    memorylessBFGSMatrix p_prev (g (k - 1)) (g k) ρ₀ =
      stabilizedQNMatrix (memorylessBaseMatrix p_prev) g
        (fun i ↦ if i = k - 1 then ρ₀ else 0) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [memorylessBFGSMatrix_def, stabilizedQNMatrix_def, show m.succ - 1 = m from rfl]
  congr 1; rw [Finset.sum_eq_single m (fun i _ him ↦ by simp [him])
    (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h)]; simp

/-- Rank-at-most-two perturbation bound `(memorylessBFGSMatrix p_prev g_prev g_curr ρ - 1).rank ≤ 2`
(`sqn.tex` line 425). -/
theorem rank_memorylessBFGSMatrix_sub_one_le_two
    (p_prev g_prev g_curr : EuclideanSpace ℝ ι) (ρ : ℝ) :
    (memorylessBFGSMatrix p_prev g_prev g_curr ρ - 1).rank ≤ 2 := by
  rw [show memorylessBFGSMatrix p_prev g_prev g_curr ρ - 1 = (-(1 / ‖p_prev‖ ^ 2)) •
      outerProd p_prev p_prev + ρ • outerProd (g_curr - g_prev) (g_curr - g_prev) from by
    rw [memorylessBFGSMatrix_def, memorylessBaseMatrix_def]; simp only [sub_eq_add_neg, neg_smul]
    abel]
  exact (Matrix.rank_add_le _ _).trans
    (Nat.add_le_add (rank_smul_outerProd_le_one _ _ _) (rank_smul_outerProd_le_one _ _ _))

/-- Sharp positive-definiteness characterization of `memorylessBFGSMatrix` (`sqn.tex` lines
403--405): for `p_prev ≠ 0` and `0 < ρ`, `memorylessBFGSMatrix p_prev g_prev g_curr ρ` is
positive definite iff `⟪g_curr - g_prev, p_prev⟫_ℝ ≠ 0`. -/
theorem posDef_memorylessBFGSMatrix_iff {p_prev g_prev g_curr : EuclideanSpace ℝ ι}
    {ρ : ℝ} (hp : p_prev ≠ 0) (hρ : 0 < ρ) :
    (memorylessBFGSMatrix p_prev g_prev g_curr ρ).PosDef ↔ ⟪g_curr - g_prev, p_prev⟫_ℝ ≠ 0 := by
  have hsymm := isSymm_memorylessBFGSMatrix p_prev g_prev g_curr ρ
  have hV_psd := posSemidef_memorylessBaseMatrix p_prev
  constructor
  · intro hpd hzero
    have hBp0 : (memorylessBFGSMatrix p_prev g_prev g_curr ρ).toEuclideanLin p_prev = 0 := by
      rw [memorylessBFGSMatrix_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        (toEuclideanLin_memorylessBaseMatrix_eq_zero_iff hp p_prev).mpr
          (Submodule.mem_span_singleton_self p_prev),
        toEuclideanLin_outerProd_apply, hzero, zero_smul, smul_zero, add_zero]
    have hpos := inner_lin_pos hpd hp; rw [hBp0, inner_zero_right] at hpos; exact lt_irrefl 0 hpos
  · intro hne; refine posDef_of_inner_pos hsymm fun v hv ↦ ?_
    rw [show ⟪v, (memorylessBFGSMatrix p_prev g_prev g_curr ρ).toEuclideanLin v⟫_ℝ =
        ⟪v, (memorylessBaseMatrix p_prev).toEuclideanLin v⟫_ℝ + ρ * ⟪g_curr - g_prev, v⟫_ℝ ^ 2 by
      rw [memorylessBFGSMatrix_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        inner_add_right, inner_smul_right, toEuclideanLin_outerProd_apply, inner_smul_right,
        real_inner_comm v (g_curr - g_prev), sq]]
    by_cases hv_span : v ∈ ℝ ∙ p_prev
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv_span
      have ha : a ≠ 0 := by rintro rfl; exact hv (zero_smul ℝ p_prev)
      have hV_nonneg :
          0 ≤ ⟪a • p_prev, (memorylessBaseMatrix p_prev).toEuclideanLin (a • p_prev)⟫_ℝ := by
        rw [inner_lin_eq_dot]; simpa only [star_trivial] using hV_psd.dotProduct_mulVec_nonneg _
      exact add_pos_of_nonneg_of_pos hV_nonneg (mul_pos hρ (sq_pos_of_ne_zero (by
        rw [inner_smul_right]; exact mul_ne_zero ha hne)))
    · have hV_ne0 : (memorylessBaseMatrix p_prev).toEuclideanLin v ≠ 0 :=
        fun h0 ↦ hv_span ((toEuclideanLin_memorylessBaseMatrix_eq_zero_iff hp v).mp h0)
      have hV_pos : 0 < ⟪v, (memorylessBaseMatrix p_prev).toEuclideanLin v⟫_ℝ := by
        calc 0 < ‖(memorylessBaseMatrix p_prev).toEuclideanLin v‖ ^ 2 :=
              sq_pos_of_pos (norm_pos_iff.mpr hV_ne0)
          _ = ⟪(memorylessBaseMatrix p_prev).toEuclideanLin v,
                (memorylessBaseMatrix p_prev).toEuclideanLin v⟫_ℝ :=
              (real_inner_self_eq_norm_sq _).symm
          _ = ⟪v, (memorylessBaseMatrix p_prev).toEuclideanLin
                ((memorylessBaseMatrix p_prev).toEuclideanLin v)⟫_ℝ :=
              inner_lin_left (isSymm_memorylessBaseMatrix p_prev) _ _
          _ = ⟪v, (memorylessBaseMatrix p_prev).toEuclideanLin v⟫_ℝ := by
              rw [← toEuclideanLin_mul_apply, memorylessBaseMatrix_mul_self hp]
      exact add_pos_of_pos_of_nonneg hV_pos (mul_nonneg hρ.le (sq_nonneg _))

/-- Nonsingularity (`IsUnit`) of `memorylessBFGSMatrix` (`sqn.tex` line 405). -/
theorem isUnit_memorylessBFGSMatrix {p_prev g_prev g_curr : EuclideanSpace ℝ ι} {ρ : ℝ}
    (hp : p_prev ≠ 0) (hρ : 0 < ρ) (hne : ⟪g_curr - g_prev, p_prev⟫_ℝ ≠ 0) :
    IsUnit (memorylessBFGSMatrix p_prev g_prev g_curr ρ) :=
  ((posDef_memorylessBFGSMatrix_iff hp hρ).mpr hne).isUnit

/-- Non-vanishing of `V_k (g_k - g_{k-1})` along exact-arithmetic non-terminal steps
(`sqn.tex` lines 729--730). -/
theorem toEuclideanLin_memorylessBaseMatrix_sub_ne_zero
    {p_prev g_prev g_curr : EuclideanSpace ℝ ι} (hp : p_prev ≠ 0) (hg : g_curr ≠ 0)
    (horth_p : ⟪g_curr, p_prev⟫_ℝ = 0) (horth_g : ⟪g_curr, g_prev⟫_ℝ = 0) :
    (memorylessBaseMatrix p_prev).toEuclideanLin (g_curr - g_prev) ≠ 0 := by
  intro hzero; obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    ((toEuclideanLin_memorylessBaseMatrix_eq_zero_iff hp (g_curr - g_prev)).mp hzero)
  have hg_inner := congrArg (⟪g_curr, ·⟫_ℝ) ha.symm
  rw [inner_sub_right, real_inner_self_eq_norm_sq, horth_g, sub_zero, inner_smul_right, horth_p,
    mul_zero] at hg_inner
  exact hg (norm_eq_zero.mp (sq_eq_zero_iff.mp hg_inner))

/-- Exact-linesearch secant condition for `memorylessBFGSMatrix` (`\label{eqn-secant}`,
`(2.8)`). -/
theorem smul_toEuclideanLin_memorylessBFGSMatrix_secantRho
    {p_prev g_prev g_curr : EuclideanSpace ℝ ι} {α_prev : ℝ} (hp : p_prev ≠ 0)
    (hα : α_prev ≠ 0) (hgp : ⟪g_prev, p_prev⟫_ℝ ≠ 0) (horth : ⟪g_curr, p_prev⟫_ℝ = 0) :
    α_prev • (memorylessBFGSMatrix p_prev g_prev g_curr
        (secantRho α_prev g_prev p_prev)).toEuclideanLin p_prev = g_curr - g_prev := by
  have hVp := (toEuclideanLin_memorylessBaseMatrix_eq_zero_iff hp p_prev).mpr
    (Submodule.mem_span_singleton_self p_prev)
  have hdiff : ⟪g_curr - g_prev, p_prev⟫_ℝ = -⟪g_prev, p_prev⟫_ℝ := by
    rw [inner_sub_left, horth, zero_sub]
  rw [memorylessBFGSMatrix_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    hVp, zero_add, toEuclideanLin_outerProd_apply, hdiff, secantRho_def, smul_smul, smul_smul,
    show α_prev * (-1 / (α_prev * ⟪g_prev, p_prev⟫_ℝ)) * -⟪g_prev, p_prev⟫_ℝ = 1 by
      field_simp [hα, hgp], one_smul]

/-- Concrete memoryless-BFGS quasi-Newton trajectory `(x_k, B_k, p_k)` initialized at
`(x₀, 1, -g₀)`. -/
noncomputable def mlBfgsState (H : Matrix ι ι ℝ) (c x₀ : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι × Matrix ι ι ℝ × EuclideanSpace ℝ ι
  | 0 => (x₀, 1, -quadraticGrad H c x₀)
  | k + 1 =>
    let st := mlBfgsState H c x₀ k; let g_k := quadraticGrad H c st.1
    let α_k := quadraticExactStep H g_k st.2.2; let x_next := st.1 + α_k • st.2.2
    let g_next := quadraticGrad H c x_next
    let B_next := memorylessBFGSMatrix st.2.2 g_k g_next (secantRho α_k g_k st.2.2)
    (x_next, B_next, -B_next⁻¹.toEuclideanLin g_next)

@[simp, grind =] theorem mlBfgsState_zero (H : Matrix ι ι ℝ) (c x₀ : EuclideanSpace ℝ ι) :
    mlBfgsState H c x₀ 0 = (x₀, 1, -quadraticGrad H c x₀) := rfl

@[simp, grind =] theorem mlBfgsState_fst_succ (H : Matrix ι ι ℝ) (c x₀ : EuclideanSpace ℝ ι)
    (k : ℕ) : (mlBfgsState H c x₀ (k + 1)).1 = (mlBfgsState H c x₀ k).1 +
      quadraticExactStep H (quadraticGrad H c (mlBfgsState H c x₀ k).1)
        (mlBfgsState H c x₀ k).2.2 • (mlBfgsState H c x₀ k).2.2 := rfl

@[simp, grind =] theorem mlBfgsState_mat_succ (H : Matrix ι ι ℝ) (c x₀ : EuclideanSpace ℝ ι)
    (k : ℕ) : (mlBfgsState H c x₀ (k + 1)).2.1 = memorylessBFGSMatrix (mlBfgsState H c x₀ k).2.2
      (quadraticGrad H c (mlBfgsState H c x₀ k).1)
      (quadraticGrad H c (mlBfgsState H c x₀ (k + 1)).1)
      (secantRho (quadraticExactStep H (quadraticGrad H c (mlBfgsState H c x₀ k).1)
        (mlBfgsState H c x₀ k).2.2)
        (quadraticGrad H c (mlBfgsState H c x₀ k).1) (mlBfgsState H c x₀ k).2.2) := rfl

@[simp, grind =] theorem mlBfgsState_dir_succ (H : Matrix ι ι ℝ) (c x₀ : EuclideanSpace ℝ ι)
    (k : ℕ) : (mlBfgsState H c x₀ (k + 1)).2.2 =
      -((mlBfgsState H c x₀ (k + 1)).2.1)⁻¹.toEuclideanLin
        (quadraticGrad H c (mlBfgsState H c x₀ (k + 1)).1) := rfl

private lemma mlBfgsState_core {H : Matrix ι ι ℝ} (hH : H.PosDef) (c x₀ : EuclideanSpace ℝ ι)
    {k : ℕ} (hg : ∀ m < k, quadraticGrad H c (mlBfgsState H c x₀ m).1 ≠ 0) :
    (mlBfgsState H c x₀ k).2.1.PosDef ∧
      (∀ j ≤ k, (mlBfgsState H c x₀ j).1 = (cgState H c x₀ j).1 ∧
        (mlBfgsState H c x₀ j).2.2 = (cgState H c x₀ j).2) ∧
      (∀ m < k, quadraticGrad H c (cgState H c x₀ m).1 ≠ 0) := by
  have hres := (qn_traj_succ_step H c x₀
    (fun _ g_k g_next p_k α_k ↦ memorylessBFGSMatrix p_k g_k g_next (secantRho α_k g_k p_k))
    (mlBfgsState H c x₀) rfl (fun _ ↦ rfl) (fun _ _ ↦ True) trivial (fun _ m hg_le _ _ _ ↦ by
      let g_cg := fun i ↦ quadraticGrad H c (cgState H c x₀ i).1
      let p_cg := fun i ↦ (cgState H c x₀ i).2
      obtain ⟨hpm_ne, hαm_pos, -, hgm_pm_neg, hgm1_pm⟩ := cgState_step_props hH c x₀ hg_le
      refine ⟨(posDef_memorylessBFGSMatrix_iff hpm_ne (secantRho_pos hαm_pos hgm_pm_neg)).mpr (by
        rw [inner_sub_left, hgm1_pm, zero_sub, neg_ne_zero]; exact hgm_pm_neg.ne), trivial,
        fun hgm1 ↦ ?_⟩
      have hVp : (memorylessBaseMatrix (p_cg m)).toEuclideanLin (p_cg (m + 1)) = -g_cg (m + 1) := by
        dsimp only [p_cg]; rw [cgState_snd_succ]
        exact toEuclideanLin_memorylessBaseMatrix_cgNextDir hpm_ne hgm1_pm
      let ρ_seq : ℕ → ℝ := fun i ↦ if i = m then
        secantRho (quadraticExactStep H (g_cg m) (p_cg m)) (g_cg m) (p_cg m) else 0
      change (memorylessBFGSMatrix (p_cg m) (g_cg m) (g_cg (m + 1))
        (secantRho (quadraticExactStep H (g_cg m) (p_cg m)) (g_cg m) (p_cg m))).toEuclideanLin
          (p_cg (m + 1)) = -g_cg (m + 1)
      rw [show memorylessBFGSMatrix (p_cg m) (g_cg m) (g_cg (m + 1))
          (secantRho (quadraticExactStep H (g_cg m) (p_cg m)) (g_cg m) (p_cg m)) =
          stabilizedQNMatrix (memorylessBaseMatrix (p_cg m)) g_cg ρ_seq (m + 1) from by
        simpa only [Nat.succ_sub_one, Nat.succ_eq_add_one] using
          memorylessBFGSMatrix_eq_stabilizedQNMatrix (p_cg m) g_cg
            (secantRho (quadraticExactStep H (g_cg m) (p_cg m)) (g_cg m) (p_cg m)) (Nat.succ_pos m)]
      exact toEuclideanLin_stabilizedQNMatrix_of_isKrylovCorrectDir ρ_seq
        (isKrylovCorrectDir_cgState hH c x₀ fun j hj ↦
          (Nat.of_le_succ hj).elim (hg_le j) (fun h ↦ h ▸ hgm1)) hVp)).2 k hg
  exact ⟨hres.1, hres.2.2⟩

/-- Prior to termination (`∀ m < k, g m ≠ 0`), `(mlBfgsState H c x₀ k).2.1` is positive definite. -/
theorem mlBfgsState_posDef {H : Matrix ι ι ℝ} (hH : H.PosDef) (c x₀ : EuclideanSpace ℝ ι) {k : ℕ}
    (hg : ∀ m < k, quadraticGrad H c (mlBfgsState H c x₀ m).1 ≠ 0) :
    (mlBfgsState H c x₀ k).2.1.PosDef := (mlBfgsState_core hH c x₀ hg).1

/-- Exact-arithmetic equivalence of iterates and search directions between `mlBfgsState` and
`cgState` prior to termination (`sqn.tex` lines 397--398). -/
theorem mlBfgsState_eq_cgState {H : Matrix ι ι ℝ} (hH : H.PosDef) (c x₀ : EuclideanSpace ℝ ι)
    {k : ℕ} (hg : ∀ m < k, quadraticGrad H c (mlBfgsState H c x₀ m).1 ≠ 0) {j : ℕ} (hj : j ≤ k) :
    (mlBfgsState H c x₀ j).1 = (cgState H c x₀ j).1 ∧
      (mlBfgsState H c x₀ j).2.2 = (cgState H c x₀ j).2 :=
  (mlBfgsState_core hH c x₀ hg).2.1 j hj

end MemorylessBFGS

/-! ### Symmetric CG Quasi-Newton Matrix (`(2.9)`) -/

section SymmetricCG

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Left factor $F_k = I - \frac{1}{\langle g_{k-1}, p_{k-1} \rangle} g_k p_{k-1}^{\mathsf{T}}$
of the symmetric CG quasi-Newton matrix (`\label{eqn-BksymCG}`, `(2.9)`). -/
noncomputable def symCGFactor (g_prev g_curr p_prev : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  1 - (1 / ⟪g_prev, p_prev⟫_ℝ) • outerProd g_curr p_prev

theorem symCGFactor_def (g_prev g_curr p_prev : EuclideanSpace ℝ ι) :
    symCGFactor g_prev g_curr p_prev =
      1 - (1 / ⟪g_prev, p_prev⟫_ℝ) • outerProd g_curr p_prev := rfl

@[simp, grind =] theorem symCGFactor_apply (g_prev g_curr p_prev : EuclideanSpace ℝ ι) (i j : ι) :
    symCGFactor g_prev g_curr p_prev i j =
      (1 : Matrix ι ι ℝ) i j - (1 / ⟪g_prev, p_prev⟫_ℝ) * (g_curr.ofLp i * p_prev.ofLp j) := rfl

/-- Symmetric CG quasi-Newton matrix (`\label{eqn-BksymCG}`, `(2.9)`). -/
noncomputable def symCGMatrix (g_prev g_curr p_prev : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  symCGFactor g_prev g_curr p_prev * (symCGFactor g_prev g_curr p_prev)ᵀ

theorem symCGMatrix_def (g_prev g_curr p_prev : EuclideanSpace ℝ ι) :
    symCGMatrix g_prev g_curr p_prev =
      symCGFactor g_prev g_curr p_prev * (symCGFactor g_prev g_curr p_prev)ᵀ := rfl

/-- Symmetry of `symCGMatrix`. -/
theorem isSymm_symCGMatrix (g_prev g_curr p_prev : EuclideanSpace ℝ ι) :
    (symCGMatrix g_prev g_curr p_prev).IsSymm := by
  rw [Matrix.IsSymm, symCGMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Unconditional positive semidefiniteness of `symCGMatrix` (`(2.9)`). -/
theorem posSemidef_symCGMatrix (g_prev g_curr p_prev : EuclideanSpace ℝ ι) :
    (symCGMatrix g_prev g_curr p_prev).PosSemidef := by
  rw [symCGMatrix_def]; simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial]
    using (Matrix.PosSemidef.one (n := ι) (R := ℝ)).mul_mul_conjTranspose_same
      (symCGFactor g_prev g_curr p_prev)

/-- Embedding of `symCGMatrix` into `stabilizedQNMatrix` with `ρ = 0`. -/
theorem symCGMatrix_eq_stabilizedQNMatrix (g_prev g_curr p_prev : EuclideanSpace ℝ ι)
    (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ) : symCGMatrix g_prev g_curr p_prev =
      stabilizedQNMatrix (symCGMatrix g_prev g_curr p_prev) g (fun _ ↦ 0) k := by
  rw [stabilizedQNMatrix_def]; simp

private lemma symCGMatrix_sub_one_eq (g_prev g_curr p_prev : EuclideanSpace ℝ ι) :
    symCGMatrix g_prev g_curr p_prev - 1 =
      (-(1 / ⟪g_prev, p_prev⟫_ℝ)) •
          outerProd g_curr (p_prev - (‖p_prev‖ ^ 2 / ⟪g_prev, p_prev⟫_ℝ) • g_curr) +
        (-(1 / ⟪g_prev, p_prev⟫_ℝ)) • outerProd p_prev g_curr := by
  set α : ℝ := 1 / ⟪g_prev, p_prev⟫_ℝ
  have hF_tr : (symCGFactor g_prev g_curr p_prev)ᵀ = 1 - α • outerProd p_prev g_curr := by
    rw [symCGFactor_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      transpose_outerProd]
  rw [symCGMatrix_def, hF_tr, symCGFactor_def]
  simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
    outerProd_mul_outerProd, real_inner_self_eq_norm_sq]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, outerProd_apply,
    WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, α, div_eq_mul_inv]
  ring

/-- Symmetry and rank-at-most-two bound for `symCGMatrix g_prev g_curr p_prev - 1`
(`sqn.tex` lines 424--425). -/
theorem rank_symCGMatrix_sub_one_le_two (g_prev g_curr p_prev : EuclideanSpace ℝ ι) :
    (symCGMatrix g_prev g_curr p_prev - 1).IsSymm ∧
      (symCGMatrix g_prev g_curr p_prev - 1).rank ≤ 2 := by
  refine ⟨(isSymm_symCGMatrix g_prev g_curr p_prev).sub Matrix.isSymm_one, ?_⟩
  rw [symCGMatrix_sub_one_eq]; exact (Matrix.rank_add_le _ _).trans
    (Nat.add_le_add (rank_smul_outerProd_le_one _ _ _) (rank_smul_outerProd_le_one _ _ _))

/-- Strict positive definiteness of `symCGMatrix` when `⟪g_prev, p_prev⟫_ℝ ≠ 0`
and `⟪g_curr, p_prev⟫_ℝ = 0` (`(2.9)`). -/
theorem posDef_symCGMatrix {g_prev g_curr p_prev : EuclideanSpace ℝ ι}
    (_hgp : ⟪g_prev, p_prev⟫_ℝ ≠ 0) (horth : ⟪g_curr, p_prev⟫_ℝ = 0) :
    (symCGMatrix g_prev g_curr p_prev).PosDef := by
  have hF_unit : IsUnit (symCGFactor g_prev g_curr p_prev) := by
    let invF : Matrix ι ι ℝ := 1 + (1 / ⟪g_prev, p_prev⟫_ℝ) • outerProd g_curr p_prev
    have hmul_out : outerProd g_curr p_prev * outerProd g_curr p_prev = 0 := by
      rw [outerProd_mul_outerProd, real_inner_comm, horth, zero_smul]
    refine ⟨⟨symCGFactor g_prev g_curr p_prev, invF, ?_, ?_⟩, rfl⟩
    · rw [symCGFactor_def]; simp only [invF, sub_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
        smul_mul_assoc, mul_smul_comm, hmul_out, smul_zero, sub_zero, sub_add_cancel]
    · rw [symCGFactor_def]; simp only [invF, add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
        smul_mul_assoc, mul_smul_comm, hmul_out, smul_zero, add_zero, add_sub_cancel_right]
  rw [symCGMatrix_def]
  simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.one (n := ι) (R := ℝ)).mul_mul_conjTranspose_same
      (Matrix.vecMul_injective_of_isUnit hF_unit)

/-- Exact CG search-direction equation (`sqn.tex` lines 415--416):
`(symCGMatrix g_prev g_curr p_prev).toEuclideanLin (cgNextDir g_prev g_curr p_prev) = -g_curr`. -/
theorem toEuclideanLin_symCGMatrix_cgNextDir {g_prev g_curr p_prev : EuclideanSpace ℝ ι}
    (hg : g_prev ≠ 0) (hgp : ⟪g_prev, p_prev⟫_ℝ = -‖g_prev‖ ^ 2)
    (horth : ⟪g_curr, p_prev⟫_ℝ = 0) :
    (symCGMatrix g_prev g_curr p_prev).toEuclideanLin (cgNextDir g_prev g_curr p_prev) =
      -g_curr := by
  have hg_ne := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have hFt_apply : (symCGFactor g_prev g_curr p_prev)ᵀ.toEuclideanLin
      (cgNextDir g_prev g_curr p_prev) = -g_curr := by
    rw [symCGFactor_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      transpose_outerProd, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      toEuclideanLin_one_apply, toEuclideanLin_outerProd_apply, cgNextDir_def, inner_add_right,
      inner_neg_right, real_inner_self_eq_norm_sq, inner_smul_right, horth, mul_zero, add_zero,
      hgp, smul_smul, show 1 / -‖g_prev‖ ^ 2 * -‖g_curr‖ ^ 2 = ‖g_curr‖ ^ 2 / ‖g_prev‖ ^ 2 by
        field_simp [hg_ne]]; abel
  have hF_apply : (symCGFactor g_prev g_curr p_prev).toEuclideanLin (-g_curr) = -g_curr := by
    have hpg : ⟪p_prev, g_curr⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth
    rw [symCGFactor_def, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      toEuclideanLin_one_apply, toEuclideanLin_outerProd_apply, inner_neg_right, hpg,
      neg_zero, zero_smul, smul_zero, sub_zero]
  rw [symCGMatrix_def, toEuclideanLin_mul_apply, hFt_apply, hF_apply]

/-- Concrete symmetric-CG quasi-Newton trajectory `(x_k, B_k, p_k)` initialized at
`(x₀, 1, -g₀)`. -/
noncomputable def symCGState (H : Matrix ι ι ℝ) (c x₀ : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι × Matrix ι ι ℝ × EuclideanSpace ℝ ι
  | 0 => (x₀, 1, -quadraticGrad H c x₀)
  | k + 1 =>
    let st := symCGState H c x₀ k; let g_k := quadraticGrad H c st.1
    let α_k := quadraticExactStep H g_k st.2.2; let x_next := st.1 + α_k • st.2.2
    let g_next := quadraticGrad H c x_next; let B_next := symCGMatrix g_k g_next st.2.2
    (x_next, B_next, -B_next⁻¹.toEuclideanLin g_next)

@[simp, grind =] theorem symCGState_zero (H : Matrix ι ι ℝ) (c x₀ : EuclideanSpace ℝ ι) :
    symCGState H c x₀ 0 = (x₀, 1, -quadraticGrad H c x₀) := rfl

@[simp, grind =] theorem symCGState_fst_succ (H : Matrix ι ι ℝ) (c x₀ : EuclideanSpace ℝ ι)
    (k : ℕ) : (symCGState H c x₀ (k + 1)).1 = (symCGState H c x₀ k).1 +
      quadraticExactStep H (quadraticGrad H c (symCGState H c x₀ k).1)
        (symCGState H c x₀ k).2.2 • (symCGState H c x₀ k).2.2 := rfl

@[simp, grind =] theorem symCGState_mat_succ (H : Matrix ι ι ℝ) (c x₀ : EuclideanSpace ℝ ι)
    (k : ℕ) : (symCGState H c x₀ (k + 1)).2.1 =
      symCGMatrix (quadraticGrad H c (symCGState H c x₀ k).1)
        (quadraticGrad H c (symCGState H c x₀ (k + 1)).1) (symCGState H c x₀ k).2.2 := rfl

@[simp, grind =] theorem symCGState_dir_succ (H : Matrix ι ι ℝ) (c x₀ : EuclideanSpace ℝ ι)
    (k : ℕ) : (symCGState H c x₀ (k + 1)).2.2 =
      -((symCGState H c x₀ (k + 1)).2.1)⁻¹.toEuclideanLin
        (quadraticGrad H c (symCGState H c x₀ (k + 1)).1) := rfl

private lemma symCGState_core {H : Matrix ι ι ℝ} (hH : H.PosDef) (c x₀ : EuclideanSpace ℝ ι)
    {k : ℕ} (hg : ∀ m < k, quadraticGrad H c (symCGState H c x₀ m).1 ≠ 0) :
    (symCGState H c x₀ k).2.1.PosDef ∧
      (∀ j ≤ k, (symCGState H c x₀ j).1 = (cgState H c x₀ j).1 ∧
        (symCGState H c x₀ j).2.2 = (cgState H c x₀ j).2) ∧
      (∀ m < k, quadraticGrad H c (cgState H c x₀ m).1 ≠ 0) := by
  have hres := (qn_traj_succ_step H c x₀ (fun _ g_k g_next p_k _ ↦ symCGMatrix g_k g_next p_k)
    (symCGState H c x₀) rfl (fun _ ↦ rfl) (fun _ _ ↦ True) trivial (fun _ m hg_le _ _ _ ↦ by
      let g_cg := fun i ↦ quadraticGrad H c (cgState H c x₀ i).1
      let p_cg := fun i ↦ (cgState H c x₀ i).2
      obtain ⟨-, -, hgm_pm_eq, -, hgm1_pm⟩ := cgState_step_props hH c x₀ hg_le
      refine ⟨posDef_symCGMatrix (by rw [hgm_pm_eq]; exact neg_ne_zero.mpr (pow_ne_zero 2
        (norm_ne_zero_iff.mpr (hg_le m le_rfl)))) hgm1_pm, trivial, fun _ ↦ ?_⟩
      change (symCGMatrix (g_cg m) (g_cg (m + 1)) (p_cg m)).toEuclideanLin (p_cg (m + 1)) =
        -g_cg (m + 1)
      dsimp only [p_cg]; rw [cgState_snd_succ]
      exact toEuclideanLin_symCGMatrix_cgNextDir (hg_le m le_rfl) hgm_pm_eq hgm1_pm)).2 k hg
  exact ⟨hres.1, hres.2.2⟩

/-- Prior to termination (`∀ m < k, g m ≠ 0`), `(symCGState H c x₀ k).2.1` is positive definite. -/
theorem symCGState_posDef {H : Matrix ι ι ℝ} (hH : H.PosDef) (c x₀ : EuclideanSpace ℝ ι) {k : ℕ}
    (hg : ∀ m < k, quadraticGrad H c (symCGState H c x₀ m).1 ≠ 0) :
    (symCGState H c x₀ k).2.1.PosDef := (symCGState_core hH c x₀ hg).1

/-- Exact-arithmetic equivalence of iterates and search directions between `symCGState` and
`cgState` prior to termination (`sqn.tex` lines 415--418). -/
theorem symCGState_eq_cgState {H : Matrix ι ι ℝ} (hH : H.PosDef) (c x₀ : EuclideanSpace ℝ ι)
    {k : ℕ} (hg : ∀ m < k, quadraticGrad H c (symCGState H c x₀ m).1 ≠ 0) {j : ℕ} (hj : j ≤ k) :
    (symCGState H c x₀ j).1 = (cgState H c x₀ j).1 ∧
      (symCGState H c x₀ j).2.2 = (cgState H c x₀ j).2 :=
  (symCGState_core hH c x₀ hg).2.1 j hj

end SymmetricCG

/-! ### Concrete `Fin 2` Non-Vacuity Witness and Singularity Counterexample -/

section FinTwoWitness

private lemma finTwo_rank_two_of_det_ne {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : A.det ≠ 0) :
    A.rank = 2 :=
  le_antisymm (Matrix.rank_le_width _) ((Matrix.rank_of_det_ne_zero hdet).symm ▸ by simp)

/-- Concrete two-dimensional non-vacuity witness on `H = Matrix.diagonal ![4, 1]` with
`c = ![5, 5]` and `x₀ = 0`: `cgState`, `bfgsState`, `mlBfgsState`, and `symCGState` produce
identical non-trivial 2-step iterates and directions, `(bfgsState H c x₀ 2).2.1 = H`, and
`(B₁ - 1).rank = 2` for both `mlBfgsState` and `symCGState`. -/
theorem exists_fin_two_quasiNewton_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 5]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    H.PosDef ∧ H ≠ 1 ∧ quadraticGrad H c (cgState H c x₀ 0).1 ≠ 0 ∧
      quadraticGrad H c (cgState H c x₀ 1).1 ≠ 0 ∧
      quadraticGrad H c (cgState H c x₀ 2).1 = 0 ∧
      (∀ j ≤ 2, (bfgsState H c x₀ j).1 = (cgState H c x₀ j).1 ∧
        (bfgsState H c x₀ j).2.2 = (cgState H c x₀ j).2 ∧
        (mlBfgsState H c x₀ j).1 = (cgState H c x₀ j).1 ∧
        (mlBfgsState H c x₀ j).2.2 = (cgState H c x₀ j).2 ∧
        (symCGState H c x₀ j).1 = (cgState H c x₀ j).1 ∧
        (symCGState H c x₀ j).2.2 = (cgState H c x₀ j).2) ∧
      (bfgsState H c x₀ 2).2.1 = H ∧ ((mlBfgsState H c x₀ 1).2.1 - 1).rank = 2 ∧
      ((symCGState H c x₀ 1).2.1 - 1).rank = 2 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 5]; let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  have hH : H.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hH_ne : H ≠ 1 := fun h ↦ by have h00 := congr_fun (congr_fun h 0) 0; norm_num [H] at h00
  let g := fun k ↦ quadraticGrad H c (cgState H c x₀ k).1; let p := fun k ↦ (cgState H c x₀ k).2
  have hg0_eq : g 0 = WithLp.toLp 2 ![5, 5] := by
    apply WithLp.ofLp_injective 2; ext r; fin_cases r <;> simp [g, x₀, c]
  have hp0_eq : p 0 = WithLp.toLp 2 ![-5, -5] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [p, x₀, c]
  have hg0 : g 0 ≠ 0 := fun h0 ↦ by
    have := congr_fun (congr_arg WithLp.ofLp h0) 0; rw [hg0_eq] at this; norm_num at this
  have hgp0 : ⟪g 0, p 0⟫_ℝ = -50 := by
    rw [inner_euclid_eq_dot, hg0_eq, hp0_eq]; simp [dotProduct, Fin.sum_univ_two]; norm_num
  have hp0_norm : ‖p 0‖ ^ 2 = 50 := by
    rw [← real_inner_self_eq_norm_sq, inner_euclid_eq_dot, hp0_eq]
    simp [dotProduct, Fin.sum_univ_two]; norm_num
  have hα0 : quadraticExactStep H (g 0) (p 0) = 2 / 5 := by
    have hpHp : ⟪p 0, H.toEuclideanLin (p 0)⟫_ℝ = 125 := by
      rw [inner_lin_eq_dot]; simp [hp0_eq, H, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    rw [quadraticExactStep_def, hgp0, hpHp]; norm_num
  have hx1_eq : (cgState H c x₀ 1).1 = WithLp.toLp 2 ![-2, -2] := by
    apply WithLp.ofLp_injective 2; ext i
    change ((cgState H c x₀ 0).1 + quadraticExactStep H (g 0) (p 0) • p 0).ofLp i = _
    rw [hα0, hp0_eq]; fin_cases i <;> simp [x₀]
  have hg1_eq : g 1 = WithLp.toLp 2 ![-3, 3] := by
    apply WithLp.ofLp_injective 2; ext i
    change (quadraticGrad H c (cgState H c x₀ 1).1).ofLp i = _; rw [ofLp_quadraticGrad, hx1_eq]
    fin_cases i <;> simp [H, c, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hg1 : g 1 ≠ 0 := fun h1 ↦ by
    have hc1 := congr_fun (congr_arg WithLp.ofLp h1) 0; rw [hg1_eq] at hc1; norm_num at hc1
  have hg_lt2 : ∀ m < 2, g m ≠ 0 := fun m hm ↦ by interval_cases m <;> [exact hg0; exact hg1]
  have hg2 : g 2 = 0 := (quadraticGrad_eq_zero_iff hH).mpr <| by
    rw [cgState_fst_eq_cgIterate hH c x₀ (fun m hm ↦ hg_lt2 m (Nat.lt_succ_of_le hm)) (by omega),
      Matrix.cgIterate_eq_of_card_le hH (-c) x₀ (by simp), map_neg H⁻¹.toEuclideanLin c]
  have hg_bfgs : ∀ m < 2, quadraticGrad H c (bfgsState H c x₀ m).1 ≠ 0 := fun m hm ↦ by
    interval_cases m; · exact hg0
    · rw [bfgsState_fst_eq_cgState hH c x₀ (fun r hr ↦ by
        rw [Nat.lt_one_iff.mp hr]; exact hg0) (j := 1) le_rfl]; exact hg1
  have hg_ml : ∀ m < 2, quadraticGrad H c (mlBfgsState H c x₀ m).1 ≠ 0 := fun m hm ↦ by
    interval_cases m; · exact hg0
    · rw [(mlBfgsState_eq_cgState hH c x₀ (fun r hr ↦ by
        rw [Nat.lt_one_iff.mp hr]; exact hg0) (j := 1) le_rfl).1]; exact hg1
  have hg_sym : ∀ m < 2, quadraticGrad H c (symCGState H c x₀ m).1 ≠ 0 := fun m hm ↦ by
    interval_cases m; · exact hg0
    · rw [(symCGState_eq_cgState hH c x₀ (fun r hr ↦ by
        rw [Nat.lt_one_iff.mp hr]; exact hg0) (j := 1) le_rfl).1]; exact hg1
  have hB_eq_H : (bfgsState H c x₀ 2).2.1 = H := by
    simpa only [Fintype.card_fin] using bfgsState_card_hessian_eq hH c x₀
      (fun m hm ↦ hg_bfgs m (by simpa using hm))
  have hml_B1 : (mlBfgsState H c x₀ 1).2.1 =
      memorylessBFGSMatrix (p 0) (g 0) (g 1) (secantRho (2 / 5) (g 0) (p 0)) := by
    rw [mlBfgsState_mat_succ, mlBfgsState_zero, (mlBfgsState_eq_cgState hH c x₀ hg_ml (j := 1)
      (by decide)).1, show p 0 = (cgState H c x₀ 0).2 from rfl]
    change memorylessBFGSMatrix (p 0) (g 0) (g 1)
      (secantRho (quadraticExactStep H (g 0) (p 0)) (g 0) (p 0)) = _; rw [hα0]
  have hsym_B1 : (symCGState H c x₀ 1).2.1 = symCGMatrix (g 0) (g 1) (p 0) := by
    rw [symCGState_mat_succ, (symCGState_eq_cgState hH c x₀ hg_sym (j := 1) (by decide)).1]; rfl
  have hml_rank : ((mlBfgsState H c x₀ 1).2.1 - 1).rank = 2 := by
    refine finTwo_rank_two_of_det_ne ?_; rw [hml_B1, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, memorylessBFGSMatrix_apply, memorylessBaseMatrix_apply,
      secantRho_def]; rw [hgp0, hp0_norm, hg0_eq, hg1_eq, hp0_eq]; simp; norm_num
  have hsym_rank : ((symCGState H c x₀ 1).2.1 - 1).rank = 2 := by
    refine finTwo_rank_two_of_det_ne ?_; rw [hsym_B1, symCGMatrix_sub_one_eq, Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, outerProd_apply, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hgp0, hp0_norm, hg1_eq, hp0_eq]; simp; norm_num
  exact ⟨hH, hH_ne, hg0, hg1, hg2, fun j hj ↦
    ⟨bfgsState_fst_eq_cgState hH c x₀ hg_bfgs hj, bfgsState_dir_eq_cgState hH c x₀ hg_bfgs hj,
      (mlBfgsState_eq_cgState hH c x₀ hg_ml hj).1, (mlBfgsState_eq_cgState hH c x₀ hg_ml hj).2,
      (symCGState_eq_cgState hH c x₀ hg_sym hj).1, (symCGState_eq_cgState hH c x₀ hg_sym hj).2⟩,
    hB_eq_H, hml_rank, hsym_rank⟩

/-- Erratum counterexample for `sqn.tex` lines 403--405: in `ℝ²` (`Fin 2`), with nonzero
`p_prev = ![1, 0]`, `g_prev = ![0, 0]`, `g_curr = ![0, 1]`, and `ρ = 1 > 0`, we have
`⟪g_curr - g_prev, p_prev⟫_ℝ = 0` and `memorylessBFGSMatrix p_prev g_prev g_curr ρ` has
nontrivial kernel (`B p_prev = 0`), hence is neither invertible nor positive definite. -/
theorem exists_finTwo_memorylessBFGS_singular_witness :
    ∃ (p_prev g_prev g_curr : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ),
      p_prev ≠ 0 ∧ 0 < ρ ∧ ⟪g_curr - g_prev, p_prev⟫_ℝ = 0 ∧
      (memorylessBFGSMatrix p_prev g_prev g_curr ρ).toEuclideanLin p_prev = 0 ∧
      ¬ IsUnit (memorylessBFGSMatrix p_prev g_prev g_curr ρ) ∧
      ¬ (memorylessBFGSMatrix p_prev g_prev g_curr ρ).PosDef := by
  let p_prev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let g_prev : EuclideanSpace ℝ (Fin 2) := 0
  let g_curr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hp : p_prev ≠ 0 := fun h0 ↦ by
    have h := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [p_prev] at h
  have horth : ⟪g_curr - g_prev, p_prev⟫_ℝ = 0 := by
    rw [inner_euclid_eq_dot]; simp [g_curr, g_prev, p_prev, dotProduct, Fin.sum_univ_two]
  have hBp : (memorylessBFGSMatrix p_prev g_prev g_curr 1).toEuclideanLin p_prev = 0 := by
    rw [memorylessBFGSMatrix_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      (toEuclideanLin_memorylessBaseMatrix_eq_zero_iff hp p_prev).mpr
        (Submodule.mem_span_singleton_self p_prev),
      toEuclideanLin_outerProd_apply, horth, zero_smul, smul_zero, add_zero]
  refine ⟨p_prev, g_prev, g_curr, 1, hp, zero_lt_one, horth, hBp, ?_, ?_⟩
  · intro hU
    have h1 := (inv_lin_apply hU p_prev).1
    rw [hBp, map_zero] at h1
    exact hp h1.symm
  · intro hpd
    exact ((posDef_memorylessBFGSMatrix_iff hp zero_lt_one).mp hpd) horth

end FinTwoWitness

end Papers.arxiv_2109_00072
