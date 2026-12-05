module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe Naumann, "Numerical Stability of
   Tangents and Adjoints of Implicit Functions", arXiv:2106.08714,
   https://arxiv.org/abs/2106.08714. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Implicit Function Differentiation and Symbolic Tangents/Adjoints

This module formalizes the differential calculus of smooth implicit functions `F : ℝᵐ → ℝⁿ`
defined by parameterized nonlinear residuals `R : ℝⁿ × ℝᵐ → ℝⁿ` via `R (F p, p) = 0`,
together with symbolic tangent and adjoint evaluations and the second-derivative contraction
matrices governing their state perturbations (`arXiv:2106.08714`, v1, Sections 1 and 3).

## Main declarations

- `Papers.arxiv_2106_08714.euclidJac`, `Papers.arxiv_2106_08714.jacX`,
  `Papers.arxiv_2106_08714.jacP`, `Papers.arxiv_2106_08714.fderiv_prod_eq_jacX_add_jacP`.
- `Papers.arxiv_2106_08714.exists_contDiffOn_two_implicit`,
  `Papers.arxiv_2106_08714.implicit_jacX_mul_euclidJac_add_jacP`,
  `Papers.arxiv_2106_08714.implicit_euclidJac_eq_neg_inv_mul`.
- `Papers.arxiv_2106_08714.symTangent`, `Papers.arxiv_2106_08714.symTangent_spec`,
  `Papers.arxiv_2106_08714.symTangent_unique`,
  `Papers.arxiv_2106_08714.symTangent_eq_euclidJac_mul`.
- `Papers.arxiv_2106_08714.symAdjointAux`, `Papers.arxiv_2106_08714.symAdjointAux_spec`,
  `Papers.arxiv_2106_08714.symAdjoint`,
  `Papers.arxiv_2106_08714.symAdjoint_eq_neg_transpose_inv_mul`,
  `Papers.arxiv_2106_08714.symAdjoint_eq_transpose_euclidJac_mul`.
- `Papers.arxiv_2106_08714.deltaTanJacX`, `Papers.arxiv_2106_08714.deltaTanJacP`,
  `Papers.arxiv_2106_08714.deltaAdjJacX`, `Papers.arxiv_2106_08714.deltaAdjJacP`.

## Source correspondence

- `paper.tex` (`arXiv:2106.08714`, v1):
  - Section 1, Eqs. `(1.1)`–`(1.5)`: `euclidJac`, `exists_contDiffOn_two_implicit`,
    `symTangent_eq_euclidJac_mul`, `symAdjoint_eq_transpose_euclidJac_mul`.
  - Section 3 preamble, Eqs. `(3.1)`–`(3.3)`:
    `implicit_jacX_mul_euclidJac_add_jacP`, `implicit_euclidJac_eq_neg_inv_mul`,
    `symTangent`, `symTangent_spec`, `symTangent_unique`, `symAdjointAux`,
    `symAdjointAux_spec`, `symAdjoint`, `symAdjoint_eq_neg_transpose_inv_mul`.
  - Section 3.2 second-derivative contractions: `deltaTanJacX`, `deltaTanJacP`,
    `deltaAdjJacX`, `deltaAdjJacP`.
-/

public section

open Filter Set
open scoped Topology ContDiff RealInnerProductSpace Matrix

namespace Papers.arxiv_2106_08714

/-! ### Euclidean Basis and Linear Map Helpers -/

private lemma sum_ofLp_smul_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, v.ofLp j • (EuclideanSpace.single j (1 : ℝ)) = v := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [EuclideanSpace.single, Pi.single_apply]

private lemma toEuclideanLin_apply_ofLp {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (A.toEuclideanLin v).ofLp i = ∑ j : Fin m, A i j * v.ofLp j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_single_ofLp {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) :
    (A.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))).ofLp i = A i j := by
  rw [toEuclideanLin_apply_ofLp]
  simp [EuclideanSpace.single]

private lemma toEuclideanLin_injective {m n : ℕ} :
    Function.Injective (Matrix.toEuclideanLin :
      Matrix (Fin n) (Fin m) ℝ → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  intro A B h
  ext i j
  have h1 := congrArg (fun f ↦ (f (EuclideanSpace.single j (1 : ℝ))).ofLp i) h
  simpa only [toEuclideanLin_single_ofLp] using h1

private lemma toEuclideanLin_mul_apply {n m k : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  simp only [toEuclideanLin_apply_ofLp, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

private lemma toEuclideanLin_add_apply {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    (A + B).toEuclideanLin v = A.toEuclideanLin v + B.toEuclideanLin v := by
  ext i
  simp [toEuclideanLin_apply_ofLp]

private lemma toEuclideanLin_neg_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    (-A).toEuclideanLin v = -(A.toEuclideanLin v) := by
  ext i
  simp [toEuclideanLin_apply_ofLp]

private lemma toEuclideanLin_one_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
  ext i
  simp

/-! ### Euclidean Jacobians and Implicit Differentiation -/

/-- Jacobian matrix of `F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)` at `p`, whose
`(i, j)` entry is the `i`-th coordinate of `fderiv ℝ F p (EuclideanSpace.single j 1)`. -/
noncomputable def euclidJac {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ F p (EuclideanSpace.single j 1)).ofLp i

/-- Definitional unfolding of `euclidJac`. -/
theorem euclidJac_def {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin m)) :
    euclidJac F p = Matrix.of fun i j ↦ (fderiv ℝ F p (EuclideanSpace.single j 1)).ofLp i := by
  unfold euclidJac; rfl

/-- Entrywise evaluation of `euclidJac`. -/
@[simp, grind =]
theorem euclidJac_apply {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin m)) (i : Fin n) (j : Fin m) :
    euclidJac F p i j = (fderiv ℝ F p (EuclideanSpace.single j 1)).ofLp i := by
  unfold euclidJac; rfl

/-- The linear map induced by `euclidJac F p` agrees with `fderiv ℝ F p` on every vector. -/
theorem toEuclideanLin_euclidJac {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m)) :
    (euclidJac F p).toEuclideanLin v = fderiv ℝ F p v := by
  ext i
  rw [toEuclideanLin_apply_ofLp]
  conv_rhs => rw [← sum_ofLp_smul_single v, map_sum]
  simp only [euclidJac_apply, ContinuousLinearMap.map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- For endomorphisms of `EuclideanSpace ℝ (Fin n)`, `Matrix.toEuclideanCLM (euclidJac F p)`
equals `fderiv ℝ F p`. -/
theorem toEuclideanCLM_euclidJac {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (euclidJac F p) = fderiv ℝ F p := by
  ext v i
  rw [Matrix.toEuclideanCLM_apply, toEuclideanLin_euclidJac]

/-- Partial Jacobian matrix `∂R/∂x` of `R : ℝⁿ × ℝᵐ → ℝⁿ` at `(x, p)`. -/
noncomputable def jacX {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin n) (Fin n) ℝ :=
  euclidJac (fun x' ↦ R (x', p)) x

/-- Definitional unfolding of `jacX`. -/
theorem jacX_def {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m)) :
    jacX R x p = euclidJac (fun x' ↦ R (x', p)) x := by
  unfold jacX; rfl

/-- Entrywise evaluation of `jacX`. -/
@[simp, grind =]
theorem jacX_apply {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m)) (i j : Fin n) :
    jacX R x p i j = (fderiv ℝ (fun x' ↦ R (x', p)) x (EuclideanSpace.single j 1)).ofLp i := by
  unfold jacX euclidJac; rfl

/-- `Matrix.toEuclideanCLM (jacX R x p)` equals `fderiv ℝ (fun x' ↦ R (x', p)) x`. -/
theorem toEuclideanCLM_jacX {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacX R x p) = fderiv ℝ (fun x' ↦ R (x', p)) x :=
  toEuclideanCLM_euclidJac (fun x' ↦ R (x', p)) x

/-- Partial Jacobian matrix `∂R/∂p` of `R : ℝⁿ × ℝᵐ → ℝⁿ` at `(x, p)`. -/
noncomputable def jacP {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin n) (Fin m) ℝ :=
  euclidJac (fun p' ↦ R (x, p')) p

/-- Definitional unfolding of `jacP`. -/
theorem jacP_def {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m)) :
    jacP R x p = euclidJac (fun p' ↦ R (x, p')) p := by
  unfold jacP; rfl

/-- Entrywise evaluation of `jacP`. -/
@[simp, grind =]
theorem jacP_apply {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m)) (i : Fin n) (j : Fin m) :
    jacP R x p i j = (fderiv ℝ (fun p' ↦ R (x, p')) p (EuclideanSpace.single j 1)).ofLp i := by
  unfold jacP euclidJac; rfl

/-- The linear map of `jacP R x p` agrees with `fderiv ℝ (fun p' ↦ R (x, p')) p`. -/
theorem toEuclideanLin_jacP {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) :
    (jacP R x p).toEuclideanLin v = fderiv ℝ (fun p' ↦ R (x, p')) p v :=
  toEuclideanLin_euclidJac (fun p' ↦ R (x, p')) p v

/-- Total Fréchet derivative decomposition `DR(x, p)(dx, dp) = R_x dx + R_p dp`. -/
theorem fderiv_prod_eq_jacX_add_jacP {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hR : DifferentiableAt ℝ R (x, p))
    (dx : EuclideanSpace ℝ (Fin n)) (dp : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ R (x, p) (dx, dp) =
      (jacX R x p).toEuclideanLin dx + (jacP R x p).toEuclideanLin dp := by
  have hx : HasFDerivAt (fun x' ↦ R (x', p))
      (fderiv ℝ R (x, p) ∘L ContinuousLinearMap.inl ℝ _ _) x :=
    hR.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const p x))
  have hp : HasFDerivAt (fun p' ↦ R (x, p'))
      (fderiv ℝ R (x, p) ∘L ContinuousLinearMap.inr ℝ _ _) p :=
    hR.hasFDerivAt.comp p ((hasFDerivAt_const x p).prodMk (hasFDerivAt_id p))
  rw [jacX_def, jacP_def, toEuclideanLin_euclidJac, toEuclideanLin_euclidJac, hx.fderiv, hp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- Local `C^2` Implicit Function Theorem on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)`:
near a root `(x₀, p₀)` where `jacX R x₀ p₀` is nonsingular, there exists an open neighborhood `U`
of `p₀` and a `C^2` map `F` on `U` with `F p₀ = x₀`, `R (F p, p) = 0` on `U`, and
`(jacX R (F p) p).det ≠ 0` eventually near `p₀`. -/
theorem exists_contDiffOn_two_implicit {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {p₀ : EuclideanSpace ℝ (Fin m)}
    (hR : ContDiffOn ℝ 2 R s) (hs : IsOpen s) (hx₀p₀ : (x₀, p₀) ∈ s)
    (hroot : R (x₀, p₀) = 0) (hdet : (jacX R x₀ p₀).det ≠ 0) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin m)))
      (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ p₀ ∈ U ∧ F p₀ = x₀ ∧ ContDiffOn ℝ 2 F U ∧
      (∀ p ∈ U, R (F p, p) = 0) ∧ (∀ᶠ p in 𝓝 p₀, (jacX R (F p) p).det ≠ 0) := by
  let Rswap : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ R (q.2, q.1)
  let sswap : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) := Prod.swap ⁻¹' s
  have hsswap : IsOpen sswap := hs.preimage continuous_swap
  have hmem : (p₀, x₀) ∈ sswap := hx₀p₀
  have hswap_cd : ContDiff ℝ 2
      (Prod.swap : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n))).contDiff
  have hRswap : ContDiffOn ℝ 2 Rswap sswap :=
    hR.comp hswap_cd.contDiffOn fun _ h ↦ h
  have hRswapAt : ContDiffAt ℝ 2 Rswap (p₀, x₀) := hRswap.contDiffAt (hsswap.mem_nhds hmem)
  have hslice : (fun x' ↦ Rswap (p₀, x')) = (fun x' ↦ R (x', p₀)) := rfl
  have hderiv_inr :
      fderiv ℝ Rswap (p₀, x₀) ∘L ContinuousLinearMap.inr ℝ _ _ =
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (jacX R x₀ p₀) := by
    have hd : HasFDerivAt (fun x' ↦ Rswap (p₀, x'))
        (fderiv ℝ Rswap (p₀, x₀) ∘L ContinuousLinearMap.inr ℝ _ _) x₀ :=
      (hRswapAt.differentiableAt two_ne_zero).hasFDerivAt.comp x₀
        ((hasFDerivAt_const p₀ x₀).prodMk (hasFDerivAt_id x₀))
    rw [← hd.fderiv, hslice, toEuclideanCLM_jacX]
  have hinv : (fderiv ℝ Rswap (p₀, x₀) ∘L ContinuousLinearMap.inr ℝ _ _).IsInvertible := by
    rw [hderiv_inr]
    exact ⟨(jacX R x₀ p₀).toEuclideanCLE hdet, Matrix.coe_toEuclideanCLE _ hdet⟩
  obtain ⟨U₁, hU₁, hp₀U₁, hF_smooth⟩ :=
    hRswap.exists_isOpen_contDiffOn_implicitFunction hsswap hmem two_ne_zero hinv
  let F := (hRswap.contDiffAt (hsswap.mem_nhds hmem)).implicitFunction two_ne_zero hinv
  have hFp₀ : F p₀ = x₀ :=
    (hRswap.contDiffAt (hsswap.mem_nhds hmem)).implicitFunction_apply_self two_ne_zero hinv
  have hev_root : ∀ᶠ p in 𝓝 p₀, R (F p, p) = 0 := by
    filter_upwards [(hRswap.contDiffAt (hsswap.mem_nhds hmem)).eventually_apply_implicitFunction
      two_ne_zero hinv] with p hp
    simpa [Rswap, hroot] using hp
  obtain ⟨V, hV_sub, hV_open, hp₀V⟩ := eventually_nhds_iff.mp hev_root
  refine ⟨U₁ ∩ V, F, hU₁.inter hV_open, ⟨hp₀U₁, hp₀V⟩, hFp₀,
    hF_smooth.mono inter_subset_left, fun p hp ↦ hV_sub p hp.2, ?_⟩
  have hF_cont : ContinuousAt F p₀ := (hF_smooth.contDiffAt (hU₁.mem_nhds hp₀U₁)).continuousAt
  have hR_cont_fderiv : ContinuousAt (fderiv ℝ R) (x₀, p₀) :=
    ((hR.contDiffAt (hs.mem_nhds hx₀p₀)).fderiv_right (m := 1) (by decide)).continuousAt
  have hpair_cont : ContinuousAt (fun p ↦ (F p, p)) p₀ := hF_cont.prodMk continuousAt_id
  have hfderiv_cont : ContinuousAt (fun p ↦ fderiv ℝ R (F p, p)) p₀ := by
    have hR_cont_fderiv' : ContinuousAt (fderiv ℝ R) (F p₀, p₀) := by
      simpa [hFp₀] using hR_cont_fderiv
    exact ContinuousAt.comp (g := fderiv ℝ R) (f := fun p ↦ (F p, p)) hR_cont_fderiv' hpair_cont
  have hev_mem_s : ∀ᶠ p in 𝓝 p₀, (F p, p) ∈ s :=
    hpair_cont (by simpa [hFp₀] using hs.mem_nhds hx₀p₀)
  have hjac_cont : ContinuousAt (fun p ↦ jacX R (F p) p) p₀ := by
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
    have hev_eq :
        (fun p ↦ jacX R (F p) p i j) =ᶠ[𝓝 p₀]
          (fun p ↦ (fderiv ℝ R (F p, p) (EuclideanSpace.single j 1, 0)).ofLp i) := by
      filter_upwards [hev_mem_s] with p hp
      have hRp : DifferentiableAt ℝ R (F p, p) :=
        (hR.contDiffAt (hs.mem_nhds hp)).differentiableAt two_ne_zero
      have hdx := fderiv_prod_eq_jacX_add_jacP hRp (EuclideanSpace.single j 1) 0
      rw [map_zero, add_zero] at hdx
      have hdx_i := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hdx
      rw [toEuclideanLin_single_ofLp] at hdx_i
      exact hdx_i.symm
    refine ContinuousAt.congr ?_ hev_eq.symm
    have h_eval : ContinuousAt (fun L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ]
        EuclideanSpace ℝ (Fin n) ↦ (L (EuclideanSpace.single j 1, 0)).ofLp i)
        (fderiv ℝ R (F p₀, p₀)) := by
      fun_prop
    exact ContinuousAt.comp (f := fun p ↦ fderiv ℝ R (F p, p)) h_eval hfderiv_cont
  have hdet_cont : ContinuousAt (fun p ↦ (jacX R (F p) p).det) p₀ := by
    have hdet_poly : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.det) := by fun_prop
    exact hdet_poly.continuousAt.comp hjac_cont
  have hdet₀ : (jacX R (F p₀) p₀).det ≠ 0 := by simpa [hFp₀] using hdet
  exact hdet_cont.eventually_ne hdet₀

/-- Implicit Jacobian relation `R_x * (dF/dp) + R_p = 0` along a local root `R (F p, p) = 0`. -/
theorem implicit_jacX_mul_euclidJac_add_jacP {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin m)}
    (hR : DifferentiableAt ℝ R (F p, p)) (hF : DifferentiableAt ℝ F p)
    (hroot : (fun q ↦ R (F q, q)) =ᶠ[𝓝 p] 0) :
    jacX R (F p) p * euclidJac F p + jacP R (F p) p = 0 := by
  have hpair : HasFDerivAt (fun q ↦ (F q, q))
      ((fderiv ℝ F p).prod (ContinuousLinearMap.id ℝ _)) p :=
    hF.hasFDerivAt.prodMk (hasFDerivAt_id p)
  have hR_at : HasFDerivAt R (fderiv ℝ R (F p, p)) ((fun q ↦ (F q, q)) p) := hR.hasFDerivAt
  have hcomp : HasFDerivAt (fun q ↦ R (F q, q))
      (fderiv ℝ R (F p, p) ∘L (fderiv ℝ F p).prod (ContinuousLinearMap.id ℝ _)) p :=
    HasFDerivAt.comp (g := R) (f := fun q ↦ (F q, q)) p hR_at hpair
  have hzero : fderiv ℝ (fun q ↦ R (F q, q)) p = 0 := by
    rw [hroot.fderiv_eq]
    simp
  apply toEuclideanLin_injective
  ext dp
  have h1 : fderiv ℝ (fun q ↦ R (F q, q)) p dp = 0 := by rw [hzero]; rfl
  rw [hcomp.fderiv] at h1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply] at h1
  rw [fderiv_prod_eq_jacX_add_jacP hR, ← toEuclideanLin_euclidJac F p dp] at h1
  change (jacX R (F p) p).toEuclideanLin ((euclidJac F p).toEuclideanLin dp) +
      (jacP R (F p) p).toEuclideanLin dp = 0 at h1
  rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_add_apply] at h1
  have hzero_lin : (0 : EuclideanSpace ℝ (Fin n)) =
      (0 : Matrix (Fin n) (Fin m) ℝ).toEuclideanLin dp := by simp
  rw [hzero_lin] at h1
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp _) h1

/-- Explicit Jacobian formula `dF/dp = -R_x⁻¹ * R_p` when `R_x` is nonsingular. -/
theorem implicit_euclidJac_eq_neg_inv_mul {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin m)}
    (hR : DifferentiableAt ℝ R (F p, p)) (hF : DifferentiableAt ℝ F p)
    (hroot : (fun q ↦ R (F q, q)) =ᶠ[𝓝 p] 0)
    (hdet : (jacX R (F p) p).det ≠ 0) :
    euclidJac F p = -(jacX R (F p) p)⁻¹ * jacP R (F p) p := by
  have h := implicit_jacX_mul_euclidJac_add_jacP hR hF hroot
  have h1 : jacX R (F p) p * euclidJac F p = -jacP R (F p) p := eq_neg_of_add_eq_zero_left h
  have h2 := congrArg ((jacX R (F p) p)⁻¹ * ·) h1
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mul, Matrix.mul_neg] at h2
  rw [← Matrix.neg_mul] at h2
  exact h2

/-! ### Symbolic Tangents and Two-Stage Adjoints -/

/-- Symbolic tangent vector `ẋ = -(R_x⁻¹ * R_p) ṗ`. -/
noncomputable def symTangent {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  -((jacX R x p)⁻¹ * jacP R x p).toEuclideanLin pdot

/-- Definitional unfolding of `symTangent`. -/
theorem symTangent_def {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) :
    symTangent R x p pdot = -((jacX R x p)⁻¹ * jacP R x p).toEuclideanLin pdot := by
  unfold symTangent; rfl

/-- Evaluation of `symTangent`. -/
@[simp, grind =]
theorem symTangent_apply {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) :
    symTangent R x p pdot = -((jacX R x p)⁻¹ * jacP R x p).toEuclideanLin pdot := by
  unfold symTangent; rfl

/-- `symTangent R x p pdot` satisfies the tangent residual equation `R_x ẋ + R_p ṗ = 0`. -/
theorem symTangent_spec {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) (hdet : (jacX R x p).det ≠ 0) :
    (jacX R x p).toEuclideanLin (symTangent R x p pdot) +
      (jacP R x p).toEuclideanLin pdot = 0 := by
  rw [symTangent_def, map_neg, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul, neg_add_cancel]

/-- Uniqueness of solutions to the tangent linear system `R_x ẋ + R_p ṗ = 0`. -/
theorem symTangent_unique {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    {xdot : EuclideanSpace ℝ (Fin n)} {pdot : EuclideanSpace ℝ (Fin m)}
    (hdet : (jacX R x p).det ≠ 0)
    (heq : (jacX R x p).toEuclideanLin xdot + (jacP R x p).toEuclideanLin pdot = 0) :
    xdot = symTangent R x p pdot := by
  have h1 : (jacX R x p).toEuclideanLin xdot = -(jacP R x p).toEuclideanLin pdot :=
    eq_neg_of_add_eq_zero_left heq
  have h2 := congrArg (jacX R x p)⁻¹.toEuclideanLin h1
  rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    toEuclideanLin_one_apply, map_neg, ← toEuclideanLin_mul_apply, ← symTangent_def] at h2
  exact h2

/-- At an exact root `x = F p`, `symTangent R (F p) p pdot` agrees with `(dF/dp) ṗ`. -/
theorem symTangent_eq_euclidJac_mul {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin m)} (pdot : EuclideanSpace ℝ (Fin m))
    (hR : DifferentiableAt ℝ R (F p, p)) (hF : DifferentiableAt ℝ F p)
    (hroot : (fun q ↦ R (F q, q)) =ᶠ[𝓝 p] 0)
    (hdet : (jacX R (F p) p).det ≠ 0) :
    symTangent R (F p) p pdot = (euclidJac F p).toEuclideanLin pdot := by
  rw [symTangent_def, implicit_euclidJac_eq_neg_inv_mul hR hF hroot hdet,
    Matrix.neg_mul, toEuclideanLin_neg_apply]

/-- Auxiliary adjoint state `z = -(R_xᵀ)⁻¹ x̄` solving `R_xᵀ z = -x̄`. -/
noncomputable def symAdjointAux {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -((jacX R x p)ᵀ)⁻¹.toEuclideanLin xbar

/-- Definitional unfolding of `symAdjointAux`. -/
theorem symAdjointAux_def {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) :
    symAdjointAux R x p xbar = -((jacX R x p)ᵀ)⁻¹.toEuclideanLin xbar := by
  unfold symAdjointAux; rfl

/-- Evaluation of `symAdjointAux`. -/
@[simp, grind =]
theorem symAdjointAux_apply {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) :
    symAdjointAux R x p xbar = -((jacX R x p)ᵀ)⁻¹.toEuclideanLin xbar := by
  unfold symAdjointAux; rfl

/-- `symAdjointAux R x p xbar` solves `R_xᵀ z = -x̄`. -/
theorem symAdjointAux_spec {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) (hdet : (jacX R x p).det ≠ 0) :
    (jacX R x p)ᵀ.toEuclideanLin (symAdjointAux R x p xbar) = -xbar := by
  have hdetT : (jacX R x p)ᵀ.det ≠ 0 := by simpa [Matrix.det_transpose] using hdet
  rw [symAdjointAux_def, map_neg, ← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetT), toEuclideanLin_one_apply]

/-- Symbolic adjoint `p̄ = R_pᵀ z` where `z = symAdjointAux R x p xbar`. -/
noncomputable def symAdjoint {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  (jacP R x p)ᵀ.toEuclideanLin (symAdjointAux R x p xbar)

/-- Definitional unfolding of `symAdjoint`. -/
theorem symAdjoint_def {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) :
    symAdjoint R x p xbar = (jacP R x p)ᵀ.toEuclideanLin (symAdjointAux R x p xbar) := by
  unfold symAdjoint; rfl

/-- Evaluation of `symAdjoint`. -/
@[simp, grind =]
theorem symAdjoint_apply {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) :
    symAdjoint R x p xbar = (jacP R x p)ᵀ.toEuclideanLin (symAdjointAux R x p xbar) := by
  unfold symAdjoint; rfl

/-- Closed-form expression `p̄ = -(R_pᵀ * (R_xᵀ)⁻¹) x̄`. -/
theorem symAdjoint_eq_neg_transpose_inv_mul {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) :
    symAdjoint R x p xbar =
      -((jacP R x p)ᵀ * ((jacX R x p)ᵀ)⁻¹).toEuclideanLin xbar := by
  rw [symAdjoint_def, symAdjointAux_def, map_neg, ← toEuclideanLin_mul_apply]

/-- At an exact root `x = F p`, `symAdjoint R (F p) p xbar` agrees with `(dF/dp)ᵀ x̄`. -/
theorem symAdjoint_eq_transpose_euclidJac_mul {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin m)} (xbar : EuclideanSpace ℝ (Fin n))
    (hR : DifferentiableAt ℝ R (F p, p)) (hF : DifferentiableAt ℝ F p)
    (hroot : (fun q ↦ R (F q, q)) =ᶠ[𝓝 p] 0)
    (hdet : (jacX R (F p) p).det ≠ 0) :
    symAdjoint R (F p) p xbar = (euclidJac F p)ᵀ.toEuclideanLin xbar := by
  rw [symAdjoint_eq_neg_transpose_inv_mul,
    implicit_euclidJac_eq_neg_inv_mul hR hF hroot hdet,
    Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_nonsing_inv,
    Matrix.mul_neg, toEuclideanLin_neg_apply]

/-! ### State-Perturbation Second-Derivative Contraction Definitions -/

/-- State-perturbation contraction `ΔṘ_x` with `(i, k)` entry `∂((R_x ẋ)_i)/∂x_k`. -/
noncomputable def deltaTanJacX {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xdot : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦
    (fderiv ℝ (fun x' ↦ ((jacX R x' p).toEuclideanLin xdot).ofLp i) x)
      (EuclideanSpace.single k 1)

/-- Definitional unfolding of `deltaTanJacX`. -/
theorem deltaTanJacX_def {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xdot : EuclideanSpace ℝ (Fin n)) :
    deltaTanJacX R x p xdot = Matrix.of fun i k ↦
      (fderiv ℝ (fun x' ↦ ((jacX R x' p).toEuclideanLin xdot).ofLp i) x)
        (EuclideanSpace.single k 1) := by
  unfold deltaTanJacX; rfl

/-- Entrywise evaluation of `deltaTanJacX`. -/
@[simp, grind =]
theorem deltaTanJacX_apply {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xdot : EuclideanSpace ℝ (Fin n)) (i k : Fin n) :
    deltaTanJacX R x p xdot i k =
      (fderiv ℝ (fun x' ↦ ((jacX R x' p).toEuclideanLin xdot).ofLp i) x)
        (EuclideanSpace.single k 1) := by
  unfold deltaTanJacX; rfl

/-- State-perturbation contraction `ΔṘ_p` with `(i, k)` entry `∂((R_p ṗ)_i)/∂x_k`. -/
noncomputable def deltaTanJacP {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦
    (fderiv ℝ (fun x' ↦ ((jacP R x' p).toEuclideanLin pdot).ofLp i) x)
      (EuclideanSpace.single k 1)

/-- Definitional unfolding of `deltaTanJacP`. -/
theorem deltaTanJacP_def {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) :
    deltaTanJacP R x p pdot = Matrix.of fun i k ↦
      (fderiv ℝ (fun x' ↦ ((jacP R x' p).toEuclideanLin pdot).ofLp i) x)
        (EuclideanSpace.single k 1) := by
  unfold deltaTanJacP; rfl

/-- Entrywise evaluation of `deltaTanJacP`. -/
@[simp, grind =]
theorem deltaTanJacP_apply {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) (i k : Fin n) :
    deltaTanJacP R x p pdot i k =
      (fderiv ℝ (fun x' ↦ ((jacP R x' p).toEuclideanLin pdot).ofLp i) x)
        (EuclideanSpace.single k 1) := by
  unfold deltaTanJacP; rfl

/-- State-perturbation contraction `ΔR̄_x` with `(j, k)` entry `∂((R_xᵀ z)_j)/∂x_k`. -/
noncomputable def deltaAdjJacX {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦
    (fderiv ℝ (fun x' ↦ ((jacX R x' p)ᵀ.toEuclideanLin z).ofLp j) x)
      (EuclideanSpace.single k 1)

/-- Definitional unfolding of `deltaAdjJacX`. -/
theorem deltaAdjJacX_def {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    deltaAdjJacX R x p z = Matrix.of fun j k ↦
      (fderiv ℝ (fun x' ↦ ((jacX R x' p)ᵀ.toEuclideanLin z).ofLp j) x)
        (EuclideanSpace.single k 1) := by
  unfold deltaAdjJacX; rfl

/-- Entrywise evaluation of `deltaAdjJacX`. -/
@[simp, grind =]
theorem deltaAdjJacX_apply {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    deltaAdjJacX R x p z j k =
      (fderiv ℝ (fun x' ↦ ((jacX R x' p)ᵀ.toEuclideanLin z).ofLp j) x)
        (EuclideanSpace.single k 1) := by
  unfold deltaAdjJacX; rfl

/-- State-perturbation contraction `ΔR̄_p` with `(j, k)` entry `∂((R_pᵀ z)_j)/∂x_k`. -/
noncomputable def deltaAdjJacP {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j k ↦
    (fderiv ℝ (fun x' ↦ ((jacP R x' p)ᵀ.toEuclideanLin z).ofLp j) x)
      (EuclideanSpace.single k 1)

/-- Definitional unfolding of `deltaAdjJacP`. -/
theorem deltaAdjJacP_def {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    deltaAdjJacP R x p z = Matrix.of fun j k ↦
      (fderiv ℝ (fun x' ↦ ((jacP R x' p)ᵀ.toEuclideanLin z).ofLp j) x)
        (EuclideanSpace.single k 1) := by
  unfold deltaAdjJacP; rfl

/-- Entrywise evaluation of `deltaAdjJacP`. -/
@[simp, grind =]
theorem deltaAdjJacP_apply {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) (j : Fin m) (k : Fin n) :
    deltaAdjJacP R x p z j k =
      (fderiv ℝ (fun x' ↦ ((jacP R x' p)ᵀ.toEuclideanLin z).ofLp j) x)
        (EuclideanSpace.single k 1) := by
  unfold deltaAdjJacP; rfl

end Papers.arxiv_2106_08714
