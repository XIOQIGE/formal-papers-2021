module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Ashwin Renganathan, Jeffrey Larson,
   Stefan M. Wild, "Lookahead Acquisition Functions for Finite-Horizon Time-Dependent Bayesian
   Optimization and Application to Quantum Optimal Control", arXiv:2105.09824 (v1),
   https://arxiv.org/abs/2105.09824. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09824.TwoStepLookahead

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Concrete GP `2LEY` Gradient Calculus, Danskin Envelope, and Compact One-Shot Optimization

This module strengthens the Section 2, Section 3, Remark 4.1, and Section 5.4 results of
Renganathan, Larson, and Wild (`arXiv:2105.09824v1`) on the canonical `productSEKernel` Gaussian
process carrier over `unitCube d` using standard Lean axioms:

1. **`2LUCB` reparameterization bridge (``, Section 3)**:
   identifies `acq2LUCB` directly with the `reparamValueFunction` form for the UCB utility
   $h(y; \beta) = y + \beta^{1/2}\sigma_{n,1}(\tilde{\mathbf{x}}, T)$.
2. **Concrete Eq. (3.9) (``) GP posterior mean calculus and counterexample**:
   connects `gpPosteriorMean₀` under `appendObsPoint` directly to `bilinearInvForm`, establishes
   joint $C^\infty$ smoothness in $(\mathbf{x}, \tilde{\mathbf{x}})$ via
   `Matrix.contDiffAt_inv_of_isUnit`, derives exact directional and Fréchet derivatives matching
   `repairedBilinearInvDeriv`, and gives a direct `gpPosteriorMean₀ (productSEKernel 1 1)`
   counterexample inside `unitCube 1` to the literal `+` sign in equation (3.9).
3. **Concrete GP `2LEY` Danskin envelope theorem (Section 3 & Remark 4.1)**:
   instantiates `hasFDerivAt_maxHorizonValue_of_isMaxOn` for `productSEKernel` and
   $h = \mathrm{id}$, automatically discharging smoothness and continuous-derivative hypotheses.
4. **Automatic attainment on `unitCube d` for one-shot optimization (Section 5.4)**:
   proves spatial continuity of `gpValueFunction` under `productSEKernel` for Lipschitz utilities
   (covering `2LEY` and `2LEI`) and for the `2LPI` indicator utility, automatically discharging
   inner maximizer attainment on the compact domain `unitCube d`.

## Source correspondence

* ``, Section 3 (`main.tex`, lines 496, 801):
  `acq2LUCB_eq_integral_sup_reparamValueFunction`.
* `` (`main.tex`, lines 772–779) & Remark 4.1 (`main.tex`, lines 980–983):
  `gpPosteriorMean₀_append_eq_bilinearInvForm`,
  `contDiff_gpPosteriorMean₀_append_productSEKernel_joint`,
  `contDiff_gpPosteriorMean₀_append_productSEKernel`, `hasDerivAt_productSEKernel_left_ray`,
  `productSEKernelAppendVecDeriv`, `productSEKernelAppendGramDeriv`,
  `hasDerivAt_gpPosteriorMean₀_append_productSEKernel_ray`,
  `hasFDerivAt_gpPosteriorMean₀_append_productSEKernel`,
  `fderiv_gpPosteriorMean₀_append_productSEKernel_apply`,
  `exists_gpPosteriorMean₀_2LEY_grad_plus_sign_counterexample`,
  `hasFDerivAt_maxHorizonValue_2LEY_productSEKernel`.
* Section 5.4 (`main.tex`, lines 2064–2069): `continuous_reparamValueFunction_of_lipschitz`,
  `continuous_gpValueFunction_productSEKernel_of_lipschitz`,
  `continuous_gpValueFunction_productSEKernel_indicatorImprovement`,
  `exists_isMaxOn_gpValueFunction_unitCube_of_lipschitz`,
  `exists_isMaxOn_gpValueFunction_unitCube_indicatorImprovement`,
  `isMaxOn_oneShotLookaheadObj_imp_unitCube_of_lipschitz`,
  `exists_isMaxOn_oneShotLookaheadObj_iff_unitCube_of_lipschitz`, and concrete `2LEY`, `2LEI`, and
  `2LPI` specializations on `unitCube d`.
-/

public section

namespace Papers.arxiv_2105_09824

open Filter MeasureTheory Matrix PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped Topology Real Matrix RealInnerProductSpace

/-! ### 1. `2LUCB` Reparameterization Bridge -/

section Acq2LUCBReparam

/-- Reparameterization representation of `acq2LUCB` via `reparamValueFunction` and the UCB
utility $h(y; \beta) = y + \beta^{1/2} \sigma_{n,1}(\tilde{\mathbf{x}}, T)$
(``, Section 3). -/
theorem acq2LUCB_eq_integral_sup_reparamValueFunction
    {E τ : Type*} {n : ℕ} (k : (E × τ) → (E × τ) → ℝ) (X : Set E) (T : τ) (σNoise β : ℝ)
    (z : Fin n → E × τ) (y : Fin n → ℝ) (x : E) (tNext : τ) :
    acq2LUCB k X T σNoise β z y x tNext =
      ∫ γ : ℝ,
        sSup ((fun xT ↦
          reparamValueFunction
            (fun yVal ↦ yVal + √β *
              gpPosteriorStd₀ k (appendObsPoint z (x, tNext)) σNoise (xT, T))
            (gpPosteriorMean₀ k (appendObsPoint z (x, tNext))
              (appendObsVal y
                (gpPosteriorMean₀ k z y σNoise (x, tNext) +
                  gpPosteriorStd₀ k z σNoise (x, tNext) * γ)) σNoise (xT, T))
            (gpPosteriorStd₀ k (appendObsPoint z (x, tNext)) σNoise (xT, T))) '' X) *
          gaussianPDFReal 0 1 γ := by
  rw [acq2LUCB_def]
  refine integral_congr_ae (ae_of_all _ fun γ ↦ ?_)
  dsimp only
  congr 2
  exact image_congr fun xT _ ↦ (reparamValueFunction_ucb _ _ β).symm

end Acq2LUCBReparam

/-! ### 2. Direct Eq. (3.9) GP Posterior Mean Bridge, Smoothness, and Counterexample -/

section ConcreteGPGradient

/-- Direct identification of the augmented GP posterior mean `gpPosteriorMean₀` along a curve
$s \mapsto x(s)$ with `bilinearInvForm` (``). -/
theorem gpPosteriorMean₀_append_eq_bilinearInvForm
    {E τ : Type*} {n : ℕ} (k : (E × τ) → (E × τ) → ℝ) (z : Fin n → E × τ) (y : Fin n → ℝ)
    (x : ℝ → E) (tNext : τ) (yNext σNoise : ℝ) (pT : E × τ) (s : ℝ) :
    gpPosteriorMean₀ k (appendObsPoint z (x s, tNext)) (appendObsVal y yNext) σNoise pT =
      bilinearInvForm
        (fun r i ↦ k (appendObsPoint z (x r, tNext) i) pT)
        (fun r ↦ nuggetMatrix (gpGramMatrix k (appendObsPoint z (x r, tNext))) (σNoise ^ 2))
        (appendObsVal y yNext) s := by
  rw [gpPosteriorMean₀_def, bilinearInvForm_def]
  congr 1; ext i; exact gpCrossCov_apply k (appendObsPoint z (x s, tNext)) pT i

private lemma contDiff_productSEKernel_comp
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (θx θt : ℝ) (m : WithTop ℕ∞) {f g : F → E × ℝ}
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m (fun a ↦ productSEKernel θx θt (f a) (g a)) := by
  have h1 : ContDiff ℝ m (fun a : F ↦ squaredExpKernel (V := E) 1 θx (f a).1 (g a).1) :=
    (contDiff_squaredExpKernel (F := E) 1 θx m).comp (f := fun a : F ↦ ((f a).1, (g a).1))
      ((contDiff_fst.comp hf).prodMk (contDiff_fst.comp hg))
  have h2 : ContDiff ℝ m (fun a : F ↦ squaredExpKernel (V := ℝ) 1 θt (f a).2 (g a).2) :=
    (contDiff_squaredExpKernel (F := ℝ) 1 θt m).comp (f := fun a : F ↦ ((f a).2, (g a).2))
      ((contDiff_snd.comp hf).prodMk (contDiff_snd.comp hg))
  rw [show (fun a : F ↦ productSEKernel θx θt (f a) (g a)) = fun a ↦
      squaredExpKernel (V := E) 1 θx (f a).1 (g a).1 *
        squaredExpKernel (V := ℝ) 1 θt (f a).2 (g a).2 from
    funext fun a ↦ productSEKernel_eq_mul θx θt (f a) (g a)]
  exact h1.mul h2

private lemma contDiff_appendObsPoint_entry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (z : Fin n → E × ℝ) (tNext : ℝ) (m : WithTop ℕ∞) (i : Fin (n + 1)) :
    ContDiff ℝ m (fun x : E ↦ appendObsPoint z (x, tNext) i) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [appendObsPoint_last]; exact contDiff_id.prodMk contDiff_const
  · simp only [appendObsPoint_castSucc]; exact contDiff_const

open scoped Matrix.Norms.Operator in
private lemma contDiff_nuggetMatrix_inv_mulVec_append_productSEKernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (z : Fin n → E × ℝ) (tNext : ℝ) (yExt : Fin (n + 1) → ℝ)
    (m : WithTop ℕ∞) (i : Fin (n + 1)) :
    ContDiff ℝ m (fun x : E ↦
      ((nuggetMatrix (gpGramMatrix (productSEKernel θx θt) (appendObsPoint z (x, tNext)))
          (σNoise ^ 2))⁻¹ *ᵥ yExt) i) := by
  let _ : TopologicalSpace (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
  let KMat : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun x ↦
    nuggetMatrix (gpGramMatrix (productSEKernel θx θt) (appendObsPoint z (x, tNext))) (σNoise ^ 2)
  let Eij : Fin (n + 1) → Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun p q ↦
    Matrix.of fun a b ↦ if a = p ∧ b = q then (1 : ℝ) else 0
  have hdecomp : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      A = ∑ p, ∑ q, A p q • Eij p q := fun A ↦ by
    ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Eij, Matrix.of_apply]
    rw [Finset.sum_eq_single a (fun p _ hp ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hp.symm])
      (fun h ↦ absurd (Finset.mem_univ a) h),
      Finset.sum_eq_single b (fun _ _ hq ↦ by simp [hq.symm])
        (fun h ↦ absurd (Finset.mem_univ b) h)]
    simp
  have hK_entry : ∀ a b : Fin (n + 1), ContDiff ℝ m (fun x : E ↦ KMat x a b) := fun a b ↦ by
    rw [show (fun x : E ↦ KMat x a b) = fun x ↦
        productSEKernel θx θt (appendObsPoint z (x, tNext) a) (appendObsPoint z (x, tNext) b) +
          σNoise ^ 2 * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) a b from
      funext fun x ↦ by simp [KMat, nuggetMatrix_apply, gpGramMatrix_apply]]
    exact (contDiff_productSEKernel_comp θx θt m (contDiff_appendObsPoint_entry z tNext m a)
      (contDiff_appendObsPoint_entry z tNext m b)).add contDiff_const
  have hK_cd : ContDiff ℝ m KMat := by
    rw [show KMat = fun x ↦ ∑ p, ∑ q, KMat x p q • Eij p q from funext fun x ↦ hdecomp (KMat x)]
    exact ContDiff.sum fun p _ ↦ ContDiff.sum fun q _ ↦ (hK_entry p q).smul contDiff_const
  have hK_inv_cd : ContDiff ℝ m (fun x : E ↦ (KMat x)⁻¹) :=
    contDiff_iff_contDiffAt.mpr fun x ↦
      (Matrix.contDiffAt_inv_of_isUnit <| (Matrix.isUnit_iff_isUnit_det _).mpr <|
        isUnit_iff_ne_zero.mpr <| (posDef_nuggetMatrix_gpGramMatrix
          (isCovarianceKernel_anisoSquaredExpKernel (V₁ := E) (V₂ := ℝ) zero_le_one hθx hθt)
          (appendObsPoint z (x, tNext)) hσ).det_pos.ne').comp x hK_cd.contDiffAt
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ (A *ᵥ yExt) i, map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec],
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec] }
  let Lc : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →L[ℝ] ℝ := L.mkContinuous ‖yExt‖ fun A ↦
    ((norm_le_pi_norm (A *ᵥ yExt) i).trans (Matrix.linfty_opNorm_mulVec A yExt)).trans_eq
      (mul_comm _ _)
  exact Lc.contDiff.comp hK_inv_cd

/-- Joint $C^m$ smoothness (for all $m \in \mathbb{N}_\infty^\omega$, including $C^\infty$) of the
one-step updated GP posterior mean $(\mathbf{x}, \tilde{\mathbf{x}}) \mapsto
\mu_{n,1}(\tilde{\mathbf{x}}, T \mid \mathcal{D}_n \cup \{(\mathbf{x}, t_{n+1}), y_{n+1}\})$
under `productSEKernel` whenever $\theta_{\mathbf{x}} \ne 0$, $\theta_t \ne 0$, and
$\sigma_\epsilon \ne 0$. -/
theorem contDiff_gpPosteriorMean₀_append_productSEKernel_joint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (z : Fin n → E × ℝ) (y : Fin n → ℝ) (tNext yNext T : ℝ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun p : E × E ↦
      gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (p.1, tNext))
        (appendObsVal y yNext) σNoise (p.2, T)) := by
  rw [show (fun p : E × E ↦
      gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (p.1, tNext))
        (appendObsVal y yNext) σNoise (p.2, T)) =
      fun p : E × E ↦ ∑ i : Fin (n + 1),
        productSEKernel θx θt (appendObsPoint z (p.1, tNext) i) (p.2, T) *
          ((nuggetMatrix (gpGramMatrix (productSEKernel θx θt) (appendObsPoint z (p.1, tNext)))
              (σNoise ^ 2))⁻¹ *ᵥ appendObsVal y yNext) i from
    funext fun ⟨x, xT⟩ ↦ by simp [gpPosteriorMean₀_def, dotProduct, gpCrossCov_apply]]
  exact ContDiff.sum fun i _ ↦
    (contDiff_productSEKernel_comp θx θt m
        ((contDiff_appendObsPoint_entry z tNext m i).comp contDiff_fst)
        (contDiff_snd.prodMk contDiff_const)).mul
      ((contDiff_nuggetMatrix_inv_mulVec_append_productSEKernel hθx hθt hσ z tNext
        (appendObsVal y yNext) m i).comp contDiff_fst)

/-- $C^m$ smoothness of the one-step updated GP posterior mean in the action $\mathbf{x}$ at any
fixed target-horizon point $(\tilde{\mathbf{x}}, T)$ under `productSEKernel`. -/
theorem contDiff_gpPosteriorMean₀_append_productSEKernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (z : Fin n → E × ℝ) (y : Fin n → ℝ) (tNext yNext : ℝ) (xT : E) (T : ℝ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun x : E ↦
      gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (x, tNext))
        (appendObsVal y yNext) σNoise (xT, T)) :=
  (contDiff_gpPosteriorMean₀_append_productSEKernel_joint hθx hθt hσ z y tNext yNext T m).comp
    (contDiff_id.prodMk contDiff_const)

private lemma productSEKernel_eq_exp_mul
    {E : Type*} [Norm E] [Sub E] (θx θt : ℝ) (p q : E × ℝ) :
    productSEKernel θx θt p q =
      Real.exp (-‖p.1 - q.1‖ ^ 2 / (2 * θx ^ 2)) * temporalSEKernel θt p.2 q.2 := by
  simpa only [squaredExpKernel_apply, one_mul] using anisoSquaredExpKernel_eq_mul 1 θx θt p q

/-- Exact directional derivative of `productSEKernel` with respect to its first spatial argument
along a differentiable curve $x : \mathbb{R} \to E$:
$$\frac{d}{ds} k((x(s), t_1), (y, t_2)) =
-\frac{k((x(s_0), t_1), (y, t_2))}{\theta_{\mathbf{x}}^2}
\langle x(s_0) - y, x'(s_0) \rangle.$$ -/
theorem hasDerivAt_productSEKernel_left_ray
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θx θt : ℝ) {x : ℝ → E} {v : E} {s₀ : ℝ} (hx : HasDerivAt x v s₀)
    (t₁ : ℝ) (q : E × ℝ) :
    HasDerivAt (fun s ↦ productSEKernel θx θt (x s, t₁) q)
      (-(productSEKernel θx θt (x s₀, t₁) q / θx ^ 2) * ⟪x s₀ - q.1, v⟫) s₀ := by
  rw [show (fun s ↦ productSEKernel θx θt (x s, t₁) q) =
      fun s ↦ Real.exp (-‖x s - q.1‖ ^ 2 / (2 * θx ^ 2)) * temporalSEKernel θt t₁ q.2 from
    funext fun s ↦ productSEKernel_eq_exp_mul θx θt (x s, t₁) q]
  by_cases hθx : θx = 0
  · subst hθx
    simp only [sq, mul_zero, div_zero, Real.exp_zero, one_mul, neg_zero, zero_mul]
    exact hasDerivAt_const s₀ (temporalSEKernel θt t₁ q.2)
  · have hsub : HasDerivAt (fun s ↦ x s - q.1) v s₀ := hx.sub_const q.1
    have hnormSq : HasDerivAt (fun s ↦ ‖x s - q.1‖ ^ 2) (2 * ⟪x s₀ - q.1, v⟫) s₀ := by
      rw [show (fun s ↦ ‖x s - q.1‖ ^ 2) = fun s ↦ ⟪x s - q.1, x s - q.1⟫ from
        funext fun s ↦ (real_inner_self_eq_norm_sq (x s - q.1)).symm]
      refine (hsub.inner ℝ hsub).congr_deriv ?_
      rw [real_inner_comm v (x s₀ - q.1)]; ring
    have hexpArg : HasDerivAt (fun s ↦ -‖x s - q.1‖ ^ 2 / (2 * θx ^ 2))
        (-(2 * ⟪x s₀ - q.1, v⟫) / (2 * θx ^ 2)) s₀ :=
      hnormSq.neg.div_const (2 * θx ^ 2)
    refine (hexpArg.exp.mul_const (temporalSEKernel θt t₁ q.2)).congr_deriv ?_
    rw [productSEKernel_eq_exp_mul]
    field_simp [hθx]

/-- Explicit derivative vector $\frac{d}{ds}\mathbf{k}_{n+1}(x(s), t_{n+1}; \tilde{x}, T)$
along direction $v \in E$ at $x_0 \in E$ for `productSEKernel`. -/
noncomputable def productSEKernelAppendVecDeriv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (θx θt : ℝ) (x₀ v : E) (tNext : ℝ) (pT : E × ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (fun _ : Fin n ↦ (0 : ℝ))
    (-(productSEKernel θx θt (x₀, tNext) pT / θx ^ 2) * ⟪x₀ - pT.1, v⟫)

/-- Unfolding equation for `productSEKernelAppendVecDeriv`. -/
lemma productSEKernelAppendVecDeriv_def
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (θx θt : ℝ) (x₀ v : E) (tNext : ℝ) (pT : E × ℝ) :
    productSEKernelAppendVecDeriv (n := n) θx θt x₀ v tNext pT =
      Fin.snoc (fun _ : Fin n ↦ (0 : ℝ))
        (-(productSEKernel θx θt (x₀, tNext) pT / θx ^ 2) * ⟪x₀ - pT.1, v⟫) := by rfl

/-- Explicit derivative matrix $\frac{d}{ds} \mathbf{K}_{n+1}(x(s), t_{n+1})$ along a direction
$v \in E$ at $x_0 \in E$ for `productSEKernel`. -/
noncomputable def productSEKernelAppendGramDeriv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (θx θt : ℝ) (z : Fin n → E × ℝ) (x₀ v : E) (tNext : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases
    (Fin.lastCases 0
      (fun b ↦ -(productSEKernel θx θt (x₀, tNext) (z b) / θx ^ 2) * ⟪x₀ - (z b).1, v⟫) j)
    (fun a ↦ Fin.lastCases
      (-(productSEKernel θx θt (x₀, tNext) (z a) / θx ^ 2) * ⟪x₀ - (z a).1, v⟫) (fun _ ↦ 0) j) i

/-- Unfolding equation for `productSEKernelAppendGramDeriv`. -/
lemma productSEKernelAppendGramDeriv_def
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (θx θt : ℝ) (z : Fin n → E × ℝ) (x₀ v : E) (tNext : ℝ) :
    productSEKernelAppendGramDeriv θx θt z x₀ v tNext = Matrix.of fun i j ↦ Fin.lastCases
      (Fin.lastCases 0
        (fun b ↦ -(productSEKernel θx θt (x₀, tNext) (z b) / θx ^ 2) * ⟪x₀ - (z b).1, v⟫) j)
      (fun a ↦ Fin.lastCases
        (-(productSEKernel θx θt (x₀, tNext) (z a) / θx ^ 2) * ⟪x₀ - (z a).1, v⟫)
        (fun _ ↦ 0) j) i := by rfl

private lemma hasDerivAt_nuggetMatrix_append_productSEKernel_entry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (θx θt σNoise : ℝ) (z : Fin n → E × ℝ) {x : ℝ → E} {v : E} {s₀ : ℝ}
    (hx : HasDerivAt x v s₀) (tNext : ℝ) (i j : Fin (n + 1)) :
    HasDerivAt (fun s ↦ nuggetMatrix
        (gpGramMatrix (productSEKernel θx θt) (appendObsPoint z (x s, tNext))) (σNoise ^ 2) i j)
      (productSEKernelAppendGramDeriv θx θt z (x s₀) v tNext i j) s₀ := by
  refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
  · simp only [nuggetMatrix_apply, gpGramMatrix_apply, appendObsPoint_last,
      anisoSquaredExpKernel_self, productSEKernelAppendGramDeriv_def, Matrix.of_apply,
      Fin.lastCases_last]; exact hasDerivAt_const s₀ _
  · simp only [nuggetMatrix_apply, gpGramMatrix_apply, appendObsPoint_last,
      appendObsPoint_castSucc, productSEKernelAppendGramDeriv_def, Matrix.of_apply,
      Fin.lastCases_last, Fin.lastCases_castSucc]
    exact (hasDerivAt_productSEKernel_left_ray θx θt hx tNext (z b)).add_const _
  · simp only [nuggetMatrix_apply, gpGramMatrix_apply, appendObsPoint_castSucc,
      appendObsPoint_last, productSEKernelAppendGramDeriv_def, Matrix.of_apply,
      Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [show (fun s ↦ productSEKernel θx θt (z a) (x s, tNext) +
          σNoise ^ 2 * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) a.castSucc (Fin.last n)) =
        fun s ↦ productSEKernel θx θt (x s, tNext) (z a) +
          σNoise ^ 2 * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) a.castSucc (Fin.last n) from
      funext fun s ↦ congrArg (· + _) (anisoSquaredExpKernel_comm 1 θx θt (z a) (x s, tNext))]
    exact (hasDerivAt_productSEKernel_left_ray θx θt hx tNext (z a)).add_const _
  · simp only [nuggetMatrix_apply, gpGramMatrix_apply, appendObsPoint_castSucc,
      productSEKernelAppendGramDeriv_def, Matrix.of_apply, Fin.lastCases_castSucc]
    exact hasDerivAt_const s₀ _

/-- Exact directional derivative of the augmented GP posterior mean `gpPosteriorMean₀` along any
differentiable ray $x : \mathbb{R} \to E$ under `productSEKernel`, matching
`repairedBilinearInvDeriv` (``). -/
theorem hasDerivAt_gpPosteriorMean₀_append_productSEKernel_ray
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (z : Fin n → E × ℝ) (y : Fin n → ℝ) {x : ℝ → E} {v : E} {s₀ : ℝ}
    (hx : HasDerivAt x v s₀) (tNext yNext : ℝ) (pT : E × ℝ) :
    HasDerivAt
      (fun s ↦
        gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (x s, tNext))
          (appendObsVal y yNext) σNoise pT)
      (repairedBilinearInvDeriv
        (fun i ↦ productSEKernel θx θt (appendObsPoint z (x s₀, tNext) i) pT)
        (productSEKernelAppendVecDeriv (n := n) θx θt (x s₀) v tNext pT)
        (nuggetMatrix
          (gpGramMatrix (productSEKernel θx θt) (appendObsPoint z (x s₀, tNext))) (σNoise ^ 2))
        (productSEKernelAppendGramDeriv θx θt z (x s₀) v tNext)
        (appendObsVal y yNext)) s₀ := by
  rw [show (fun s ↦
      gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (x s, tNext))
        (appendObsVal y yNext) σNoise pT) =
      bilinearInvForm
        (fun r i ↦ productSEKernel θx θt (appendObsPoint z (x r, tNext) i) pT)
        (fun r ↦ nuggetMatrix
          (gpGramMatrix (productSEKernel θx θt) (appendObsPoint z (x r, tNext))) (σNoise ^ 2))
        (appendObsVal y yNext) from
    funext fun s ↦ gpPosteriorMean₀_append_eq_bilinearInvForm
      (productSEKernel θx θt) z y x tNext yNext σNoise pT s]
  have hK₀_unit : IsUnit
      (nuggetMatrix
        (gpGramMatrix (productSEKernel θx θt) (appendObsPoint z (x s₀, tNext)))
        (σNoise ^ 2)).det :=
    isUnit_iff_ne_zero.mpr (posDef_nuggetMatrix_gpGramMatrix
      (isCovarianceKernel_anisoSquaredExpKernel (V₁ := E) (V₂ := ℝ) zero_le_one hθx hθt)
      (appendObsPoint z (x s₀, tNext)) hσ).det_pos.ne'
  refine hasDerivAt_bilinearInvForm (appendObsVal y yNext) hK₀_unit ?_
    (hasDerivAt_nuggetMatrix_append_productSEKernel_entry θx θt σNoise z hx tNext)
  intro i
  refine Fin.lastCases ?_ (fun a ↦ ?_) i
  · simp only [appendObsPoint_last, productSEKernelAppendVecDeriv_def, Fin.snoc_last]
    exact hasDerivAt_productSEKernel_left_ray θx θt hx tNext pT
  · simp only [appendObsPoint_castSucc, productSEKernelAppendVecDeriv_def, Fin.snoc_castSucc]
    exact hasDerivAt_const s₀ _

/-- Fréchet differentiability of the augmented GP posterior mean `gpPosteriorMean₀` in the
candidate action $\mathbf{x} \in E$ under `productSEKernel`. -/
theorem hasFDerivAt_gpPosteriorMean₀_append_productSEKernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (z : Fin n → E × ℝ) (y : Fin n → ℝ) (tNext yNext : ℝ) (xT : E) (T : ℝ) (x₀ : E) :
    HasFDerivAt
      (fun x : E ↦
        gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (x, tNext))
          (appendObsVal y yNext) σNoise (xT, T))
      (fderiv ℝ (fun x : E ↦
        gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (x, tNext))
          (appendObsVal y yNext) σNoise (xT, T)) x₀) x₀ :=
  ((contDiff_gpPosteriorMean₀_append_productSEKernel hθx hθt hσ z y tNext yNext xT T
    1).differentiable one_ne_zero x₀).hasFDerivAt

/-- Exact evaluation of the Fréchet derivative of `gpPosteriorMean₀` in any direction $v \in E$
under `productSEKernel`, recovering `repairedBilinearInvDeriv` (``). -/
theorem fderiv_gpPosteriorMean₀_append_productSEKernel_apply
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (z : Fin n → E × ℝ) (y : Fin n → ℝ) (tNext yNext : ℝ) (xT : E) (T : ℝ) (x₀ v : E) :
    fderiv ℝ (fun x : E ↦
        gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (x, tNext))
          (appendObsVal y yNext) σNoise (xT, T)) x₀ v =
      repairedBilinearInvDeriv
        (fun i ↦ productSEKernel θx θt (appendObsPoint z (x₀, tNext) i) (xT, T))
        (productSEKernelAppendVecDeriv (n := n) θx θt x₀ v tNext (xT, T))
        (nuggetMatrix
          (gpGramMatrix (productSEKernel θx θt) (appendObsPoint z (x₀, tNext))) (σNoise ^ 2))
        (productSEKernelAppendGramDeriv θx θt z x₀ v tNext)
        (appendObsVal y yNext) := by
  let g : E → ℝ := fun x ↦ gpPosteriorMean₀ (productSEKernel θx θt)
    (appendObsPoint z (x, tNext)) (appendObsVal y yNext) σNoise (xT, T)
  have hray : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v (0 : ℝ) := by
    simpa only [zero_add, id_eq, one_smul] using
      (hasDerivAt_const (0 : ℝ) x₀).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hfd : HasFDerivAt g (fderiv ℝ g x₀) (x₀ + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using
      hasFDerivAt_gpPosteriorMean₀_append_productSEKernel hθx hθt hσ z y tNext yNext xT T x₀
  have h1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd hray
  have h2 := hasDerivAt_gpPosteriorMean₀_append_productSEKernel_ray hθx hθt hσ z y hray tNext
    yNext (xT, T)
  simpa only [zero_smul, add_zero, g] using h1.unique h2

/-- Direct `gpPosteriorMean₀` counterexample on `productSEKernel 1 1` inside `unitCube 1` to the
literal `+` sign in equation (3.9) (``, `main.tex`, line 776): with
$z_0 = (0, 0)$, $y_0 = 1$, $y_{\mathrm{next}} = 0$, $t_{\mathrm{next}} = 1$, $T = 2$ (satisfying
the standing future-horizon ordering $t_1 = 0 < t_2 = 1 < T = 2$), $\sigma_\epsilon = 1$,
$x^* = 0 \in \arg\max_{\tilde{x} \in [0, 1]} \mu_{1,1}(\tilde{x}, 2)$, and $x(s) = s$ at
$s_0 = 1 \in [0, 1]$, the regularized Gram matrix is positive definite, the exact derivative of
$s \mapsto \mu_{1,1}(x^*, 2 \mid \mathcal{D}_1 \cup \{(x(s), 1), 0\})$ equals
`repairedBilinearInvDeriv`, and it strictly differs from `paperLiteralBilinearInvDeriv`. -/
theorem exists_gpPosteriorMean₀_2LEY_grad_plus_sign_counterexample :
    ∃ (z : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ) (y : Fin 1 → ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin 1)) (xStar : EuclideanSpace ℝ (Fin 1))
      (k₀ k' : Fin 2 → ℝ) (K₀ K' : Matrix (Fin 2) (Fin 2) ℝ),
      (z 0).2 < (1 : ℝ) ∧ (z 0).1 ∈ unitCube 1 ∧ xStar ∈ unitCube 1 ∧ x 1 ∈ unitCube 1 ∧
      IsMaxOn (fun xT ↦ gpPosteriorMean₀ (productSEKernel 1 1) (appendObsPoint z (x 1, 1))
          (appendObsVal y 0) 1 (xT, 2)) (unitCube 1) xStar ∧
      K₀.PosDef ∧
      k₀ = (fun i ↦ productSEKernel 1 1 (appendObsPoint z (x 1, 1) i) (xStar, 2)) ∧
      K₀ = nuggetMatrix
        (gpGramMatrix (productSEKernel 1 1) (appendObsPoint z (x 1, 1))) (1 ^ 2) ∧
      (∀ i, HasDerivAt (fun s ↦ productSEKernel 1 1 (appendObsPoint z (x s, 1) i) (xStar, 2))
        (k' i) 1) ∧
      (∀ i j, HasDerivAt (fun s ↦ nuggetMatrix
          (gpGramMatrix (productSEKernel 1 1) (appendObsPoint z (x s, 1))) (1 ^ 2) i j)
        (K' i j) 1) ∧
      HasDerivAt (fun s ↦ gpPosteriorMean₀ (productSEKernel 1 1) (appendObsPoint z (x s, 1))
          (appendObsVal y 0) 1 (xStar, 2))
        (repairedBilinearInvDeriv k₀ k' K₀ K' (appendObsVal y 0)) 1 ∧
      ¬ HasDerivAt (fun s ↦ gpPosteriorMean₀ (productSEKernel 1 1) (appendObsPoint z (x s, 1))
          (appendObsVal y 0) 1 (xStar, 2))
        (paperLiteralBilinearInvDeriv k₀ k' K₀ K' (appendObsVal y 0)) 1 ∧
      repairedBilinearInvDeriv k₀ k' K₀ K' (appendObsVal y 0) ≠
        paperLiteralBilinearInvDeriv k₀ k' K₀ K' (appendObsVal y 0) := by
  let z : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ := fun _ ↦ (0, 0)
  let y : Fin 1 → ℝ := ![1]
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ WithLp.toLp 2 ![s]
  let xStar : EuclideanSpace ℝ (Fin 1) := 0
  let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let e : ℝ := Real.exp (-1)
  have he_pos : 0 < e := Real.exp_pos _
  have he_lt : e < 1 := by dsimp [e]; rw [Real.exp_lt_one_iff]; norm_num
  have hx_deriv : HasDerivAt x v 1 := by
    rw [show x = fun s : ℝ ↦ s • v from funext fun s ↦ by ext i; fin_cases i; simp [x, v]]
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
  have hk_at_one : productSEKernel 1 1 (x 1, 1) (0, 0) = e := by
    rw [productSEKernel_eq_exp_mul, temporalSEKernel_eq_exp,
      show ‖x 1 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 by
        rw [sub_zero, EuclideanSpace.norm_sq_eq]; simp [x], ← Real.exp_add]
    dsimp [e]; congr 1; norm_num
  have hk_at_one_two : productSEKernel 1 1 (x 1, 1) (0, 2) = e := by
    rw [productSEKernel_eq_exp_mul, temporalSEKernel_eq_exp,
      show ‖x 1 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 by
        rw [sub_zero, EuclideanSpace.norm_sq_eq]; simp [x], ← Real.exp_add]
    dsimp [e]; congr 1; norm_num
  have hk_zero_two :
      productSEKernel 1 1 ((0 : EuclideanSpace ℝ (Fin 1)), (0 : ℝ))
        ((0 : EuclideanSpace ℝ (Fin 1)), (2 : ℝ)) = e ^ 2 := by
    rw [productSEKernel_eq_exp_mul, temporalSEKernel_eq_exp]
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero,
      one_mul]
    dsimp [e]; rw [← Real.exp_nat_mul]; congr 1; norm_num
  have hinner_one : ⟪x 1 - (0 : EuclideanSpace ℝ (Fin 1)), v⟫ = 1 := by
    rw [sub_zero, EuclideanSpace.inner_eq_star_dotProduct]; simp [x, v, dotProduct]
  let k₀ : Fin 2 → ℝ := fun i ↦ productSEKernel 1 1 (appendObsPoint z (x 1, 1) i) (xStar, 2)
  let k' : Fin 2 → ℝ := productSEKernelAppendVecDeriv (n := 1) 1 1 (x 1) v 1 (xStar, 2)
  let K₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    nuggetMatrix (gpGramMatrix (productSEKernel 1 1) (appendObsPoint z (x 1, 1))) (1 ^ 2)
  let K' : Matrix (Fin 2) (Fin 2) ℝ := productSEKernelAppendGramDeriv 1 1 z (x 1) v 1
  have hx1_mem : x 1 ∈ unitCube 1 := by rw [mem_unitCube_iff]; intro i; fin_cases i; simp [x]
  have hK₀_posDef : K₀.PosDef :=
    posDef_nuggetMatrix_gpGramMatrix
      (isCovarianceKernel_anisoSquaredExpKernel
        (V₁ := EuclideanSpace ℝ (Fin 1)) (V₂ := ℝ) zero_le_one one_ne_zero one_ne_zero)
      (appendObsPoint z (x 1, 1)) one_ne_zero
  have hk₀_expl : k₀ = ![e ^ 2, e] := by
    ext i; fin_cases i
    · change productSEKernel 1 1 (appendObsPoint z (x 1, 1) (Fin.castSucc 0)) (0, 2) = e ^ 2
      rw [appendObsPoint_castSucc]; exact hk_zero_two
    · change productSEKernel 1 1 (appendObsPoint z (x 1, 1) (Fin.last 1)) (0, 2) = e
      rw [appendObsPoint_last]; exact hk_at_one_two
  have hK₀_expl : K₀ = Matrix.of ![![2, e], ![e, 2]] := by
    ext i j; fin_cases i <;> fin_cases j
    · change K₀ (Fin.castSucc 0) (Fin.castSucc 0) = 2
      simp [K₀, nuggetMatrix_apply, gpGramMatrix_apply, anisoSquaredExpKernel_self]; norm_num
    · change K₀ (Fin.castSucc 0) (Fin.last 1) = e
      simp only [K₀, nuggetMatrix_apply, gpGramMatrix_apply, appendObsPoint_castSucc,
        appendObsPoint_last, Matrix.one_apply_ne (show (Fin.castSucc (0 : Fin 1)) ≠ Fin.last 1 by
          decide), mul_zero, add_zero]
      exact (anisoSquaredExpKernel_comm 1 1 1 (z 0) (x 1, 1)).trans hk_at_one
    · change K₀ (Fin.last 1) (Fin.castSucc 0) = e
      simp only [K₀, nuggetMatrix_apply, gpGramMatrix_apply, appendObsPoint_castSucc,
        appendObsPoint_last, Matrix.one_apply_ne (show Fin.last 1 ≠ (Fin.castSucc (0 : Fin 1)) by
          decide), mul_zero, add_zero]
      exact hk_at_one
    · change K₀ (Fin.last 1) (Fin.last 1) = 2
      simp [K₀, nuggetMatrix_apply, gpGramMatrix_apply, anisoSquaredExpKernel_self]; norm_num
  have hK'_expl : K' = Matrix.of ![![0, -e], ![-e, 0]] := by
    ext i j; fin_cases i <;> fin_cases j
    · change productSEKernelAppendGramDeriv 1 1 z (x 1) v 1 (Fin.castSucc 0) (Fin.castSucc 0) = 0
      simp only [productSEKernelAppendGramDeriv_def, Matrix.of_apply, Fin.lastCases_castSucc]
    · change productSEKernelAppendGramDeriv 1 1 z (x 1) v 1 (Fin.castSucc 0) (Fin.last 1) = -e
      simp only [productSEKernelAppendGramDeriv_def, Matrix.of_apply, Fin.lastCases_castSucc,
        Fin.lastCases_last, z, hk_at_one, hinner_one, one_pow, div_one, mul_one]
    · change productSEKernelAppendGramDeriv 1 1 z (x 1) v 1 (Fin.last 1) (Fin.castSucc 0) = -e
      simp only [productSEKernelAppendGramDeriv_def, Matrix.of_apply, Fin.lastCases_last,
        Fin.lastCases_castSucc, z, hk_at_one, hinner_one, one_pow, div_one, mul_one]
    · change productSEKernelAppendGramDeriv 1 1 z (x 1) v 1 (Fin.last 1) (Fin.last 1) = 0
      simp only [productSEKernelAppendGramDeriv_def, Matrix.of_apply, Fin.lastCases_last]
  have hy_expl : appendObsVal y 0 = ![1, 0] := by
    ext i; fin_cases i
    · change appendObsVal y 0 (Fin.castSucc 0) = 1; rw [appendObsVal_castSucc]; rfl
    · change appendObsVal y 0 (Fin.last 1) = 0; rw [appendObsVal_last]
  have hdet_pos : 0 < 4 - e ^ 2 := by nlinarith
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, e], ![e, 2]]
  have hdet : M.det = 4 - e ^ 2 := by
    rw [Matrix.det_fin_two]; simp only [M, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hM_inv : M⁻¹ = (4 - e ^ 2)⁻¹ • Matrix.of ![![2, -e], ![-e, 2]] := by
    rw [Matrix.inv_def, hdet, Ring.inverse_eq_inv']
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.adjugate_fin_two]
  have hxStar_max : IsMaxOn (fun xT ↦ gpPosteriorMean₀ (productSEKernel 1 1)
      (appendObsPoint z (x 1, 1)) (appendObsVal y 0) 1 (xT, 2)) (unitCube 1) xStar := by
    intro xT hxT
    have hu0 : 0 ≤ xT 0 := (mem_unitCube_iff.mp hxT 0).1
    have hu1 : xT 0 ≤ 1 := (mem_unitCube_iff.mp hxT 0).2
    have hmean_eq : ∀ p : EuclideanSpace ℝ (Fin 1),
        gpPosteriorMean₀ (productSEKernel 1 1) (appendObsPoint z (x 1, 1))
          (appendObsVal y 0) 1 (p, 2) =
        (4 - e ^ 2)⁻¹ * (2 * productSEKernel 1 1 (0, 0) (p, 2) -
          e * productSEKernel 1 1 (x 1, 1) (p, 2)) := fun p ↦ by
      rw [gpPosteriorMean₀_def, show nuggetMatrix (gpGramMatrix (productSEKernel 1 1)
          (appendObsPoint z (x 1, 1))) (1 ^ 2) = M from hK₀_expl, hM_inv, hy_expl]
      simp only [dotProduct, mulVec, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        gpCrossCov_apply]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : appendObsPoint z (x 1, 1) 0 = (0, 0) := appendObsPoint_castSucc z (x 1, 1) 0
      have h1 : appendObsPoint z (x 1, 1) 1 = (x 1, 1) := appendObsPoint_last z (x 1, 1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
      ring
    change gpPosteriorMean₀ (productSEKernel 1 1) (appendObsPoint z (x 1, 1))
        (appendObsVal y 0) 1 (xT, 2) ≤
      gpPosteriorMean₀ (productSEKernel 1 1) (appendObsPoint z (x 1, 1))
        (appendObsVal y 0) 1 (xStar, 2)
    rw [hmean_eq xT, hmean_eq xStar, hk_zero_two, hk_at_one_two]
    have hk0_le : productSEKernel 1 1 (0, 0) (xT, 2) ≤ e ^ 2 := by
      rw [productSEKernel_eq_exp_mul, temporalSEKernel_eq_exp]
      have hexp0 : Real.exp (-(‖(0 : EuclideanSpace ℝ (Fin 1)) - xT‖ ^ 2) / (2 * 1 ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖(0 : EuclideanSpace ℝ (Fin 1)) - xT‖])
      have ht2 : Real.exp (-(0 - (2 : ℝ)) ^ 2 / (2 * 1 ^ 2)) = e ^ 2 := by
        dsimp [e]; rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [ht2]; nlinarith [sq_nonneg e]
    have hk1_ge : e ≤ productSEKernel 1 1 (x 1, 1) (xT, 2) := by
      rw [productSEKernel_eq_exp_mul, temporalSEKernel_eq_exp, ← Real.exp_add]
      have hnorm : ‖x 1 - xT‖ ^ 2 = (1 - xT 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [x]
      rw [hnorm]
      refine Real.exp_le_exp.mpr ?_
      have hsq : (1 - xT 0) ^ 2 ≤ 1 := by nlinarith
      linarith
    have hinv_nonneg : 0 ≤ (4 - e ^ 2)⁻¹ := (inv_pos.mpr hdet_pos).le
    exact mul_le_mul_of_nonneg_left (by nlinarith) hinv_nonneg
  have hk'_deriv : ∀ i,
      HasDerivAt (fun s ↦ productSEKernel 1 1 (appendObsPoint z (x s, 1) i) (xStar, 2))
        (k' i) 1 := fun i ↦ by
    refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · simp only [appendObsPoint_last, k', productSEKernelAppendVecDeriv_def, Fin.snoc_last]
      exact hasDerivAt_productSEKernel_left_ray 1 1 hx_deriv 1 (xStar, 2)
    · simp only [appendObsPoint_castSucc, k', productSEKernelAppendVecDeriv_def,
        Fin.snoc_castSucc]
      exact hasDerivAt_const 1 _
  have hderiv_rep := hasDerivAt_gpPosteriorMean₀_append_productSEKernel_ray
    one_ne_zero one_ne_zero one_ne_zero z y hx_deriv 1 0 (xStar, 2)
  have hne : repairedBilinearInvDeriv k₀ k' K₀ K' (appendObsVal y 0) ≠
      paperLiteralBilinearInvDeriv k₀ k' K₀ K' (appendObsVal y 0) := by
    intro heq
    have hdiff :=
      paperLiteralBilinearInvDeriv_sub_repairedBilinearInvDeriv k₀ k' K₀ K' (appendObsVal y 0)
    rw [heq, sub_self, hk₀_expl, hK₀_expl, hK'_expl, hy_expl] at hdiff
    have hterm : dotProduct ![e ^ 2, e]
        (M⁻¹ *ᵥ ((Matrix.of ![![0, -e], ![-e, 0]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          (M⁻¹ *ᵥ ![1, 0]))) = (4 - e ^ 2)⁻¹ ^ 2 * e ^ 2 * (3 * e ^ 2 - 4) := by
      rw [hM_inv]; simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; ring
    change (0 : ℝ) = 2 * dotProduct ![e ^ 2, e]
      (M⁻¹ *ᵥ ((Matrix.of ![![0, -e], ![-e, 0]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        (M⁻¹ *ᵥ ![1, 0]))) at hdiff
    rw [hterm] at hdiff
    have hinv_pos : 0 < (4 - e ^ 2)⁻¹ := inv_pos.mpr hdet_pos
    have hfactor_pos : 0 < (4 - e ^ 2)⁻¹ ^ 2 * e ^ 2 := by positivity
    have hneg : 3 * e ^ 2 - 4 < 0 := by nlinarith
    have hprod_neg : (4 - e ^ 2)⁻¹ ^ 2 * e ^ 2 * (3 * e ^ 2 - 4) < 0 :=
      mul_neg_of_pos_of_neg hfactor_pos hneg
    linarith
  refine ⟨z, y, x, xStar, k₀, k', K₀, K', by norm_num, zero_mem_unitCube 1, zero_mem_unitCube 1,
    hx1_mem, hxStar_max, hK₀_posDef, rfl, rfl, hk'_deriv,
    hasDerivAt_nuggetMatrix_append_productSEKernel_entry 1 1 1 z hx_deriv 1,
    hderiv_rep, fun hlit ↦ hne (hderiv_rep.unique hlit), hne⟩

end ConcreteGPGradient

/-! ### 3. Concrete GP `2LEY` Danskin Envelope Theorem -/

section ConcreteDanskinEnvelope

/-- Concrete multidimensional Danskin envelope theorem for the `2LEY` target-horizon maximum value
function under `productSEKernel` (Section 3 & Remark 4.1): automatically discharges smoothness and
derivative continuity from `contDiff_gpPosteriorMean₀_append_productSEKernel_joint`, requiring
only local maximizer selection and continuity of $\mathbf{x}^*(\mathbf{x})$ at $\mathbf{x}_0$. -/
theorem hasFDerivAt_maxHorizonValue_2LEY_productSEKernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (X : Set E) (T tNext yNext : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ)
    {xStar : E → E} {x₀ : E}
    (hmax : ∀ᶠ x in 𝓝 x₀, xStar x ∈ X ∧
      IsMaxOn (fun xT ↦ gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (x, tNext))
          (appendObsVal y yNext) σNoise (xT, T)) X (xStar x))
    (hcont : ContinuousAt xStar x₀) :
    HasFDerivAt
      (fun x ↦ maxHorizonValue (productSEKernel θx θt) X T σNoise (fun yVal ↦ yVal)
        z y x tNext yNext)
      (fderiv ℝ (fun x' ↦ gpPosteriorMean₀ (productSEKernel θx θt) (appendObsPoint z (x', tNext))
          (appendObsVal y yNext) σNoise (xStar x₀, T)) x₀) x₀ := by
  let F : E × E → ℝ := fun p ↦ gpPosteriorMean₀ (productSEKernel θx θt)
    (appendObsPoint z (p.1, tNext)) (appendObsVal y yNext) σNoise (p.2, T)
  have hF1 : ContDiff ℝ 1 F :=
    contDiff_gpPosteriorMean₀_append_productSEKernel_joint hθx hθt hσ z y tNext yNext T 1
  let dx : E → E → (E →L[ℝ] ℝ) := fun x xT ↦
    (fderiv ℝ F (x, xT)).comp (ContinuousLinearMap.inl ℝ E E)
  have hmax' : ∀ᶠ x in 𝓝 x₀, xStar x ∈ X ∧
      IsMaxOn (fun xT ↦ gpValueFunction (productSEKernel θx θt) (appendObsPoint z (x, tNext))
          (appendObsVal y yNext) σNoise (fun yVal ↦ yVal) (xT, T)) X (xStar x) := by
    filter_upwards [hmax] with x hx
    simpa only [gpValueFunction_def, reparamValueFunction_id] using hx
  have hdiff_all : ∀ p : E × E, HasFDerivAt (fun x ↦ F (x, p.2)) (dx p.1 p.2) p.1 := fun p ↦ by
    have hinl : HasFDerivAt (fun x : E ↦ (x, p.2)) (ContinuousLinearMap.inl ℝ E E) p.1 :=
      ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) p.2 p.1)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact ((hF1.differentiable one_ne_zero p).hasFDerivAt).comp p.1 hinl
  have hdiff : ∀ᶠ p in 𝓝 (x₀, xStar x₀),
      HasFDerivAt (fun x ↦ gpValueFunction (productSEKernel θx θt) (appendObsPoint z (x, tNext))
          (appendObsVal y yNext) σNoise (fun yVal ↦ yVal) (p.2, T)) (dx p.1 p.2) p.1 :=
    Filter.Eventually.of_forall fun p ↦ by
      simpa only [gpValueFunction_def, reparamValueFunction_id] using hdiff_all p
  have hdx_cont : ContinuousAt (fun p : E × E ↦ dx p.1 p.2) (x₀, xStar x₀) :=
    (((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip
      (ContinuousLinearMap.inl ℝ E E)).continuous.comp
      (hF1.continuous_fderiv one_ne_zero)).continuousAt
  have hres := hasFDerivAt_maxHorizonValue_of_isMaxOn (productSEKernel θx θt) X T σNoise
    (fun yVal ↦ yVal) z y tNext yNext hmax' hcont hdiff hdx_cont
  rwa [(hdiff_all (x₀, xStar x₀)).fderiv.symm] at hres

end ConcreteDanskinEnvelope

/-! ### 4. Continuity and Automatic Attainment on `unitCube d` for One-Shot Optimization -/

section CompactOneShot

/-- Joint continuity of `reparamValueFunction h` in $(\mu, \sigma)$ for any $L$-Lipschitz
utility $h : \mathbb{R} \to \mathbb{R}$. -/
theorem continuous_reparamValueFunction_of_lipschitz
    {h : ℝ → ℝ} {L : NNReal} (hh : LipschitzWith L h) :
    Continuous (fun p : ℝ × ℝ ↦ reparamValueFunction h p.1 p.2) := by
  set C : ℝ := ∫ γ : ℝ, |γ| * gaussianPDFReal 0 1 γ
  have hC : 0 ≤ C :=
    integral_nonneg fun γ ↦ mul_nonneg (abs_nonneg γ) (gaussianPDFReal_nonneg 0 1 γ)
  rw [Metric.continuous_iff]; intro p ε hε
  set M : ℝ := (L : ℝ) * (1 + C) + 1
  have hL : 0 ≤ (L : ℝ) := NNReal.coe_nonneg L
  have hM : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM, fun q hq ↦ ?_⟩
  rw [Prod.dist_eq] at hq
  have hq1 : |q.1 - p.1| < ε / M := by
    simpa [Real.dist_eq] using (le_max_left (dist q.1 p.1) (dist q.2 p.2)).trans_lt hq
  have hq2 : |q.2 - p.2| < ε / M := by
    simpa [Real.dist_eq] using (le_max_right (dist q.1 p.1) (dist q.2 p.2)).trans_lt hq
  rw [Real.dist_eq]
  have hbound : (L : ℝ) * (|q.1 - p.1| + |q.2 - p.2| * C) ≤ (L : ℝ) * (1 + C) * (ε / M) := by
    linarith [mul_le_mul_of_nonneg_left (show |q.1 - p.1| + |q.2 - p.2| * C ≤
      (ε / M) + (ε / M) * C by nlinarith [hq1.le, hq2.le, hC]) hL]
  have hlt : (L : ℝ) * (1 + C) * (ε / M) < ε := by
    have hmul := mul_lt_mul_of_pos_right (show (L : ℝ) * (1 + C) < M by linarith) (div_pos hε hM)
    rwa [mul_div_cancel₀ _ hM.ne'] at hmul
  exact (abs_reparamValueFunction_sub_le hh q.1 q.2 p.1 p.2).trans_lt (hbound.trans_lt hlt)

/-- Spatial continuity of `gpValueFunction` under `productSEKernel` for any $L$-Lipschitz utility
function $h$. -/
theorem continuous_gpValueFunction_productSEKernel_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (θx θt σNoise T : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ)
    {h : ℝ → ℝ} {L : NNReal} (hh : LipschitzWith L h) :
    Continuous (fun xT : E ↦ gpValueFunction (productSEKernel θx θt) z y σNoise h (xT, T)) := by
  have hμ := (contDiff_gpPosteriorMean₀_productSEKernel θx θt z y σNoise 1).continuous.comp
    (continuous_id.prodMk (continuous_const (y := T)))
  have hσ : Continuous (fun xT : E ↦
      gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (xT, T)) := by
    rw [show (fun xT : E ↦ gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (xT, T)) =
        fun xT ↦ √(gpPosteriorVar₀ (productSEKernel θx θt) z σNoise (xT, T)) from
      funext fun xT ↦ gpPosteriorStd_apply (productSEKernel θx θt) z σNoise (xT, T)]
    exact ((contDiff_gpPosteriorVar₀_productSEKernel θx θt z σNoise 1).continuous.comp
      (continuous_id.prodMk continuous_const)).sqrt
  rw [show (fun xT : E ↦ gpValueFunction (productSEKernel θx θt) z y σNoise h (xT, T)) =
      (fun p : ℝ × ℝ ↦ reparamValueFunction h p.1 p.2) ∘
        fun xT ↦ (gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (xT, T),
          gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (xT, T)) from
    funext fun xT ↦ gpValueFunction_def (productSEKernel θx θt) z y σNoise h (xT, T)]
  exact (continuous_reparamValueFunction_of_lipschitz hh).comp (hμ.prodMk hσ)

/-- Spatial continuity of the `2LPI` target-horizon value function under `productSEKernel`
whenever $\theta_{\mathbf{x}} \ne 0$, $\theta_t \ne 0$, and $\sigma_\epsilon \ne 0$. -/
theorem continuous_gpValueFunction_productSEKernel_indicatorImprovement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (T ξ : ℝ) (z : Fin n → E × ℝ) (y : Fin n → ℝ) :
    Continuous (fun xT : E ↦
      gpValueFunction (productSEKernel θx θt) z y σNoise (indicatorImprovement ξ) (xT, T)) := by
  rw [show (fun xT : E ↦
      gpValueFunction (productSEKernel θx θt) z y σNoise (indicatorImprovement ξ) (xT, T)) =
      fun xT : E ↦ cdf (gaussianReal 0 1)
        ((gpPosteriorMean₀ (productSEKernel θx θt) z y σNoise (xT, T) - ξ) /
          gpPosteriorStd₀ (productSEKernel θx θt) z σNoise (xT, T)) from
    funext fun xT ↦ by rw [gpValueFunction_def, reparamValueFunction_indicatorPI _
      (gpPosteriorStd₀_productSEKernel_pos hθx hθt hσ z (xT, T)) ξ, myopicPI_def]]
  exact (continuous_iff_continuousAt.mpr fun w ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero w).continuousAt).comp
    ((((contDiff_gpPosteriorMean₀_productSEKernel θx θt z y σNoise 1).continuous.comp
        (continuous_id.prodMk continuous_const)).sub continuous_const).div
      ((contDiff_gpPosteriorStd₀_productSEKernel hθx hθt hσ z 1).continuous.comp
        (continuous_id.prodMk continuous_const))
      fun xT ↦ (gpPosteriorStd₀_productSEKernel_pos hθx hθt hσ z (xT, T)).ne')

variable {d n N : ℕ}

/-- Automatic inner maximizer attainment on `unitCube d` for any $L$-Lipschitz utility under
`productSEKernel`. -/
theorem exists_isMaxOn_gpValueFunction_unitCube_of_lipschitz
    (θx θt σNoise T : ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (y : Fin n → ℝ)
    {h : ℝ → ℝ} {L : NNReal} (hh : LipschitzWith L h) :
    ∃ xTStar ∈ unitCube d,
      IsMaxOn (fun xT ↦ gpValueFunction (productSEKernel θx θt) z y σNoise h (xT, T))
        (unitCube d) xTStar :=
  (isCompact_unitCube d).exists_isMaxOn (unitCube_nonempty d)
    (continuous_gpValueFunction_productSEKernel_of_lipschitz θx θt σNoise T z y hh).continuousOn

/-- Automatic inner maximizer attainment on `unitCube d` for the `2LPI` indicator utility under
`productSEKernel`. -/
theorem exists_isMaxOn_gpValueFunction_unitCube_indicatorImprovement
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (T ξ : ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (y : Fin n → ℝ) :
    ∃ xTStar ∈ unitCube d,
      IsMaxOn (fun xT ↦ gpValueFunction (productSEKernel θx θt) z y σNoise
        (indicatorImprovement ξ) (xT, T)) (unitCube d) xTStar :=
  (isCompact_unitCube d).exists_isMaxOn (unitCube_nonempty d)
    (continuous_gpValueFunction_productSEKernel_indicatorImprovement hθx hθt hσ T ξ z
      y).continuousOn

private lemma hAttain_unitCube_of_forall_exists
    (k : (EuclideanSpace ℝ (Fin d) × ℝ) → (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)
    (T σNoise : ℝ) (h : ℝ → ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (y : Fin n → ℝ)
    (tNext : ℝ) (yFantasy : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    (hex : ∀ x : EuclideanSpace ℝ (Fin d), ∀ j : Fin N, ∃ xTStar ∈ unitCube d,
      IsMaxOn (fun xT ↦ gpValueFunction k (appendObsPoint z (x, tNext))
        (appendObsVal y (yFantasy x j)) σNoise h (xT, T)) (unitCube d) xTStar) :
    ∀ x ∈ unitCube d, ∃ xF : Fin N → EuclideanSpace ℝ (Fin d), (∀ j, xF j ∈ unitCube d) ∧
      ∀ j, IsMaxOn (fun xT ↦ gpValueFunction k (appendObsPoint z (x, tNext))
        (appendObsVal y (yFantasy x j)) σNoise h (xT, T)) (unitCube d) (xF j) := fun x _ ↦ by
  choose xF hxF_mem hxF_max using fun j : Fin N ↦ hex x j
  exact ⟨xF, hxF_mem, hxF_max⟩

/-- One-shot fantasy optimization forward implication on `unitCube d` for `productSEKernel` and
any $L$-Lipschitz utility $h$, automatically discharging inner attainment. -/
theorem isMaxOn_oneShotLookaheadObj_imp_unitCube_of_lipschitz
    (θx θt T σNoise : ℝ) {h : ℝ → ℝ} {L : NNReal} (hh : LipschitzWith L h)
    (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (y : Fin n → ℝ) (tNext : ℝ)
    (yFantasy : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    {xStar : EuclideanSpace ℝ (Fin d)} {xFantasyStar : Fin N → EuclideanSpace ℝ (Fin d)}
    (hN : N ≠ 0) (hxStar : xStar ∈ unitCube d) (hxF : ∀ j : Fin N, xFantasyStar j ∈ unitCube d)
    (hOneShot : IsMaxOn (fun p ↦ oneShotLookaheadObj (productSEKernel θx θt) T σNoise h z y tNext
        yFantasy p.1 p.2)
      (unitCube d ×ˢ {xF : Fin N → EuclideanSpace ℝ (Fin d) | ∀ j, xF j ∈ unitCube d})
      (xStar, xFantasyStar)) :
    (∀ j : Fin N, IsMaxOn (fun xT ↦ gpValueFunction (productSEKernel θx θt)
        (appendObsPoint z (xStar, tNext)) (appendObsVal y (yFantasy xStar j)) σNoise h (xT, T))
        (unitCube d) (xFantasyStar j)) ∧
      IsMaxOn (fun x ↦ mcTwoStepLookaheadAcq (productSEKernel θx θt) (unitCube d) T σNoise h
        z y x tNext (yFantasy x)) (unitCube d) xStar :=
  isMaxOn_oneShotLookaheadObj_imp (productSEKernel θx θt) (unitCube d) T σNoise h z y tNext
    yFantasy hN hxStar hxF
    (hAttain_unitCube_of_forall_exists (productSEKernel θx θt) T σNoise h z y tNext yFantasy
      fun x j ↦ exists_isMaxOn_gpValueFunction_unitCube_of_lipschitz θx θt σNoise T
        (appendObsPoint z (x, tNext)) (appendObsVal y (yFantasy x j)) hh) hOneShot

/-- Exact one-shot fantasy optimization equivalence on `unitCube d` for `productSEKernel` and
any $L$-Lipschitz utility $h$, automatically discharging inner attainment. -/
theorem exists_isMaxOn_oneShotLookaheadObj_iff_unitCube_of_lipschitz
    (θx θt T σNoise : ℝ) {h : ℝ → ℝ} {L : NNReal} (hh : LipschitzWith L h)
    (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (y : Fin n → ℝ) (tNext : ℝ)
    (yFantasy : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    {xStar : EuclideanSpace ℝ (Fin d)} (hN : N ≠ 0) (hxStar : xStar ∈ unitCube d) :
    (∃ xFantasyStar : Fin N → EuclideanSpace ℝ (Fin d),
        (∀ j : Fin N, xFantasyStar j ∈ unitCube d) ∧
        IsMaxOn (fun p ↦ oneShotLookaheadObj (productSEKernel θx θt) T σNoise h z y tNext
            yFantasy p.1 p.2)
          (unitCube d ×ˢ {xF : Fin N → EuclideanSpace ℝ (Fin d) | ∀ j, xF j ∈ unitCube d})
          (xStar, xFantasyStar)) ↔
      IsMaxOn (fun x ↦ mcTwoStepLookaheadAcq (productSEKernel θx θt) (unitCube d) T σNoise h
        z y x tNext (yFantasy x)) (unitCube d) xStar :=
  exists_isMaxOn_oneShotLookaheadObj_iff (productSEKernel θx θt) (unitCube d) T σNoise h z y tNext
    yFantasy hN hxStar
    (hAttain_unitCube_of_forall_exists (productSEKernel θx θt) T σNoise h z y tNext yFantasy
      fun x j ↦ exists_isMaxOn_gpValueFunction_unitCube_of_lipschitz θx θt σNoise T
        (appendObsPoint z (x, tNext)) (appendObsVal y (yFantasy x j)) hh)

private lemma lipschitzWith_max_sub_zero (ξ : ℝ) :
    LipschitzWith 1 (fun yVal : ℝ ↦ max (yVal - ξ) 0) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    simpa [show (a - ξ) - (b - ξ) = a - b by ring] using abs_max_sub_max_le_abs (a - ξ) (b - ξ) 0

/-- Concrete `2LEY` specialization of `isMaxOn_oneShotLookaheadObj_imp` on `unitCube d`. -/
theorem isMaxOn_oneShotLookaheadObj_imp_unitCube_2LEY
    (θx θt T σNoise : ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (y : Fin n → ℝ) (tNext : ℝ)
    (yFantasy : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    {xStar : EuclideanSpace ℝ (Fin d)} {xFantasyStar : Fin N → EuclideanSpace ℝ (Fin d)}
    (hN : N ≠ 0) (hxStar : xStar ∈ unitCube d) (hxF : ∀ j : Fin N, xFantasyStar j ∈ unitCube d)
    (hOneShot : IsMaxOn (fun p ↦ oneShotLookaheadObj (productSEKernel θx θt) T σNoise
        (fun yVal ↦ yVal) z y tNext yFantasy p.1 p.2)
      (unitCube d ×ˢ {xF : Fin N → EuclideanSpace ℝ (Fin d) | ∀ j, xF j ∈ unitCube d})
      (xStar, xFantasyStar)) :
    (∀ j : Fin N, IsMaxOn (fun xT ↦ gpValueFunction (productSEKernel θx θt)
        (appendObsPoint z (xStar, tNext)) (appendObsVal y (yFantasy xStar j)) σNoise
        (fun yVal ↦ yVal) (xT, T)) (unitCube d) (xFantasyStar j)) ∧
      IsMaxOn (fun x ↦ mcTwoStepLookaheadAcq (productSEKernel θx θt) (unitCube d) T σNoise
        (fun yVal ↦ yVal) z y x tNext (yFantasy x)) (unitCube d) xStar :=
  isMaxOn_oneShotLookaheadObj_imp_unitCube_of_lipschitz θx θt T σNoise LipschitzWith.id z y tNext
    yFantasy hN hxStar hxF hOneShot

/-- Concrete `2LEY` specialization of `exists_isMaxOn_oneShotLookaheadObj_iff` on `unitCube d`. -/
theorem exists_isMaxOn_oneShotLookaheadObj_iff_unitCube_2LEY
    (θx θt T σNoise : ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (y : Fin n → ℝ) (tNext : ℝ)
    (yFantasy : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    {xStar : EuclideanSpace ℝ (Fin d)} (hN : N ≠ 0) (hxStar : xStar ∈ unitCube d) :
    (∃ xFantasyStar : Fin N → EuclideanSpace ℝ (Fin d),
        (∀ j : Fin N, xFantasyStar j ∈ unitCube d) ∧
        IsMaxOn (fun p ↦ oneShotLookaheadObj (productSEKernel θx θt) T σNoise
            (fun yVal ↦ yVal) z y tNext yFantasy p.1 p.2)
          (unitCube d ×ˢ {xF : Fin N → EuclideanSpace ℝ (Fin d) | ∀ j, xF j ∈ unitCube d})
          (xStar, xFantasyStar)) ↔
      IsMaxOn (fun x ↦ mcTwoStepLookaheadAcq (productSEKernel θx θt) (unitCube d) T σNoise
        (fun yVal ↦ yVal) z y x tNext (yFantasy x)) (unitCube d) xStar :=
  exists_isMaxOn_oneShotLookaheadObj_iff_unitCube_of_lipschitz θx θt T σNoise LipschitzWith.id
    z y tNext yFantasy hN hxStar

/-- Concrete `2LEI` specialization of `isMaxOn_oneShotLookaheadObj_imp` on `unitCube d`. -/
theorem isMaxOn_oneShotLookaheadObj_imp_unitCube_2LEI
    (θx θt T σNoise ξ : ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (y : Fin n → ℝ) (tNext : ℝ)
    (yFantasy : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    {xStar : EuclideanSpace ℝ (Fin d)} {xFantasyStar : Fin N → EuclideanSpace ℝ (Fin d)}
    (hN : N ≠ 0) (hxStar : xStar ∈ unitCube d) (hxF : ∀ j : Fin N, xFantasyStar j ∈ unitCube d)
    (hOneShot : IsMaxOn (fun p ↦ oneShotLookaheadObj (productSEKernel θx θt) T σNoise
        (fun yVal ↦ max (yVal - ξ) 0) z y tNext yFantasy p.1 p.2)
      (unitCube d ×ˢ {xF : Fin N → EuclideanSpace ℝ (Fin d) | ∀ j, xF j ∈ unitCube d})
      (xStar, xFantasyStar)) :
    (∀ j : Fin N, IsMaxOn (fun xT ↦ gpValueFunction (productSEKernel θx θt)
        (appendObsPoint z (xStar, tNext)) (appendObsVal y (yFantasy xStar j)) σNoise
        (fun yVal ↦ max (yVal - ξ) 0) (xT, T)) (unitCube d) (xFantasyStar j)) ∧
      IsMaxOn (fun x ↦ mcTwoStepLookaheadAcq (productSEKernel θx θt) (unitCube d) T σNoise
        (fun yVal ↦ max (yVal - ξ) 0) z y x tNext (yFantasy x)) (unitCube d) xStar :=
  isMaxOn_oneShotLookaheadObj_imp_unitCube_of_lipschitz θx θt T σNoise
    (lipschitzWith_max_sub_zero ξ) z y tNext yFantasy hN hxStar hxF hOneShot

/-- Concrete `2LEI` specialization of `exists_isMaxOn_oneShotLookaheadObj_iff` on `unitCube d`. -/
theorem exists_isMaxOn_oneShotLookaheadObj_iff_unitCube_2LEI
    (θx θt T σNoise ξ : ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (y : Fin n → ℝ) (tNext : ℝ)
    (yFantasy : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    {xStar : EuclideanSpace ℝ (Fin d)} (hN : N ≠ 0) (hxStar : xStar ∈ unitCube d) :
    (∃ xFantasyStar : Fin N → EuclideanSpace ℝ (Fin d),
        (∀ j : Fin N, xFantasyStar j ∈ unitCube d) ∧
        IsMaxOn (fun p ↦ oneShotLookaheadObj (productSEKernel θx θt) T σNoise
            (fun yVal ↦ max (yVal - ξ) 0) z y tNext yFantasy p.1 p.2)
          (unitCube d ×ˢ {xF : Fin N → EuclideanSpace ℝ (Fin d) | ∀ j, xF j ∈ unitCube d})
          (xStar, xFantasyStar)) ↔
      IsMaxOn (fun x ↦ mcTwoStepLookaheadAcq (productSEKernel θx θt) (unitCube d) T σNoise
        (fun yVal ↦ max (yVal - ξ) 0) z y x tNext (yFantasy x)) (unitCube d) xStar :=
  exists_isMaxOn_oneShotLookaheadObj_iff_unitCube_of_lipschitz θx θt T σNoise
    (lipschitzWith_max_sub_zero ξ) z y tNext yFantasy hN hxStar

/-- Concrete `2LPI` specialization of `isMaxOn_oneShotLookaheadObj_imp` on `unitCube d`. -/
theorem isMaxOn_oneShotLookaheadObj_imp_unitCube_2LPI
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (T ξ : ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (y : Fin n → ℝ) (tNext : ℝ)
    (yFantasy : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    {xStar : EuclideanSpace ℝ (Fin d)} {xFantasyStar : Fin N → EuclideanSpace ℝ (Fin d)}
    (hN : N ≠ 0) (hxStar : xStar ∈ unitCube d) (hxF : ∀ j : Fin N, xFantasyStar j ∈ unitCube d)
    (hOneShot : IsMaxOn (fun p ↦ oneShotLookaheadObj (productSEKernel θx θt) T σNoise
        (indicatorImprovement ξ) z y tNext yFantasy p.1 p.2)
      (unitCube d ×ˢ {xF : Fin N → EuclideanSpace ℝ (Fin d) | ∀ j, xF j ∈ unitCube d})
      (xStar, xFantasyStar)) :
    (∀ j : Fin N, IsMaxOn (fun xT ↦ gpValueFunction (productSEKernel θx θt)
        (appendObsPoint z (xStar, tNext)) (appendObsVal y (yFantasy xStar j)) σNoise
        (indicatorImprovement ξ) (xT, T)) (unitCube d) (xFantasyStar j)) ∧
      IsMaxOn (fun x ↦ mcTwoStepLookaheadAcq (productSEKernel θx θt) (unitCube d) T σNoise
        (indicatorImprovement ξ) z y x tNext (yFantasy x)) (unitCube d) xStar :=
  isMaxOn_oneShotLookaheadObj_imp (productSEKernel θx θt) (unitCube d) T σNoise
    (indicatorImprovement ξ) z y tNext yFantasy hN hxStar hxF
    (hAttain_unitCube_of_forall_exists (productSEKernel θx θt) T σNoise (indicatorImprovement ξ)
      z y tNext yFantasy fun x j ↦
        exists_isMaxOn_gpValueFunction_unitCube_indicatorImprovement hθx hθt hσ T ξ
          (appendObsPoint z (x, tNext)) (appendObsVal y (yFantasy x j))) hOneShot

/-- Concrete `2LPI` specialization of `exists_isMaxOn_oneShotLookaheadObj_iff` on `unitCube d`. -/
theorem exists_isMaxOn_oneShotLookaheadObj_iff_unitCube_2LPI
    {θx θt σNoise : ℝ} (hθx : θx ≠ 0) (hθt : θt ≠ 0) (hσ : σNoise ≠ 0)
    (T ξ : ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (y : Fin n → ℝ) (tNext : ℝ)
    (yFantasy : EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    {xStar : EuclideanSpace ℝ (Fin d)} (hN : N ≠ 0) (hxStar : xStar ∈ unitCube d) :
    (∃ xFantasyStar : Fin N → EuclideanSpace ℝ (Fin d),
        (∀ j : Fin N, xFantasyStar j ∈ unitCube d) ∧
        IsMaxOn (fun p ↦ oneShotLookaheadObj (productSEKernel θx θt) T σNoise
            (indicatorImprovement ξ) z y tNext yFantasy p.1 p.2)
          (unitCube d ×ˢ {xF : Fin N → EuclideanSpace ℝ (Fin d) | ∀ j, xF j ∈ unitCube d})
          (xStar, xFantasyStar)) ↔
      IsMaxOn (fun x ↦ mcTwoStepLookaheadAcq (productSEKernel θx θt) (unitCube d) T σNoise
        (indicatorImprovement ξ) z y x tNext (yFantasy x)) (unitCube d) xStar :=
  exists_isMaxOn_oneShotLookaheadObj_iff (productSEKernel θx θt) (unitCube d) T σNoise
    (indicatorImprovement ξ) z y tNext yFantasy hN hxStar
    (hAttain_unitCube_of_forall_exists (productSEKernel θx θt) T σNoise (indicatorImprovement ξ)
      z y tNext yFantasy fun x j ↦
        exists_isMaxOn_gpValueFunction_unitCube_indicatorImprovement hθx hθt hσ T ξ
          (appendObsPoint z (x, tNext)) (appendObsVal y (yFantasy x j)))

end CompactOneShot

end Papers.arxiv_2105_09824
