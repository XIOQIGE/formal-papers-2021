module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Moczurad, Piotr Zgliczyński,
   "Central configurations on the plane with $N$ heavy and $k$ light bodies", arXiv:2109.09110
   (v1), https://arxiv.org/abs/2109.09110, DOI: https://doi.org/10.1016/j.cnsns.2022.106533.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2109_09110.NormalizedCC

import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Restricted Potential, $(N + k)$-Body Splitting, Induced Potential, and Divided Differences

This module formalizes the restricted $(N + 1)$-body potential and its non-degenerate critical
points, the exact potential and residual decomposition of the $(N + k)$-body problem into heavy
and light subsystems, the quadratic-plus-Newtonian potential $\widetilde{W}$ induced around a
point for a light-body cluster, and the smooth rationalized divided-difference kernel for the
restricted gradient from Section 4.2 and Section 4.3 of Moczurad and Zgliczyński,
*Central configurations on the plane with $N$ heavy and $k$ light bodies* (`arXiv:2109.09110v1`).

## Main declarations

- `restrictedPotential`, `restrictedGrad`, `restrictedHessian`:
  restricted $(N + 1)$-body effective potential $V_{\mathrm{res}}(Q_N^m, p)$, its Euclidean
  gradient, and its self-adjoint Hessian operator, with linear-isometry and heavy-permutation
  invariances and Fréchet / joint $C^\omega$ regularity away from the heavy bodies
  (`hasFDerivAt_restrictedPotential`, `hasFDerivAt_restrictedGrad`,
  `contDiffAt_restrictedGrad_uncurry`).
- `IsRestrictedCC`, `IsNonDegenerateRestrictedCC`: relative normalized central
  configurations $x \in \mathrm{RE}(Q_N^m)$ of the restricted $(N + 1)$-body problem and their
  non-degeneracy, gradient/fixed-point characterizations, second-derivative characterization on
  complete spaces, and symmetry invariances.
- `lightInteractionPotential`, `isCollisionFree_append_iff`,
  `ccPotential_append`, `ccResidual_append_heavy`,
  `ccResidual_append_light`: decomposition
  $V(Q_N^m, P_k^\mu) = V(Q_N^m) + W(Q_N^m, P_k^\mu)$ and heavy/light residual splittings along
  `Fin.append`.
- `inducedPotential`, `inducedGrad`, `inducedResidual`,
  `IsInducedCC`, `IsNonDegenerateInducedCC`,
  `sum_smul_eq_zero_of_isInducedCC`, `barycenter_eq_zero_of_isInducedCC`:
  cluster potential $\widetilde{W}$ induced by $(Q_N^m, x)$, its variational calculus, smoothness,
  zero-barycenter law when `restrictedHessian m Q x` is injective, and linear-isometry and
  heavy-permutation invariances.
- `invCubeDiffQuot`, `restrictedGradDiffQuot`,
  `smul_restrictedGradDiffQuot`, `restrictedGradDiffQuot_zero`,
  `contDiffAt_restrictedGradDiffQuot_uncurry`: smooth rationalized divided-difference
  operator factoring $\nabla_p V_{\mathrm{res}}(Q, x + \delta w) - \nabla_p V_{\mathrm{res}}(Q, x)
  = \delta \, \mathrm{restrictedGradDiffQuot}(m, Q, x, w, \delta)$ with value
  $\mathrm{restrictedHessian}(m, Q, x)(w)$ at $\delta = 0$.

## Source correspondence

From `loc-pot-main.tex`:
- `` (Definition 3, ``,
  ``): `restrictedPotential`, `restrictedGrad`,
  `restrictedHessian`, `hasFDerivAt_restrictedPotential`,
  `hasFDerivAt_restrictedGrad`, `IsRestrictedCC`,
  `isRestrictedCC_iff_restrictedGrad_eq_zero`, `isRestrictedCC_iff_eq_sum`,
  `IsNonDegenerateRestrictedCC`,
  `isNonDegenerateRestrictedCC_iff_bijective_fderiv_fderiv`.
- Section 4.3 potential and force splitting (lines 985–1012, ``,
  ``): `lightInteractionPotential`,
  `isCollisionFree_append_iff`, `ccPotential_append`,
  `ccResidual_append_heavy`, `ccResidual_append_light`,
  `counterexample_ccResidual_append_light_plus_sign`.
- `` (Definition 4, ``) and ``:
  `inducedPotential`, `inducedGrad`, `inducedResidual`,
  `hasFDerivAt_inducedPotential`, `IsInducedCC`,
  `isInducedCC_iff_inducedResidual_eq_zero`,
  `isInducedCC_iff_inducedGrad_eq_zero`, `IsNonDegenerateInducedCC`,
  `isNonDegenerateInducedCC_iff_bijective_fderiv_inducedGrad`,
  `sum_smul_eq_zero_of_isInducedCC`, `barycenter_eq_zero_of_isInducedCC`.
- Section 4.3 Taylor/rescaling remainder (``, ``):
  `invCubeDiffQuot`, `restrictedGradDiffQuot`,
  `smul_restrictedGradDiffQuot`, `restrictedGradDiffQuot_zero`,
  `contDiffAt_restrictedGradDiffQuot_uncurry`.
- `` (Appendix A.8 planar equilateral benchmark):
  `restrictedHessian_twoBodyPrimary_equilateral`,
  `isNonDegenerateRestrictedCC_twoBodyPrimary_equilateral`.

## Formalization Notes

In Section 4.3 (line 1011 of `arXiv:2109.09110v1`), displayed equation ``
writes $+\sum_{i \neq j} \mu_i (p_j - p_i) / |p_j - p_i|^3$ inside $\partial W / \partial p_j$,
whereas differentiating $W$ in `(57)` (and rewriting `(4)`) gives
$-\sum_{i \neq j} \mu_i (p_j - p_i) / |p_j - p_i|^3 = \sum_{i \neq j} \mu_i (p_i - p_j) /
|p_j - p_i|^3$, i.e., `newtonianGrad μ P j`, matching `` in Section 5
(`counterexample_ccResidual_append_light_plus_sign` vs. `ccResidual_append_light`).
-/

public section

namespace Papers.arxiv_2109_09110

open Dynamics

open scoped InnerProductSpace

/-! ### Restricted $(N + 1)$-body potential, gradient, and Hessian -/

section RestrictedPotentialNormedGroup

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Effective potential $V_{\mathrm{res}}(Q_N^m, p) = \frac{1}{2}\|p\|^2 + \sum_{i=1}^N
\frac{m_i}{\|p - Q_i\|}$ for a test particle at $p \in E$ in the field of $N$ heavy bodies at
positions $Q_i$ with masses $m_i$. -/
noncomputable def restrictedPotential (m : Fin N → ℝ) (Q : Fin N → E) (p : E) : ℝ :=
  (1 / 2) * ‖p‖ ^ 2 + ∑ i : Fin N, m i / ‖p - Q i‖

lemma restrictedPotential_def (m : Fin N → ℝ) (Q : Fin N → E) (p : E) :
    restrictedPotential m Q p = (1 / 2) * ‖p‖ ^ 2 + ∑ i : Fin N, m i / ‖p - Q i‖ := by rfl

/-- Heavy-body permutation invariance of `restrictedPotential`. -/
@[simp, grind =]
theorem restrictedPotential_comp_equiv (σ : Equiv.Perm (Fin N)) (m : Fin N → ℝ) (Q : Fin N → E)
    (p : E) :
    restrictedPotential (m ∘ σ) (Q ∘ σ) p = restrictedPotential m Q p := by
  rw [restrictedPotential_def, restrictedPotential_def]
  congr 1
  simpa [Function.comp_apply] using Equiv.sum_comp σ (fun i ↦ m i / ‖p - Q i‖)

end RestrictedPotentialNormedGroup

section RestrictedPotentialLinearIsometry

variable {N : ℕ} {F E : Type*} [NormedAddCommGroup F] [Module ℝ F]
  [NormedAddCommGroup E] [Module ℝ E]

/-- Linear-isometry invariance of `restrictedPotential`. -/
@[simp, grind =]
theorem restrictedPotential_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin N → ℝ) (Q : Fin N → F)
    (p : F) :
    restrictedPotential m (ι ∘ Q) (ι p) = restrictedPotential m Q p := by
  rw [restrictedPotential_def, restrictedPotential_def, ι.norm_map]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Function.comp_apply, ← map_sub, ι.norm_map]

end RestrictedPotentialLinearIsometry

section RestrictedGradNormedSpace

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Euclidean gradient $\nabla_p V_{\mathrm{res}}(Q_N^m, p) = p - \sum_{i=1}^N
\frac{m_i}{\|p - Q_i\|^3}(p - Q_i)$ of the restricted $(N + 1)$-body potential with respect to the
light-body position $p$. -/
noncomputable def restrictedGrad (m : Fin N → ℝ) (Q : Fin N → E) (p : E) : E :=
  p - ∑ i : Fin N, (m i / ‖p - Q i‖ ^ 3) • (p - Q i)

lemma restrictedGrad_def (m : Fin N → ℝ) (Q : Fin N → E) (p : E) :
    restrictedGrad m Q p = p - ∑ i : Fin N, (m i / ‖p - Q i‖ ^ 3) • (p - Q i) := by rfl

/-- Heavy-body permutation invariance of `restrictedGrad`. -/
@[simp, grind =]
theorem restrictedGrad_comp_equiv (σ : Equiv.Perm (Fin N)) (m : Fin N → ℝ) (Q : Fin N → E)
    (p : E) :
    restrictedGrad (m ∘ σ) (Q ∘ σ) p = restrictedGrad m Q p := by
  rw [restrictedGrad_def, restrictedGrad_def]
  congr 1
  simpa [Function.comp_apply] using Equiv.sum_comp σ (fun i ↦ (m i / ‖p - Q i‖ ^ 3) • (p - Q i))

end RestrictedGradNormedSpace

section RestrictedGradLinearIsometry

variable {N : ℕ} {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear-isometry equivariance of `restrictedGrad`. -/
@[simp, grind =]
theorem restrictedGrad_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin N → ℝ) (Q : Fin N → F)
    (p : F) :
    restrictedGrad m (ι ∘ Q) (ι p) = ι (restrictedGrad m Q p) := by
  rw [restrictedGrad_def, restrictedGrad_def, map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Function.comp_apply, ← map_sub, ι.norm_map, map_smul]

end RestrictedGradLinearIsometry

section RestrictedHessianAndCalculus

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Self-adjoint Hessian operator $\nabla_p^2 V_{\mathrm{res}}(Q_N^m, p) : E \to_L E$ of the
restricted $(N + 1)$-body potential at $p$, sending $v$ to
$v - \sum_{i=1}^N \left(\frac{m_i}{\|p - Q_i\|^3} v -
\frac{3 m_i \langle p - Q_i, v \rangle}{\|p - Q_i\|^5}(p - Q_i)\right)$. -/
noncomputable def restrictedHessian (m : Fin N → ℝ) (Q : Fin N → E) (p : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E -
    ∑ i : Fin N,
      ((m i / ‖p - Q i‖ ^ 3) • ContinuousLinearMap.id ℝ E -
        ((3 * m i / ‖p - Q i‖ ^ 5) • innerSL ℝ (p - Q i)).smulRight (p - Q i))

lemma restrictedHessian_def (m : Fin N → ℝ) (Q : Fin N → E) (p : E) :
    restrictedHessian m Q p = ContinuousLinearMap.id ℝ E - ∑ i : Fin N,
      ((m i / ‖p - Q i‖ ^ 3) • ContinuousLinearMap.id ℝ E -
        ((3 * m i / ‖p - Q i‖ ^ 5) • innerSL ℝ (p - Q i)).smulRight (p - Q i)) := by rfl

@[simp, grind =]
lemma restrictedHessian_apply (m : Fin N → ℝ) (Q : Fin N → E) (p v : E) :
    restrictedHessian m Q p v = v - ∑ i : Fin N, ((m i / ‖p - Q i‖ ^ 3) • v -
      (3 * m i * ⟪p - Q i, v⟫_ℝ / ‖p - Q i‖ ^ 5) • (p - Q i)) := by
  rw [restrictedHessian_def]
  simp only [sub_apply, ContinuousLinearMap.id_apply, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_mul_eq_mul_div]

/-- Self-adjointness $\langle H u, v \rangle = \langle u, H v \rangle$ of
`restrictedHessian`. -/
theorem inner_restrictedHessian_left (m : Fin N → ℝ) (Q : Fin N → E) (p u v : E) :
    ⟪restrictedHessian m Q p u, v⟫_ℝ = ⟪u, restrictedHessian m Q p v⟫_ℝ := by
  rw [restrictedHessian_apply, restrictedHessian_apply, inner_sub_left, inner_sub_right, sum_inner,
    inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm u (p - Q i)]
  ring

/-- Heavy-body permutation invariance of `restrictedHessian`. -/
@[simp, grind =]
theorem restrictedHessian_comp_equiv (σ : Equiv.Perm (Fin N)) (m : Fin N → ℝ) (Q : Fin N → E)
    (p : E) :
    restrictedHessian (m ∘ σ) (Q ∘ σ) p = restrictedHessian m Q p := by
  ext v
  rw [restrictedHessian_apply, restrictedHessian_apply]
  congr 1
  exact Equiv.sum_comp σ fun i ↦
    (m i / ‖p - Q i‖ ^ 3) • v - (3 * m i * ⟪p - Q i, v⟫_ℝ / ‖p - Q i‖ ^ 5) • (p - Q i)

/-- **Fréchet derivative of `restrictedPotential`** away from the heavy bodies: whenever
$p \ne Q_i$ for every $i$, $D_p V_{\mathrm{res}}(Q, p)(v) =
\langle \nabla_p V_{\mathrm{res}}(Q, p), v \rangle$. -/
theorem hasFDerivAt_restrictedPotential (m : Fin N → ℝ) {Q : Fin N → E} {p : E}
    (hp : ∀ i, p ≠ Q i) :
    HasFDerivAt (restrictedPotential m Q) (innerSL ℝ (restrictedGrad m Q p)) p := by
  have hquad : HasFDerivAt (fun y : E ↦ (1 / 2) * ‖y‖ ^ 2) (innerSL ℝ p) p := by
    refine ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    ring
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasFDerivAt (fun y : E ↦ m i / ‖y - Q i‖)
        ((-(m i / ‖p - Q i‖ ^ 3)) • innerSL ℝ (p - Q i)) p := fun i _ ↦ by
    have hsub : p - Q i ≠ 0 := sub_ne_zero.mpr (hp i)
    have hinv := ((hasDerivAt_inv (norm_ne_zero_iff.mpr hsub)).comp_hasFDerivAt (p - Q i)
      (TauCeti.hasFDerivAt_norm_of_ne hsub)).comp p ((hasFDerivAt_id p).sub_const (Q i))
    refine (hinv.const_mul (m i)).congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp [div_eq_mul_inv]) |>.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, smul_eq_mul]; field_simp
  refine (hquad.add (HasFDerivAt.sum hterm)).congr_of_eventuallyEq
    (.of_forall fun y ↦ by simp [restrictedPotential_def]) |>.congr_fderiv ?_
  ext v
  simp only [add_apply, sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, restrictedGrad_def]
  rw [inner_sub_left, sum_inner]
  simp only [real_inner_smul_left, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Fréchet derivative of `restrictedPotential` away from the heavy bodies. -/
theorem fderiv_restrictedPotential (m : Fin N → ℝ) {Q : Fin N → E} {p : E} (hp : ∀ i, p ≠ Q i) :
    fderiv ℝ (restrictedPotential m Q) p = innerSL ℝ (restrictedGrad m Q p) :=
  (hasFDerivAt_restrictedPotential m hp).fderiv

/-- Evaluation of `fderiv ℝ (restrictedPotential m Q) p` on direction $v$ away from the heavy
bodies. -/
theorem fderiv_restrictedPotential_apply (m : Fin N → ℝ) {Q : Fin N → E} {p : E}
    (hp : ∀ i, p ≠ Q i) (v : E) :
    fderiv ℝ (restrictedPotential m Q) p v = ⟪restrictedGrad m Q p, v⟫_ℝ := by
  rw [fderiv_restrictedPotential m hp, innerSL_apply_apply]

private lemma hasFDerivAt_inv_norm_cube_smul {u : E} (hu : u ≠ 0) :
    HasFDerivAt (fun z : E ↦ (‖z‖ ^ 3)⁻¹ • z)
      ((‖u‖ ^ 3)⁻¹ • ContinuousLinearMap.id ℝ E -
        ((3 / ‖u‖ ^ 5) • innerSL ℝ u).smulRight u) u := by
  have hpow : HasDerivAt (fun r : ℝ ↦ (r ^ 3)⁻¹) (-(3 * ‖u‖ ^ 2) / (‖u‖ ^ 3) ^ 2) ‖u‖ :=
    (hasDerivAt_pow 3 ‖u‖).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr hu))
  have hscalar : HasFDerivAt (fun z : E ↦ (‖z‖ ^ 3)⁻¹) ((-3 / ‖u‖ ^ 5) • innerSL ℝ u) u := by
    refine (hpow.comp_hasFDerivAt u (TauCeti.hasFDerivAt_norm_of_ne hu)).congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; field_simp
  refine (hscalar.smul (hasFDerivAt_id u)).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, id_eq]
  rw [show -3 / ‖u‖ ^ 5 * ⟪u, v⟫_ℝ = -(3 / ‖u‖ ^ 5 * ⟪u, v⟫_ℝ) by ring, neg_smul,
    ← sub_eq_add_neg]

/-- **Fréchet derivative of `restrictedGrad`** away from the heavy bodies: whenever
$p \ne Q_i$ for every $i$, $D_p(\nabla_p V_{\mathrm{res}})(Q, p) =
\mathrm{restrictedHessian}(m, Q, p)$. -/
theorem hasFDerivAt_restrictedGrad (m : Fin N → ℝ) {Q : Fin N → E} {p : E} (hp : ∀ i, p ≠ Q i) :
    HasFDerivAt (restrictedGrad m Q) (restrictedHessian m Q p) p := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasFDerivAt (fun y : E ↦ (m i / ‖y - Q i‖ ^ 3) • (y - Q i))
        ((m i / ‖p - Q i‖ ^ 3) • ContinuousLinearMap.id ℝ E -
          ((3 * m i / ‖p - Q i‖ ^ 5) • innerSL ℝ (p - Q i)).smulRight (p - Q i)) p := by
    intro i _
    have hsub : p - Q i ≠ 0 := sub_ne_zero.mpr (hp i)
    have hc := ((hasFDerivAt_inv_norm_cube_smul hsub).const_smul (m i)).comp p
      ((hasFDerivAt_id p).sub_const (Q i))
    refine hc.congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp [div_eq_mul_inv, mul_smul]) |>.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      smul_eq_mul, div_eq_mul_inv]
    module
  refine ((hasFDerivAt_id p).sub (HasFDerivAt.sum hterm)).congr_of_eventuallyEq
    (.of_forall fun y ↦ by simp [restrictedGrad_def]) |>.congr_fderiv rfl

/-- Fréchet derivative of `restrictedGrad` away from the heavy bodies. -/
theorem fderiv_restrictedGrad (m : Fin N → ℝ) {Q : Fin N → E} {p : E} (hp : ∀ i, p ≠ Q i) :
    fderiv ℝ (restrictedGrad m Q) p = restrictedHessian m Q p :=
  (hasFDerivAt_restrictedGrad m hp).fderiv

/-- Joint smoothness ($C^\omega$ / `ContDiffAt ℝ ⊤`) of `(Q, p) ↦ restrictedGrad m Q p` on the open
domain `{ qp : (Fin N → E) × E | ∀ i, qp.2 ≠ qp.1 i }` away from collisions with the heavy
bodies. -/
theorem contDiffAt_restrictedGrad_uncurry (m : Fin N → ℝ) {qp : (Fin N → E) × E}
    (hqp : ∀ i, qp.2 ≠ qp.1 i) :
    ContDiffAt ℝ ⊤ (Function.uncurry (restrictedGrad m)) qp := by
  have hp : ContDiffAt ℝ ⊤ (fun z : (Fin N → E) × E ↦ z.2) qp := contDiffAt_snd
  have hsum : ContDiffAt ℝ ⊤
      (fun z : (Fin N → E) × E ↦ ∑ i : Fin N, (m i / ‖z.2 - z.1 i‖ ^ 3) • (z.2 - z.1 i)) qp := by
    refine ContDiffAt.sum fun i _ ↦ ?_
    have hQi : ContDiffAt ℝ ⊤ (fun z : (Fin N → E) × E ↦ z.1 i) qp :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) i).contDiff.contDiffAt.comp qp
        contDiffAt_fst
    have hdiff : ContDiffAt ℝ ⊤ (fun z : (Fin N → E) × E ↦ z.2 - z.1 i) qp := hp.sub hQi
    have hsub : qp.2 - qp.1 i ≠ 0 := sub_ne_zero.mpr (hqp i)
    have hnorm : ContDiffAt ℝ ⊤ (fun z : (Fin N → E) × E ↦ ‖z.2 - z.1 i‖) qp :=
      hdiff.norm ℝ hsub
    have hcoef : ContDiffAt ℝ ⊤ (fun z : (Fin N → E) × E ↦ m i / ‖z.2 - z.1 i‖ ^ 3) qp :=
      contDiffAt_const.div (hnorm.pow 3) (pow_ne_zero 3 (norm_ne_zero_iff.mpr hsub))
    exact hcoef.smul hdiff
  exact (hp.sub hsum).congr_of_eventuallyEq (.of_forall fun z ↦ rfl)

/-- Smoothness ($C^\omega$ / `ContDiffAt ℝ ⊤`) of `restrictedGrad m Q` at $p$ away from the heavy
bodies. -/
theorem contDiffAt_restrictedGrad (m : Fin N → ℝ) {Q : Fin N → E} {p : E} (hp : ∀ i, p ≠ Q i) :
    ContDiffAt ℝ ⊤ (restrictedGrad m Q) p :=
  (contDiffAt_restrictedGrad_uncurry m (qp := (Q, p)) hp).comp p
    (contDiffAt_const.prodMk contDiffAt_id)

/-- Joint smoothness ($C^\omega$ / `ContDiffAt ℝ ⊤`) of `(Q, x, v) ↦ restrictedHessian m Q x v`
away from collisions between $x$ and the heavy bodies $Q_i$. -/
theorem contDiffAt_restrictedHessian_uncurry (m : Fin N → ℝ) {qxv : (Fin N → E) × E × E}
    (hx : ∀ i, qxv.2.1 ≠ qxv.1 i) :
    ContDiffAt ℝ ⊤ (fun z : (Fin N → E) × E × E ↦ restrictedHessian m z.1 z.2.1 z.2.2) qxv := by
  have hx_cd : ContDiffAt ℝ ⊤ (fun z : (Fin N → E) × E × E ↦ z.2.1) qxv :=
    contDiffAt_fst.comp qxv contDiffAt_snd
  have hv_cd : ContDiffAt ℝ ⊤ (fun z : (Fin N → E) × E × E ↦ z.2.2) qxv :=
    contDiffAt_snd.comp qxv contDiffAt_snd
  have hsum : ContDiffAt ℝ ⊤ (fun z : (Fin N → E) × E × E ↦
      ∑ i : Fin N, ((m i / ‖z.2.1 - z.1 i‖ ^ 3) • z.2.2 -
        (3 * m i * ⟪z.2.1 - z.1 i, z.2.2⟫_ℝ / ‖z.2.1 - z.1 i‖ ^ 5) • (z.2.1 - z.1 i))) qxv := by
    refine ContDiffAt.sum fun i _ ↦ ?_
    have hQi : ContDiffAt ℝ ⊤ (fun z : (Fin N → E) × E × E ↦ z.1 i) qxv :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) i).contDiff.contDiffAt.comp qxv
        contDiffAt_fst
    have hd : ContDiffAt ℝ ⊤ (fun z : (Fin N → E) × E × E ↦ z.2.1 - z.1 i) qxv := hx_cd.sub hQi
    have hsub : qxv.2.1 - qxv.1 i ≠ 0 := sub_ne_zero.mpr (hx i)
    have hn : ContDiffAt ℝ ⊤ (fun z : (Fin N → E) × E × E ↦ ‖z.2.1 - z.1 i‖) qxv :=
      hd.norm ℝ hsub
    have hne : ‖qxv.2.1 - qxv.1 i‖ ≠ 0 := norm_ne_zero_iff.mpr hsub
    have hc1 : ContDiffAt ℝ ⊤ (fun z : (Fin N → E) × E × E ↦ m i / ‖z.2.1 - z.1 i‖ ^ 3) qxv :=
      contDiffAt_const.div (hn.pow 3) (pow_ne_zero 3 hne)
    have hc2 : ContDiffAt ℝ ⊤ (fun z : (Fin N → E) × E × E ↦
        3 * m i * ⟪z.2.1 - z.1 i, z.2.2⟫_ℝ / ‖z.2.1 - z.1 i‖ ^ 5) qxv :=
      (contDiffAt_const.mul (hd.inner ℝ hv_cd)).div (hn.pow 5) (pow_ne_zero 5 hne)
    exact (hc1.smul hv_cd).sub (hc2.smul hd)
  exact (hv_cd.sub hsum).congr_of_eventuallyEq
    (.of_forall fun z ↦ restrictedHessian_apply m z.1 z.2.1 z.2.2)

end RestrictedHessianAndCalculus

section RestrictedHessianLinearIsometry

variable {N : ℕ} {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear-isometry equivariance of `restrictedHessian`. -/
@[grind =]
theorem restrictedHessian_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin N → ℝ) (Q : Fin N → F)
    (p v : F) :
    restrictedHessian m (ι ∘ Q) (ι p) (ι v) = ι (restrictedHessian m Q p v) := by
  rw [restrictedHessian_apply, restrictedHessian_apply, map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, ← map_sub, ι.norm_map, ι.inner_map_map, ← map_smul]

/-- Conjugation of `restrictedHessian` by a real linear isometric equivalence. -/
theorem restrictedHessian_comp_linearIsometryEquiv_apply (ι : F ≃ₗᵢ[ℝ] E) (m : Fin N → ℝ)
    (Q : Fin N → F) (p : F) (w : E) :
    restrictedHessian m (ι ∘ Q) (ι p) w = ι (restrictedHessian m Q p (ι.symm w)) := by
  have hw : w = ι (ι.symm w) := (ι.apply_symm_apply w).symm
  nth_rw 1 [hw]
  exact restrictedHessian_comp_linearIsometry ι.toLinearIsometry m Q p (ι.symm w)

end RestrictedHessianLinearIsometry

/-! ### Relative normalized central configurations in the restricted $(N + 1)$-body problem -/

section RestrictedCentralConfig

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A point $x \in E$ is a **relative normalized central configuration in the restricted
$(N + 1)$-body problem** for heavy-body configuration $(m, Q)$, written $x \in \mathrm{RE}(Q_N^m)$,
if $x$ avoids all heavy bodies ($x \ne Q_i$ for every $i$) and is a critical point of
`restrictedPotential m Q`. -/
def IsRestrictedCC (m : Fin N → ℝ) (Q : Fin N → E) (x : E) : Prop :=
  (∀ i, x ≠ Q i) ∧ fderiv ℝ (restrictedPotential m Q) x = 0

lemma isRestrictedCC_def (m : Fin N → ℝ) (Q : Fin N → E) (x : E) :
    IsRestrictedCC m Q x = ((∀ i, x ≠ Q i) ∧ fderiv ℝ (restrictedPotential m Q) x = 0) := by rfl

@[simp, grind =]
lemma isRestrictedCC_iff {m : Fin N → ℝ} {Q : Fin N → E} {x : E} :
    IsRestrictedCC m Q x ↔ (∀ i, x ≠ Q i) ∧ fderiv ℝ (restrictedPotential m Q) x = 0 := by rfl

lemma IsRestrictedCC.ne_heavy {m : Fin N → ℝ} {Q : Fin N → E} {x : E} (hx : IsRestrictedCC m Q x)
    (i : Fin N) : x ≠ Q i := hx.1 i

lemma IsRestrictedCC.fderiv_eq_zero {m : Fin N → ℝ} {Q : Fin N → E} {x : E}
    (hx : IsRestrictedCC m Q x) : fderiv ℝ (restrictedPotential m Q) x = 0 := hx.2

/-- **Gradient characterization** of `IsRestrictedCC`: $x \in \mathrm{RE}(Q_N^m)$ if and
only if $x$ avoids every heavy body $Q_i$ and `restrictedGrad m Q x = 0`. -/
theorem isRestrictedCC_iff_restrictedGrad_eq_zero {m : Fin N → ℝ} {Q : Fin N → E} {x : E} :
    IsRestrictedCC m Q x ↔ (∀ i, x ≠ Q i) ∧ restrictedGrad m Q x = 0 := by
  rw [isRestrictedCC_iff]
  refine and_congr_right fun hx ↦ ?_
  rw [fderiv_restrictedPotential m hx]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hv : (innerSL ℝ (restrictedGrad m Q x)) (restrictedGrad m Q x) = 0 := by simp [h]
  rwa [innerSL_apply_apply, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hv

lemma IsRestrictedCC.restrictedGrad_eq_zero {m : Fin N → ℝ} {Q : Fin N → E} {x : E}
    (hx : IsRestrictedCC m Q x) : restrictedGrad m Q x = 0 :=
  (isRestrictedCC_iff_restrictedGrad_eq_zero.mp hx).2

/-- **Fixed-point sum characterization** of `IsRestrictedCC`: $x \in \mathrm{RE}(Q_N^m)$
if and only if $x \ne Q_i$ for all $i$ and
$x = \sum_{i=1}^N \frac{m_i}{\|x - Q_i\|^3}(x - Q_i)$. -/
theorem isRestrictedCC_iff_eq_sum {m : Fin N → ℝ} {Q : Fin N → E} {x : E} :
    IsRestrictedCC m Q x ↔
      (∀ i, x ≠ Q i) ∧ x = ∑ i : Fin N, (m i / ‖x - Q i‖ ^ 3) • (x - Q i) := by
  rw [isRestrictedCC_iff_restrictedGrad_eq_zero, restrictedGrad_def, sub_eq_zero]

/-- Heavy-body permutation invariance of `IsRestrictedCC`. -/
@[grind =]
theorem isRestrictedCC_comp_equiv_iff (σ : Equiv.Perm (Fin N)) {m : Fin N → ℝ} {Q : Fin N → E}
    {x : E} : IsRestrictedCC (m ∘ σ) (Q ∘ σ) x ↔ IsRestrictedCC m Q x := by
  rw [isRestrictedCC_iff_restrictedGrad_eq_zero, isRestrictedCC_iff_restrictedGrad_eq_zero,
    restrictedGrad_comp_equiv]
  refine and_congr_left fun _ ↦ ⟨fun h i ↦ ?_, fun h i ↦ h (σ i)⟩
  simpa [Function.comp_apply] using h (σ.symm i)

/-- A relative normalized central configuration $x \in \mathrm{RE}(Q_N^m)$ of the restricted
$(N + 1)$-body problem is **non-degenerate** if its Hessian `restrictedHessian m Q x` is bijective
on $E$. -/
def IsNonDegenerateRestrictedCC (m : Fin N → ℝ) (Q : Fin N → E) (x : E) : Prop :=
  IsRestrictedCC m Q x ∧ Function.Bijective (restrictedHessian m Q x)

lemma isNonDegenerateRestrictedCC_def (m : Fin N → ℝ) (Q : Fin N → E) (x : E) :
    IsNonDegenerateRestrictedCC m Q x =
      (IsRestrictedCC m Q x ∧ Function.Bijective (restrictedHessian m Q x)) := by rfl

@[simp, grind =]
lemma isNonDegenerateRestrictedCC_iff {m : Fin N → ℝ} {Q : Fin N → E} {x : E} :
    IsNonDegenerateRestrictedCC m Q x ↔
      IsRestrictedCC m Q x ∧ Function.Bijective (restrictedHessian m Q x) := by rfl

lemma IsNonDegenerateRestrictedCC.isRestrictedCC {m : Fin N → ℝ} {Q : Fin N → E} {x : E}
    (hx : IsNonDegenerateRestrictedCC m Q x) : IsRestrictedCC m Q x := hx.1

lemma IsNonDegenerateRestrictedCC.bijective_restrictedHessian {m : Fin N → ℝ} {Q : Fin N → E}
    {x : E} (hx : IsNonDegenerateRestrictedCC m Q x) :
    Function.Bijective (restrictedHessian m Q x) := hx.2

/-- On a complete real inner-product space, `IsNonDegenerateRestrictedCC` is equivalent to
`IsRestrictedCC m Q x` together with bijectivity of the second Fréchet derivative
`fderiv ℝ (fun p ↦ fderiv ℝ (restrictedPotential m Q) p) x : E →L[ℝ] (E →L[ℝ] ℝ)`. -/
theorem isNonDegenerateRestrictedCC_iff_bijective_fderiv_fderiv [CompleteSpace E] {m : Fin N → ℝ}
    {Q : Fin N → E} {x : E} :
    IsNonDegenerateRestrictedCC m Q x ↔
      IsRestrictedCC m Q x ∧
        Function.Bijective (fderiv ℝ (fun p ↦ fderiv ℝ (restrictedPotential m Q) p) x) := by
  rw [isNonDegenerateRestrictedCC_iff]
  refine and_congr_right fun hx ↦ ?_
  have hopen : IsOpen {p : E | ∀ i, p ≠ Q i} := by
    have heq : {p : E | ∀ i, p ≠ Q i} = ⋂ i : Fin N, {Q i}ᶜ := by ext p; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun _ ↦ isOpen_compl_singleton
  have hev : (fun p ↦ fderiv ℝ (restrictedPotential m Q) p) =ᶠ[nhds x]
      fun p ↦ (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (restrictedGrad m Q p) := by
    filter_upwards [hopen.mem_nhds hx.ne_heavy] with p hp
    exact fderiv_restrictedPotential m hp
  have hfd : HasFDerivAt (fun p ↦ fderiv ℝ (restrictedPotential m Q) p)
      ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp (restrictedHessian m Q x)) x :=
    (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt).comp x
      (hasFDerivAt_restrictedGrad m hx.ne_heavy)).congr_of_eventuallyEq hev
  have hiso : Function.Bijective (innerSL ℝ : E → E →L[ℝ] ℝ) := by
    have heq : (innerSL ℝ : E → E →L[ℝ] ℝ) = ⇑(InnerProductSpace.toDual ℝ E) := by
      ext y v; rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ E).bijective
  rw [hfd.fderiv]
  change _ ↔ Function.Bijective ((innerSL ℝ : E → E →L[ℝ] ℝ) ∘ ⇑(restrictedHessian m Q x))
  exact ⟨fun h ↦ hiso.comp h, fun h ↦
    ⟨fun u v huv ↦ h.1 (congr_arg (innerSL ℝ : E → E →L[ℝ] ℝ) huv),
      fun w ↦ by
        obtain ⟨u, hu⟩ := h.2 ((innerSL ℝ : E → E →L[ℝ] ℝ) w)
        exact ⟨u, hiso.1 hu⟩⟩⟩

/-- Heavy-body permutation invariance of `IsNonDegenerateRestrictedCC`. -/
@[grind =]
theorem isNonDegenerateRestrictedCC_comp_equiv_iff (σ : Equiv.Perm (Fin N)) {m : Fin N → ℝ}
    {Q : Fin N → E} {x : E} :
    IsNonDegenerateRestrictedCC (m ∘ σ) (Q ∘ σ) x ↔ IsNonDegenerateRestrictedCC m Q x := by
  rw [isNonDegenerateRestrictedCC_iff, isNonDegenerateRestrictedCC_iff,
    isRestrictedCC_comp_equiv_iff, restrictedHessian_comp_equiv]

end RestrictedCentralConfig

section RestrictedCCLinearIsometry

variable {N : ℕ} {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear-isometry invariance of `IsRestrictedCC`. -/
@[grind =]
theorem isRestrictedCC_comp_linearIsometry_iff (ι : F →ₗᵢ[ℝ] E) {m : Fin N → ℝ} {Q : Fin N → F}
    {x : F} :
    IsRestrictedCC m (ι ∘ Q) (ι x) ↔ IsRestrictedCC m Q x := by
  simp only [isRestrictedCC_iff_restrictedGrad_eq_zero, Function.comp_apply, ι.injective.ne_iff,
    restrictedGrad_comp_linearIsometry, map_eq_zero_iff ι ι.injective]

/-- Linear-isometric-equivalence invariance of `IsNonDegenerateRestrictedCC`. -/
@[grind =]
theorem isNonDegenerateRestrictedCC_comp_linearIsometry_iff (ι : F ≃ₗᵢ[ℝ] E) {m : Fin N → ℝ}
    {Q : Fin N → F} {x : F} :
    IsNonDegenerateRestrictedCC m (ι ∘ Q) (ι x) ↔ IsNonDegenerateRestrictedCC m Q x := by
  have hiso : IsRestrictedCC m (ι ∘ Q) (ι x) ↔ IsRestrictedCC m Q x :=
    isRestrictedCC_comp_linearIsometry_iff ι.toLinearIsometry
  rw [isNonDegenerateRestrictedCC_iff, isNonDegenerateRestrictedCC_iff, hiso]
  refine and_congr_right fun _ ↦ ?_
  have hfun : (⇑(restrictedHessian m (ι ∘ Q) (ι x)) : E → E) =
      ⇑ι ∘ ⇑(restrictedHessian m Q x) ∘ ⇑ι.symm :=
    funext (restrictedHessian_comp_linearIsometryEquiv_apply ι m Q x)
  have hback : (⇑ι.symm ∘ (⇑ι ∘ ⇑(restrictedHessian m Q x) ∘ ⇑ι.symm)) ∘ ⇑ι =
      ⇑(restrictedHessian m Q x) :=
    funext fun v ↦ by simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [hfun]
  exact ⟨fun h ↦ hback ▸ (ι.symm.bijective.comp h).comp ι.bijective,
    fun h ↦ (ι.bijective.comp h).comp ι.symm.bijective⟩

end RestrictedCCLinearIsometry

/-! ### $(N + k)$-body potential and residual decomposition along `Fin.append` -/

section AppendDecomposition

variable {N k : ℕ}

/-- Collision-free characterization of an appended $(N + k)$-body configuration `Fin.append Q P`:
heavy bodies are pairwise distinct, light bodies are pairwise distinct, and no heavy body coincides
with any light body. -/
theorem isCollisionFree_append_iff {E : Type*} {Q : Fin N → E} {P : Fin k → E} :
    IsCollisionFree (Fin.append Q P) ↔
      IsCollisionFree Q ∧ IsCollisionFree P ∧ ∀ i j, Q i ≠ P j := by
  rw [isCollisionFree_iff, isCollisionFree_iff, isCollisionFree_iff]
  refine ⟨fun h ↦ ⟨fun i₁ i₂ hi ↦ ?_, fun j₁ j₂ hj ↦ ?_, fun i j ↦ ?_⟩,
    fun ⟨hQ, hP, hQP⟩ a b hab ↦ ?_⟩
  · simpa [Fin.append_left] using h (Fin.castAdd k i₁) (Fin.castAdd k i₂)
      (fun heq ↦ hi (Fin.ext (by simpa only [Fin.ext_iff, Fin.val_castAdd] using heq)))
  · simpa [Fin.append_right] using h (Fin.natAdd N j₁) (Fin.natAdd N j₂) (fun heq ↦
      hj (Fin.ext (by simpa only [Fin.ext_iff, Fin.val_natAdd, add_right_inj] using heq)))
  · simpa [Fin.append_left, Fin.append_right] using h (Fin.castAdd k i) (Fin.natAdd N j)
      (by simp [Fin.ext_iff]; omega)
  · refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun i₂ hi ↦ ?_) (fun j _ ↦ ?_) b)
      (fun j₁ ↦ Fin.addCases (fun i _ ↦ ?_) (fun j₂ hj ↦ ?_) b) a hab
    · simpa [Fin.append_left] using hQ i₁ i₂ (fun heq ↦ hi (heq ▸ rfl))
    · simpa [Fin.append_left, Fin.append_right] using hQP i₁ j
    · simpa [Fin.append_left, Fin.append_right] using (hQP i j₁).symm
    · simpa [Fin.append_right] using hP j₁ j₂ (fun heq ↦ hj (heq ▸ rfl))

section LightInteractionNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Light-body and heavy-light interaction potential
$W(Q_N^m, P_k^\mu) = \sum_{j=1}^k \mu_j V_{\mathrm{res}}(Q_N^m, P_j) + U_k(\mu, P)$ separating out
all light-body terms of the $(N + k)$-body effective potential. -/
noncomputable def lightInteractionPotential (m : Fin N → ℝ) (Q : Fin N → E)
    (μ : Fin k → ℝ) (P : Fin k → E) : ℝ :=
  (∑ j : Fin k, μ j * restrictedPotential m Q (P j)) + newtonianPotential μ P

lemma lightInteractionPotential_def (m : Fin N → ℝ) (Q : Fin N → E)
    (μ : Fin k → ℝ) (P : Fin k → E) :
    lightInteractionPotential m Q μ P =
      (∑ j : Fin k, μ j * restrictedPotential m Q (P j)) + newtonianPotential μ P := by rfl

/-- Heavy-body permutation invariance of `lightInteractionPotential`. -/
@[simp, grind =]
theorem lightInteractionPotential_comp_equiv (σ : Equiv.Perm (Fin N)) (m : Fin N → ℝ)
    (Q : Fin N → E) (μ : Fin k → ℝ) (P : Fin k → E) :
    lightInteractionPotential (m ∘ σ) (Q ∘ σ) μ P = lightInteractionPotential m Q μ P := by
  simp only [lightInteractionPotential_def, restrictedPotential_comp_equiv]

/-- Decomposition of `Dynamics.newtonianPotential` into heavy-heavy, heavy-light, and light-light
pairwise gravitational interactions along `Fin.append`. -/
theorem newtonianPotential_append (m : Fin N → ℝ) (Q : Fin N → E) (μ : Fin k → ℝ)
    (P : Fin k → E) :
    newtonianPotential (Fin.append m μ) (Fin.append Q P) =
      newtonianPotential m Q + (∑ i : Fin N, ∑ j : Fin k, m i * μ j / ‖Q i - P j‖) +
        newtonianPotential μ P := by
  have hunpack : ∀ {n : ℕ} (m' : Fin n → ℝ) (q' : Fin n → E),
      newtonianPotential m' q' =
        ∑ a : Fin n, ∑ b : Fin n, if a < b then m' a * m' b / ‖q' a - q' b‖ else 0 := by
    intro n m' q'
    rw [newtonianPotential_def, Finset.sum_filter, Fintype.sum_prod_type]
  rw [hunpack, hunpack, hunpack, Fin.sum_univ_add]
  simp_rw [Fin.sum_univ_add, Finset.sum_add_distrib]
  have hHH : ∀ i₁ i₂ : Fin N, Fin.castAdd k i₁ < Fin.castAdd k i₂ ↔ i₁ < i₂ := fun i₁ i₂ ↦ by
    simp only [Fin.lt_def, Fin.val_castAdd]
  have hLL : ∀ j₁ j₂ : Fin k, Fin.natAdd N j₁ < Fin.natAdd N j₂ ↔ j₁ < j₂ := fun j₁ j₂ ↦ by
    simp only [Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left]
  have hHL : ∀ (i : Fin N) (j : Fin k), Fin.castAdd k i < Fin.natAdd N j := fun i j ↦ by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  have hLH : ∀ (j : Fin k) (i : Fin N), ¬ Fin.natAdd N j < Fin.castAdd k i := fun j i ↦ by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  simp only [Fin.append_left, Fin.append_right, hHH, hLL, hHL, hLH, ↓reduceIte,
    Finset.sum_const_zero, zero_add]

end LightInteractionNormed

section LightInteractionLinearIsometry

variable {F E : Type*} [NormedAddCommGroup F] [Module ℝ F] [NormedAddCommGroup E] [Module ℝ E]

/-- Linear-isometry invariance of `lightInteractionPotential`. -/
@[simp, grind =]
theorem lightInteractionPotential_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin N → ℝ)
    (Q : Fin N → F) (μ : Fin k → ℝ) (P : Fin k → F) :
    lightInteractionPotential m (ι ∘ Q) μ (ι ∘ P) = lightInteractionPotential m Q μ P := by
  simp only [lightInteractionPotential_def, Function.comp_apply,
    restrictedPotential_comp_linearIsometry, newtonianPotential_comp_linearIsometry]

end LightInteractionLinearIsometry

section PotentialSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **$(N + k)$-body effective potential splitting**:
$V(Q_N^m, P_k^\mu) = V(Q_N^m) + W(Q_N^m, P_k^\mu)$. -/
theorem ccPotential_append (m : Fin N → ℝ) (Q : Fin N → E) (μ : Fin k → ℝ) (P : Fin k → E) :
    ccPotential (Fin.append m μ) (Fin.append Q P) =
      ccPotential m Q + lightInteractionPotential m Q μ P := by
  rw [ccPotential_def, ccPotential_def, lightInteractionPotential_def, massNormSq_eq_sum,
    massNormSq_eq_sum, Fin.sum_univ_add, newtonianPotential_append]
  simp only [Fin.append_left, Fin.append_right, restrictedPotential_def, mul_add,
    Finset.sum_add_distrib]
  have hquad : (∑ j : Fin k, μ j * (1 / 2 * ‖P j‖ ^ 2)) = 1 / 2 * ∑ j : Fin k, μ j * ‖P j‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcross : (∑ j : Fin k, μ j * ∑ i : Fin N, m i / ‖P j - Q i‖) =
      ∑ i : Fin N, ∑ j : Fin k, m i * μ j / ‖Q i - P j‖ := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_sub_rev (P j) (Q i)]; ring
  rw [hquad, hcross]; ring

end PotentialSplitting

section ResidualSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Heavy-body component of `ccVectorField` on `Fin.append`:
$F_{i}(Q, P) = F_i(Q) - \sum_{j=1}^k \frac{\mu_j}{\|Q_i - P_j\|^3}(Q_i - P_j)$. -/
theorem ccVectorField_append_heavy (m : Fin N → ℝ) (Q : Fin N → E) (μ : Fin k → ℝ) (P : Fin k → E)
    (i : Fin N) :
    ccVectorField (Fin.append m μ) (Fin.append Q P) (Fin.castAdd k i) =
      ccVectorField m Q i - ∑ j : Fin k, (μ j / ‖Q i - P j‖ ^ 3) • (Q i - P j) := by
  rw [ccVectorField_apply, ccVectorField_apply, newtonianGrad_apply_eq_sum_univ,
    newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have hneg : (∑ j : Fin k, (μ j / ‖Q i - P j‖ ^ 3) • (P j - Q i)) =
      -∑ j : Fin k, (μ j / ‖Q i - P j‖ ^ 3) • (Q i - P j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_neg, neg_sub]
  rw [hneg, ← add_assoc, ← sub_eq_add_neg]

/-- Light-body component of `ccVectorField` on `Fin.append`:
$F_{N + j}(Q, P) = \nabla_p V_{\mathrm{res}}(Q_N^m, P_j) + (\nabla_\mu U_k(P))_j$. -/
theorem ccVectorField_append_light (m : Fin N → ℝ) (Q : Fin N → E) (μ : Fin k → ℝ) (P : Fin k → E)
    (j : Fin k) :
    ccVectorField (Fin.append m μ) (Fin.append Q P) (Fin.natAdd N j) =
      restrictedGrad m Q (P j) + newtonianGrad μ P j := by
  rw [ccVectorField_apply, newtonianGrad_apply_eq_sum_univ, newtonianGrad_apply_eq_sum_univ,
    Fin.sum_univ_add, restrictedGrad_def]
  simp only [Fin.append_left, Fin.append_right]
  have hneg : (∑ i : Fin N, (m i / ‖P j - Q i‖ ^ 3) • (Q i - P j)) =
      -∑ i : Fin N, (m i / ‖P j - Q i‖ ^ 3) • (P j - Q i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_neg, neg_sub]
  rw [hneg, ← add_assoc, ← sub_eq_add_neg]

/-- **Heavy-body $(N + k)$ residual splitting**: for every heavy body $i \in \mathrm{Fin}\, N$,
$R_i(Q, P) = R_i(Q) - \sum_{j=1}^k \frac{m_i \mu_j}{\|Q_i - P_j\|^3}(Q_i - P_j)$. -/
theorem ccResidual_append_heavy (m : Fin N → ℝ) (Q : Fin N → E) (μ : Fin k → ℝ) (P : Fin k → E)
    (i : Fin N) :
    ccResidual (Fin.append m μ) (Fin.append Q P) (Fin.castAdd k i) =
      ccResidual m Q i - ∑ j : Fin k, (m i * μ j / ‖Q i - P j‖ ^ 3) • (Q i - P j) := by
  rw [ccResidual_apply_eq_smul_ccVectorField, ccResidual_apply_eq_smul_ccVectorField,
    Fin.append_left, ccVectorField_append_heavy, smul_sub, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_assoc]

/-- **Light-body $(N + k)$ residual splitting**: for every light body $j \in \mathrm{Fin}\, k$,
$R_{N + j}(Q, P) = \mu_j (\nabla_p V_{\mathrm{res}}(Q_N^m, P_j) + (\nabla_\mu U_k(P))_j)$. -/
theorem ccResidual_append_light (m : Fin N → ℝ) (Q : Fin N → E) (μ : Fin k → ℝ) (P : Fin k → E)
    (j : Fin k) :
    ccResidual (Fin.append m μ) (Fin.append Q P) (Fin.natAdd N j) =
      μ j • (restrictedGrad m Q (P j) + newtonianGrad μ P j) := by
  rw [ccResidual_apply_eq_smul_ccVectorField, Fin.append_right, ccVectorField_append_light]

end ResidualSplitting

end AppendDecomposition

/-! ### Potential $\widetilde{W}$ and central configurations induced around a point -/

section InducedPotentialAndCC

variable {N k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cluster potential $\widetilde{W}(x, Q_N^m, P_k^\mu) =
\sum_{j=1}^k \frac{\mu_j}{2} \langle \nabla_p^2 V_{\mathrm{res}}(Q_N^m, x)(P_j), P_j \rangle +
U_k(\mu, P)$ induced by $(Q_N^m, x)$ for light-body masses $\mu$. -/
noncomputable def inducedPotential (m : Fin N → ℝ) (Q : Fin N → E) (x : E)
    (μ : Fin k → ℝ) (P : Fin k → E) : ℝ :=
  (∑ j : Fin k, (μ j / 2) * ⟪restrictedHessian m Q x (P j), P j⟫_ℝ) + newtonianPotential μ P

lemma inducedPotential_def (m : Fin N → ℝ) (Q : Fin N → E) (x : E)
    (μ : Fin k → ℝ) (P : Fin k → E) :
    inducedPotential m Q x μ P =
      (∑ j : Fin k, (μ j / 2) * ⟪restrictedHessian m Q x (P j), P j⟫_ℝ) +
        newtonianPotential μ P := by
  rfl

/-- Mass-normalized gradient $(\nabla_\mu \widetilde{W}(P))_j =
\nabla_p^2 V_{\mathrm{res}}(Q_N^m, x)(P_j) + (\nabla_\mu U_k(P))_j$ of `inducedPotential`.
-/
noncomputable def inducedGrad (m : Fin N → ℝ) (Q : Fin N → E) (x : E)
    (μ : Fin k → ℝ) (P : Fin k → E) : Fin k → E :=
  fun j ↦ restrictedHessian m Q x (P j) + newtonianGrad μ P j

lemma inducedGrad_def (m : Fin N → ℝ) (Q : Fin N → E) (x : E)
    (μ : Fin k → ℝ) (P : Fin k → E) :
    inducedGrad m Q x μ P = fun j ↦ restrictedHessian m Q x (P j) + newtonianGrad μ P j := by rfl

@[simp, grind =]
lemma inducedGrad_apply (m : Fin N → ℝ) (Q : Fin N → E) (x : E)
    (μ : Fin k → ℝ) (P : Fin k → E) (j : Fin k) :
    inducedGrad m Q x μ P j = restrictedHessian m Q x (P j) + newtonianGrad μ P j := by rfl

/-- Euclidean partial-derivative residual $(\partial \widetilde{W} / \partial P_j)(P) =
\mu_j (\nabla_p^2 V_{\mathrm{res}}(Q_N^m, x)(P_j) + (\nabla_\mu U_k(P))_j)$ of
`inducedPotential`. -/
noncomputable def inducedResidual (m : Fin N → ℝ) (Q : Fin N → E) (x : E)
    (μ : Fin k → ℝ) (P : Fin k → E) : Fin k → E :=
  fun j ↦ μ j • inducedGrad m Q x μ P j

lemma inducedResidual_def (m : Fin N → ℝ) (Q : Fin N → E) (x : E)
    (μ : Fin k → ℝ) (P : Fin k → E) :
    inducedResidual m Q x μ P = fun j ↦ μ j • inducedGrad m Q x μ P j := by rfl

@[simp, grind =]
lemma inducedResidual_apply (m : Fin N → ℝ) (Q : Fin N → E) (x : E)
    (μ : Fin k → ℝ) (P : Fin k → E) (j : Fin k) :
    inducedResidual m Q x μ P j = μ j • inducedGrad m Q x μ P j := by rfl

/-- Pairing identity $\langle \nabla_\mu \widetilde{W}(P), V \rangle_\mu =
\sum_{j=1}^k \langle (\partial \widetilde{W} / \partial P_j)(P), V_j \rangle$. -/
theorem massInner_inducedGrad_eq_sum_inner_inducedResidual (m : Fin N → ℝ) (Q : Fin N → E) (x : E)
    (μ : Fin k → ℝ) (P V : Fin k → E) :
    massInner μ (inducedGrad m Q x μ P) V = ∑ j : Fin k, ⟪inducedResidual m Q x μ P j, V j⟫_ℝ := by
  rw [massInner_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inducedResidual_apply, real_inner_smul_left]

/-- **Fréchet derivative of `inducedPotential`** at any collision-free light-body
configuration $P$: its differential pairs direction $V$ with `inducedResidual m Q x μ P` (and with
`inducedGrad m Q x μ P` in `massInner μ`). -/
theorem hasFDerivAt_inducedPotential (m : Fin N → ℝ) (Q : Fin N → E) (x : E) (μ : Fin k → ℝ)
    {P : Fin k → E} (hP : IsCollisionFree P) :
    HasFDerivAt (inducedPotential m Q x μ) (massInnerSL μ (inducedGrad m Q x μ P)) P := by
  let H := restrictedHessian m Q x
  let projE := fun j : Fin k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ E) j
  have hquad_term : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      HasFDerivAt (fun Y : Fin k → E ↦ (μ j / 2) * ⟪H (Y j), Y j⟫_ℝ)
        (μ j • (innerSL ℝ (H (P j))).comp (projE j)) P := by
    intro j _
    have hPj : HasFDerivAt (fun Y : Fin k → E ↦ Y j) (projE j) P := (projE j).hasFDerivAt
    have hHPj : HasFDerivAt (fun Y : Fin k → E ↦ H (Y j)) (H.comp (projE j)) P :=
      (H.comp (projE j)).hasFDerivAt
    refine ((hHPj.inner ℝ hPj).const_mul (μ j / 2)).congr_fderiv ?_
    ext V
    simp only [projE, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul]
    have hsym : ⟪H (V j), P j⟫_ℝ = ⟪H (P j), V j⟫_ℝ := by
      rw [inner_restrictedHessian_left, real_inner_comm]
    rw [hsym]
    ring
  refine ((HasFDerivAt.sum hquad_term).add (hasFDerivAt_newtonianPotential μ hP))
    |>.congr_of_eventuallyEq (.of_forall fun Y ↦ by
      simp only [inducedPotential_def, Finset.sum_apply, Pi.add_apply]; rfl)
    |>.congr_fderiv ?_
  ext V
  simp only [projE, add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, massInnerSL_apply]
  rw [massInner_def, massInner_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inducedGrad_apply, inner_add_left, mul_add]

/-- Residual inner-product evaluation of `fderiv ℝ (inducedPotential m Q x μ) P` at a
collision-free light-body configuration $P$. -/
theorem fderiv_inducedPotential_apply (m : Fin N → ℝ) (Q : Fin N → E) (x : E) (μ : Fin k → ℝ)
    {P : Fin k → E} (hP : IsCollisionFree P) (V : Fin k → E) :
    fderiv ℝ (inducedPotential m Q x μ) P V =
      ∑ j : Fin k, ⟪inducedResidual m Q x μ P j, V j⟫_ℝ := by
  rw [(hasFDerivAt_inducedPotential m Q x μ hP).fderiv, massInnerSL_apply,
    massInner_inducedGrad_eq_sum_inner_inducedResidual]

/-- Mass-inner-product evaluation of `fderiv ℝ (inducedPotential m Q x μ) P` at a collision-free
light-body configuration $P$. -/
theorem fderiv_inducedPotential_apply_eq_massInner (m : Fin N → ℝ) (Q : Fin N → E) (x : E)
    (μ : Fin k → ℝ) {P : Fin k → E} (hP : IsCollisionFree P) (V : Fin k → E) :
    fderiv ℝ (inducedPotential m Q x μ) P V = massInner μ (inducedGrad m Q x μ P) V := by
  rw [(hasFDerivAt_inducedPotential m Q x μ hP).fderiv, massInnerSL_apply]

private lemma contDiffAt_newtonianGrad_aux (μ : Fin k → ℝ) {P : Fin k → E}
    (hP : IsCollisionFree P) :
    ContDiffAt ℝ ⊤ (newtonianGrad μ) P := by
  refine contDiffAt_pi.mpr fun j ↦ ?_
  have hPj : ContDiffAt ℝ ⊤ (fun Y : Fin k → E ↦ Y j) P :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ E) j).contDiff.contDiffAt
  refine (ContDiffAt.sum (s := Finset.univ.erase j) fun i hi ↦ ?_).congr_of_eventuallyEq
    (.of_forall fun Y ↦ newtonianGrad_apply μ Y j)
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
  have hPi : ContDiffAt ℝ ⊤ (fun Y : Fin k → E ↦ Y i) P :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ E) i).contDiff.contDiffAt
  have hji : P j - P i ≠ 0 := hP.sub_ne_zero hi.symm
  have hnorm : ContDiffAt ℝ ⊤ (fun Y : Fin k → E ↦ ‖Y j - Y i‖) P := (hPj.sub hPi).norm ℝ hji
  exact (contDiffAt_const.div (hnorm.pow 3) (pow_ne_zero 3 (norm_ne_zero_iff.mpr hji))).smul
    (hPi.sub hPj)

/-- Smoothness ($C^\omega$ / `ContDiffAt ℝ ⊤`) of `inducedGrad` at any collision-free
light-body configuration $P$. -/
theorem contDiffAt_inducedGrad (m : Fin N → ℝ) (Q : Fin N → E) (x : E) (μ : Fin k → ℝ)
    {P : Fin k → E} (hP : IsCollisionFree P) :
    ContDiffAt ℝ ⊤ (inducedGrad m Q x μ) P := by
  have hlin : ContDiffAt ℝ ⊤ (fun Y : Fin k → E ↦ fun j ↦ restrictedHessian m Q x (Y j)) P :=
    contDiffAt_pi.mpr fun j ↦ ((restrictedHessian m Q x).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ E) j)).contDiff.contDiffAt
  exact hlin.add (contDiffAt_newtonianGrad_aux μ hP)

/-- Smoothness ($C^\omega$ / `ContDiffAt ℝ ⊤`) of `inducedResidual` at any collision-free
light-body configuration $P$. -/
theorem contDiffAt_inducedResidual (m : Fin N → ℝ) (Q : Fin N → E) (x : E) (μ : Fin k → ℝ)
    {P : Fin k → E} (hP : IsCollisionFree P) :
    ContDiffAt ℝ ⊤ (inducedResidual m Q x μ) P := by
  have hgrad := contDiffAt_pi.mp (contDiffAt_inducedGrad m Q x μ hP)
  exact contDiffAt_pi.mpr fun j ↦ contDiffAt_const.smul (hgrad j)

/-- Joint smoothness ($C^\omega$ / `ContDiffAt ℝ ⊤`) of `(Q, x, P) ↦ inducedGrad m Q x μ P` when
$x$ avoids the heavy bodies $Q_i$ and $P$ is collision-free. -/
theorem contDiffAt_inducedGrad_uncurry (m : Fin N → ℝ) (μ : Fin k → ℝ)
    {z : (Fin N → E) × E × (Fin k → E)} (hx : ∀ i, z.2.1 ≠ z.1 i) (hP : IsCollisionFree z.2.2) :
    ContDiffAt ℝ ⊤ (fun w : (Fin N → E) × E × (Fin k → E) ↦ inducedGrad m w.1 w.2.1 μ w.2.2) z := by
  have hQ : ContDiffAt ℝ ⊤ (fun w : (Fin N → E) × E × (Fin k → E) ↦ w.1) z := contDiffAt_fst
  have hx_cd : ContDiffAt ℝ ⊤ (fun w : (Fin N → E) × E × (Fin k → E) ↦ w.2.1) z :=
    contDiffAt_fst.comp z contDiffAt_snd
  have hP_cd : ContDiffAt ℝ ⊤ (fun w : (Fin N → E) × E × (Fin k → E) ↦ w.2.2) z :=
    contDiffAt_snd.comp z contDiffAt_snd
  have hH : ContDiffAt ℝ ⊤
      (fun w : (Fin N → E) × E × (Fin k → E) ↦ fun j ↦ restrictedHessian m w.1 w.2.1 (w.2.2 j))
      z := by
    refine contDiffAt_pi.mpr fun j ↦ ?_
    have hPj : ContDiffAt ℝ ⊤ (fun w : (Fin N → E) × E × (Fin k → E) ↦ w.2.2 j) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ E) j).contDiff.contDiffAt.comp z
        hP_cd
    exact (contDiffAt_restrictedHessian_uncurry m (qxv := (z.1, z.2.1, z.2.2 j)) hx).comp z
      (hQ.prodMk (hx_cd.prodMk hPj))
  have hN : ContDiffAt ℝ ⊤
      (fun w : (Fin N → E) × E × (Fin k → E) ↦ newtonianGrad μ w.2.2) z :=
    (contDiffAt_newtonianGrad_aux μ hP).comp z hP_cd
  exact hH.add hN

/-- A light-body configuration $P : \mathrm{Fin}\, k \to E$ is a **central configuration of the
potential $\widetilde{W}$ induced by $(Q_N^m, x)$ for $\mu$**, written
$P \in \mathrm{CC}(\widetilde{W}, Q_N^m, x)$, if $P$ is collision-free and is a critical point of
`inducedPotential m Q x μ`. -/
def IsInducedCC (m : Fin N → ℝ) (Q : Fin N → E) (x : E) (μ : Fin k → ℝ) (P : Fin k → E) : Prop :=
  IsCollisionFree P ∧ fderiv ℝ (inducedPotential m Q x μ) P = 0

lemma isInducedCC_def (m : Fin N → ℝ) (Q : Fin N → E) (x : E) (μ : Fin k → ℝ) (P : Fin k → E) :
    IsInducedCC m Q x μ P = (IsCollisionFree P ∧ fderiv ℝ (inducedPotential m Q x μ) P = 0) := by
  rfl

@[simp, grind =]
lemma isInducedCC_iff {m : Fin N → ℝ} {Q : Fin N → E} {x : E} {μ : Fin k → ℝ} {P : Fin k → E} :
    IsInducedCC m Q x μ P ↔ IsCollisionFree P ∧ fderiv ℝ (inducedPotential m Q x μ) P = 0 := by rfl

lemma IsInducedCC.isCollisionFree {m : Fin N → ℝ} {Q : Fin N → E} {x : E} {μ : Fin k → ℝ}
    {P : Fin k → E} (hP : IsInducedCC m Q x μ P) : IsCollisionFree P := hP.1

lemma IsInducedCC.fderiv_eq_zero {m : Fin N → ℝ} {Q : Fin N → E} {x : E} {μ : Fin k → ℝ}
    {P : Fin k → E} (hP : IsInducedCC m Q x μ P) :
    fderiv ℝ (inducedPotential m Q x μ) P = 0 := hP.2

/-- **Residual characterization** of `IsInducedCC`: $P$ is an induced central configuration
if and only if $P$ is collision-free and `inducedResidual m Q x μ P = 0`. -/
theorem isInducedCC_iff_inducedResidual_eq_zero {m : Fin N → ℝ} {Q : Fin N → E} {x : E}
    {μ : Fin k → ℝ} {P : Fin k → E} :
    IsInducedCC m Q x μ P ↔ IsCollisionFree P ∧ inducedResidual m Q x μ P = 0 := by
  rw [isInducedCC_iff]
  refine and_congr_right fun hP ↦ ⟨fun hdf ↦ ?_, fun hres ↦ ?_⟩
  · have hv : fderiv ℝ (inducedPotential m Q x μ) P (inducedResidual m Q x μ P) = 0 := by
      simp [hdf]
    rw [fderiv_inducedPotential_apply m Q x μ hP] at hv
    have hsq : ∑ j : Fin k, ‖inducedResidual m Q x μ P j‖ ^ 2 = 0 := by
      simpa only [real_inner_self_eq_norm_sq] using hv
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _] at hsq
    exact funext fun j ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hsq j (Finset.mem_univ j)))
  · ext V; rw [fderiv_inducedPotential_apply m Q x μ hP, hres]; simp

lemma IsInducedCC.inducedResidual_eq_zero {m : Fin N → ℝ} {Q : Fin N → E} {x : E} {μ : Fin k → ℝ}
    {P : Fin k → E} (hP : IsInducedCC m Q x μ P) : inducedResidual m Q x μ P = 0 :=
  (isInducedCC_iff_inducedResidual_eq_zero.mp hP).2

/-- **Mass-normalized gradient characterization** of `IsInducedCC` for positive light
masses $\mu_j > 0$: $P$ is an induced central configuration if and only if $P$ is collision-free
and `inducedGrad m Q x μ P = 0`. -/
theorem isInducedCC_iff_inducedGrad_eq_zero {m : Fin N → ℝ} {Q : Fin N → E} {x : E} {μ : Fin k → ℝ}
    (hμ : ∀ j, 0 < μ j) {P : Fin k → E} :
    IsInducedCC m Q x μ P ↔ IsCollisionFree P ∧ inducedGrad m Q x μ P = 0 := by
  rw [isInducedCC_iff_inducedResidual_eq_zero]
  refine and_congr_right fun _ ↦ ?_
  simp only [funext_iff, Pi.zero_apply, inducedResidual_apply, smul_eq_zero]
  exact forall_congr' fun j ↦ or_iff_right (hμ j).ne'

/-- An induced central configuration $P \in \mathrm{CC}(\widetilde{W}, Q_N^m, x)$ is
**non-degenerate** if the Fréchet derivative `fderiv ℝ (inducedResidual m Q x μ) P` is bijective on
$\mathrm{Fin}\, k \to E$. -/
def IsNonDegenerateInducedCC (m : Fin N → ℝ) (Q : Fin N → E) (x : E) (μ : Fin k → ℝ)
    (P : Fin k → E) : Prop :=
  IsInducedCC m Q x μ P ∧ Function.Bijective (fderiv ℝ (inducedResidual m Q x μ) P)

lemma isNonDegenerateInducedCC_def (m : Fin N → ℝ) (Q : Fin N → E) (x : E) (μ : Fin k → ℝ)
    (P : Fin k → E) :
    IsNonDegenerateInducedCC m Q x μ P =
      (IsInducedCC m Q x μ P ∧ Function.Bijective (fderiv ℝ (inducedResidual m Q x μ) P)) := by
  rfl

@[simp, grind =]
lemma isNonDegenerateInducedCC_iff {m : Fin N → ℝ} {Q : Fin N → E} {x : E} {μ : Fin k → ℝ}
    {P : Fin k → E} :
    IsNonDegenerateInducedCC m Q x μ P ↔
      IsInducedCC m Q x μ P ∧ Function.Bijective (fderiv ℝ (inducedResidual m Q x μ) P) := by rfl

lemma IsNonDegenerateInducedCC.isInducedCC {m : Fin N → ℝ} {Q : Fin N → E} {x : E} {μ : Fin k → ℝ}
    {P : Fin k → E} (hP : IsNonDegenerateInducedCC m Q x μ P) : IsInducedCC m Q x μ P := hP.1

lemma IsNonDegenerateInducedCC.bijective_fderiv_inducedResidual {m : Fin N → ℝ} {Q : Fin N → E}
    {x : E} {μ : Fin k → ℝ} {P : Fin k → E} (hP : IsNonDegenerateInducedCC m Q x μ P) :
    Function.Bijective (fderiv ℝ (inducedResidual m Q x μ) P) := hP.2

private noncomputable def massScaleCLE {μ : Fin k → ℝ} (hμ : ∀ j, 0 < μ j) :
    (Fin k → E) ≃L[ℝ] (Fin k → E) where
  toFun V j := μ j • V j
  map_add' U V := funext fun j ↦ smul_add (μ j) (U j) (V j)
  map_smul' c V := funext fun j ↦ smul_comm (μ j) c (V j)
  invFun W j := (μ j)⁻¹ • W j
  left_inv V := funext fun j ↦ inv_smul_smul₀ (hμ j).ne' (V j)
  right_inv W := funext fun j ↦ smul_inv_smul₀ (hμ j).ne' (W j)
  continuous_toFun := continuous_pi fun j ↦ continuous_const.smul (continuous_apply j)
  continuous_invFun := continuous_pi fun j ↦ continuous_const.smul (continuous_apply j)

/-- For positive light masses $\mu_j > 0$, `IsNonDegenerateInducedCC` is equivalent to
`IsInducedCC m Q x μ P` together with bijectivity of `fderiv ℝ (inducedGrad m Q x μ) P`. -/
theorem isNonDegenerateInducedCC_iff_bijective_fderiv_inducedGrad {m : Fin N → ℝ} {Q : Fin N → E}
    {x : E} {μ : Fin k → ℝ} (hμ : ∀ j, 0 < μ j) {P : Fin k → E} :
    IsNonDegenerateInducedCC m Q x μ P ↔
      IsInducedCC m Q x μ P ∧ Function.Bijective (fderiv ℝ (inducedGrad m Q x μ) P) := by
  rw [isNonDegenerateInducedCC_iff]
  refine and_congr_right fun hP ↦ ?_
  let L := massScaleCLE (E := E) hμ
  have hdiff : DifferentiableAt ℝ (inducedGrad m Q x μ) P :=
    (contDiffAt_inducedGrad m Q x μ hP.isCollisionFree).differentiableAt (by simp)
  have hcomp : inducedResidual m Q x μ = ⇑L ∘ inducedGrad m Q x μ := rfl
  have hfd : HasFDerivAt (inducedResidual m Q x μ)
      ((L : (Fin k → E) →L[ℝ] (Fin k → E)).comp (fderiv ℝ (inducedGrad m Q x μ) P)) P := by
    rw [hcomp]
    exact (L : (Fin k → E) →L[ℝ] (Fin k → E)).hasFDerivAt.comp P hdiff.hasFDerivAt
  rw [hfd.fderiv]
  change Function.Bijective (⇑L ∘ ⇑(fderiv ℝ (inducedGrad m Q x μ) P)) ↔ _
  exact ⟨fun h ↦ by simpa [Function.comp_def] using L.symm.bijective.comp h,
    fun h ↦ L.bijective.comp h⟩

/-- **Vanishing total light-body mass moment** for an induced central configuration whenever
`restrictedHessian m Q x` is injective: summing the critical-point equations cancels all pairwise
Newtonian forces and applies $\nabla_p^2 V_{\mathrm{res}}(Q, x)$ to $\sum_j \mu_j P_j$. -/
theorem sum_smul_eq_zero_of_isInducedCC {m : Fin N → ℝ} {Q : Fin N → E} {x : E} {μ : Fin k → ℝ}
    {P : Fin k → E} (hinj : Function.Injective (restrictedHessian m Q x))
    (hP : IsInducedCC m Q x μ P) :
    ∑ j : Fin k, μ j • P j = 0 := by
  have hsum : ∑ j : Fin k, inducedResidual m Q x μ P j = 0 := by
    rw [hP.inducedResidual_eq_zero]
    simp
  simp only [inducedResidual_apply, inducedGrad_apply, smul_add, Finset.sum_add_distrib,
    sum_smul_newtonianGrad, add_zero, ← map_smul, ← map_sum] at hsum
  exact hinj (hsum.trans (map_zero (restrictedHessian m Q x)).symm)

/-- **Zero-barycenter law** for an induced central configuration whenever `restrictedHessian m Q x`
is injective. -/
theorem barycenter_eq_zero_of_isInducedCC {m : Fin N → ℝ} {Q : Fin N → E} {x : E} {μ : Fin k → ℝ}
    {P : Fin k → E} (hinj : Function.Injective (restrictedHessian m Q x))
    (hP : IsInducedCC m Q x μ P) :
    barycenter μ P = 0 := by
  rw [barycenter_def, sum_smul_eq_zero_of_isInducedCC hinj hP, smul_zero]

lemma IsInducedCC.sum_smul_eq_zero_of_isNonDegenerateRestrictedCC {m : Fin N → ℝ} {Q : Fin N → E}
    {x : E} {μ : Fin k → ℝ} {P : Fin k → E} (hx : IsNonDegenerateRestrictedCC m Q x)
    (hP : IsInducedCC m Q x μ P) :
    ∑ j : Fin k, μ j • P j = 0 :=
  sum_smul_eq_zero_of_isInducedCC hx.bijective_restrictedHessian.injective hP

lemma IsInducedCC.barycenter_eq_zero_of_isNonDegenerateRestrictedCC {m : Fin N → ℝ} {Q : Fin N → E}
    {x : E} {μ : Fin k → ℝ} {P : Fin k → E} (hx : IsNonDegenerateRestrictedCC m Q x)
    (hP : IsInducedCC m Q x μ P) :
    barycenter μ P = 0 :=
  barycenter_eq_zero_of_isInducedCC hx.bijective_restrictedHessian.injective hP

/-- Heavy-body permutation invariance of `inducedPotential`. -/
@[simp, grind =]
theorem inducedPotential_comp_equiv (σ : Equiv.Perm (Fin N)) (m : Fin N → ℝ) (Q : Fin N → E)
    (x : E) (μ : Fin k → ℝ) (P : Fin k → E) :
    inducedPotential (m ∘ σ) (Q ∘ σ) x μ P = inducedPotential m Q x μ P := by
  simp only [inducedPotential_def, restrictedHessian_comp_equiv]

/-- Heavy-body permutation invariance of `inducedGrad`. -/
@[simp, grind =]
theorem inducedGrad_comp_equiv (σ : Equiv.Perm (Fin N)) (m : Fin N → ℝ) (Q : Fin N → E) (x : E)
    (μ : Fin k → ℝ) (P : Fin k → E) :
    inducedGrad (m ∘ σ) (Q ∘ σ) x μ P = inducedGrad m Q x μ P := by
  ext j
  simp only [inducedGrad_apply, restrictedHessian_comp_equiv]

/-- Heavy-body permutation invariance of `inducedResidual`. -/
@[simp, grind =]
theorem inducedResidual_comp_equiv (σ : Equiv.Perm (Fin N)) (m : Fin N → ℝ) (Q : Fin N → E) (x : E)
    (μ : Fin k → ℝ) (P : Fin k → E) :
    inducedResidual (m ∘ σ) (Q ∘ σ) x μ P = inducedResidual m Q x μ P := by
  ext j
  simp only [inducedResidual_apply, inducedGrad_comp_equiv]

/-- Heavy-body permutation invariance of `IsInducedCC`. -/
@[grind =]
theorem isInducedCC_comp_equiv_iff (σ : Equiv.Perm (Fin N)) {m : Fin N → ℝ} {Q : Fin N → E} {x : E}
    {μ : Fin k → ℝ} {P : Fin k → E} :
    IsInducedCC (m ∘ σ) (Q ∘ σ) x μ P ↔ IsInducedCC m Q x μ P := by
  have heq : inducedPotential (m ∘ σ) (Q ∘ σ) x μ = inducedPotential m Q x μ :=
    funext (inducedPotential_comp_equiv σ m Q x μ)
  rw [isInducedCC_iff, isInducedCC_iff, heq]

/-- Heavy-body permutation invariance of `IsNonDegenerateInducedCC`. -/
@[grind =]
theorem isNonDegenerateInducedCC_comp_equiv_iff (σ : Equiv.Perm (Fin N)) {m : Fin N → ℝ}
    {Q : Fin N → E} {x : E} {μ : Fin k → ℝ} {P : Fin k → E} :
    IsNonDegenerateInducedCC (m ∘ σ) (Q ∘ σ) x μ P ↔ IsNonDegenerateInducedCC m Q x μ P := by
  have heq : inducedResidual (m ∘ σ) (Q ∘ σ) x μ = inducedResidual m Q x μ :=
    funext (inducedResidual_comp_equiv σ m Q x μ)
  rw [isNonDegenerateInducedCC_iff, isNonDegenerateInducedCC_iff, isInducedCC_comp_equiv_iff, heq]

end InducedPotentialAndCC

section InducedPotentialLinearIsometry

variable {N k : ℕ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Linear-isometry invariance of `inducedPotential`. -/
@[simp, grind =]
theorem inducedPotential_comp_linearIsometry (ι : E ≃ₗᵢ[ℝ] F) (m : Fin N → ℝ) (Q : Fin N → E)
    (x : E) (μ : Fin k → ℝ) (P : Fin k → E) :
    inducedPotential m (ι ∘ Q) (ι x) μ (ι ∘ P) = inducedPotential m Q x μ P := by
  have hU : newtonianPotential μ (ι ∘ P) = newtonianPotential μ P :=
    newtonianPotential_comp_linearIsometry ι.toLinearIsometry μ P
  rw [inducedPotential_def, inducedPotential_def, hU]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hH : restrictedHessian m (ι ∘ Q) (ι x) (ι (P j)) = ι (restrictedHessian m Q x (P j)) :=
    restrictedHessian_comp_linearIsometry ι.toLinearIsometry m Q x (P j)
  rw [Function.comp_apply, hH, ι.inner_map_map]

/-- Linear-isometry equivariance of `inducedGrad`. -/
@[simp, grind =]
theorem inducedGrad_comp_linearIsometry (ι : E ≃ₗᵢ[ℝ] F) (m : Fin N → ℝ) (Q : Fin N → E) (x : E)
    (μ : Fin k → ℝ) (P : Fin k → E) :
    inducedGrad m (ι ∘ Q) (ι x) μ (ι ∘ P) = ι ∘ inducedGrad m Q x μ P := by
  ext j
  have hH : restrictedHessian m (ι ∘ Q) (ι x) (ι (P j)) = ι (restrictedHessian m Q x (P j)) :=
    restrictedHessian_comp_linearIsometry ι.toLinearIsometry m Q x (P j)
  have hN : newtonianGrad μ (ι ∘ P) j = ι (newtonianGrad μ P j) :=
    congr_fun (newtonianGrad_comp_linearIsometry ι.toLinearIsometry μ P) j
  rw [Function.comp_apply, inducedGrad_apply, inducedGrad_apply, Function.comp_apply, hH, hN,
    map_add]

/-- Linear-isometry equivariance of `inducedResidual`. -/
@[simp, grind =]
theorem inducedResidual_comp_linearIsometry (ι : E ≃ₗᵢ[ℝ] F) (m : Fin N → ℝ) (Q : Fin N → E)
    (x : E) (μ : Fin k → ℝ) (P : Fin k → E) :
    inducedResidual m (ι ∘ Q) (ι x) μ (ι ∘ P) = ι ∘ inducedResidual m Q x μ P := by
  ext j
  rw [Function.comp_apply, inducedResidual_apply, inducedResidual_apply,
    congr_fun (inducedGrad_comp_linearIsometry ι m Q x μ P) j, Function.comp_apply, map_smul]

/-- Linear-isometry invariance of `IsInducedCC`. -/
@[grind =]
theorem isInducedCC_comp_linearIsometry_iff (ι : E ≃ₗᵢ[ℝ] F) {m : Fin N → ℝ} {Q : Fin N → E}
    {x : E} {μ : Fin k → ℝ} {P : Fin k → E} :
    IsInducedCC m (ι ∘ Q) (ι x) μ (ι ∘ P) ↔ IsInducedCC m Q x μ P := by
  have hcf : IsCollisionFree (ι ∘ P) ↔ IsCollisionFree P :=
    isCollisionFree_comp_linearIsometry_iff ι.toLinearIsometry
  rw [isInducedCC_iff_inducedResidual_eq_zero, isInducedCC_iff_inducedResidual_eq_zero, hcf,
    inducedResidual_comp_linearIsometry]
  refine and_congr_right fun _ ↦ ?_
  simp only [funext_iff, Function.comp_apply, Pi.zero_apply, map_eq_zero_iff ι ι.injective]

private noncomputable def piLinearIsometryCLE (ι : E ≃ₗᵢ[ℝ] F) : (Fin k → E) ≃L[ℝ] (Fin k → F) where
  toFun P := ι ∘ P
  map_add' P₁ P₂ := funext fun j ↦ map_add ι (P₁ j) (P₂ j)
  map_smul' c P := funext fun j ↦ map_smul ι c (P j)
  invFun P' := ι.symm ∘ P'
  left_inv P := funext fun j ↦ ι.symm_apply_apply (P j)
  right_inv P' := funext fun j ↦ ι.apply_symm_apply (P' j)
  continuous_toFun := continuous_pi fun j ↦ ι.continuous.comp (continuous_apply j)
  continuous_invFun := continuous_pi fun j ↦ ι.symm.continuous.comp (continuous_apply j)

/-- Linear-isometry invariance of `IsNonDegenerateInducedCC`. -/
@[grind =]
theorem isNonDegenerateInducedCC_comp_linearIsometry_iff (ι : E ≃ₗᵢ[ℝ] F) {m : Fin N → ℝ}
    {Q : Fin N → E} {x : E} {μ : Fin k → ℝ} {P : Fin k → E} :
    IsNonDegenerateInducedCC m (ι ∘ Q) (ι x) μ (ι ∘ P) ↔ IsNonDegenerateInducedCC m Q x μ P := by
  rw [isNonDegenerateInducedCC_iff, isNonDegenerateInducedCC_iff,
    isInducedCC_comp_linearIsometry_iff ι]
  refine and_congr_right fun hP ↦ ?_
  let L := piLinearIsometryCLE (k := k) ι
  have hconj : inducedResidual m (ι ∘ Q) (ι x) μ = ⇑L ∘ inducedResidual m Q x μ ∘ ⇑L.symm := by
    ext P' j
    have hP' : P' = ι ∘ (ι.symm ∘ P') := funext fun l ↦ (ι.apply_symm_apply (P' l)).symm
    nth_rw 1 [hP']
    exact congr_fun (inducedResidual_comp_linearIsometry ι m Q x μ (ι.symm ∘ P')) j
  have hLP : L.symm (ι ∘ P) = P := L.left_inv P
  have hdiff : DifferentiableAt ℝ (inducedResidual m Q x μ) (L.symm (ι ∘ P)) := by
    rw [hLP]
    exact (contDiffAt_inducedResidual m Q x μ hP.isCollisionFree).differentiableAt (by simp)
  have hfd : HasFDerivAt (inducedResidual m (ι ∘ Q) (ι x) μ)
      ((L : (Fin k → E) →L[ℝ] (Fin k → F)).comp
        ((fderiv ℝ (inducedResidual m Q x μ) (L.symm (ι ∘ P))).comp
          (L.symm : (Fin k → F) →L[ℝ] (Fin k → E)))) (ι ∘ P) := by
    rw [hconj]
    exact (L : (Fin k → E) →L[ℝ] (Fin k → F)).hasFDerivAt.comp (ι ∘ P)
      (hdiff.hasFDerivAt.comp (ι ∘ P) (L.symm : (Fin k → F) →L[ℝ] (Fin k → E)).hasFDerivAt)
  rw [hfd.fderiv, hLP]
  change Function.Bijective
      (⇑L ∘ ⇑(fderiv ℝ (inducedResidual m Q x μ) P) ∘ ⇑L.symm) ↔ _
  exact ⟨fun h ↦ by simpa [Function.comp_def] using (L.symm.bijective.comp h).comp L.bijective,
    fun h ↦ (L.bijective.comp h).comp L.symm.bijective⟩

end InducedPotentialLinearIsometry

/-! ### Smooth rationalized divided-difference kernel for `restrictedGrad` -/

section DividedDifferenceKernel

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smooth rationalized divided-difference kernel for the inverse-cube map $z \mapsto \|z\|^{-3} z$
along $v + \delta w$:
$\mathrm{invCubeDiffQuot}(v, w, \delta) = \frac{1}{\|v + \delta w\|^3} w -
\frac{(2\langle v, w \rangle + \delta \|w\|^2)(\|v\|^2 + \|v\|\|v + \delta w\| +
\|v + \delta w\|^2)}{\|v + \delta w\|^3 \|v\|^3 (\|v\| + \|v + \delta w\|)} v$. -/
noncomputable def invCubeDiffQuot (v w : E) (δ : ℝ) : E :=
  (1 / ‖v + δ • w‖ ^ 3) • w -
    ((2 * ⟪v, w⟫_ℝ + δ * ‖w‖ ^ 2) * (‖v‖ ^ 2 + ‖v‖ * ‖v + δ • w‖ + ‖v + δ • w‖ ^ 2) /
      (‖v + δ • w‖ ^ 3 * ‖v‖ ^ 3 * (‖v‖ + ‖v + δ • w‖))) • v

lemma invCubeDiffQuot_def (v w : E) (δ : ℝ) :
    invCubeDiffQuot v w δ = (1 / ‖v + δ • w‖ ^ 3) • w -
      ((2 * ⟪v, w⟫_ℝ + δ * ‖w‖ ^ 2) * (‖v‖ ^ 2 + ‖v‖ * ‖v + δ • w‖ + ‖v + δ • w‖ ^ 2) /
        (‖v + δ • w‖ ^ 3 * ‖v‖ ^ 3 * (‖v‖ + ‖v + δ • w‖))) • v := by rfl

/-- Exact algebraic factorization $\delta \cdot \mathrm{invCubeDiffQuot}(v, w, \delta) =
\|v + \delta w\|^{-3}(v + \delta w) - \|v\|^{-3} v$ when $v \ne 0$ and $v + \delta w \ne 0$. -/
theorem smul_invCubeDiffQuot {v w : E} {δ : ℝ} (hv : v ≠ 0) (hvw : v + δ • w ≠ 0) :
    δ • invCubeDiffQuot v w δ =
      (1 / ‖v + δ • w‖ ^ 3) • (v + δ • w) - (1 / ‖v‖ ^ 3) • v := by
  set a : ℝ := ‖v‖
  set b : ℝ := ‖v + δ • w‖
  have ha : 0 < a := norm_pos_iff.mpr hv
  have hb : 0 < b := norm_pos_iff.mpr hvw
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hsq : b ^ 2 - a ^ 2 = δ * (2 * ⟪v, w⟫_ℝ + δ * ‖w‖ ^ 2) := by
    dsimp only [a, b]
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hcoef : δ * ((2 * ⟪v, w⟫_ℝ + δ * ‖w‖ ^ 2) * (a ^ 2 + a * b + b ^ 2) /
        (b ^ 3 * a ^ 3 * (a + b))) = 1 / a ^ 3 - 1 / b ^ 3 := by
    have hnum : δ * ((2 * ⟪v, w⟫_ℝ + δ * ‖w‖ ^ 2) * (a ^ 2 + a * b + b ^ 2)) =
        (b ^ 3 - a ^ 3) * (a + b) := by linear_combination -(a ^ 2 + a * b + b ^ 2) * hsq
    rw [← mul_div_assoc, hnum]; field_simp [ha.ne', hb.ne', hab]
  rw [invCubeDiffQuot_def]
  change δ • ((1 / b ^ 3) • w -
      ((2 * ⟪v, w⟫_ℝ + δ * ‖w‖ ^ 2) * (a ^ 2 + a * b + b ^ 2) / (b ^ 3 * a ^ 3 * (a + b))) • v) =
    (1 / b ^ 3) • (v + δ • w) - (1 / a ^ 3) • v
  rw [smul_sub, smul_smul, smul_smul, hcoef, smul_add, smul_smul, sub_smul,
    mul_comm δ (1 / b ^ 3)]
  abel

/-- Evaluating `invCubeDiffQuot` at $\delta = 0$ recovers the directional derivative of
$z \mapsto \|z\|^{-3} z$ at $v \ne 0$. -/
theorem invCubeDiffQuot_zero {v : E} (hv : v ≠ 0) (w : E) :
    invCubeDiffQuot v w 0 = (1 / ‖v‖ ^ 3) • w - (3 * ⟪v, w⟫_ℝ / ‖v‖ ^ 5) • v := by
  have ha : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [invCubeDiffQuot_def, zero_smul, add_zero, zero_mul, add_zero]
  congr 2; field_simp [ha]; ring

/-- Joint smoothness ($C^\omega$ / `ContDiffAt ℝ ⊤`) of `(v, w, δ) ↦ invCubeDiffQuot v w δ` whenever
$v \ne 0$ and $v + \delta w \ne 0$. -/
theorem contDiffAt_invCubeDiffQuot_uncurry {p : E × E × ℝ} (hv : p.1 ≠ 0)
    (hvw : p.1 + p.2.2 • p.2.1 ≠ 0) :
    ContDiffAt ℝ ⊤ (fun q : E × E × ℝ ↦ invCubeDiffQuot q.1 q.2.1 q.2.2) p := by
  have hv_cd : ContDiffAt ℝ ⊤ (fun q : E × E × ℝ ↦ q.1) p := contDiffAt_fst
  have hw_cd : ContDiffAt ℝ ⊤ (fun q : E × E × ℝ ↦ q.2.1) p :=
    contDiffAt_fst.comp p contDiffAt_snd
  have hδ_cd : ContDiffAt ℝ ⊤ (fun q : E × E × ℝ ↦ q.2.2) p :=
    contDiffAt_snd.comp p contDiffAt_snd
  have hu_cd : ContDiffAt ℝ ⊤ (fun q : E × E × ℝ ↦ q.1 + q.2.2 • q.2.1) p :=
    hv_cd.add (hδ_cd.smul hw_cd)
  have hna : ContDiffAt ℝ ⊤ (fun q : E × E × ℝ ↦ ‖q.1‖) p := hv_cd.norm ℝ hv
  have hnb : ContDiffAt ℝ ⊤ (fun q : E × E × ℝ ↦ ‖q.1 + q.2.2 • q.2.1‖) p := hu_cd.norm ℝ hvw
  have ha_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hv
  have hb_pos : 0 < ‖p.1 + p.2.2 • p.2.1‖ := norm_pos_iff.mpr hvw
  have ht1 := (contDiffAt_const (c := (1 : ℝ)).div (hnb.pow 3) (pow_pos hb_pos 3).ne').smul hw_cd
  have hnum := ((contDiffAt_const (c := (2 : ℝ)).mul (hv_cd.inner ℝ hw_cd)).add
    (hδ_cd.mul (hw_cd.norm_sq ℝ))).mul (((hna.pow 2).add (hna.mul hnb)).add (hnb.pow 2))
  have hden := ((hnb.pow 3).mul (hna.pow 3)).mul (hna.add hnb)
  have hden_ne : ‖p.1 + p.2.2 • p.2.1‖ ^ 3 * ‖p.1‖ ^ 3 *
      (‖p.1‖ + ‖p.1 + p.2.2 • p.2.1‖) ≠ 0 := by positivity
  exact (ht1.sub ((hnum.div hden hden_ne).smul hv_cd)).congr_of_eventuallyEq
    (.of_forall fun _ ↦ rfl)

/-- Smooth rationalized divided-difference operator for `restrictedGrad`:
$\mathrm{restrictedGradDiffQuot}(m, Q, x, w, \delta) = w - \sum_{i=1}^N m_i \,
\mathrm{invCubeDiffQuot}(x - Q_i, w, \delta)$. -/
noncomputable def restrictedGradDiffQuot (m : Fin N → ℝ) (Q : Fin N → E) (x w : E) (δ : ℝ) : E :=
  w - ∑ i : Fin N, m i • invCubeDiffQuot (x - Q i) w δ

lemma restrictedGradDiffQuot_def (m : Fin N → ℝ) (Q : Fin N → E) (x w : E) (δ : ℝ) :
    restrictedGradDiffQuot m Q x w δ =
      w - ∑ i : Fin N, m i • invCubeDiffQuot (x - Q i) w δ := by rfl

/-- **Exact divided-difference identity** for `restrictedGrad`: whenever $x \ne Q_i$ and
$x + \delta w \ne Q_i$ for all $i$,
$\delta \cdot \mathrm{restrictedGradDiffQuot}(m, Q, x, w, \delta) =
\nabla_p V_{\mathrm{res}}(Q, x + \delta w) - \nabla_p V_{\mathrm{res}}(Q, x)$. -/
theorem smul_restrictedGradDiffQuot (m : Fin N → ℝ) {Q : Fin N → E} {x w : E} {δ : ℝ}
    (hx : ∀ i, x ≠ Q i) (hxw : ∀ i, x + δ • w ≠ Q i) :
    δ • restrictedGradDiffQuot m Q x w δ =
      restrictedGrad m Q (x + δ • w) - restrictedGrad m Q x := by
  rw [restrictedGradDiffQuot_def, smul_sub, Finset.smul_sum]
  have hsum : (∑ i : Fin N, δ • m i • invCubeDiffQuot (x - Q i) w δ) =
      (∑ i : Fin N, (m i / ‖(x + δ • w) - Q i‖ ^ 3) • ((x + δ • w) - Q i)) -
        ∑ i : Fin N, (m i / ‖x - Q i‖ ^ 3) • (x - Q i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hshift : (x - Q i) + δ • w = (x + δ • w) - Q i := sub_add_eq_add_sub x (Q i) (δ • w)
    have hvw : (x - Q i) + δ • w ≠ 0 := hshift ▸ sub_ne_zero.mpr (hxw i)
    rw [smul_comm δ (m i), smul_invCubeDiffQuot (sub_ne_zero.mpr (hx i)) hvw, hshift, smul_sub,
      smul_smul, smul_smul, mul_one_div, mul_one_div]
  rw [hsum, restrictedGrad_def, restrictedGrad_def]; abel

/-- **Limit value at $\delta = 0$**: whenever $x \ne Q_i$ for every $i$,
$\mathrm{restrictedGradDiffQuot}(m, Q, x, w, 0) = \mathrm{restrictedHessian}(m, Q, x)(w)$. -/
@[simp, grind =]
theorem restrictedGradDiffQuot_zero (m : Fin N → ℝ) {Q : Fin N → E} {x : E} (hx : ∀ i, x ≠ Q i)
    (w : E) :
    restrictedGradDiffQuot m Q x w 0 = restrictedHessian m Q x w := by
  rw [restrictedGradDiffQuot_def, restrictedHessian_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [invCubeDiffQuot_zero (sub_ne_zero.mpr (hx i)), smul_sub, smul_smul, smul_smul, mul_one_div]
  congr 2; ring

/-- **Joint smoothness** ($C^\omega$ / `ContDiffAt ℝ ⊤`) of
`(Q, x, w, δ) ↦ restrictedGradDiffQuot m Q x w δ` whenever $x \ne Q_i$ and $x + \delta w \ne Q_i$
for every heavy body $i$. -/
theorem contDiffAt_restrictedGradDiffQuot_uncurry (m : Fin N → ℝ)
    {p : (Fin N → E) × E × E × ℝ} (hx : ∀ i, p.2.1 ≠ p.1 i)
    (hxw : ∀ i, p.2.1 + p.2.2.2 • p.2.2.1 ≠ p.1 i) :
    ContDiffAt ℝ ⊤
      (fun q : (Fin N → E) × E × E × ℝ ↦
        restrictedGradDiffQuot m q.1 q.2.1 q.2.2.1 q.2.2.2) p := by
  have hx_cd : ContDiffAt ℝ ⊤ (fun q : (Fin N → E) × E × E × ℝ ↦ q.2.1) p :=
    contDiffAt_fst.comp p contDiffAt_snd
  have hw_cd : ContDiffAt ℝ ⊤ (fun q : (Fin N → E) × E × E × ℝ ↦ q.2.2.1) p :=
    contDiffAt_fst.comp p (contDiffAt_snd.comp p contDiffAt_snd)
  have hδ_cd : ContDiffAt ℝ ⊤ (fun q : (Fin N → E) × E × E × ℝ ↦ q.2.2.2) p :=
    contDiffAt_snd.comp p (contDiffAt_snd.comp p contDiffAt_snd)
  have hsum : ContDiffAt ℝ ⊤ (fun q : (Fin N → E) × E × E × ℝ ↦
      ∑ i : Fin N, m i • invCubeDiffQuot (q.2.1 - q.1 i) q.2.2.1 q.2.2.2) p := by
    refine ContDiffAt.sum fun i _ ↦ ?_
    have hQi : ContDiffAt ℝ ⊤ (fun q : (Fin N → E) × E × E × ℝ ↦ q.1 i) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) i).contDiff.contDiffAt.comp p
        contDiffAt_fst
    have hshift : (p.2.1 - p.1 i) + p.2.2.2 • p.2.2.1 ≠ 0 := by
      rw [sub_add_eq_add_sub]; exact sub_ne_zero.mpr (hxw i)
    have hker := (contDiffAt_invCubeDiffQuot_uncurry
      (p := (p.2.1 - p.1 i, p.2.2.1, p.2.2.2)) (sub_ne_zero.mpr (hx i)) hshift).comp p
      ((hx_cd.sub hQi).prodMk (hw_cd.prodMk hδ_cd))
    exact contDiffAt_const.smul hker
  exact (hw_cd.sub hsum).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)

end DividedDifferenceKernel

/-! ### Planar equilateral Lagrange point $L_4$ benchmarks -/

section PlanarEquilateralBenchmarks

private lemma norm_sub_equilateral_zero :
    ‖planarVec 0 (Real.sqrt 3 / 2) - twoBodyPrimaryConfig 0‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [twoBodyPrimaryConfig_zero, planarVec_sub, norm_sq_planarVec]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * hsq

private lemma norm_sub_equilateral_one :
    ‖planarVec 0 (Real.sqrt 3 / 2) - twoBodyPrimaryConfig 1‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [twoBodyPrimaryConfig_one, planarVec_sub, norm_sq_planarVec]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * hsq

/-- Diagonal evaluation $(x, y) \mapsto (\frac{3}{4}x, \frac{9}{4}y)$ of `restrictedHessian`
at the equal-mass equilateral Lagrange point $L_4 = (0, \sqrt{3}/2)$. -/
theorem restrictedHessian_twoBodyPrimary_equilateral (x y : ℝ) :
    restrictedHessian twoBodyEqualMass twoBodyPrimaryConfig (planarVec 0 (Real.sqrt 3 / 2))
        (planarVec x y) =
      planarVec ((3 / 4) * x) ((9 / 4) * y) := by
  rw [restrictedHessian_apply, Fin.sum_univ_two, norm_sub_equilateral_zero,
    norm_sub_equilateral_one]
  simp only [twoBodyEqualMass_apply, twoBodyPrimaryConfig_zero, twoBodyPrimaryConfig_one,
    planarVec_sub, inner_planarVec, planarVec_smul, planarVec_add, one_pow, div_one]
  rw [planarVec_ext_iff]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  exact ⟨by linear_combination, by linear_combination (3 / 4 * y) * hsq⟩

/-- **Planar equilateral $L_4$ benchmark for `IsNonDegenerateRestrictedCC`**: for two
equal-mass primaries at $(-1/2, 0)$ and $(1/2, 0)$ with masses $(1/2, 1/2)$, the equilateral
Lagrange point $L_4 = (0, \sqrt{3}/2)$ is a non-degenerate relative normalized central
configuration with diagonal Hessian $(x, y) \mapsto (\frac{3}{4} x, \frac{9}{4} y)$. -/
theorem isNonDegenerateRestrictedCC_twoBodyPrimary_equilateral :
    IsNonDegenerateRestrictedCC twoBodyEqualMass twoBodyPrimaryConfig
      (planarVec 0 (Real.sqrt 3 / 2)) := by
  have hne : ∀ i : Fin 2, planarVec 0 (Real.sqrt 3 / 2) ≠ twoBodyPrimaryConfig i := by
    refine Fin.forall_fin_two.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at h0
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at h0
  refine ⟨isRestrictedCC_iff_eq_sum.mpr ⟨hne, ?_⟩, ?_, ?_⟩
  · rw [Fin.sum_univ_two, norm_sub_equilateral_zero, norm_sub_equilateral_one]
    simp only [twoBodyEqualMass_apply, twoBodyPrimaryConfig_zero, twoBodyPrimaryConfig_one,
      planarVec_sub, planarVec_smul, planarVec_add, one_pow, div_one]
    rw [planarVec_ext_iff]
    exact ⟨by ring, by ring⟩
  · intro u v huv
    rw [← planarVec_eta u, ← planarVec_eta v] at huv ⊢
    rw [restrictedHessian_twoBodyPrimary_equilateral,
      restrictedHessian_twoBodyPrimary_equilateral, planarVec_ext_iff] at huv
    rw [planarVec_ext_iff]
    exact ⟨by linarith [huv.1], by linarith [huv.2]⟩
  · intro w
    refine ⟨planarVec ((4 / 3) * w 0) ((4 / 9) * w 1), ?_⟩
    rw [restrictedHessian_twoBodyPrimary_equilateral]
    conv_rhs => rw [← planarVec_eta w]
    rw [planarVec_ext_iff]
    exact ⟨by ring, by ring⟩

/-- Negative benchmark for `IsRestrictedCC`: the non-collision point $(0, 1)$ on the
perpendicular bisector is not a relative normalized central configuration of the equal-mass
two-primary system. -/
theorem not_isRestrictedCC_twoBodyPrimary_unitY :
    ¬ IsRestrictedCC twoBodyEqualMass twoBodyPrimaryConfig (planarVec 0 1) := by
  intro hx
  have hsum := (isRestrictedCC_iff_eq_sum.mp hx).2
  have hn0 : ‖planarVec 0 1 - twoBodyPrimaryConfig 0‖ = Real.sqrt (5 / 4) := by
    rw [twoBodyPrimaryConfig_zero, planarVec_sub, norm_planarVec]; norm_num
  have hn1 : ‖planarVec 0 1 - twoBodyPrimaryConfig 1‖ = Real.sqrt (5 / 4) := by
    rw [twoBodyPrimaryConfig_one, planarVec_sub, norm_planarVec]; norm_num
  have hy := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
  rw [Fin.sum_univ_two, hn0, hn1] at hy
  simp only [twoBodyEqualMass_apply, twoBodyPrimaryConfig_zero, twoBodyPrimaryConfig_one,
    planarVec_sub, planarVec_smul, planarVec_add, planarVec_apply_one] at hy
  have hgt : (1 : ℝ) < Real.sqrt (5 / 4) ^ 3 := by
    have h1 : (1 : ℝ) < Real.sqrt (5 / 4) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    exact one_lt_pow₀ h1 (by norm_num)
  have hpos : 0 < Real.sqrt (5 / 4) ^ 3 := by linarith
  have hlt : 1 / 2 / Real.sqrt (5 / 4) ^ 3 * 1 + 1 / 2 / Real.sqrt (5 / 4) ^ 3 * 1 < 1 := by
    rw [show 1 / 2 / Real.sqrt (5 / 4) ^ 3 * 1 + 1 / 2 / Real.sqrt (5 / 4) ^ 3 * 1 =
      1 / Real.sqrt (5 / 4) ^ 3 by ring, div_lt_one hpos]
    exact hgt
  linarith

/-- On the collision-free positive-mass $(2 + 2)$-body configuration combining
`twoBodyPrimaryConfig` with $P = ((0, 1), (0, 2))$ and unit light masses, the light-body residual
`ccResidual` disagrees with the `+`-sign sum $\mu_j(\nabla_p V_{\mathrm{res}}(Q_N, p_j) +
\sum_{i \ne j} \mu_i (p_j - p_i) / \lVert p_j - p_i \rVert^3)$. -/
theorem counterexample_ccResidual_append_light_plus_sign :
    let μ : Fin 2 → ℝ := fun _ ↦ 1
    let P : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![planarVec 0 1, planarVec 0 2]
    IsCollisionFree (Fin.append twoBodyPrimaryConfig P) ∧
      ccResidual (Fin.append twoBodyEqualMass μ) (Fin.append twoBodyPrimaryConfig P)
          (Fin.natAdd 2 0) ≠
        μ 0 • (restrictedGrad twoBodyEqualMass twoBodyPrimaryConfig (P 0) +
          ∑ i ∈ Finset.univ.erase (0 : Fin 2), (μ i / ‖P 0 - P i‖ ^ 3) • (P 0 - P i)) := by
  intro μ P
  refine ⟨isCollisionFree_append_iff.mpr ⟨isNormalizedCC_twoBodyPrimaryConfig.isCollisionFree,
    ?_, ?_⟩, fun h ↦ ?_⟩
  · rw [isCollisionFree_iff]; intro a b hab; fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · intro heq; have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
      norm_num [P] at h1
    · intro heq; have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
      norm_num [P] at h1
    · exact absurd rfl hab
  · intro i j heq; have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    fin_cases i <;> fin_cases j <;> norm_num [P] at h1
  · rw [ccResidual_append_light] at h
    have hn : ‖P 0 - P 1‖ = 1 := by
      change ‖planarVec 0 1 - planarVec 0 2‖ = 1; rw [planarVec_sub, norm_planarVec]; norm_num
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_two, herase, Finset.sum_singleton, hn]
      at hcoord
    simp only [μ, P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sub_self, smul_zero, zero_add, one_pow, div_one, one_smul, PiLp.add_apply,
      planarVec_sub, planarVec_apply_one] at hcoord
    linarith

end PlanarEquilateralBenchmarks

end Papers.arxiv_2109_09110
