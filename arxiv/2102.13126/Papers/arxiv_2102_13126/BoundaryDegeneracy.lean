module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Hu, Thomas Machon, "Stability of
   highly-twisted Skyrmions from contact topology", arXiv:2102.13126 (v1),
   https://arxiv.org/abs/2102.13126. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13126.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Boundary Contact Degeneracy and Counterexample to Global Boundary Conformal Pullback

This module formalizes the boundary-degeneracy analysis for isolated chiral Skyrmions from Section 2
of Yichen Hu and Thomas Machon, *"Stability of highly-twisted Skyrmions from contact topology"*
(`arXiv:2102.13126v1`, lines 204–219), under standard Lean axioms:

- **Boundary vanishing of Bloch helicity and contact degeneracy**: on `frontier S ∩ M`, the
  Bloch helicity density vanishes whenever the planar field is $C^1$ on `M` and constant on
  `M \ S` (`blochHelicity_eq_zero_on_frontier`, specialized to the unit circle in
  `blochHelicity_eq_zero_on_unitSphere`), so the metric-dual cylindrical 1-form fails to be contact
  on `frontier S × ℝ` (`not_isContactFormAt_on_frontier`), while off-interior planar lifts pull
  back the vertical 1-form trivially (`mpullback_planarLiftDiffeomorph_eq_vertical_off_interior`).
- **Obstruction to uncollared global conformal pullback**: explicit smooth $S^2$-valued family
  witnessing that global conformal pullback $\varphi^* \alpha_1 = \lambda \alpha_0$ across
  `frontier S × ℝ` fails in general without boundary-collar stationarity
  (`exists_isolatedChiralSkyrmion_family_no_global_conformal_pullback`).

## Main declarations

- `Papers.arxiv_2102_13126.blochHelicity_eq_zero_on_frontier`,
- `Papers.arxiv_2102_13126.blochHelicity_eq_zero_on_unitSphere`,
- `Papers.arxiv_2102_13126.mpullback_planarLiftDiffeomorph_eq_vertical_off_interior`,
- `Papers.arxiv_2102_13126.not_isContactFormAt_on_frontier`,
- `Papers.arxiv_2102_13126.exists_isolatedChiralSkyrmion_family_no_global_conformal_pullback`.

## Source correspondence

Read against `main.tex` (`arXiv:2102.13126v1`):
- `main.tex:204-212`: `blochHelicity_eq_zero_on_frontier`, `blochHelicity_eq_zero_on_unitSphere`,
  `mpullback_planarLiftDiffeomorph_eq_vertical_off_interior`, `not_isContactFormAt_on_frontier`.
- `main.tex:213-219`, ``, ``:
  `exists_isolatedChiralSkyrmion_family_no_global_conformal_pullback`.

## Formalization notes

In `main.tex:213-219`, extending Gray's isotopy $G_t : S_0 \times \mathbb{R} \to S_0 \times
\mathbb{R}$ by the identity across $\partial S_0 \times \mathbb{R}$ to establish `\eqref{eq:gray}`
globally on $M \times \mathbb{R}$ requires boundary-collar stationarity near $\partial S_0$,
because $\mathbf{v} \cdot (\nabla' \times \mathbf{v}) = 0$ and the dual 1-form ceases to be
contact on $\partial S_t \times \mathbb{R}$ (`not_isContactFormAt_on_frontier`,
`exists_isolatedChiralSkyrmion_family_no_global_conformal_pullback`). The sharp positive
construction under collar stationarity is formalized in
`Papers.arxiv_2102_13126.StructuralStability`; see `Papers/arxiv_2102_13126/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_13126

open Filter Function Metric Set TopologicalSpace WithLp
open scoped ContDiff Manifold RealInnerProductSpace Topology

private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)
private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

private lemma inner_euc3_eq (u w : Euc3) :
    ⟪u, w⟫ = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma real_norm_sq_euc2 (p : Euc2) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma real_norm_sq_euc3 (x : Euc3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private def proj3To2CLM : Euc3 →L[ℝ] Euc2 :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun x ↦ toLp 2 ![x 0, x 1]
       map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
       map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp } : Euc3 →ₗ[ℝ] Euc2)

private lemma proj3To2CLM_apply (x : Euc3) : proj3To2CLM x = toLp 2 ![x 0, x 1] := rfl

private def embed2To3CLM : Euc2 →L[ℝ] Euc3 :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun p ↦ toLp 2 ![p 0, p 1, 0]
       map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
       map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp } : Euc2 →ₗ[ℝ] Euc3)

private lemma embed2To3CLM_apply (p : Euc2) : embed2To3CLM p = toLp 2 ![p 0, p 1, 0] := rfl

private lemma norm_proj3To2_le (x : Euc3) : ‖proj3To2CLM x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), real_norm_sq_euc2, real_norm_sq_euc3]
  simp only [proj3To2CLM_apply, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (x 2)]

/-! ### 1. Boundary degeneracy and counterexample to global boundary conformal pullback -/

/-- **Boundary vanishing of Bloch helicity**: for an isolated chiral Skyrmion
`IsIsolatedChiralSkyrmionPole M S σ v`, at every boundary point `p ∈ frontier S` where `M \ S`
has interior accumulating at `p`, `v p = verticalPole σ` and `blochHelicity v p = 0`. -/
theorem blochHelicity_eq_zero_on_frontier
    {M S : Opens (EuclideanSpace ℝ (Fin 2))} {σ : ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hv : IsIsolatedChiralSkyrmionPole M S σ v) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hacc : p ∈ closure (interior ((M : Set (EuclideanSpace ℝ (Fin 2))) \ S))) :
    v p = verticalPole σ ∧ EuclideanSpace.blochHelicity v p = 0 := by
  rcases (isIsolatedChiralSkyrmionPole_iff M S σ v).mp hv with
    ⟨_, hSM, _, hv_smooth, _, _, hv_out⟩
  have hpM : p ∈ M := hSM hp.1
  have hp_notS : p ∉ S := fun hpS ↦ hp.2 (S.isOpen.interior_eq.symm ▸ hpS)
  exact ⟨hv_out p hpM hp_notS,
    EuclideanSpace.blochHelicity_eq_zero_of_eq_const_nhdsWithin M.isOpen
      (hv_smooth.of_le (by simp)) (fun q hq ↦ hv_out q hq.1 hq.2) ⟨hp, hpM⟩ hacc⟩

/-- On `M = ball 0 2` and `S = ball 0 1`, every point `p ∈ sphere 0 1` lies on `frontier S` and in
`closure (interior (M \ S))`, so `v p = verticalPole σ` and `blochHelicity v p = 0`. -/
theorem blochHelicity_eq_zero_on_unitSphere
    {σ : ℝ} {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hv : IsIsolatedChiralSkyrmionPole
      (Opens.mk (ball 0 2) isOpen_ball) (Opens.mk (ball 0 1) isOpen_ball) σ v)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    p ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      v p = verticalPole σ ∧ EuclideanSpace.blochHelicity v p = 0 := by
  have hp_norm : ‖p‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hp
  have hp_cl : p ∈ closure (ball (0 : Euc2) 1) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    let r : ℝ := 1 - min (ε / 2) (1 / 2)
    have hr_pos : 0 < r := by linarith [min_le_right (ε / 2) (1 / 2)]
    have hr_lt : r < 1 := by linarith [lt_min (half_pos hε) (by positivity : (0 : ℝ) < 1 / 2)]
    refine ⟨r • p, by simp [norm_smul, hp_norm, abs_of_pos hr_pos, hr_lt], ?_⟩
    rw [dist_eq_norm, show p - r • p = (1 - r) • p by module, norm_smul, hp_norm, mul_one,
      Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr_lt)]
    linarith [min_le_left (ε / 2) (1 / 2), show 1 - r = min (ε / 2) (1 / 2) by ring]
  have hp_front : p ∈ frontier (ball (0 : Euc2) 1) :=
    ⟨hp_cl, by rw [isOpen_ball.interior_eq, mem_ball_zero_iff, hp_norm]; exact lt_irrefl 1⟩
  have hp_acc : p ∈ closure (interior (ball (0 : Euc2) 2 \ ball (0 : Euc2) 1)) := by
    let A : Set Euc2 := {q | 1 < ‖q‖ ∧ ‖q‖ < 2}
    have hA_int : A ⊆ interior (ball (0 : Euc2) 2 \ ball (0 : Euc2) 1) :=
      interior_maximal (fun q ⟨hq1, hq2⟩ ↦ ⟨by simpa [mem_ball_zero_iff] using hq2,
        by simp [not_lt.mpr hq1.le]⟩)
        ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const))
    rw [Metric.mem_closure_iff]; intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by positivity)
    have hδ_lt : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine ⟨(1 + δ) • p, hA_int ?_, ?_⟩
    · simp only [A, Set.mem_ofPred_eq, norm_smul, hp_norm, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < 1 + δ)]
      exact ⟨by linarith, by linarith⟩
    · rw [dist_eq_norm, show p - (1 + δ) • p = (-δ) • p by module, norm_smul, hp_norm, mul_one,
        Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
      linarith [min_le_left (ε / 2) (1 / 2)]
  exact ⟨hp_front, blochHelicity_eq_zero_on_frontier hv hp_front hp_acc⟩

/-- Outside `openCylinder S₀` (and on `frontier S₀ × ℝ`), the pulled-back 1-form
$\beta = F^* \alpha$ under `F = planarLiftDiffeomorph f` evaluates identically to $\sigma \, dz$. -/
theorem mpullback_planarLiftDiffeomorph_eq_vertical_off_interior
    {M S₀ S : Opens (EuclideanSpace ℝ (Fin 2))} {σ : ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hv : IsIsolatedChiralSkyrmionPole M S σ v)
    (f : M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ M)
    (hfS : ∀ p : M, (f p).1 ∈ S ↔ p.1 ∈ S₀)
    (hlift : ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift v) (openCylinder M))
    (x : openCylinder M)
    (hx : (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x).1 ∉ S₀)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    (TauCeti.SmoothForm.mpullback (planarLiftDiffeomorph f) (planarLiftDiffeomorph f).contMDiff
      (EuclideanSpace.metricDualOneFormOn (openCylinder M)
        (EuclideanSpace.cylindricalLift v) hlift)).1 x ![u] =
      σ * (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 3))
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x u)) 2 := by
  rcases (isIsolatedChiralSkyrmionPole_iff M S σ v).mp hv with ⟨_, _, _, _, _, _, hv_out⟩
  let F := planarLiftDiffeomorph f
  have hFx_proj : toLp 2 ![(F x : Euc3) 0, (F x : Euc3) 1] =
      (f (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x)).1 := by
    rw [planarLiftDiffeomorph_coe_apply]; ext i; fin_cases i <;> rfl
  have hv_Fx : EuclideanSpace.cylindricalLift v (F x).1 = verticalPole σ := by
    rw [EuclideanSpace.cylindricalLift_apply]
    exact hv_out _ ((mem_openCylinder_iff M (F x).1).mp (F x).2) (hFx_proj ▸ mt (hfS _).mp hx)
  let p2 : Euc3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
  have hz_eq : p2 ∘ (Subtype.val : openCylinder M → Euc3) ∘ F =
      p2 ∘ (Subtype.val : openCylinder M → Euc3) := by
    funext y; simp [Function.comp_apply, p2, F, planarLiftDiffeomorph_coe_apply]
  have hz_diff := congrArg (fun g ↦ mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, ℝ) g x u) hz_eq
  have hmd_F : MDifferentiableAt 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) F x :=
    F.contMDiff.mdifferentiableAt (by simp)
  have hmd_sub : ∀ y : openCylinder M,
      MDifferentiableAt 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) (Subtype.val : openCylinder M → Euc3) y :=
    fun _ ↦ contMDiff_subtype_val.mdifferentiableAt one_ne_zero
  have hmd_p2 : ∀ z : Euc3, MDifferentiableAt 𝓘(ℝ, Euc3) 𝓘(ℝ, ℝ) p2 z :=
    fun z ↦ (p2.differentiableAt (x := z)).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  rw [mfderiv_comp x (hmd_p2 _) ((hmd_sub _).comp x hmd_F), mfderiv_comp x (hmd_sub _) hmd_F,
    mfderiv_comp x (hmd_p2 _) (hmd_sub _)] at hz_diff
  simp only [ContinuousLinearMap.comp_apply, TauCeti.Manifold.mfderiv_subtype_val] at hz_diff
  have hp2_mf : ∀ (z : Euc3) (w : TangentSpace 𝓘(ℝ, Euc3) z),
      mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, ℝ) p2 z w = (NormedSpace.fromTangentSpace (𝕜 := ℝ) z w) 2 :=
    fun _ w ↦ DFunLike.congr_fun p2.hasFDerivAt.hasMFDerivAt.mfderiv w
  rw [hp2_mf, hp2_mf] at hz_diff
  rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
  have hvec : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) F x (![u] i)) =
      ![mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) F x u] := by ext i; fin_cases i; rfl
  rw [hvec, EuclideanSpace.metricDualOneFormOn_apply, hv_Fx]
  let wF : Euc3 := NormedSpace.fromTangentSpace (𝕜 := ℝ) (F x : Euc3)
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc3)) (F x)
      (mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) F x u))
  have hwF : (mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) F x u : Euc3) = wF := by
    simp [wF, NormedSpace.fromTangentSpace_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  rw [hwF, inner_euc3_eq]
  simp only [verticalPole_apply_zero, verticalPole_apply_one, verticalPole_apply_two, zero_mul,
    zero_add]
  dsimp only [wF]
  exact congrArg (σ * ·) hz_diff

/-- At any boundary point `x ∈ frontier S₀ × ℝ` whose planar image `f(π x) ∈ frontier S` lies in
`closure (interior (M \ S))`, neither $\alpha$ at `F x` nor $\beta = F^* \alpha$ at `x` satisfies
`TauCeti.IsContactFormAt`. -/
theorem not_isContactFormAt_on_frontier
    {M S : Opens (EuclideanSpace ℝ (Fin 2))} {σ : ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hv : IsIsolatedChiralSkyrmionPole M S σ v)
    (f : M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ M)
    (hlift : ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift v) (openCylinder M))
    (x : openCylinder M)
    (hfront : (f (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x)).1 ∈
      frontier (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hacc : (f (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x)).1 ∈
      closure (interior ((M : Set (EuclideanSpace ℝ (Fin 2))) \ S))) :
    let α := EuclideanSpace.metricDualOneFormOn (openCylinder M)
      (EuclideanSpace.cylindricalLift v) hlift
    let F := planarLiftDiffeomorph f
    ¬ TauCeti.IsContactFormAt α.1 (F x) ∧
      ¬ TauCeti.IsContactFormAt (TauCeti.SmoothForm.mpullback F F.contMDiff α).1 x := by
  intro α F
  have hzero := (blochHelicity_eq_zero_on_frontier hv hfront hacc).2
  have hFx_proj : toLp 2 ![(F x : Euc3) 0, (F x : Euc3) 1] =
      (f (EuclideanSpace.cylindricalProj (mem_openCylinder_iff M) x)).1 := by
    rw [planarLiftDiffeomorph_coe_apply]; ext i; fin_cases i <;> rfl
  have hdim : Module.finrank ℝ Euc3 = 2 * 1 + 1 := by rw [finrank_euclideanSpace_fin]
  have hpow_one : ∀ γ : TauCeti.SmoothForm 𝓘(ℝ, Euc3) (openCylinder M) ℝ 2,
      γ.wedgePow 1 = γ := fun γ ↦ by
    apply Subtype.ext; funext y; ext u
    rw [TauCeti.SmoothForm.wedgePow_apply, ContinuousAlternatingMap.wedgePow_succ,
      ContinuousAlternatingMap.pairedWedge_apply_zero_left]
    simp only [ContinuousLinearMap.mul_apply', ContinuousAlternatingMap.wedgePow_zero_apply,
      one_mul]; rfl
  have hα_zero :
      (TauCeti.SmoothForm.wedge α (TauCeti.mextDerivₗ 𝓘(ℝ, Euc3) 1 α)).1 (F x) = 0 := by
    ext w
    have hw_eta : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
    rw [hw_eta, EuclideanSpace.wedge_mextDeriv_metricDualOneFormOn_apply,
      EuclideanSpace.inner_cylindricalLift_curl, hFx_proj, hzero, zero_mul]; rfl
  refine ⟨by
    rw [TauCeti.SmoothForm.isContactFormAt_iff_wedge_wedgePow_apply_ne_zero hdim α (F x), hpow_one]
    exact fun hne ↦ hne hα_zero, ?_⟩
  let β := TauCeti.SmoothForm.mpullback F F.contMDiff α
  rw [TauCeti.SmoothForm.isContactFormAt_iff_wedge_wedgePow_apply_ne_zero hdim β x, not_not,
    hpow_one, TauCeti.SmoothForm.mextDerivₗ_mpullback, ← TauCeti.SmoothForm.mpullback_wedge]
  ext u; rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply, hα_zero]; rfl

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {df dg : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg x) (hgx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((1 / g x ^ 2) • (g x • df - f x • dg)) x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • dg) x := by
    refine ((hasDerivAt_inv hgx).comp_hasFDerivAt x hg).congr_fderiv ?_
    ext w; simp
  simp only [div_eq_mul_inv]
  refine (hf.fun_mul hinv).congr_fderiv ?_
  ext w; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  field_simp [hgx]; ring

/-- **Exact rational Bloch helicity formula for `stereographicBlochField`**: whenever `b : ℝ → ℝ`
is differentiable at $s = p_0^2 + p_1^2$ and $s + b(s)^2 > 0$,
$h_{\mathrm{Bloch}}(\mathbf{v}_b)(p) = (4 b(s)^3 - 4 s b'(s)(s + b(s)^2)) / (s + b(s)^2)^2$. -/
private lemma blochHelicity_stereographicBlochField
    {b : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hb : DifferentiableAt ℝ b (p 0 ^ 2 + p 1 ^ 2))
    (hd : 0 < p 0 ^ 2 + p 1 ^ 2 + b (p 0 ^ 2 + p 1 ^ 2) ^ 2) :
    let s := p 0 ^ 2 + p 1 ^ 2
    EuclideanSpace.blochHelicity (stereographicBlochField b) p =
      (4 * b s ^ 3 - 4 * s * deriv b s * (s + b s ^ 2)) / (s + b s ^ 2) ^ 2 := by
  intro s
  have hd_ne : s + b s ^ 2 ≠ 0 := hd.ne'
  let L0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let L1 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have h0 : HasFDerivAt (fun q : Euc2 ↦ q 0) L0 p := L0.hasFDerivAt
  have h1 : HasFDerivAt (fun q : Euc2 ↦ q 1) L1 p := L1.hasFDerivAt
  let ds : Euc2 →L[ℝ] ℝ := (2 * p 0) • L0 + (2 * p 1) • L1
  have hs : HasFDerivAt (fun q : Euc2 ↦ q 0 ^ 2 + q 1 ^ 2) ds p :=
    ((h0.pow 2).fun_add (h1.pow 2)).congr_fderiv (by ext w; simp [ds, L0, L1])
  let db : Euc2 →L[ℝ] ℝ := deriv b s • ds
  have hb_comp : HasFDerivAt (fun q : Euc2 ↦ b (q 0 ^ 2 + q 1 ^ 2)) db p :=
    (hb.hasDerivAt.comp_hasFDerivAt p hs).congr_fderiv (by ext w; simp [db, s])
  let dd : Euc2 →L[ℝ] ℝ := ds + (2 * b s) • db
  have hd_fd : HasFDerivAt (fun q : Euc2 ↦ q 0 ^ 2 + q 1 ^ 2 + b (q 0 ^ 2 + q 1 ^ 2) ^ 2) dd p :=
    (hs.fun_add (hb_comp.pow 2)).congr_fderiv (by ext w; simp [dd, s])
  have hn0 : HasFDerivAt (fun q : Euc2 ↦ 2 * b (q 0 ^ 2 + q 1 ^ 2) * q 1)
      ((2 * p 1) • db + (2 * b s) • L1) p :=
    ((hb_comp.const_mul 2).fun_mul h1).congr_fderiv (by ext w; simp [s]; ring)
  have hn1 : HasFDerivAt (fun q : Euc2 ↦ -(2 * b (q 0 ^ 2 + q 1 ^ 2) * q 0))
      (-((2 * p 0) • db + (2 * b s) • L0)) p :=
    (((hb_comp.const_mul 2).fun_mul h0).fun_neg).congr_fderiv (by ext w; simp [s]; ring)
  have hn2 : HasFDerivAt (fun q : Euc2 ↦ q 0 ^ 2 + q 1 ^ 2 - b (q 0 ^ 2 + q 1 ^ 2) ^ 2)
      (ds - (2 * b s) • db) p :=
    (hs.fun_sub (hb_comp.pow 2)).congr_fderiv (by ext w; simp [s])
  have hf0 : HasFDerivAt (fun q : Euc2 ↦ stereographicBlochField b q 0)
      ((1 / (s + b s ^ 2) ^ 2) • ((s + b s ^ 2) • ((2 * p 1) • db + (2 * b s) • L1) -
        (2 * b s * p 1) • dd)) p := by
    simpa only [stereographicBlochField_apply_zero] using hasFDerivAt_div_real hn0 hd_fd hd_ne
  have hf1 : HasFDerivAt (fun q : Euc2 ↦ stereographicBlochField b q 1)
      ((1 / (s + b s ^ 2) ^ 2) • ((s + b s ^ 2) • (-((2 * p 0) • db + (2 * b s) • L0)) -
        (-(2 * b s * p 0)) • dd)) p := by
    simpa only [stereographicBlochField_apply_one] using hasFDerivAt_div_real hn1 hd_fd hd_ne
  have hf2 : HasFDerivAt (fun q : Euc2 ↦ stereographicBlochField b q 2)
      ((1 / (s + b s ^ 2) ^ 2) • ((s + b s ^ 2) • (ds - (2 * b s) • db) -
        (s - b s ^ 2) • dd)) p := by
    simpa only [stereographicBlochField_apply_two] using hasFDerivAt_div_real hn2 hd_fd hd_ne
  have hv_diff : DifferentiableAt ℝ (stereographicBlochField b) p := by
    have hsum : stereographicBlochField b = fun q ↦
        stereographicBlochField b q 0 • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
          stereographicBlochField b q 1 • EuclideanSpace.basisFun (Fin 3) ℝ 1 +
          stereographicBlochField b q 2 • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
      funext q; ext j; fin_cases j <;> simp [stereographicBlochField_def]
    rw [hsum]
    exact (((hf0.smul_const _).fun_add (hf1.smul_const _)).fun_add
      (hf2.smul_const _)).differentiableAt
  rw [EuclideanSpace.blochHelicity_apply,
    EuclideanSpace.partialDeriv2_apply_coord hv_diff 1 2,
    EuclideanSpace.partialDeriv2_apply_coord hv_diff 0 2,
    EuclideanSpace.partialDeriv2_apply_coord hv_diff 0 1,
    EuclideanSpace.partialDeriv2_apply_coord hv_diff 1 0,
    EuclideanSpace.partialDeriv2_def, EuclideanSpace.partialDeriv2_def,
    EuclideanSpace.partialDeriv2_def, EuclideanSpace.partialDeriv2_def,
    hf0.fderiv, hf1.fderiv, hf2.fderiv, stereographicBlochField_apply_zero,
    stereographicBlochField_apply_one, stereographicBlochField_apply_two]
  simp only [ds, db, dd, L0, L1, s, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul,
    EuclideanSpace.coe_proj, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
    PiLp.single_apply, ↓reduceIte, one_ne_zero, zero_ne_one]
  set B := b (p 0 ^ 2 + p 1 ^ 2); set B' := deriv b (p 0 ^ 2 + p 1 ^ 2)
  have hD : p 0 ^ 2 + p 1 ^ 2 + B ^ 2 ≠ 0 := hd_ne
  field_simp [hD]; ring

private def variableDecayProfile (t s : ℝ) : ℝ :=
  (1 - Real.smoothTransition t) * expNegInvGlue (1 - s) +
    Real.smoothTransition t * expNegInvGlue ((1 - s) ^ 3)

private lemma variableDecayProfile_pos_of_lt_one (t : ℝ) {s : ℝ} (hs : s < 1) :
    0 < variableDecayProfile t s := by
  have hu : 0 < 1 - s := sub_pos.mpr hs
  have he1 : 0 < expNegInvGlue (1 - s) := expNegInvGlue.pos_of_pos hu
  have he3 : 0 < expNegInvGlue ((1 - s) ^ 3) := expNegInvGlue.pos_of_pos (pow_pos hu 3)
  have hτ0 : 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg t
  have hτ1 : 0 ≤ 1 - Real.smoothTransition t := sub_nonneg.mpr (Real.smoothTransition.le_one t)
  rw [variableDecayProfile]
  rcases eq_or_lt_of_le hτ0 with h0 | hpos
  · rw [← h0, sub_zero, one_mul, zero_mul, add_zero]; exact he1
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hτ1 he1.le) (mul_pos hpos he3)

private lemma variableDecayProfile_eq_zero_of_one_le (t : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    variableDecayProfile t s = 0 := by
  have hu : 1 - s ≤ 0 := sub_nonpos.mpr hs
  have hu3 : (1 - s) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (1 - s)]
  simp [variableDecayProfile, expNegInvGlue.zero_of_nonpos hu, expNegInvGlue.zero_of_nonpos hu3]

private lemma denom_variableDecayProfile_pos (t : ℝ) (p : Euc2) :
    0 < p 0 ^ 2 + p 1 ^ 2 + variableDecayProfile t (p 0 ^ 2 + p 1 ^ 2) ^ 2 := by
  rcases lt_or_ge (p 0 ^ 2 + p 1 ^ 2) 1 with hs | hs
  · have hb := variableDecayProfile_pos_of_lt_one t hs
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  · nlinarith [sq_nonneg (variableDecayProfile t (p 0 ^ 2 + p 1 ^ 2))]

private lemma hasDerivAt_variableDecayProfile (t s : ℝ) :
    HasDerivAt (variableDecayProfile t)
      (-((1 - Real.smoothTransition t) * ((1 - s)⁻¹ ^ 2 * expNegInvGlue (1 - s)) +
        Real.smoothTransition t *
          (((1 - s) ^ 3)⁻¹ ^ 2 * expNegInvGlue ((1 - s) ^ 3) * (3 * (1 - s) ^ 2)))) s := by
  have hglue : ∀ u : ℝ, HasDerivAt expNegInvGlue (u⁻¹ ^ 2 * expNegInvGlue u) u :=
    fun u ↦ by simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 u
  have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) s := by
    simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
  have h3 : HasDerivAt (fun r : ℝ ↦ (1 - r) ^ 3) (-(3 * (1 - s) ^ 2)) s :=
    (h1.pow 3).congr_deriv (by ring)
  have hg1 := ((hglue (1 - s)).comp s h1).congr_deriv
    (show (1 - s)⁻¹ ^ 2 * expNegInvGlue (1 - s) * -1 =
      -((1 - s)⁻¹ ^ 2 * expNegInvGlue (1 - s)) by ring)
  have hg3 := ((hglue ((1 - s) ^ 3)).comp s h3).congr_deriv
    (show ((1 - s) ^ 3)⁻¹ ^ 2 * expNegInvGlue ((1 - s) ^ 3) * -(3 * (1 - s) ^ 2) =
      -(((1 - s) ^ 3)⁻¹ ^ 2 * expNegInvGlue ((1 - s) ^ 3) * (3 * (1 - s) ^ 2)) by ring)
  exact ((hg1.const_mul (1 - Real.smoothTransition t)).fun_add
    (hg3.const_mul (Real.smoothTransition t))).congr_deriv (by ring)

private lemma contDiff_uncurry_variableDecayField :
    ContDiff ℝ ∞
      (Function.uncurry fun t : ℝ ↦ stereographicBlochField (variableDecayProfile t)) := by
  let sq2 : ℝ × Euc2 → ℝ := fun q ↦ q.2 0 ^ 2 + q.2 1 ^ 2
  have h0 : ContDiff ℝ ∞ (fun q : ℝ × Euc2 ↦ q.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × Euc2 ↦ q.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp contDiff_snd
  have hsq : ContDiff ℝ ∞ sq2 := (h0.pow 2).add (h1.pow 2)
  have hτ : ContDiff ℝ ∞ (fun q : ℝ × Euc2 ↦ Real.smoothTransition q.1) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hb : ContDiff ℝ ∞ (fun q : ℝ × Euc2 ↦ variableDecayProfile q.1 (sq2 q)) :=
    ((contDiff_const.sub hτ).mul (expNegInvGlue.contDiff.comp (contDiff_const.sub hsq))).add
      (hτ.mul (expNegInvGlue.contDiff.comp ((contDiff_const.sub hsq).pow 3)))
  have hd : ContDiff ℝ ∞ (fun q : ℝ × Euc2 ↦ sq2 q + variableDecayProfile q.1 (sq2 q) ^ 2) :=
    hsq.add (hb.pow 2)
  have hd_ne : ∀ q : ℝ × Euc2, sq2 q + variableDecayProfile q.1 (sq2 q) ^ 2 ≠ 0 :=
    fun q ↦ (denom_variableDecayProfile_pos q.1 q.2).ne'
  have hc0 := (((contDiff_const (c := (2 : ℝ))).mul hb).mul h1).div hd hd_ne
  have hc1 := ((((contDiff_const (c := (2 : ℝ))).mul hb).mul h0).neg).div hd hd_ne
  have hc2 := (hsq.sub (hb.pow 2)).div hd hd_ne
  have hfn : (Function.uncurry fun t : ℝ ↦ stereographicBlochField (variableDecayProfile t)) =
      fun q : ℝ × Euc2 ↦
        (2 * variableDecayProfile q.1 (sq2 q) * q.2 1 /
            (sq2 q + variableDecayProfile q.1 (sq2 q) ^ 2)) •
          EuclideanSpace.basisFun (Fin 3) ℝ 0 +
        (-(2 * variableDecayProfile q.1 (sq2 q) * q.2 0) /
            (sq2 q + variableDecayProfile q.1 (sq2 q) ^ 2)) •
          EuclideanSpace.basisFun (Fin 3) ℝ 1 +
        ((sq2 q - variableDecayProfile q.1 (sq2 q) ^ 2) /
            (sq2 q + variableDecayProfile q.1 (sq2 q) ^ 2)) •
          EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
    funext ⟨t, p⟩; ext j; fin_cases j <;> simp [Function.uncurry, stereographicBlochField_def, sq2]
  rw [hfn]
  exact ((hc0.smul contDiff_const).add (hc1.smul contDiff_const)).add (hc2.smul contDiff_const)

private lemma isIsolatedChiralSkyrmion_variableDecayField (t : ℝ) :
    IsIsolatedChiralSkyrmion
      (Opens.mk (ball 0 2) isOpen_ball) (Opens.mk (ball 0 1) isOpen_ball)
      (stereographicBlochField (variableDecayProfile t)) ∧
      ∀ p ∈ ball (0 : Euc2) 1,
        0 < EuclideanSpace.blochHelicity (stereographicBlochField (variableDecayProfile t)) p := by
  have hsub : closure (ball (0 : Euc2) 1) ⊆ ball (0 : Euc2) 2 :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
  have hcomp : IsCompact (closure (ball (0 : Euc2) 1)) :=
    (isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hsmooth : ContDiff ℝ ∞ (stereographicBlochField (variableDecayProfile t)) :=
    contDiff_uncurry_variableDecayField.comp (contDiff_const.prodMk contDiff_id)
  have hpos_hel : ∀ p ∈ ball (0 : Euc2) 1,
      0 < EuclideanSpace.blochHelicity (stereographicBlochField (variableDecayProfile t)) p := by
    intro p hp
    let s := p 0 ^ 2 + p 1 ^ 2
    have hs_lt : s < 1 := by
      have hp1 : ‖p‖ < 1 := by simpa [mem_ball_zero_iff] using hp
      change p 0 ^ 2 + p 1 ^ 2 < 1; rw [← real_norm_sq_euc2]; nlinarith [norm_nonneg p]
    have hd_pos := denom_variableDecayProfile_pos t p
    rw [blochHelicity_stereographicBlochField
      (hasDerivAt_variableDecayProfile t s).differentiableAt hd_pos]
    have hb_pos := variableDecayProfile_pos_of_lt_one t hs_lt
    have hb_deriv_nonpos : deriv (variableDecayProfile t) s ≤ 0 := by
      rw [(hasDerivAt_variableDecayProfile t s).deriv]
      have hτ0 := Real.smoothTransition.nonneg t
      have hτ1 : 0 ≤ 1 - Real.smoothTransition t := sub_nonneg.mpr (Real.smoothTransition.le_one t)
      have hterm1 := mul_nonneg hτ1 (mul_nonneg (sq_nonneg (1 - s)⁻¹)
        (expNegInvGlue.nonneg (1 - s)))
      have hterm2 := mul_nonneg hτ0 (mul_nonneg (mul_nonneg (sq_nonneg ((1 - s) ^ 3)⁻¹)
        (expNegInvGlue.nonneg ((1 - s) ^ 3)))
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg (1 - s))))
      linarith
    have hs_nn : 0 ≤ s := by positivity
    have hterm_nonneg : 0 ≤ -(4 * s * deriv (variableDecayProfile t) s *
        (s + variableDecayProfile t s ^ 2)) := by
      have h2 := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 4 * s)
        (neg_nonneg.mpr hb_deriv_nonpos)) hd_pos.le
      linarith
    have hb_cube_pos : 0 < variableDecayProfile t s ^ 3 := pow_pos hb_pos 3
    exact div_pos (by linarith) (sq_pos_of_pos hd_pos)
  refine ⟨(isIsolatedChiralSkyrmion_iff _ _ _).mpr
    ⟨hsub, hcomp, hsmooth.contDiffOn,
      fun p _ ↦ norm_stereographicBlochField (denom_variableDecayProfile_pos t p),
      fun p hp ↦ (hpos_hel p hp).ne', fun p _ hp_not ↦ ?_⟩, hpos_hel⟩
  have hs_ge : 1 ≤ p 0 ^ 2 + p 1 ^ 2 := by
    have hp1 : 1 ≤ ‖p‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hp_not)
    rw [← real_norm_sq_euc2]; nlinarith
  have hs_ne : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by linarith
  have hb0 := variableDecayProfile_eq_zero_of_one_le t hs_ge
  ext j; fin_cases j
  · simp [stereographicBlochField_apply_zero, hb0, unitVertical_apply_zero]
  · simp [stereographicBlochField_apply_one, hb0, unitVertical_apply_one]
  · simp [stereographicBlochField_apply_two, hb0, unitVertical_apply_two, div_self hs_ne]

/-- The canonical $1\pi$ chiral Bloch Skyrmion `isolatedPiSkyrmion` from `Defs.lean` is an
isolated chiral Skyrmion on `ball 0 1 ⊂ ball 0 2` with strictly positive Bloch helicity on
`ball 0 1`. -/
private lemma isIsolatedChiralSkyrmion_isolatedPiSkyrmion :
    IsIsolatedChiralSkyrmion
      (Opens.mk (ball 0 2) isOpen_ball) (Opens.mk (ball 0 1) isOpen_ball) isolatedPiSkyrmion ∧
      ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        0 < EuclideanSpace.blochHelicity isolatedPiSkyrmion p := by
  have h0 : isolatedPiSkyrmion = stereographicBlochField (variableDecayProfile 0) := by
    rw [isolatedPiSkyrmion_def]; congr 1; funext s; simp [variableDecayProfile]
  rw [h0]; exact isIsolatedChiralSkyrmion_variableDecayField 0

private lemma continuous_det_clm3 :
    Continuous (fun A : Euc3 →L[ℝ] Euc3 ↦ LinearMap.det A.toLinearMap) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hfn : (fun A : Euc3 →L[ℝ] Euc3 ↦ LinearMap.det A.toLinearMap) = fun A ↦
      (A (b 0) 0 * A (b 1) 1 * A (b 2) 2 + A (b 1) 0 * A (b 2) 1 * A (b 0) 2 +
        A (b 2) 0 * A (b 0) 1 * A (b 1) 2) -
      (A (b 2) 0 * A (b 1) 1 * A (b 0) 2 + A (b 0) 0 * A (b 2) 1 * A (b 1) 2 +
        A (b 1) 0 * A (b 0) 1 * A (b 2) 2) := by
    funext A; rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
    have hent : ∀ i j : Fin 3, LinearMap.toMatrix b b A.toLinearMap i j = A (b j) i :=
      fun i j ↦ by simp [b, LinearMap.toMatrix_apply]
    simp only [hent]; ring
  rw [hfn]
  have hcoord : ∀ (j i : Fin 3), Continuous (fun A : Euc3 →L[ℝ] Euc3 ↦ A (b j) i) := fun j i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp
      ((ContinuousLinearMap.apply ℝ Euc3 (b j)).continuous)
  fun_prop

private lemma sq_mul_exp_neg_le {w : ℝ} (hw : 0 ≤ w) :
    w ^ 2 * Real.exp (-w) ≤ 16 * Real.exp (-(w / 2)) := by
  have h1 : w / 4 ≤ Real.exp (w / 4) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (w / 4))
  have h2 : (w / 4) ^ 2 ≤ Real.exp (w / 2) := by
    have hp := pow_le_pow_left₀ (by positivity) h1 2
    rwa [sq (Real.exp _), ← Real.exp_add, show w / 4 + w / 4 = w / 2 by ring] at hp
  have h3 : w ^ 2 ≤ 16 * Real.exp (w / 2) := by linarith [show (w / 4) ^ 2 = w ^ 2 / 16 by ring]
  calc
    w ^ 2 * Real.exp (-w) ≤ 16 * Real.exp (w / 2) * Real.exp (-w) :=
      mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = 16 * Real.exp (-(w / 2)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

private lemma blochHelicity_variableDecay_zero_ge {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    Real.exp (-(2 / δ)) ≤
      EuclideanSpace.blochHelicity
        (stereographicBlochField (variableDecayProfile 0)) (toLp 2 ![1 - δ, 0]) := by
  let p0 : Euc2 := toLp 2 ![1 - δ, 0]
  have hs0_eq : p0 0 ^ 2 + p0 1 ^ 2 = (1 - δ) ^ 2 := by simp [p0]
  let s0 : ℝ := p0 0 ^ 2 + p0 1 ^ 2
  have hs0_lt1 : s0 < 1 := by change p0 0 ^ 2 + p0 1 ^ 2 < 1; rw [hs0_eq]; nlinarith
  have hu0_pos : 0 < 1 - s0 := sub_pos.mpr hs0_lt1
  have hb0_eq : variableDecayProfile 0 s0 = Real.exp (-(1 - s0)⁻¹) := by
    simp [variableDecayProfile, expNegInvGlue, not_le.mpr hu0_pos]
  have hb0_le1 : variableDecayProfile 0 s0 ≤ 1 := by
    rw [hb0_eq, Real.exp_le_one_iff]; linarith [inv_pos.mpr hu0_pos]
  have hd0_pos := denom_variableDecayProfile_pos 0 p0
  have hd0_le2 : s0 + variableDecayProfile 0 s0 ^ 2 ≤ 2 := by
    nlinarith [variableDecayProfile_pos_of_lt_one 0 hs0_lt1]
  have hb0_deriv_le0 : deriv (variableDecayProfile 0) s0 ≤ 0 := by
    rw [(hasDerivAt_variableDecayProfile 0 s0).deriv]
    simp only [Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero,
      Right.neg_nonpos_iff]
    exact mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)
  rw [blochHelicity_stereographicBlochField (hasDerivAt_variableDecayProfile 0 s0).differentiableAt
    hd0_pos]
  have hs0_nonneg : 0 ≤ s0 := by positivity
  have hterm_nonneg : 0 ≤ -(4 * s0 * deriv (variableDecayProfile 0) s0 *
      (s0 + variableDecayProfile 0 s0 ^ 2)) := by
    have h2 := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 4 * s0)
      (neg_nonneg.mpr hb0_deriv_le0)) hd0_pos.le
    linarith
  have hcube : Real.exp (-(2 / δ)) ≤ variableDecayProfile 0 s0 ^ 3 := by
    rw [hb0_eq, ← Real.exp_nat_mul, Nat.cast_ofNat]
    apply Real.exp_le_exp.mpr
    have hu0_ge : 3 / 2 * δ ≤ 1 - s0 := by
      change 3 / 2 * δ ≤ 1 - (p0 0 ^ 2 + p0 1 ^ 2); rw [hs0_eq]; nlinarith
    have hinv_le : (1 - s0)⁻¹ ≤ (3 / 2 * δ)⁻¹ := inv_anti₀ (by positivity) hu0_ge
    have h2 : -(2 / δ) = -3 * (3 / 2 * δ)⁻¹ := by field_simp
    linarith
  have hden_le4 : (s0 + variableDecayProfile 0 s0 ^ 2) ^ 2 ≤ 4 := by nlinarith
  change Real.exp (-(2 / δ)) ≤ _ / _
  rw [le_div_iff₀ (sq_pos_of_pos hd0_pos)]; nlinarith [Real.exp_pos (-(2 / δ))]

private lemma blochHelicity_variableDecay_one_le {p1 : Euc2} {L δ : ℝ}
    (hp1_lt1 : ‖p1‖ < 1) (hs1_ge : 1 / 2 ≤ ‖p1‖ ^ 2) (hnorm_diff : 1 - ‖p1‖ ≤ L * δ) :
    EuclideanSpace.blochHelicity (stereographicBlochField (variableDecayProfile 1)) p1 ≤
      1792 * Real.exp (-(1 / (16 * L ^ 3 * δ ^ 3))) := by
  let s1 : ℝ := p1 0 ^ 2 + p1 1 ^ 2
  have hs1_norm : s1 = ‖p1‖ ^ 2 := (real_norm_sq_euc2 p1).symm
  have hs1_lt1 : s1 < 1 := by rw [hs1_norm]; nlinarith [norm_nonneg p1]
  have hs1_ge' : 1 / 2 ≤ s1 := by rw [hs1_norm]; exact hs1_ge
  let u1 : ℝ := 1 - s1
  have hu1_pos : 0 < u1 := sub_pos.mpr hs1_lt1
  have hu1_le_2Lδ : u1 ≤ 2 * L * δ := by
    have hfactor : u1 = (1 - ‖p1‖) * (1 + ‖p1‖) := by
      change 1 - s1 = (1 - ‖p1‖) * (1 + ‖p1‖); rw [hs1_norm]; ring
    rw [hfactor]; nlinarith [norm_nonneg p1]
  have hu1_le1 : u1 ≤ 1 := by
    have hs1_nn : 0 ≤ s1 := by positivity
    linarith
  let w : ℝ := (u1 ^ 3)⁻¹
  have hw_pos : 0 < w := inv_pos.mpr (pow_pos hu1_pos 3)
  have hw_ge1 : 1 ≤ w := (one_le_inv₀ (pow_pos hu1_pos 3)).mpr (by nlinarith [sq_nonneg u1])
  have hw_ge_δ : 1 / (8 * L ^ 3 * δ ^ 3) ≤ w := by
    have hinv := inv_anti₀ (pow_pos hu1_pos 3) (pow_le_pow_left₀ hu1_pos.le hu1_le_2Lδ 3)
    simpa [w, one_div, show (2 * L * δ) ^ 3 = 8 * L ^ 3 * δ ^ 3 by ring] using hinv
  have hb1_eq : variableDecayProfile 1 s1 = Real.exp (-w) := by
    simp [variableDecayProfile, expNegInvGlue, not_le.mpr (pow_pos hu1_pos 3), u1, w]
  have hb1_le1 : variableDecayProfile 1 s1 ≤ 1 := by rw [hb1_eq, Real.exp_le_one_iff]; linarith
  have hd1_pos := denom_variableDecayProfile_pos 1 p1
  have hd1_le2 : s1 + variableDecayProfile 1 s1 ^ 2 ≤ 2 := by
    nlinarith [variableDecayProfile_pos_of_lt_one 1 hs1_lt1]
  have hd1_sq_ge : 1 / 4 ≤ (s1 + variableDecayProfile 1 s1 ^ 2) ^ 2 := by
    have : 1 / 2 ≤ s1 + variableDecayProfile 1 s1 ^ 2 := by
      nlinarith [sq_nonneg (variableDecayProfile 1 s1)]
    nlinarith
  have hb1_deriv : deriv (variableDecayProfile 1) s1 = -(w ^ 2 * Real.exp (-w) * (3 * u1 ^ 2)) := by
    rw [(hasDerivAt_variableDecayProfile 1 s1).deriv]
    have hu1_3 : ¬ ((1 - s1) ^ 3 ≤ 0) := not_le.mpr (pow_pos hu1_pos 3)
    simp [Real.smoothTransition.one, expNegInvGlue, hu1_3, u1, w]
  rw [blochHelicity_stereographicBlochField (hasDerivAt_variableDecayProfile 1 s1).differentiableAt
    hd1_pos]
  have hb1_cube_le : variableDecayProfile 1 s1 ^ 3 ≤ Real.exp (-w) := by
    rw [hb1_eq, ← Real.exp_nat_mul, Nat.cast_ofNat]; exact Real.exp_le_exp.mpr (by linarith)
  have hnum_le : 4 * variableDecayProfile 1 s1 ^ 3 -
      4 * s1 * deriv (variableDecayProfile 1) s1 * (s1 + variableDecayProfile 1 s1 ^ 2) ≤
      28 * (w ^ 2 * Real.exp (-w)) := by
    rw [hb1_deriv]
    have hs1_nonneg : 0 ≤ s1 := by positivity
    have hu1_sq_le1 : u1 ^ 2 ≤ 1 := by nlinarith
    have hprod_le : s1 * (3 * u1 ^ 2) * (s1 + variableDecayProfile 1 s1 ^ 2) ≤ 6 := by
      have hs3 : s1 * (3 * u1 ^ 2) ≤ 3 := by nlinarith
      nlinarith [sq_nonneg u1]
    have hw_sq_ge1 : 1 ≤ w ^ 2 := by nlinarith
    have hexp_nn : 0 ≤ Real.exp (-w) := (Real.exp_pos _).le
    have hmul_le : 4 * s1 * (w ^ 2 * Real.exp (-w) * (3 * u1 ^ 2)) *
        (s1 + variableDecayProfile 1 s1 ^ 2) ≤ 24 * (w ^ 2 * Real.exp (-w)) := by
      rw [show 4 * s1 * (w ^ 2 * Real.exp (-w) * (3 * u1 ^ 2)) *
          (s1 + variableDecayProfile 1 s1 ^ 2) =
          4 * (s1 * (3 * u1 ^ 2) * (s1 + variableDecayProfile 1 s1 ^ 2)) *
            (w ^ 2 * Real.exp (-w)) by ring]
      linarith [mul_le_mul_of_nonneg_right hprod_le (mul_nonneg (sq_nonneg w) hexp_nn)]
    linarith [le_mul_of_one_le_left hexp_nn hw_sq_ge1]
  have hexp_bound : w ^ 2 * Real.exp (-w) ≤ 16 * Real.exp (-(1 / (16 * L ^ 3 * δ ^ 3))) := by
    refine (sq_mul_exp_neg_le hw_pos.le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by norm_num))
    linarith [show 1 / (16 * L ^ 3 * δ ^ 3) = (1 / (8 * L ^ 3 * δ ^ 3)) / 2 by ring]
  change _ / _ ≤ _; rw [div_le_iff₀ (sq_pos_of_pos hd1_pos)]
  have hexp_nn : 0 ≤ Real.exp (-(1 / (16 * L ^ 3 * δ ^ 3))) := (Real.exp_pos _).le
  have := mul_le_mul_of_nonneg_left hd1_sq_ge (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1792) hexp_nn)
  linarith

private lemma no_c2_conformal_pullback_variableDecayField :
    let M : Opens Euc2 := Opens.mk (ball 0 2) isOpen_ball
    let V : ℝ → Euc2 → Euc3 := fun t ↦ stereographicBlochField (variableDecayProfile t)
    ¬ ∃ (φ ψ : Euc3 → Euc3) (lam : Euc3 → ℝ),
        MapsTo φ (openCylinder M) (openCylinder M) ∧ LeftInvOn ψ φ (openCylinder M) ∧
        ContDiffOn ℝ 2 φ (openCylinder M) ∧ DifferentiableOn ℝ ψ (openCylinder M) ∧
        DifferentiableOn ℝ lam (openCylinder M) ∧ (∀ x ∈ openCylinder M, 0 < lam x) ∧
        ∀ x ∈ openCylinder M, ∀ w : Euc3,
          ⟪EuclideanSpace.cylindricalLift (V 1) (φ x), fderiv ℝ φ x w⟫ =
            lam x * ⟪EuclideanSpace.cylindricalLift (V 0) x, w⟫ := by
  intro M V
  rintro ⟨φ, ψ, lam, hφ_map, hleft, hφ_c2, hψ_diff, hlam_diff, hlam_pos, hpull⟩
  let U3 : Set Euc3 := (openCylinder M : Set Euc3)
  have hU3_open : IsOpen U3 := (openCylinder M).isOpen
  have hV_smooth : ∀ t : ℝ, ContDiff ℝ ∞ (EuclideanSpace.cylindricalLift (V t)) := fun t ↦
    (contDiff_uncurry_variableDecayField.comp (contDiff_const.prodMk contDiff_id)).comp
      proj3To2CLM.contDiff
  have hhel_iff : ∀ (t : ℝ) (q : Euc2), q ∈ M →
      (EuclideanSpace.blochHelicity (V t) q ≠ 0 ↔ q ∈ ball (0 : Euc2) 1) := by
    intro t q hqM
    obtain ⟨hiso, hpos⟩ := isIsolatedChiralSkyrmion_variableDecayField t
    refine ⟨fun hne ↦ by_contra fun hnot ↦ hne ?_, fun hq1 ↦ (hpos q hq1).ne'⟩
    rcases eq_or_lt_of_le (not_lt.mp (by simpa [mem_ball_zero_iff] using hnot)) with hq_eq | hq_gt
    · rw [isIsolatedChiralSkyrmion_def] at hiso
      exact (blochHelicity_eq_zero_on_unitSphere hiso (by simp [hq_eq.symm])).2.2
    · have hev : V t =ᶠ[𝓝 q] fun _ ↦ unitVertical := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hq_gt,
          isOpen_ball.mem_nhds hqM] with y hy1 hyM
        exact ((isIsolatedChiralSkyrmion_iff _ _ _).mp hiso).2.2.2.2.2 y hyM
          (by simp [not_lt.mpr hy1.le])
      have hfd : fderiv ℝ (V t) q = 0 := by rw [hev.fderiv_eq]; exact (hasFDerivAt_const _ _).fderiv
      simp [EuclideanSpace.blochHelicity_apply, EuclideanSpace.partialDeriv2_def, hfd]
  have hdet_eq : ∀ x ∈ U3,
      EuclideanSpace.blochHelicity (V 1) (proj3To2CLM (φ x)) *
          LinearMap.det (fderiv ℝ φ x).toLinearMap =
        lam x ^ 2 * EuclideanSpace.blochHelicity (V 0) (proj3To2CLM x) ∧
      LinearMap.det (fderiv ℝ φ x).toLinearMap ≠ 0 := by
    intro x hx
    have hφx : φ x ∈ U3 := hφ_map hx
    have hφ_at : ContDiffAt ℝ 2 φ x := hφ_c2.contDiffAt (hU3_open.mem_nhds hx)
    have hφ_d : DifferentiableAt ℝ φ x := hφ_at.differentiableAt (by norm_num)
    have hψ_d : DifferentiableAt ℝ ψ (φ x) :=
      (hψ_diff (φ x) hφx).differentiableAt (hU3_open.mem_nhds hφx)
    have heq := EuclideanSpace.det_fderiv_mul_inner_curl_eq_of_conformal_pullback hφ_at
      ((hV_smooth 0).differentiable (by simp) x) ((hV_smooth 1).differentiable (by simp) (φ x))
      ((hlam_diff x hx).differentiableAt (hU3_open.mem_nhds hx))
      (eventually_of_mem (hU3_open.mem_nhds hx) hpull)
    rw [EuclideanSpace.inner_cylindricalLift_curl, EuclideanSpace.inner_cylindricalLift_curl] at heq
    have hid_ev : ψ ∘ φ =ᶠ[𝓝 x] id := eventually_of_mem (hU3_open.mem_nhds hx) hleft
    have hcomp_fd : (fderiv ℝ ψ (φ x)).comp (fderiv ℝ φ x) = ContinuousLinearMap.id ℝ Euc3 := by
      rw [← (hψ_d.hasFDerivAt.comp x hφ_d.hasFDerivAt).fderiv, hid_ev.fderiv_eq,
        (hasFDerivAt_id x).fderiv]
    have hdet1 : LinearMap.det (fderiv ℝ ψ (φ x)).toLinearMap *
        LinearMap.det (fderiv ℝ φ x).toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      exact (congrArg LinearMap.det (congrArg ContinuousLinearMap.toLinearMap hcomp_fd)).trans
        LinearMap.det_id
    exact ⟨heq, right_ne_zero_of_mul_eq_one hdet1⟩
  have hball_iff : ∀ x ∈ U3, proj3To2CLM (φ x) ∈ ball (0 : Euc2) 1 ↔
      proj3To2CLM x ∈ ball (0 : Euc2) 1 := fun x hx ↦ by
    obtain ⟨heq, hdet_ne⟩ := hdet_eq x hx
    have hlam2_ne : lam x ^ 2 ≠ 0 := pow_ne_zero 2 (hlam_pos x hx).ne'
    rw [← hhel_iff 1 (proj3To2CLM (φ x)) ((mem_openCylinder_iff M (φ x)).mp (hφ_map hx)),
      ← hhel_iff 0 (proj3To2CLM x) ((mem_openCylinder_iff M x).mp hx)]
    exact ⟨fun h1 h0 ↦ mul_ne_zero h1 hdet_ne (by rw [h0, mul_zero] at heq; exact heq),
      fun h0 h1 ↦ mul_ne_zero hlam2_ne h0 (by rw [h1, zero_mul] at heq; exact heq.symm)⟩
  let xStar : Euc3 := toLp 2 ![1, 0, 0]
  have hxStar_norm2 : ‖proj3To2CLM xStar‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, real_norm_sq_euc2]; simp [proj3To2CLM_apply, xStar]
  have hxStar_U3 : xStar ∈ U3 := by
    rw [SetLike.mem_coe, mem_openCylinder_iff]
    change proj3To2CLM xStar ∈ ball (0 : Euc2) 2
    rw [mem_ball_zero_iff, hxStar_norm2]; norm_num
  have hyStar_ge : 1 ≤ ‖proj3To2CLM (φ xStar)‖ := by
    have hnot : proj3To2CLM xStar ∉ ball (0 : Euc2) 1 := by
      rw [mem_ball_zero_iff, hxStar_norm2]; exact lt_irrefl 1
    exact not_lt.mp (by simpa [mem_ball_zero_iff] using mt (hball_iff xStar hxStar_U3).mp hnot)
  have hφ_dStar : HasFDerivAt φ (fderiv ℝ φ xStar) xStar :=
    ((hφ_c2.contDiffAt (hU3_open.mem_nhds hxStar_U3)).differentiableAt (by norm_num)).hasFDerivAt
  let L : ℝ := ‖fderiv ℝ φ xStar‖ + 1
  have hL_pos : 0 < L := by positivity
  have hLip_ev : ∀ᶠ x in 𝓝 xStar, ‖φ x - φ xStar‖ ≤ L * ‖x - xStar‖ := by
    filter_upwards [hφ_dStar.isLittleO.bound zero_lt_one] with x hx
    have htri : ‖φ x - φ xStar‖ ≤
        ‖φ x - φ xStar - fderiv ℝ φ xStar (x - xStar)‖ + ‖fderiv ℝ φ xStar (x - xStar)‖ := by
      simpa using norm_add_le (φ x - φ xStar - fderiv ℝ φ xStar (x - xStar))
        (fderiv ℝ φ xStar (x - xStar))
    linarith [(fderiv ℝ φ xStar).le_opNorm (x - xStar)]
  let d0 : ℝ := |LinearMap.det (fderiv ℝ φ xStar).toLinearMap|
  have hd0_pos : 0 < d0 := abs_pos.mpr (hdet_eq xStar hxStar_U3).2
  let l0 : ℝ := lam xStar ^ 2
  have hl0_pos : 0 < l0 := sq_pos_of_pos (hlam_pos xStar hxStar_U3)
  have hdet_ev : ∀ᶠ x in 𝓝 xStar, |LinearMap.det (fderiv ℝ φ x).toLinearMap| ≤ 2 * d0 := by
    have hfd_cont := (hφ_c2.continuousOn_fderiv_of_isOpen hU3_open (by norm_num)).continuousAt
      (hU3_open.mem_nhds hxStar_U3)
    have hcont : ContinuousAt (fun x ↦ |LinearMap.det (fderiv ℝ φ x).toLinearMap|) xStar :=
      continuous_abs.continuousAt.comp (continuous_det_clm3.continuousAt.comp hfd_cont)
    filter_upwards [hcont.eventually (gt_mem_nhds (by linarith : d0 < 2 * d0))] with _ hx
    exact hx.le
  have hlam2_ev : ∀ᶠ x in 𝓝 xStar, l0 / 2 ≤ lam x ^ 2 := by
    have hcont : ContinuousAt (fun x ↦ lam x ^ 2) xStar :=
      (((hlam_diff xStar hxStar_U3).differentiableAt
        (hU3_open.mem_nhds hxStar_U3)).continuousAt).pow 2
    filter_upwards [hcont.eventually (lt_mem_nhds (half_lt_self hl0_pos))] with _ hx
    exact hx.le
  have hs1_ev : ∀ᶠ x in 𝓝 xStar, 1 / 2 ≤ ‖proj3To2CLM (φ x)‖ ^ 2 := by
    have hcont : ContinuousAt (fun x ↦ ‖proj3To2CLM (φ x)‖ ^ 2) xStar :=
      ((continuous_norm.comp proj3To2CLM.continuous).continuousAt.comp
        hφ_dStar.continuousAt).pow 2
    filter_upwards [hcont.eventually (lt_mem_nhds (by nlinarith : (1 / 2 : ℝ) <
      ‖proj3To2CLM (φ xStar)‖ ^ 2))] with _ hx
    exact hx.le
  have hU3_ev : ∀ᶠ x in 𝓝 xStar, x ∈ U3 := hU3_open.mem_nhds hxStar_U3
  obtain ⟨r0, hr0_pos, hr0_ball⟩ :=
    Metric.mem_nhds_iff.mp (hU3_ev.and (hLip_ev.and (hdet_ev.and (hlam2_ev.and hs1_ev))))
  let C : ℝ := 7168 * d0 / l0
  let R : ℝ := max 3 (max (1 / r0 + 1) (max (64 * L ^ 3 + 4 * L + 1) (C + 1)))
  have hR_ge3 : 3 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  let δ : ℝ := 1 / R
  have hδ_pos : 0 < δ := div_pos zero_lt_one hR_pos
  have hδ_lt_half : δ < 1 / 2 := by rw [div_lt_div_iff₀ hR_pos zero_lt_two]; linarith
  have hδ_lt_r0 : δ < r0 := by
    have hRr : 1 / r0 + 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have h1 := mul_le_mul_of_nonneg_right hRr hr0_pos.le
    rw [add_mul, one_div_mul_cancel hr0_pos.ne', one_mul] at h1
    exact (div_lt_iff₀ hR_pos).mpr (by linarith)
  let xδ : Euc3 := toLp 2 ![1 - δ, 0, 0]
  have hxδ_dist : ‖xδ - xStar‖ = δ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hδ_pos.le, real_norm_sq_euc3]
    simp only [xδ, xStar, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring
  obtain ⟨hxδ_U3, hxδ_Lip, hxδ_det, hxδ_lam, hxδ_s1_ge⟩ :=
    hr0_ball (by rw [mem_ball, dist_eq_norm, hxδ_dist]; exact hδ_lt_r0)
  have hxδ_in_ball : proj3To2CLM xδ ∈ ball (0 : Euc2) 1 := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, real_norm_sq_euc2]
    simp only [proj3To2CLM_apply, xδ, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have hyδ_in_ball : proj3To2CLM (φ xδ) ∈ ball (0 : Euc2) 1 :=
    (hball_iff xδ hxδ_U3).mpr hxδ_in_ball
  have hhel0_ge := blochHelicity_variableDecay_zero_ge hδ_pos hδ_lt_half
  have hnorm_diff : 1 - ‖proj3To2CLM (φ xδ)‖ ≤ L * δ := by
    have h1 : ‖proj3To2CLM (φ xStar)‖ - ‖proj3To2CLM (φ xδ)‖ ≤
        ‖proj3To2CLM (φ xδ - φ xStar)‖ := by
      rw [map_sub, norm_sub_rev]; exact norm_sub_norm_le _ _
    have h3 : ‖φ xδ - φ xStar‖ ≤ L * δ := by rwa [hxδ_dist] at hxδ_Lip
    linarith [norm_proj3To2_le (φ xδ - φ xStar)]
  have hhel1_le := blochHelicity_variableDecay_one_le
    (by simpa [mem_ball_zero_iff] using hyδ_in_ball) hxδ_s1_ge hnorm_diff
  have hdet_abs := congrArg abs (hdet_eq xδ hxδ_U3).1
  have hhel0_pos := (isIsolatedChiralSkyrmion_variableDecayField 0).2 _ hxδ_in_ball
  have hhel1_pos := (isIsolatedChiralSkyrmion_variableDecayField 1).2 _ hyδ_in_ball
  rw [abs_mul, abs_mul, abs_of_pos hhel1_pos, abs_of_pos (sq_pos_of_pos (hlam_pos xδ hxδ_U3)),
    abs_of_pos hhel0_pos] at hdet_abs
  have hineq1 : l0 / 2 * Real.exp (-(2 / δ)) ≤
      2 * d0 * (1792 * Real.exp (-(1 / (16 * L ^ 3 * δ ^ 3)))) := by
    calc
      l0 / 2 * Real.exp (-(2 / δ))
        ≤ lam xδ ^ 2 * EuclideanSpace.blochHelicity (V 0) (proj3To2CLM xδ) :=
          mul_le_mul hxδ_lam hhel0_ge (Real.exp_pos _).le (by positivity)
      _ = EuclideanSpace.blochHelicity (V 1) (proj3To2CLM (φ xδ)) *
            |LinearMap.det (fderiv ℝ φ xδ).toLinearMap| := hdet_abs.symm
      _ ≤ (1792 * Real.exp (-(1 / (16 * L ^ 3 * δ ^ 3)))) * (2 * d0) :=
          mul_le_mul hhel1_le hxδ_det (abs_nonneg _) (by positivity)
      _ = 2 * d0 * (1792 * Real.exp (-(1 / (16 * L ^ 3 * δ ^ 3)))) := by ring
  let E_exp : ℝ := 1 / (16 * L ^ 3 * δ ^ 3) - 2 / δ
  have hexp_le_C : Real.exp E_exp ≤ C := by
    rw [show E_exp = -(2 / δ) - -(1 / (16 * L ^ 3 * δ ^ 3)) by ring, Real.exp_sub,
      div_le_iff₀ (Real.exp_pos _), show C = 2 * d0 * 1792 / (l0 / 2) by simp [C]; ring,
      div_mul_eq_mul_div, le_div_iff₀ (half_pos hl0_pos)]; linarith
  have hE_le_C : E_exp ≤ C :=
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp E_exp)).trans hexp_le_C
  have hE_eq : E_exp = R * (R ^ 2 / (16 * L ^ 3) - 2) := by
    simp only [E_exp, δ, one_div]; field_simp
  have hRL : 64 * L ^ 3 + 4 * L + 1 ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hR_L : 64 * L ^ 3 ≤ R ^ 2 := by nlinarith [hR_ge3]
  have hquot_ge4 : 4 ≤ R ^ 2 / (16 * L ^ 3) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hRC : C + 1 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  nlinarith

/-- **Compiling $\mathbb{S}^2$-valued counterexample to global boundary conformal pullback**
(`main.tex:213-219`): there exists a smooth family `V : ℝ → ℝ² → ℝ³` with `V 0 = isolatedPiSkyrmion`
such that every `V t` is an isolated chiral Skyrmion on `S = ball 0 1 ⊂ M = ball 0 2` with
`blochHelicity (V t) > 0` on `S`, yet no $C^2$ diffeomorphism (nor smooth diffeomorphism of
`openCylinder M`) and differentiable positive `lam` satisfy $\varphi^* \alpha_1 = \lambda \alpha_0$
globally on `openCylinder M` across `frontier S × ℝ`. -/
theorem exists_isolatedChiralSkyrmion_family_no_global_conformal_pullback :
    let M : Opens (EuclideanSpace ℝ (Fin 2)) := Opens.mk (ball 0 2) isOpen_ball
    let S : Opens (EuclideanSpace ℝ (Fin 2)) := Opens.mk (ball 0 1) isOpen_ball
    ∃ (V : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
      (h0 : ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift (V 0)) (openCylinder M))
      (h1 : ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift (V 1)) (openCylinder M)),
      ContDiff ℝ ∞ (Function.uncurry V) ∧ V 0 = isolatedPiSkyrmion ∧
      (∀ t : ℝ, IsIsolatedChiralSkyrmion M S (V t) ∧
        ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          0 < EuclideanSpace.blochHelicity (V t) p) ∧
      (¬ ∃ (φ ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
          (lam : EuclideanSpace ℝ (Fin 3) → ℝ),
          MapsTo φ (openCylinder M) (openCylinder M) ∧ LeftInvOn ψ φ (openCylinder M) ∧
          ContDiffOn ℝ 2 φ (openCylinder M) ∧ DifferentiableOn ℝ ψ (openCylinder M) ∧
          DifferentiableOn ℝ lam (openCylinder M) ∧ (∀ x ∈ openCylinder M, 0 < lam x) ∧
          ∀ x ∈ openCylinder M, ∀ w : EuclideanSpace ℝ (Fin 3),
            ⟪EuclideanSpace.cylindricalLift (V 1) (φ x), fderiv ℝ φ x w⟫ =
              lam x * ⟪EuclideanSpace.cylindricalLift (V 0) x, w⟫) ∧
      (¬ ∃ (φ : openCylinder M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
              𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ openCylinder M)
          (lam : openCylinder M → ℝ),
          MDifferentiable 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) lam ∧
          (∀ x : openCylinder M, 0 < lam x) ∧
          ∀ x : openCylinder M,
            (TauCeti.SmoothForm.mpullback φ φ.contMDiff
              (EuclideanSpace.metricDualOneFormOn (openCylinder M)
                (EuclideanSpace.cylindricalLift (V 1)) h1)).1 x =
              lam x • (EuclideanSpace.metricDualOneFormOn (openCylinder M)
                (EuclideanSpace.cylindricalLift (V 0)) h0).1 x) := by
  intro M S
  let V : ℝ → Euc2 → Euc3 := fun t ↦ stereographicBlochField (variableDecayProfile t)
  have hlift_smooth : ∀ t : ℝ, ContDiffOn ℝ ∞ (EuclideanSpace.cylindricalLift (V t))
      (openCylinder M) := fun t ↦
    EuclideanSpace.contDiffOn_cylindricalLift (fun x hx ↦ (mem_openCylinder_iff M x).mp hx)
      ((isIsolatedChiralSkyrmion_iff M S (V t)).mp
        (isIsolatedChiralSkyrmion_variableDecayField t).1).2.2.1
  refine ⟨V, hlift_smooth 0, hlift_smooth 1, contDiff_uncurry_variableDecayField,
    by dsimp only [V]; rw [isolatedPiSkyrmion_def]; congr 1; funext s; simp [variableDecayProfile],
    isIsolatedChiralSkyrmion_variableDecayField, no_c2_conformal_pullback_variableDecayField, ?_⟩
  rintro ⟨φ, lam, hlam_md, hlam_pos, hpull⟩
  apply no_c2_conformal_pullback_variableDecayField
  let φ_ext : Euc3 → Euc3 := Subtype.val.extend (Subtype.val ∘ φ) id
  let ψ_ext : Euc3 → Euc3 := Subtype.val.extend (Subtype.val ∘ φ.symm) id
  let lam_ext : Euc3 → ℝ := Subtype.val.extend lam (fun _ ↦ 1)
  have hφ_eq : ∀ x : openCylinder M, φ_ext x.1 = (φ x).1 :=
    fun x ↦ Subtype.val_injective.extend_apply (Subtype.val ∘ φ) id x
  have hψ_eq : ∀ x : openCylinder M, ψ_ext x.1 = (φ.symm x).1 :=
    fun x ↦ Subtype.val_injective.extend_apply (Subtype.val ∘ φ.symm) id x
  have hlam_eq : ∀ x : openCylinder M, lam_ext x.1 = lam x :=
    fun x ↦ Subtype.val_injective.extend_apply lam (fun _ ↦ 1) x
  have hφ_c2 : ContDiffOn ℝ 2 φ_ext (openCylinder M) := fun x hx ↦
    ((contMDiffAt_iff_contDiffAt.mp (((contMDiff_subtype_val.comp φ.contMDiff).contMDiffAt
      (x := ⟨x, hx⟩)).extend_subtypeVal id)).of_le (by norm_num)).contDiffWithinAt
  have hψ_diff : DifferentiableOn ℝ ψ_ext (openCylinder M) := fun x hx ↦
    ((contMDiffAt_iff_contDiffAt.mp (((contMDiff_subtype_val.comp φ.symm.contMDiff).contMDiffAt
      (x := ⟨x, hx⟩)).extend_subtypeVal id)).differentiableAt (by simp)).differentiableWithinAt
  have hlam_diff : DifferentiableOn ℝ lam_ext (openCylinder M) := fun x hx ↦ by
    have hev : lam_ext ∘ (Subtype.val : openCylinder M → Euc3) = lam := funext hlam_eq
    have hmd : MDifferentiableAt 𝓘(ℝ, Euc3) 𝓘(ℝ, ℝ) lam_ext x := by
      rw [← TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff (x := ⟨x, hx⟩), hev]
      exact hlam_md ⟨x, hx⟩
    exact (mdifferentiableAt_iff_differentiableAt.mp hmd).differentiableWithinAt
  refine ⟨φ_ext, ψ_ext, lam_ext,
    fun x hx ↦ by rw [hφ_eq ⟨x, hx⟩]; exact (φ ⟨x, hx⟩).2,
    fun x hx ↦ by rw [hφ_eq ⟨x, hx⟩, hψ_eq (φ ⟨x, hx⟩), φ.symm_apply_apply],
    hφ_c2, hψ_diff, hlam_diff,
    fun x hx ↦ by rw [hlam_eq ⟨x, hx⟩]; exact hlam_pos ⟨x, hx⟩, fun x hx w ↦ ?_⟩
  let xM : openCylinder M := ⟨x, hx⟩
  let u : TangentSpace 𝓘(ℝ, Euc3) xM :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc3)) xM).symm
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)
  have hu_euc : (u : Euc3) = w := by
    have h := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Euc3)) xM).apply_symm_apply
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)
    rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at h
    exact h.trans ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply w)
  have hmf_euc : (mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) φ xM u : Euc3) = fderiv ℝ φ_ext x w := by
    have h1 := congrArg (fun g ↦ mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) g xM u) (funext hφ_eq).symm
    change mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) (Subtype.val ∘ φ) xM u =
      mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) (φ_ext ∘ Subtype.val) xM u at h1
    rw [TauCeti.Manifold.mfderiv_subtype_val_comp_apply,
      TauCeti.Manifold.mfderiv_comp_subtype_val_apply] at h1
    have hφ_d := (hφ_c2.differentiableOn (by simp) x hx).differentiableAt
      ((openCylinder M).isOpen.mem_nhds hx)
    exact h1.trans ((DFunLike.congr_fun hφ_d.hasFDerivAt.hasMFDerivAt.mfderiv u).trans
      (congrArg (fderiv ℝ φ_ext x) hu_euc))
  have hp := DFunLike.congr_fun (hpull xM) ![u]
  rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply] at hp
  have hvec : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) φ xM (![u] i)) =
      ![mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, Euc3) φ xM u] := by ext i; fin_cases i; rfl
  rw [hvec, EuclideanSpace.metricDualOneFormOn_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, EuclideanSpace.metricDualOneFormOn_apply, hmf_euc, hu_euc, ← hφ_eq xM,
    ← hlam_eq xM] at hp
  exact hp


end Papers.arxiv_2102_13126

end
