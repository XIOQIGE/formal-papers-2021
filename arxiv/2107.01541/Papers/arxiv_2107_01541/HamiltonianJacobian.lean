module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kunze, "A second look at the Kurth
   solution in galactic dynamics", arXiv:2107.01541, https://arxiv.org/abs/2107.01541 (Kinetic
   and Related Models, DOI: 10.3934/krm.2021028). Original paper copyright (c) 2021 Markus Kunze,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original author is implied. See
   README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Papers.arxiv_2107_01541.VlasovPoisson
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent

import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Planar Symplectic Jacobians and Spherical Vlasov Ansatz Reduction

Planar Hamiltonian Jacobian conservation and spherical Vlasov ansatz reduction for general
and $\beta$-independent spherically symmetric transformations $(R, P, B)$:

1. **Planar symplectic linear algebra & local Liouville preservation**:
   `Papers.«arxiv-2107.01541».symplectic_clm_finTwo_iff_det_eq_one`,
   `Papers.«arxiv-2107.01541».hamiltonianVectorField_real_prod_eq`,
   `Papers.«arxiv-2107.01541».det_fderiv_timeDependentHamiltonianFlow_eq_one`,
   `Papers.«arxiv-2107.01541».jacobianDet2`, local Liouville PDE theorem
   `Papers.«arxiv-2107.01541».hasDerivAt_det_fderiv_of_hamiltonian` /
   `Papers.«arxiv-2107.01541».jacobianDet2_eq_initial_of_hamiltonian`, and
   `Papers.«arxiv-2107.01541».jacobianDet2_comp_flow_eq`.
2. **General `(R, P, B)(t, r, p_r, β)` ansatz (`\label{f_ast}`) & full spherical Vlasov chain rule
   (`\label{ziss}`)**:
   `Papers.«arxiv-2107.01541».generalAnsatzRadial`,
   `Papers.«arxiv-2107.01541».generalAnsatzPhaseFunc`,
   `Papers.«arxiv-2107.01541».vlasovResidual_generalAnsatz_eq`.
3. **Specialized `(R, P)(t, r, p_r)`, `B = β` ansatz & $\beta$-polynomial extraction
   (`\label{fiss}`--`\label{trae2}`)**:
   `Papers.«arxiv-2107.01541».ansatzRadial`, `Papers.«arxiv-2107.01541».ansatzPhaseFunc`,
   `Papers.«arxiv-2107.01541».vlasovResidual_ansatz_eq`,
   `Papers.«arxiv-2107.01541».beta_poly_coeffs_eq_zero_of_three_pts`,
   `Papers.«arxiv-2107.01541».reduced_pde_of_vlasov`,
   `Papers.«arxiv-2107.01541».prod_partial_eq_one`.

Planar 2D change-of-variables and radial Poisson force matching (`\label{gema}`--`\label{umd}`)
are formalized in `Papers.«arxiv-2107.01541».ForceMatching`.

## Main declarations

* `Papers.«arxiv-2107.01541».symplectic_clm_finTwo_iff_det_eq_one`,
  `Papers.«arxiv-2107.01541».hamiltonianVectorField_real_prod_eq`,
  `Papers.«arxiv-2107.01541».det_fderiv_timeDependentHamiltonianFlow_eq_one`,
  `Papers.«arxiv-2107.01541».det_fderiv_timeDependentHamiltonianFlow_between_eq_one`,
  `Papers.«arxiv-2107.01541».jacobianDet2`, `Papers.«arxiv-2107.01541».jacobianDet2_def`,
  `Papers.«arxiv-2107.01541».det_fderiv_prodMk_eq_jacobianDet2`,
  `Papers.«arxiv-2107.01541».jacobianDet2_comp`,
  `Papers.«arxiv-2107.01541».hasDerivAt_det_fderiv_of_hamiltonian`,
  `Papers.«arxiv-2107.01541».jacobianDet2_eq_initial_of_hamiltonian`,
  `Papers.«arxiv-2107.01541».jacobianDet2_comp_flow_eq`,
  `Papers.«arxiv-2107.01541».jacobianDet2_eq_initial_of_timeDependentHamiltonianFlow`,
  `Papers.«arxiv-2107.01541».generalAnsatzRadial`,
  `Papers.«arxiv-2107.01541».generalAnsatzRadial_def`,
  `Papers.«arxiv-2107.01541».generalAnsatzPhaseFunc`,
  `Papers.«arxiv-2107.01541».generalAnsatzPhaseFunc_def`,
  `Papers.«arxiv-2107.01541».vlasovResidual_generalAnsatz_eq`,
  `Papers.«arxiv-2107.01541».ansatzRadial`, `Papers.«arxiv-2107.01541».ansatzRadial_def`,
  `Papers.«arxiv-2107.01541».ansatzPhaseFunc`, `Papers.«arxiv-2107.01541».ansatzPhaseFunc_def`,
  `Papers.«arxiv-2107.01541».exists_vec3_of_sphericalVars`,
  `Papers.«arxiv-2107.01541».vlasovResidual_ansatz_eq`,
  `Papers.«arxiv-2107.01541».beta_poly_coeffs_eq_zero_of_three_pts`,
  `Papers.«arxiv-2107.01541».reduced_pde_of_vlasov`,
  `Papers.«arxiv-2107.01541».prod_partial_eq_one`.

## Source correspondence

* `main.tex` Section 1: `\label{f_ast}` (lines 275-279);
  Section 2: `\label{ziss}`--`\label{trae2}` (lines 375-452), `\label{Zvont}`, `\label{ist1}`
  (lines 463-483).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2107_01541

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient Laplacian NNReal Real RealInnerProductSpace Topology

/-! ### 1. Planar Symplectic Linear Algebra and Local Liouville Preservation -/

section PlanarSymplecticLiouville

private lemma stdSymplecticForm_real_prod_apply (u v : ℝ × ℝ) :
    TauCeti.stdSymplecticForm (V := ℝ) u v = u.1 * v.2 - u.2 * v.1 := by
  simp [TauCeti.stdSymplecticForm_apply, mul_comm]

private lemma stdSymplecticForm_apply_clm_finTwo (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (u v : ℝ × ℝ) :
    TauCeti.stdSymplecticForm (V := ℝ) (L u) (L v) =
      (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).det * TauCeti.stdSymplecticForm (V := ℝ) u v := by
  have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hLu : L u = u.1 • L (1, 0) + u.2 • L (0, 1) := by
    conv_lhs => rw [hu, map_add, map_smul, map_smul]
  have hLv : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
  rw [hLu, hLv, TauCeti.SymplecticForm.apply_smul_add_smul, stdSymplecticForm_real_prod_apply,
    stdSymplecticForm_real_prod_apply, LinearMap.det_finTwoProd (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)]
  change _ = ((L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1) * (u.1 * v.2 - u.2 * v.1)
  ring

/-- A continuous linear endomorphism of `ℝ × ℝ` preserves `TauCeti.stdSymplecticForm (V := ℝ)` iff
its determinant equals `1`. -/
theorem symplectic_clm_finTwo_iff_det_eq_one (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    (∀ u v : ℝ × ℝ, TauCeti.stdSymplecticForm (V := ℝ) (L u) (L v) =
      TauCeti.stdSymplecticForm (V := ℝ) u v) ↔ (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).det = 1 := by
  refine ⟨fun h ↦ ?_, fun hdet u v ↦ ?_⟩
  · have h0 := h (1, 0) (0, 1)
    rw [stdSymplecticForm_apply_clm_finTwo, stdSymplecticForm_real_prod_apply] at h0; simpa using h0
  · rw [stdSymplecticForm_apply_clm_finTwo, hdet, one_mul]

/-- On `ℝ × ℝ`, the Hamiltonian vector field of a function `h` differentiable at `p` is
`(partialSnd h p, -partialFst h p)`. -/
theorem hamiltonianVectorField_real_prod_eq {h : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hh : DifferentiableAt ℝ h p) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField h p =
      (partialSnd h p, -partialFst h p) := by
  refine TauCeti.stdSymplecticForm_hamiltonianVectorField (hh.hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_))
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hL : fderiv ℝ h p v = v.1 * partialFst h p + v.2 * partialSnd h p := by
    conv_lhs => rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [← hh.hasFDerivAt.partialFst_eq, ← hh.hasFDerivAt.partialSnd_eq]
  simp [hL]

/-- Every two-time evolution map `(s, t)` of a jointly `C^2` planar Hamiltonian `H` with
globally Lipschitz suspension has Jacobian determinant `1`. -/
theorem det_fderiv_timeDependentHamiltonianFlow_between_eq_one
    (H : ℝ → ℝ × ℝ → ℝ) {K : ℝ≥0} (hX : LipschitzWith K
      ((TauCeti.stdSymplecticForm (V := ℝ)).timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) (s t : ℝ) (z : ℝ × ℝ) :
    ((fderiv ℝ ((TauCeti.stdSymplecticForm (V := ℝ)).timeDependentHamiltonianFlow H hX s t)
      z).toLinearMap).det = 1 :=
  (symplectic_clm_finTwo_iff_det_eq_one _).mp fun u v ↦
    (TauCeti.stdSymplecticForm (V := ℝ)).apply_fderiv_timeDependentHamiltonianFlow hX hH s t z u v

/-- Every time-`t` evolution map from `0` of a jointly `C^2` planar Hamiltonian `H` with
globally Lipschitz suspension has Jacobian determinant `1`. -/
theorem det_fderiv_timeDependentHamiltonianFlow_eq_one
    (H : ℝ → ℝ × ℝ → ℝ) {K : ℝ≥0} (hX : LipschitzWith K
      ((TauCeti.stdSymplecticForm (V := ℝ)).timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) (t : ℝ) (z : ℝ × ℝ) :
    ((fderiv ℝ ((TauCeti.stdSymplecticForm (V := ℝ)).timeDependentHamiltonianFlow H hX 0 t)
      z).toLinearMap).det = 1 :=
  det_fderiv_timeDependentHamiltonianFlow_between_eq_one H hX hH 0 t z

/-- Planar Jacobian determinant `∂_r R · ∂_p P - ∂_p R · ∂_r P` of `(r, p) ↦ (R t r p, P t r p)`. -/
def jacobianDet2 (R P : ℝ → ℝ → ℝ → ℝ) (t r p : ℝ) : ℝ :=
  partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p) *
      partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p) -
    partialSnd (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p) *
      partialFst (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p)

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».jacobianDet2`. -/
theorem jacobianDet2_def (R P : ℝ → ℝ → ℝ → ℝ) (t r p : ℝ) :
    jacobianDet2 R P t r p = partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p) *
      partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p) -
      partialSnd (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p) *
      partialFst (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p) := rfl

/-- Planar Jacobian determinant with zero first component vanishes. -/
@[simp, grind =] theorem jacobianDet2_zero_left (P : ℝ → ℝ → ℝ → ℝ) (t r p : ℝ) :
    jacobianDet2 0 P t r p = 0 := by simp [jacobianDet2_def, partialFst_def, partialSnd_def]
/-- Planar Jacobian determinant with zero second component vanishes. -/
@[simp, grind =] theorem jacobianDet2_zero_right (R : ℝ → ℝ → ℝ → ℝ) (t r p : ℝ) :
    jacobianDet2 R 0 t r p = 0 := by simp [jacobianDet2_def, partialFst_def, partialSnd_def]
/-- Planar Jacobian determinant with constant first component vanishes. -/
@[simp] theorem jacobianDet2_const_left (c : ℝ) (P : ℝ → ℝ → ℝ → ℝ) (t r p : ℝ) :
    jacobianDet2 (fun _ _ _ ↦ c) P t r p = 0 := by simp [jacobianDet2_def]
/-- Planar Jacobian determinant with constant second component vanishes. -/
@[simp] theorem jacobianDet2_const_right (R : ℝ → ℝ → ℝ → ℝ) (c : ℝ) (t r p : ℝ) :
    jacobianDet2 R (fun _ _ _ ↦ c) t r p = 0 := by simp [jacobianDet2_def]
/-- Planar Jacobian determinant of a repeated map vanishes. -/
@[simp, grind =] theorem jacobianDet2_self (R : ℝ → ℝ → ℝ → ℝ) (t r p : ℝ) :
    jacobianDet2 R R t r p = 0 := by rw [jacobianDet2_def]; ring
/-- Negating the first component negates `Papers.«arxiv-2107.01541».jacobianDet2`. -/
theorem jacobianDet2_neg_left (R P : ℝ → ℝ → ℝ → ℝ) (t r p : ℝ) :
    jacobianDet2 (-R) P t r p = -jacobianDet2 R P t r p := by simp [jacobianDet2_def]; ring
/-- Negating the second component negates `Papers.«arxiv-2107.01541».jacobianDet2`. -/
theorem jacobianDet2_neg_right (R P : ℝ → ℝ → ℝ → ℝ) (t r p : ℝ) :
    jacobianDet2 R (-P) t r p = -jacobianDet2 R P t r p := by simp [jacobianDet2_def]; ring
/-- Swapping the two components negates `Papers.«arxiv-2107.01541».jacobianDet2`. -/
theorem jacobianDet2_swap (R P : ℝ → ℝ → ℝ → ℝ) (t r p : ℝ) :
    jacobianDet2 P R t r p = -jacobianDet2 R P t r p := by
  rw [jacobianDet2_def, jacobianDet2_def]; ring
/-- Planar Jacobian determinant of the coordinate projections `(r, p) ↦ (r, p)` equals `1`. -/
theorem jacobianDet2_id (t r p : ℝ) :
    jacobianDet2 (fun _ x _ ↦ x) (fun _ _ y ↦ y) t r p = 1 := by simp [jacobianDet2_def]
/-- When `R` is independent of the second variable, `jacobianDet2` reduces to `∂_r R · ∂_p P`. -/
@[simp] theorem jacobianDet2_indep_snd (R₀ : ℝ → ℝ → ℝ) (P : ℝ → ℝ → ℝ → ℝ) (t r p : ℝ) :
    jacobianDet2 (fun s x _ ↦ R₀ s x) P t r p =
      deriv (R₀ t) r * partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p) := by
  simp [jacobianDet2_def]
/-- When `partialSnd R = 0` at `(r, p)`, `jacobianDet2` equals `∂_r R · ∂_p P`. -/
theorem jacobianDet2_eq_mul_of_partialSnd_eq_zero {R P : ℝ → ℝ → ℝ → ℝ} {t r p : ℝ}
    (hSnd : partialSnd (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p) = 0) :
    jacobianDet2 R P t r p = partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p) *
      partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p) := by
  rw [jacobianDet2_def, hSnd, zero_mul, sub_zero]

private lemma det_fderiv_planar_eq {f : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    (fderiv ℝ f p).toLinearMap.det = partialFst (fun q ↦ (f q).1) p *
      partialSnd (fun q ↦ (f q).2) p - partialSnd (fun q ↦ (f q).1) p *
      partialFst (fun q ↦ (f q).2) p := by
  have h1 := hf.fst.hasFDerivAt; have h2 := hf.snd.hasFDerivAt
  rw [(h1.prodMk h2).fderiv, LinearMap.det_finTwoProd]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply]
  rw [← h1.partialFst_eq, ← h1.partialSnd_eq, ← h2.partialFst_eq, ← h2.partialSnd_eq]; ring

/-- Bridge between `(fderiv ℝ (fun q ↦ (R t q.1 q.2, P t q.1 q.2)) (r, p)).toLinearMap.det`
and `Papers.«arxiv-2107.01541».jacobianDet2 R P t r p`. -/
theorem det_fderiv_prodMk_eq_jacobianDet2 {R P : ℝ → ℝ → ℝ → ℝ} {t r p : ℝ}
    (hR : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p))
    (hP : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p)) :
    ((fderiv ℝ (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) (r, p)).toLinearMap).det =
      jacobianDet2 R P t r p := by rw [det_fderiv_planar_eq (hR.prodMk hP), jacobianDet2_def]

/-- Multiplicativity of `Papers.«arxiv-2107.01541».jacobianDet2` under composition with a
planar map `Φ`. -/
theorem jacobianDet2_comp {R P : ℝ → ℝ → ℝ → ℝ} {Φ Y : ℝ × ℝ → ℝ × ℝ} {t r p : ℝ}
    (hEq : ∀ q : ℝ × ℝ, (R t q.1 q.2, P t q.1 q.2) = Φ (Y q))
    (hY : DifferentiableAt ℝ Y (r, p)) (hΦ : DifferentiableAt ℝ Φ (Y (r, p))) :
    jacobianDet2 R P t r p =
      (fderiv ℝ Φ (Y (r, p))).toLinearMap.det * (fderiv ℝ Y (r, p)).toLinearMap.det := by
  have hcomp : HasFDerivAt (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2))
      ((fderiv ℝ Φ (Y (r, p))).comp (fderiv ℝ Y (r, p))) (r, p) := by
    rw [show (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) = Φ ∘ Y from funext hEq]
    exact hΦ.hasFDerivAt.comp (r, p) hY.hasFDerivAt
  rw [← det_fderiv_prodMk_eq_jacobianDet2 hcomp.differentiableAt.fst hcomp.differentiableAt.snd,
    hcomp.fderiv, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]

private lemma hasDerivAt_partial_slice_of_ham {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiffOn ℝ 2 F Ω) {JgradH : ℝ × ℝ → ℝ × ℝ}
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hJ : ContDiffOn ℝ 1 JgradH V)
    (t a : ℝ) (hta : (t, a) ∈ Ω) (hFV : F (t, a) ∈ V)
    (hev : (fun x ↦ partialFst F (t, x)) =ᶠ[𝓝 a] fun x ↦ JgradH (F (t, x))) :
    HasDerivAt (fun s ↦ partialSnd F (s, a)) ((partialSnd F (t, a)).1 •
      partialFst JgradH (F (t, a)) + (partialSnd F (t, a)).2 • partialSnd JgradH (F (t, a))) t := by
  have hd := ((hF.partialSnd hΩ).differentiableAt_fst hΩ le_rfl hta).hasDerivAt
  have hFx := (hF.differentiableAt_snd hΩ (by norm_num) hta).hasDerivAt
  dsimp only at hd hFx
  change HasDerivAt (fun s ↦ partialSnd F (s, a)) (partialFst (partialSnd F) (t, a)) t at hd
  have heq : partialSnd (partialFst F) (t, a) = (partialSnd F (t, a)).1 •
      partialFst JgradH (F (t, a)) + (partialSnd F (t, a)).2 • partialSnd JgradH (F (t, a)) := by
    rw [partialSnd_def, hev.deriv_eq]; exact (hasDerivAt_comp_curve hV hJ hFV hFx.fst hFx.snd).deriv
  rwa [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hF hta, heq] at hd

private lemma hasDerivAt_prod_fst {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun s ↦ (f s).1) v.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t hf
private lemma hasDerivAt_prod_snd {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun s ↦ (f s).2) v.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t hf

/-- **Local Liouville PDE theorem**: if `Z : ℝ → ℝ × ℝ → ℝ × ℝ` is jointly `C^2` on `ℝ × U` for
an open planar set `U`, `H t` is `C^2` on an open neighborhood `V` of `Z t z`, and `Z` solves
`∂_t Z = (∂_p H(t, Z), -∂_r H(t, Z))` at time `t` on a neighborhood of `z`, then
`s ↦ det(D Z_s(z))` has zero time derivative at `t`. No global Lipschitz bound is required. -/
theorem hasDerivAt_det_fderiv_of_hamiltonian {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {Z : ℝ → ℝ × ℝ → ℝ × ℝ} (hZ : ContDiffOn ℝ 2 (Function.uncurry Z) (Set.univ ×ˢ U))
    {H : ℝ → ℝ × ℝ → ℝ} {t : ℝ} {z : ℝ × ℝ} (hz : z ∈ U) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hZV : Z t z ∈ V) (hH : ContDiffOn ℝ 2 (H t) V) {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 z)
    (hODE : ∀ z' ∈ N, HasDerivAt (fun τ ↦ Z τ z')
      (partialSnd (H t) (Z t z'), -partialFst (H t) (Z t z')) t) :
    HasDerivAt (fun s ↦ (fderiv ℝ (Z s) z).toLinearMap.det) 0 t := by
  let JgradH : ℝ × ℝ → ℝ × ℝ := fun w ↦ (partialSnd (H t) w, -partialFst (H t) w)
  have hJ : ContDiffOn ℝ 1 JgradH V := (hH.partialSnd hV).prodMk (hH.partialFst hV).neg
  let Fx : ℝ × ℝ → ℝ × ℝ := fun w ↦ Z w.1 (w.2, z.2)
  let Fy : ℝ × ℝ → ℝ × ℝ := fun w ↦ Z w.1 (z.1, w.2)
  have hFx_cd : ContDiffOn ℝ 2 Fx (Set.univ ×ˢ {x : ℝ | (x, z.2) ∈ U}) := hZ.comp
    (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
    fun _ hw ↦ ⟨Set.mem_univ _, hw.2⟩
  have hFy_cd : ContDiffOn ℝ 2 Fy (Set.univ ×ˢ {y : ℝ | (z.1, y) ∈ U}) := hZ.comp
    (contDiffOn_fst.prodMk (contDiffOn_const.prodMk contDiffOn_snd))
    fun _ hw ↦ ⟨Set.mem_univ _, hw.2⟩
  have hdx := hasDerivAt_partial_slice_of_ham
    (isOpen_univ.prod (hU.preimage (continuous_id.prodMk continuous_const))) hFx_cd hV hJ t z.1
    ⟨Set.mem_univ _, hz⟩ hZV (Filter.mem_of_superset
      ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hN)
      fun x hx ↦ (hODE (x, z.2) hx).deriv)
  have hdy := hasDerivAt_partial_slice_of_ham
    (isOpen_univ.prod (hU.preimage (continuous_const.prodMk continuous_id))) hFy_cd hV hJ t z.2
    ⟨Set.mem_univ _, hz⟩ hZV (Filter.mem_of_superset
      ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hN)
      fun y hy ↦ (hODE (z.1, y) hy).deriv)
  have hJ_fst : partialFst JgradH (Z t z) =
      (partialFst (partialSnd (H t)) (Z t z), -partialFst (partialFst (H t)) (Z t z)) :=
    (((hH.partialSnd hV).differentiableAt_fst hV le_rfl hZV).hasDerivAt.prodMk
      ((hH.partialFst hV).differentiableAt_fst hV le_rfl hZV).hasDerivAt.neg).deriv
  have hJ_snd : partialSnd JgradH (Z t z) =
      (partialSnd (partialSnd (H t)) (Z t z), -partialSnd (partialFst (H t)) (Z t z)) :=
    (((hH.partialSnd hV).differentiableAt_snd hV le_rfl hZV).hasDerivAt.prodMk
      ((hH.partialFst hV).differentiableAt_snd hV le_rfl hZV).hasDerivAt.neg).deriv
  have hcomb : HasDerivAt (fun s ↦ (partialSnd Fx (s, z.1)).1 * (partialSnd Fy (s, z.2)).2 -
      (partialSnd Fy (s, z.2)).1 * (partialSnd Fx (s, z.1)).2) 0 t := by
    refine (((hasDerivAt_prod_fst hdx).mul (hasDerivAt_prod_snd hdy)).sub
      ((hasDerivAt_prod_fst hdy).mul (hasDerivAt_prod_snd hdx))).congr_deriv ?_
    have hFx0 : Fx (t, z.1) = Z t z := rfl; have hFy0 : Fy (t, z.2) = Z t z := rfl
    rw [hFx0, hFy0, hJ_fst, hJ_snd, partialFst_partialSnd_eq_partialSnd_partialFst hV hH hZV]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; ring
  refine hcomb.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  have hZs_diff := ((hZ.comp (contDiffOn_const.prodMk contDiffOn_id)
    fun _ hq ↦ ⟨Set.mem_univ s, hq⟩).contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
  have hSndFx : partialSnd Fx (s, z.1) = fderiv ℝ (Z s) z (1, 0) :=
    hZs_diff.hasFDerivAt.hasDerivAt_fst.deriv
  have hSndFy : partialSnd Fy (s, z.2) = fderiv ℝ (Z s) z (0, 1) :=
    hZs_diff.hasFDerivAt.hasDerivAt_snd.deriv
  dsimp only; rw [LinearMap.det_finTwoProd (fderiv ℝ (Z s) z).toLinearMap]
  simp only [ContinuousLinearMap.coe_coe, ← hSndFx, ← hSndFy]; ring

/-- **Local Liouville Jacobian conservation**: under the hypotheses of
`Papers.«arxiv-2107.01541».hasDerivAt_det_fderiv_of_hamiltonian` for all `s : ℝ`,
`jacobianDet2 R P t r p` is
independent of `t`, matching `jacobianDet2 R P 0 r p`. -/
theorem jacobianDet2_eq_initial_of_hamiltonian {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {R P : ℝ → ℝ → ℝ → ℝ} (hRP : ContDiffOn ℝ 2
      (Function.uncurry fun s (q : ℝ × ℝ) ↦ (R s q.1 q.2, P s q.1 q.2)) (Set.univ ×ˢ U))
    {H : ℝ → ℝ × ℝ → ℝ} {r p : ℝ} (hz : (r, p) ∈ U)
    (hH : ∀ s : ℝ, ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (R s r p, P s r p) ∈ V ∧ ContDiffOn ℝ 2 (H s) V)
    {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 (r, p)) (hODE : ∀ z' ∈ N, ∀ s : ℝ,
      HasDerivAt (fun τ ↦ (R τ z'.1 z'.2, P τ z'.1 z'.2)) (partialSnd (H s)
        (R s z'.1 z'.2, P s z'.1 z'.2), -partialFst (H s) (R s z'.1 z'.2, P s z'.1 z'.2)) s)
    (t : ℝ) : jacobianDet2 R P t r p = jacobianDet2 R P 0 r p := by
  let Z : ℝ → ℝ × ℝ → ℝ × ℝ := fun s q ↦ (R s q.1 q.2, P s q.1 q.2)
  have hdet_deriv : ∀ s : ℝ, HasDerivAt (fun τ ↦ (fderiv ℝ (Z τ) (r, p)).toLinearMap.det) 0 s :=
    fun s ↦ let ⟨V, hV, hZV, hHs⟩ := hH s
      hasDerivAt_det_fderiv_of_hamiltonian hU hRP hz hV hZV hHs hN (fun z' hz' ↦ hODE z' hz' s)
  have hZ_diff : ∀ s : ℝ, DifferentiableAt ℝ (Z s) (r, p) := fun s ↦
    ((hRP.comp (contDiffOn_const.prodMk contDiffOn_id)
      fun _ hq ↦ ⟨Set.mem_univ s, hq⟩).contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
  rw [← det_fderiv_prodMk_eq_jacobianDet2 (hZ_diff t).fst (hZ_diff t).snd,
    ← det_fderiv_prodMk_eq_jacobianDet2 (hZ_diff 0).fst (hZ_diff 0).snd]
  exact is_const_of_deriv_eq_zero (fun s ↦ (hdet_deriv s).differentiableAt)
    (fun s ↦ (hdet_deriv s).deriv) t 0

/-- **Flow-composition Jacobian conservation**: if `(R t, P t) = φ_t ∘ (R 0, P 0)` for the
time-dependent Hamiltonian flow `φ_t` of a jointly `C^2` planar Hamiltonian `H`, and `(R 0, P 0)`
is differentiable at `(r, p)`, then `jacobianDet2 R P t r p = jacobianDet2 R P 0 r p`. -/
theorem jacobianDet2_comp_flow_eq {R P : ℝ → ℝ → ℝ → ℝ} (H : ℝ → ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K
      ((TauCeti.stdSymplecticForm (V := ℝ)).timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {t r p : ℝ} (hflow : ∀ q : ℝ × ℝ,
      (R t q.1 q.2, P t q.1 q.2) = (TauCeti.stdSymplecticForm (V := ℝ)).timeDependentHamiltonianFlow
        H hX 0 t (R 0 q.1 q.2, P 0 q.1 q.2))
    (hR0 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ R 0 q.1 q.2) (r, p))
    (hP0 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ P 0 q.1 q.2) (r, p)) :
    jacobianDet2 R P t r p = jacobianDet2 R P 0 r p := by
  let Y : ℝ × ℝ → ℝ × ℝ := fun q ↦ (R 0 q.1 q.2, P 0 q.1 q.2)
  have hΦ := ((TauCeti.stdSymplecticForm (V := ℝ)).differentiable_timeDependentHamiltonianFlow
    hX hH 0 t) (Y (r, p))
  rw [jacobianDet2_comp hflow (hR0.prodMk hP0) hΦ,
    det_fderiv_timeDependentHamiltonianFlow_eq_one H hX hH t (Y (r, p)), one_mul,
    det_fderiv_prodMk_eq_jacobianDet2 hR0 hP0]

/-- **Global Hamiltonian ODE Jacobian conservation**: if `(R, P)` solves Hamilton's equations
for a jointly `C^2` Hamiltonian `H` with globally Lipschitz suspension, then
`jacobianDet2 R P t r p = jacobianDet2 R P 0 r p`. -/
theorem jacobianDet2_eq_initial_of_timeDependentHamiltonianFlow {R P : ℝ → ℝ → ℝ → ℝ}
    (H : ℝ → ℝ × ℝ → ℝ) {K : ℝ≥0} (hX : LipschitzWith K
      ((TauCeti.stdSymplecticForm (V := ℝ)).timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {t r p : ℝ} (hODE : ∀ q : ℝ × ℝ, ∀ s : ℝ,
      HasDerivAt (fun τ ↦ (R τ q.1 q.2, P τ q.1 q.2)) (partialSnd (H s)
        (R s q.1 q.2, P s q.1 q.2), -partialFst (H s) (R s q.1 q.2, P s q.1 q.2)) s)
    (hR0 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ R 0 q.1 q.2) (r, p))
    (hP0 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ P 0 q.1 q.2) (r, p)) :
    jacobianDet2 R P t r p = jacobianDet2 R P 0 r p := by
  refine jacobianDet2_comp_flow_eq H hX hH (fun q ↦ ?_) hR0 hP0
  refine (TauCeti.stdSymplecticForm (V := ℝ)).eq_timeDependentHamiltonianFlow H hX
    (y := fun τ ↦ (R τ q.1 q.2, P τ q.1 q.2)) (fun s ↦ ?_) 0 t
  have hHs : DifferentiableAt ℝ (H s) (R s q.1 q.2, P s q.1 q.2) :=
    ((hH.differentiable (by norm_num) (s, (R s q.1 q.2, P s q.1 q.2))).comp
      (R s q.1 q.2, P s q.1 q.2) ((differentiableAt_const s).prodMk differentiableAt_id))
  rw [hamiltonianVectorField_real_prod_eq hHs]; exact hODE q s

end PlanarSymplecticLiouville

/-! ### 2. Spherical Vlasov Substitution (`\label{f_ast}`, `\label{ziss}`) and $\beta$-Extraction -/

section VlasovAnsatzSubstitution

/-- General spherically symmetric Jeans ansatz:
`Qtilde ((P t r p_r β)^2 / 2 + uQ (R t r p_r β) + B t r p_r β / (2 * (R t r p_r β)^2))`
`(B t r p_r β)` where `R`, `P`, and `B` all depend on `(t, r, p_r, β)`. -/
def generalAnsatzRadial (Qtilde : ℝ → ℝ → ℝ) (uQ : ℝ → ℝ)
    (R P B : ℝ → ℝ → ℝ → ℝ → ℝ) (t r p_r β : ℝ) : ℝ :=
  Qtilde ((P t r p_r β) ^ 2 / 2 + uQ (R t r p_r β) +
    B t r p_r β / (2 * (R t r p_r β) ^ 2)) (B t r p_r β)

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».generalAnsatzRadial`. -/
theorem generalAnsatzRadial_def (Qtilde : ℝ → ℝ → ℝ) (uQ : ℝ → ℝ)
    (R P B : ℝ → ℝ → ℝ → ℝ → ℝ) (t r p_r β : ℝ) :
    generalAnsatzRadial Qtilde uQ R P B t r p_r β =
      Qtilde ((P t r p_r β) ^ 2 / 2 + uQ (R t r p_r β) +
        B t r p_r β / (2 * (R t r p_r β) ^ 2)) (B t r p_r β) := rfl

/-- Evaluating `Papers.«arxiv-2107.01541».generalAnsatzRadial` at `Qtilde = 0` gives `0`. -/
@[simp, grind =] theorem generalAnsatzRadial_zero_left (uQ : ℝ → ℝ)
    (R P B : ℝ → ℝ → ℝ → ℝ → ℝ) (t r p_r β : ℝ) :
    generalAnsatzRadial 0 uQ R P B t r p_r β = 0 := rfl

/-- Evaluating `Papers.«arxiv-2107.01541».generalAnsatzRadial` at a constant profile `Qtilde`
gives that constant. -/
@[simp] theorem generalAnsatzRadial_const (c : ℝ) (uQ : ℝ → ℝ)
    (R P B : ℝ → ℝ → ℝ → ℝ → ℝ) (t r p_r β : ℝ) :
    generalAnsatzRadial (fun _ _ ↦ c) uQ R P B t r p_r β = c := rfl

/-- Phase-space lifting `(t, x, v) ↦ generalAnsatzRadial Qtilde uQ R P B t ‖x‖`
`(TauCeti.radialMomentum (x, v)) (angMomSq x v)` of `generalAnsatzRadial`. -/
def generalAnsatzPhaseFunc (Qtilde : ℝ → ℝ → ℝ) (uQ : ℝ → ℝ)
    (R P B : ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x v : Vec3) : ℝ :=
  generalAnsatzRadial Qtilde uQ R P B t ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v)

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».generalAnsatzPhaseFunc`. -/
theorem generalAnsatzPhaseFunc_def (Qtilde : ℝ → ℝ → ℝ) (uQ : ℝ → ℝ)
    (R P B : ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x v : Vec3) :
    generalAnsatzPhaseFunc Qtilde uQ R P B t x v =
      generalAnsatzRadial Qtilde uQ R P B t ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v) :=
  rfl

/-- Evaluating `Papers.«arxiv-2107.01541».generalAnsatzPhaseFunc` at `Qtilde = 0` gives `0`. -/
@[simp, grind =] theorem generalAnsatzPhaseFunc_zero_left (uQ : ℝ → ℝ)
    (R P B : ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x v : Vec3) :
    generalAnsatzPhaseFunc 0 uQ R P B t x v = 0 := rfl

/-- Evaluating `Papers.«arxiv-2107.01541».generalAnsatzPhaseFunc` at a constant profile `Qtilde`
gives that constant. -/
@[simp] theorem generalAnsatzPhaseFunc_const (c : ℝ) (uQ : ℝ → ℝ)
    (R P B : ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x v : Vec3) :
    generalAnsatzPhaseFunc (fun _ _ ↦ c) uQ R P B t x v = c := rfl

/-- Every `Papers.«arxiv-2107.01541».generalAnsatzPhaseFunc` is spherically symmetric in `(x, v)`.
-/
theorem isSphericallySymmetricPhase_generalAnsatzPhaseFunc (Qtilde : ℝ → ℝ → ℝ) (uQ : ℝ → ℝ)
    (R P B : ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    IsSphericallySymmetricPhase (generalAnsatzPhaseFunc Qtilde uQ R P B t) :=
  isSphericallySymmetricPhase_of_sphericalVars (generalAnsatzRadial Qtilde uQ R P B t)

/-- Transformed radial Jeans ansatz with `β`-independent `(R, P)` and `B = β`:
`Qtilde ((P t r p_r)^2 / 2 + uQ (R t r p_r) + β / (2 * (R t r p_r)^2)) β`. -/
def ansatzRadial (Qtilde : ℝ → ℝ → ℝ) (uQ : ℝ → ℝ) (R P : ℝ → ℝ → ℝ → ℝ) (t r p_r β : ℝ) : ℝ :=
  Qtilde ((P t r p_r) ^ 2 / 2 + uQ (R t r p_r) + β / (2 * (R t r p_r) ^ 2)) β
/-- Definitional unfolding of `Papers.«arxiv-2107.01541».ansatzRadial`. -/
theorem ansatzRadial_def (Qtilde : ℝ → ℝ → ℝ) (uQ : ℝ → ℝ) (R P : ℝ → ℝ → ℝ → ℝ) (t r p_r β : ℝ) :
    ansatzRadial Qtilde uQ R P t r p_r β =
      Qtilde ((P t r p_r) ^ 2 / 2 + uQ (R t r p_r) + β / (2 * (R t r p_r) ^ 2)) β := rfl
/-- Evaluating `Papers.«arxiv-2107.01541».ansatzRadial` at `Qtilde = 0` gives `0`. -/
@[simp, grind =] theorem ansatzRadial_zero_left (uQ : ℝ → ℝ) (R P : ℝ → ℝ → ℝ → ℝ)
    (t r p_r β : ℝ) : ansatzRadial 0 uQ R P t r p_r β = 0 := rfl
/-- Evaluating `Papers.«arxiv-2107.01541».ansatzRadial` at a constant profile `Qtilde` gives
that constant. -/
@[simp] theorem ansatzRadial_const (c : ℝ) (uQ : ℝ → ℝ) (R P : ℝ → ℝ → ℝ → ℝ)
    (t r p_r β : ℝ) : ansatzRadial (fun _ _ ↦ c) uQ R P t r p_r β = c := rfl

/-- Specialization of `generalAnsatzRadial` to `β`-independent `(R, P)` and `B(t, r, p_r, β) = β`.
-/
@[simp] theorem generalAnsatzRadial_indep_beta (Qtilde : ℝ → ℝ → ℝ) (uQ : ℝ → ℝ)
    (R P : ℝ → ℝ → ℝ → ℝ) (t r p_r β : ℝ) :
    generalAnsatzRadial Qtilde uQ (fun s x y _ ↦ R s x y) (fun s x y _ ↦ P s x y)
      (fun _ _ _ b ↦ b) t r p_r β = ansatzRadial Qtilde uQ R P t r p_r β := rfl

/-- Phase-space lifting `(t, x, v) ↦ ansatzRadial Qtilde uQ R P t ‖x‖
(TauCeti.radialMomentum (x, v)) (angMomSq x v)`. -/
def ansatzPhaseFunc (Qtilde : ℝ → ℝ → ℝ) (uQ : ℝ → ℝ) (R P : ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (x v : Vec3) : ℝ :=
  ansatzRadial Qtilde uQ R P t ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v)
/-- Definitional unfolding of `Papers.«arxiv-2107.01541».ansatzPhaseFunc`. -/
theorem ansatzPhaseFunc_def (Qtilde : ℝ → ℝ → ℝ) (uQ : ℝ → ℝ) (R P : ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (x v : Vec3) : ansatzPhaseFunc Qtilde uQ R P t x v =
      ansatzRadial Qtilde uQ R P t ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v) := rfl
/-- Evaluating `Papers.«arxiv-2107.01541».ansatzPhaseFunc` at `Qtilde = 0` gives `0`. -/
@[simp, grind =] theorem ansatzPhaseFunc_zero_left (uQ : ℝ → ℝ) (R P : ℝ → ℝ → ℝ → ℝ)
    (t : ℝ) (x v : Vec3) : ansatzPhaseFunc 0 uQ R P t x v = 0 := rfl
/-- Evaluating `Papers.«arxiv-2107.01541».ansatzPhaseFunc` at a constant profile `Qtilde` gives
that constant. -/
@[simp] theorem ansatzPhaseFunc_const (c : ℝ) (uQ : ℝ → ℝ) (R P : ℝ → ℝ → ℝ → ℝ)
    (t : ℝ) (x v : Vec3) : ansatzPhaseFunc (fun _ _ ↦ c) uQ R P t x v = c := rfl

/-- Specialization of `generalAnsatzPhaseFunc` to `β`-independent `(R, P)` and `B = β`. -/
@[simp] theorem generalAnsatzPhaseFunc_indep_beta (Qtilde : ℝ → ℝ → ℝ) (uQ : ℝ → ℝ)
    (R P : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x v : Vec3) :
    generalAnsatzPhaseFunc Qtilde uQ (fun s r p _ ↦ R s r p) (fun s r p _ ↦ P s r p)
      (fun _ _ _ b ↦ b) t x v = ansatzPhaseFunc Qtilde uQ R P t x v := rfl

/-- Every `Papers.«arxiv-2107.01541».ansatzPhaseFunc` is spherically symmetric in `(x, v)`. -/
theorem isSphericallySymmetricPhase_ansatzPhaseFunc (Qtilde : ℝ → ℝ → ℝ) (uQ : ℝ → ℝ)
    (R P : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : IsSphericallySymmetricPhase (ansatzPhaseFunc Qtilde uQ R P t) :=
  isSphericallySymmetricPhase_of_sphericalVars (ansatzRadial Qtilde uQ R P t)

private lemma deriv_generalAnsatz_coord {Qtilde : ℝ → ℝ → ℝ} {uQ : ℝ → ℝ}
    {R₁ P₁ B₁ : ℝ → ℝ} {z : ℝ} (hR₀ : R₁ z ≠ 0)
    (hR : DifferentiableAt ℝ R₁ z) (hP : DifferentiableAt ℝ P₁ z) (hB : DifferentiableAt ℝ B₁ z)
    (huQ : DifferentiableAt ℝ uQ (R₁ z))
    (hQtilde : DifferentiableAt ℝ (Function.uncurry Qtilde)
      (P₁ z ^ 2 / 2 + uQ (R₁ z) + B₁ z / (2 * R₁ z ^ 2), B₁ z)) :
    deriv (fun s ↦ Qtilde (P₁ s ^ 2 / 2 + uQ (R₁ s) + B₁ s / (2 * R₁ s ^ 2)) (B₁ s)) z =
      partialFst (Function.uncurry Qtilde)
          (P₁ z ^ 2 / 2 + uQ (R₁ z) + B₁ z / (2 * R₁ z ^ 2), B₁ z) *
        (P₁ z * deriv P₁ z + (deriv uQ (R₁ z) - B₁ z / R₁ z ^ 3) * deriv R₁ z +
          (1 / (2 * R₁ z ^ 2)) * deriv B₁ z) +
      partialSnd (Function.uncurry Qtilde)
          (P₁ z ^ 2 / 2 + uQ (R₁ z) + B₁ z / (2 * R₁ z ^ 2), B₁ z) *
        deriv B₁ z := by
  let R₀ := R₁ z; let P₀ := P₁ z; let B₀ := B₁ z
  let e₀ := P₀ ^ 2 / 2 + uQ R₀ + B₀ / (2 * R₀ ^ 2)
  have h1 : HasDerivAt (fun s ↦ P₁ s ^ 2 / 2) (P₀ * deriv P₁ z) z :=
    ((hP.hasDerivAt.pow 2).div_const 2).congr_deriv (by dsimp [P₀]; ring)
  have h2 : HasDerivAt (fun s ↦ uQ (R₁ s)) (deriv uQ R₀ * deriv R₁ z) z :=
    huQ.hasDerivAt.comp z hR.hasDerivAt
  have hden : HasDerivAt (fun s ↦ 2 * R₁ s ^ 2) (4 * R₀ * deriv R₁ z) z :=
    ((hR.hasDerivAt.pow 2).const_mul 2).congr_deriv (by dsimp [R₀]; ring)
  have h3 : HasDerivAt (fun s ↦ B₁ s / (2 * R₁ s ^ 2))
      ((1 / (2 * R₀ ^ 2)) * deriv B₁ z - (B₀ / R₀ ^ 3) * deriv R₁ z) z := by
    refine (hB.hasDerivAt.div hden (mul_ne_zero two_ne_zero (pow_ne_zero 2 hR₀))).congr_deriv ?_
    dsimp only [R₀, B₀]; field_simp [hR₀]; ring
  have he : HasDerivAt (fun s ↦ P₁ s ^ 2 / 2 + uQ (R₁ s) + B₁ s / (2 * R₁ s ^ 2))
      (P₀ * deriv P₁ z + (deriv uQ R₀ - B₀ / R₀ ^ 3) * deriv R₁ z +
        (1 / (2 * R₀ ^ 2)) * deriv B₁ z) z :=
    ((h1.add h2).add h3).congr_deriv (by ring)
  have hcomp := hQtilde.hasFDerivAt.comp_hasDerivAt z (he.prodMk hB.hasDerivAt)
  have hvec : (P₀ * deriv P₁ z + (deriv uQ R₀ - B₀ / R₀ ^ 3) * deriv R₁ z +
        (1 / (2 * R₀ ^ 2)) * deriv B₁ z, deriv B₁ z) =
      (P₀ * deriv P₁ z + (deriv uQ R₀ - B₀ / R₀ ^ 3) * deriv R₁ z +
        (1 / (2 * R₀ ^ 2)) * deriv B₁ z) • ((1 : ℝ), (0 : ℝ)) +
      deriv B₁ z • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  change deriv (Function.uncurry Qtilde ∘
    fun s ↦ (P₁ s ^ 2 / 2 + uQ (R₁ s) + B₁ s / (2 * R₁ s ^ 2), B₁ s)) z = _
  rw [hcomp.deriv, hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← hQtilde.hasFDerivAt.partialFst_eq, ← hQtilde.hasFDerivAt.partialSnd_eq]
  dsimp only [e₀, R₀, P₀, B₀]; ring

/-- **Full spherical Vlasov chain-rule expansion** for the general ansatz
`generalAnsatzPhaseFunc Qtilde uQ R P B`: at `(t, x, v)` with `x ≠ 0` and
`R(t, ‖x‖, p_r, β) ≠ 0`, `vlasovResidual` decomposes into the three transport brackets for
`P`, `R`, and `B` weighted by `(∂_e Qtilde) P`, `(∂_e Qtilde) (uQ'(R) - B / R^3)`, and
`(∂_e Qtilde) / (2 R^2) + ∂_β Qtilde`. -/
theorem vlasovResidual_generalAnsatz_eq {Qtilde : ℝ → ℝ → ℝ} {uQ : ℝ → ℝ}
    {R P B : ℝ → ℝ → ℝ → ℝ → ℝ} {U : ℝ → Vec3 → ℝ} {uF : ℝ → ℝ → ℝ}
    {t : ℝ} {x v : Vec3} (hx : x ≠ 0)
    (hU : ∀ y : Vec3, U t y = uF t ‖y‖) (huF : DifferentiableAt ℝ (uF t) ‖x‖)
    (hR₀ : R t ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v) ≠ 0)
    (hR : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ R q.1 q.2.1 q.2.2.1 q.2.2.2)
      (t, ‖x‖, TauCeti.radialMomentum (x, v), angMomSq x v))
    (hP : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ P q.1 q.2.1 q.2.2.1 q.2.2.2)
      (t, ‖x‖, TauCeti.radialMomentum (x, v), angMomSq x v))
    (hB : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ B q.1 q.2.1 q.2.2.1 q.2.2.2)
      (t, ‖x‖, TauCeti.radialMomentum (x, v), angMomSq x v))
    (huQ : DifferentiableAt ℝ uQ (R t ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v)))
    (hQtilde : DifferentiableAt ℝ (Function.uncurry Qtilde)
      (P t ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v) ^ 2 / 2 +
        uQ (R t ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v)) +
        B t ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v) /
          (2 * R t ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v) ^ 2),
        B t ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v))) :
    let r := ‖x‖
    let p_r := TauCeti.radialMomentum (x, v)
    let β := angMomSq x v
    let R₀ := R t r p_r β
    let P₀ := P t r p_r β
    let B₀ := B t r p_r β
    let e₀ := P₀ ^ 2 / 2 + uQ R₀ + B₀ / (2 * R₀ ^ 2)
    let dQe := partialFst (Function.uncurry Qtilde) (e₀, B₀)
    let dQβ := partialSnd (Function.uncurry Qtilde) (e₀, B₀)
    vlasovResidual (generalAnsatzPhaseFunc Qtilde uQ R P B) U t x v =
      dQe * P₀ *
          (deriv (fun s ↦ P s r p_r β) t + p_r * deriv (fun r' ↦ P t r' p_r β) r +
            (β / r ^ 3 - deriv (uF t) r) * deriv (fun p' ↦ P t r p' β) p_r) +
        dQe * (deriv uQ R₀ - B₀ / R₀ ^ 3) *
          (deriv (fun s ↦ R s r p_r β) t + p_r * deriv (fun r' ↦ R t r' p_r β) r +
            (β / r ^ 3 - deriv (uF t) r) * deriv (fun p' ↦ R t r p' β) p_r) +
        (dQe * (1 / (2 * R₀ ^ 2)) + dQβ) *
          (deriv (fun s ↦ B s r p_r β) t + p_r * deriv (fun r' ↦ B t r' p_r β) r +
            (β / r ^ 3 - deriv (uF t) r) * deriv (fun p' ↦ B t r p' β) p_r) := by
  dsimp only
  let r := ‖x‖; let p_r := TauCeti.radialMomentum (x, v); let β := angMomSq x v
  let q₀ : ℝ × ℝ × ℝ × ℝ := (t, r, p_r, β)
  have hF_diff : DifferentiableAt ℝ
      (fun q : ℝ × ℝ × ℝ × ℝ ↦ generalAnsatzRadial Qtilde uQ R P B q.1 q.2.1 q.2.2.1 q.2.2.2)
      q₀ := by
    have h1 := ((hasDerivAt_pow 2 (P t r p_r β)).div_const 2).comp_hasFDerivAt q₀ hP.hasFDerivAt
    have h2 := huQ.hasDerivAt.comp_hasFDerivAt q₀ hR.hasFDerivAt
    have h3 := (hB.hasFDerivAt.mul ((hasDerivAt_inv
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hR₀))).comp_hasFDerivAt q₀
          ((hR.hasFDerivAt.pow 2).const_mul 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
    exact (hQtilde.hasFDerivAt.comp q₀ (((h1.add h2).add h3).prodMk hB.hasFDerivAt))
      |>.differentiableAt
  have hsph := vlasovResidual_spherical_eq (f := generalAnsatzPhaseFunc Qtilde uQ R P B)
    (F := generalAnsatzRadial Qtilde uQ R P B) hx (fun _ _ _ ↦ rfl) hU hF_diff huF
  have emb_t : DifferentiableAt ℝ (fun s : ℝ ↦ (s, r, p_r, β)) t :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have emb_r : DifferentiableAt ℝ (fun r' : ℝ ↦ (t, r', p_r, β)) r :=
    (differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _))
  have emb_p : DifferentiableAt ℝ (fun p' : ℝ ↦ (t, r, p', β)) p_r :=
    (differentiableAt_const _).prodMk
      ((differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _)))
  have hdt := deriv_generalAnsatz_coord (R₁ := fun s ↦ R s r p_r β)
    (P₁ := fun s ↦ P s r p_r β) (B₁ := fun s ↦ B s r p_r β) (z := t)
    (show (fun s ↦ R s r p_r β) t ≠ 0 from hR₀)
    (by exact hR.comp t emb_t) (by exact hP.comp t emb_t) (by exact hB.comp t emb_t) huQ hQtilde
  have hdr := deriv_generalAnsatz_coord (R₁ := fun r' ↦ R t r' p_r β)
    (P₁ := fun r' ↦ P t r' p_r β) (B₁ := fun r' ↦ B t r' p_r β) (z := r)
    (show (fun r' ↦ R t r' p_r β) r ≠ 0 from hR₀)
    (by exact hR.comp r emb_r) (by exact hP.comp r emb_r) (by exact hB.comp r emb_r) huQ hQtilde
  have hdp := deriv_generalAnsatz_coord (R₁ := fun p' ↦ R t r p' β)
    (P₁ := fun p' ↦ P t r p' β) (B₁ := fun p' ↦ B t r p' β) (z := p_r)
    (show (fun p' ↦ R t r p' β) p_r ≠ 0 from hR₀)
    (by exact hR.comp p_r emb_p) (by exact hP.comp p_r emb_p) (by exact hB.comp p_r emb_p)
    huQ hQtilde
  rw [hsph]
  change deriv (fun s ↦ Qtilde (P s r p_r β ^ 2 / 2 + uQ (R s r p_r β) +
        B s r p_r β / (2 * R s r p_r β ^ 2)) (B s r p_r β)) t +
      p_r * deriv (fun r' ↦ Qtilde (P t r' p_r β ^ 2 / 2 + uQ (R t r' p_r β) +
        B t r' p_r β / (2 * R t r' p_r β ^ 2)) (B t r' p_r β)) r +
      (β / r ^ 3 - deriv (uF t) r) * deriv (fun p' ↦ Qtilde (P t r p' β ^ 2 / 2 +
        uQ (R t r p' β) + B t r p' β / (2 * R t r p' β ^ 2)) (B t r p' β)) p_r = _
  rw [hdt, hdr, hdp]
  ring

/-- Realization of arbitrary spherical coordinates `(r, p_r, β)` with `r > 0` and `β ≥ 0` by a
pair `(x, v) : Vec3 × Vec3`. -/
theorem exists_vec3_of_sphericalVars {r : ℝ} (hr : 0 < r) (p_r : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ x v : Vec3, ‖x‖ = r ∧ TauCeti.radialMomentum (x, v) = p_r ∧ angMomSq x v = β := by
  let x : Vec3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![r, 0, 0]
  let v : Vec3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![p_r, Real.sqrt β / r, 0]
  have hx_norm : ‖x‖ = r := by
    rw [EuclideanSpace.norm_eq]; simp [x, Fin.sum_univ_three, Real.sqrt_sq hr.le]
  have hinner : ⟪x, v⟫_ℝ = r * p_r := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [x, v, dotProduct, Fin.sum_univ_three, mul_comm]
  have hv_sq : ‖v‖ ^ 2 = p_r ^ 2 + β / r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v, Fin.sum_univ_three, div_pow, Real.sq_sqrt hβ]
  refine ⟨x, v, hx_norm, ?_, ?_⟩
  · rw [TauCeti.radialMomentum_apply, hx_norm, hinner, mul_div_cancel_left₀ _ hr.ne']
  · rw [angMomSq_def, hx_norm, hv_sq, hinner]; field_simp [hr.ne']; ring

private lemma gradient_radial_eq_of_ne_zero {U : Vec3 → ℝ} {u : ℝ → ℝ}
    (hU : ∀ y : Vec3, U y = u ‖y‖) {x : Vec3} (hx : x ≠ 0) (hu : DifferentiableAt ℝ u ‖x‖) :
    gradient U x = (deriv u ‖x‖ / ‖x‖) • x := by
  have hfd : HasFDerivAt U ((deriv u ‖x‖ / ‖x‖) • innerSL ℝ x) x :=
    ((hu.hasDerivAt.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)).congr_of_eventuallyEq
      (Eventually.of_forall hU)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [div_eq_mul_inv]; ring)
  exact (hasGradientAt_iff_hasFDerivAt.mpr
    (by convert hfd using 1; exact ContinuousLinearMap.ext fun _ ↦ by simp)).gradient

private lemma hasFDerivAt_ansatz_comp {Qtilde : ℝ → ℝ → ℝ} {uQ : ℝ → ℝ}
    {R P : ℝ → ℝ → ℝ → ℝ} {t r pr β : ℝ} {rF pF bF : Vec3 → ℝ} {dr dp db : Vec3 →L[ℝ] ℝ}
    {x₀ : Vec3} (hr0 : rF x₀ = r) (hp0 : pF x₀ = pr) (hb0 : bF x₀ = β)
    (hdr : HasFDerivAt rF dr x₀) (hdp : HasFDerivAt pF dp x₀) (hdb : HasFDerivAt bF db x₀)
    (hR₀ : R t r pr ≠ 0)
    (hR : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, pr))
    (hP : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, pr))
    (huQ : DifferentiableAt ℝ uQ (R t r pr))
    (hQtilde : DifferentiableAt ℝ (Function.uncurry Qtilde)
      (P t r pr ^ 2 / 2 + uQ (R t r pr) + β / (2 * R t r pr ^ 2), β))
    {dir : Vec3} (hdb0 : db dir = 0) :
    ⟪dir, gradient (fun y ↦ ansatzRadial Qtilde uQ R P t (rF y) (pF y) (bF y)) x₀⟫_ℝ =
      deriv (fun e ↦ Qtilde e β) (P t r pr ^ 2 / 2 + uQ (R t r pr) + β / (2 * R t r pr ^ 2)) *
        (P t r pr * (dr dir * partialFst (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, pr) +
            dp dir * partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, pr)) +
          (deriv uQ (R t r pr) - β / R t r pr ^ 3) *
             (dr dir * partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, pr) +
              dp dir * partialSnd (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, pr))) := by
  subst hr0; subst hp0; subst hb0
  let R₀ := R t (rF x₀) (pF x₀); let P₀ := P t (rF x₀) (pF x₀); let β := bF x₀
  let eVal := P₀ ^ 2 / 2 + uQ R₀ + β / (2 * R₀ ^ 2)
  have hR_c := hR.hasFDerivAt.comp x₀ (hdr.prodMk hdp)
  have hP_c := hP.hasFDerivAt.comp x₀ (hdr.prodMk hdp)
  have he1 : HasFDerivAt (fun y ↦ P t (rF y) (pF y) ^ 2 / 2)
      (P₀ • (fderiv ℝ (fun q : ℝ × ℝ ↦ P t q.1 q.2) (rF x₀, pF x₀) ∘L dr.prod dp)) x₀ := by
    refine (((hasDerivAt_pow 2 (P t (rF x₀) (pF x₀))).div_const 2).comp_hasFDerivAt x₀
      hP_c).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ ?_)
    dsimp only [P₀]; simp
  have he2 : HasFDerivAt (fun y ↦ uQ (R t (rF y) (pF y)))
      (deriv uQ R₀ • (fderiv ℝ (fun q : ℝ × ℝ ↦ R t q.1 q.2) (rF x₀, pF x₀) ∘L dr.prod dp)) x₀ :=
    (huQ.hasDerivAt.comp_hasFDerivAt x₀ hR_c).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [R₀])
  have hden : HasFDerivAt (fun y ↦ 2 * R t (rF y) (pF y) ^ 2)
      ((4 * R₀) • (fderiv ℝ (fun q : ℝ × ℝ ↦ R t q.1 q.2) (rF x₀, pF x₀) ∘L dr.prod dp)) x₀ :=
    ((hR_c.pow 2).const_mul 2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [R₀]; ring)
  have he3 : HasFDerivAt (fun y ↦ bF y / (2 * R t (rF y) (pF y) ^ 2))
      ((2 * R₀ ^ 2)⁻¹ • db - (β / R₀ ^ 3) •
        (fderiv ℝ (fun q : ℝ × ℝ ↦ R t q.1 q.2) (rF x₀, pF x₀) ∘L dr.prod dp)) x₀ := by
    have hinv := (hasDerivAt_inv (mul_ne_zero two_ne_zero (pow_ne_zero 2 hR₀))).comp_hasFDerivAt
      x₀ hden
    refine ((hdb.mul hinv).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp [div_eq_mul_inv])).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, add_apply, smul_eq_mul, Function.comp_apply]
    dsimp only [R₀, β]; field_simp [hR₀]; ring
  have he : HasFDerivAt (fun y ↦ P t (rF y) (pF y) ^ 2 / 2 + uQ (R t (rF y) (pF y)) +
      bF y / (2 * R t (rF y) (pF y) ^ 2)) _ x₀ := (he1.add he2).add he3
  have hQ_comp' := hQtilde.hasFDerivAt.comp x₀ (he.prodMk hdb)
  have hQ_comp : HasFDerivAt (fun y ↦ ansatzRadial Qtilde uQ R P t (rF y) (pF y) (bF y)) _ x₀ :=
    hQ_comp'
  have hQe : deriv (fun e ↦ Qtilde e β) eVal =
      fderiv ℝ (Function.uncurry Qtilde) (eVal, β) (1, 0) := by
    simpa [Function.comp_def, eVal] using (hQtilde.hasFDerivAt.comp_hasDerivAt eVal
      ((hasDerivAt_id eVal).prodMk (hasDerivAt_const eVal β))).deriv
  have hLP_R : ∀ (F : ℝ × ℝ → ℝ), DifferentiableAt ℝ F (rF x₀, pF x₀) →
      fderiv ℝ F (rF x₀, pF x₀) (dr dir, dp dir) =
        dr dir * partialFst F (rF x₀, pF x₀) + dp dir * partialSnd F (rF x₀, pF x₀) := by
    intro F hF
    rw [show (dr dir, dp dir) = dr dir • ((1 : ℝ), (0 : ℝ)) + dp dir • ((0 : ℝ), (1 : ℝ)) by
      ext <;> simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← hF.hasFDerivAt.partialFst_eq, ← hF.hasFDerivAt.partialSnd_eq]
  rw [real_inner_comm, inner_gradient_left, hQ_comp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply]
  have hfirst : (P₀ • (fderiv ℝ (fun q : ℝ × ℝ ↦ P t q.1 q.2) (rF x₀, pF x₀) ∘L dr.prod dp) +
        deriv uQ R₀ • (fderiv ℝ (fun q : ℝ × ℝ ↦ R t q.1 q.2) (rF x₀, pF x₀) ∘L dr.prod dp) +
        ((2 * R₀ ^ 2)⁻¹ • db - (β / R₀ ^ 3) •
          (fderiv ℝ (fun q : ℝ × ℝ ↦ R t q.1 q.2) (rF x₀, pF x₀) ∘L dr.prod dp))) dir =
      P₀ * (dr dir * partialFst (fun q : ℝ × ℝ ↦ P t q.1 q.2) (rF x₀, pF x₀) +
        dp dir * partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (rF x₀, pF x₀)) +
      (deriv uQ R₀ - β / R₀ ^ 3) *
        (dr dir * partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (rF x₀, pF x₀) +
          dp dir * partialSnd (fun q : ℝ × ℝ ↦ R t q.1 q.2) (rF x₀, pF x₀)) := by
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, smul_eq_mul, hdb0, mul_zero, zero_sub]
    rw [hLP_R _ hP, hLP_R _ hR]; ring
  simp only [hdb0, hfirst]
  rw [show ∀ c : ℝ, (c, (0 : ℝ)) = c • ((1 : ℝ), (0 : ℝ)) from fun c ↦ by ext <;> simp,
    map_smul, smul_eq_mul, ← hQe, mul_comm]

/-- **Spherical Vlasov substitution formula** for `β`-independent `(R, P)` and `B = β`: at
`(t, x, v)` with `x ≠ 0` and `R₀ = R t ‖x‖ (TauCeti.radialMomentum (x, v)) ≠ 0`,
`vlasovResidual (ansatzPhaseFunc Qtilde uQ R P) U t x v` factors out `∂_e Qtilde` times the
radial PDE expression. -/
theorem vlasovResidual_ansatz_eq {Qtilde : ℝ → ℝ → ℝ} {uQ : ℝ → ℝ} {R P : ℝ → ℝ → ℝ → ℝ}
    {U : ℝ → Vec3 → ℝ} {uF : ℝ → ℝ → ℝ} {t : ℝ} {x v : Vec3} (hx : x ≠ 0)
    (hU : ∀ y : Vec3, U t y = uF t ‖y‖) (huF : DifferentiableAt ℝ (uF t) ‖x‖)
    (hR₀ : R t ‖x‖ (TauCeti.radialMomentum (x, v)) ≠ 0)
    (htR : DifferentiableAt ℝ (fun s ↦ R s ‖x‖ (TauCeti.radialMomentum (x, v))) t)
    (htP : DifferentiableAt ℝ (fun s ↦ P s ‖x‖ (TauCeti.radialMomentum (x, v))) t)
    (hR : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ R t q.1 q.2) (‖x‖, TauCeti.radialMomentum (x, v)))
    (hP : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ P t q.1 q.2) (‖x‖, TauCeti.radialMomentum (x, v)))
    (huQ : DifferentiableAt ℝ uQ (R t ‖x‖ (TauCeti.radialMomentum (x, v))))
    (hQtilde : DifferentiableAt ℝ (Function.uncurry Qtilde)
      (P t ‖x‖ (TauCeti.radialMomentum (x, v)) ^ 2 / 2 +
        uQ (R t ‖x‖ (TauCeti.radialMomentum (x, v))) +
        angMomSq x v / (2 * R t ‖x‖ (TauCeti.radialMomentum (x, v)) ^ 2), angMomSq x v)) :
    vlasovResidual (ansatzPhaseFunc Qtilde uQ R P) U t x v =
      deriv (fun e ↦ Qtilde e (angMomSq x v))
          (P t ‖x‖ (TauCeti.radialMomentum (x, v)) ^ 2 / 2 +
            uQ (R t ‖x‖ (TauCeti.radialMomentum (x, v))) +
            angMomSq x v / (2 * R t ‖x‖ (TauCeti.radialMomentum (x, v)) ^ 2)) *
        (P t ‖x‖ (TauCeti.radialMomentum (x, v)) *
            (deriv (fun s ↦ P s ‖x‖ (TauCeti.radialMomentum (x, v))) t +
              TauCeti.radialMomentum (x, v) *
                partialFst (fun q : ℝ × ℝ ↦ P t q.1 q.2) (‖x‖, TauCeti.radialMomentum (x, v)) +
              (angMomSq x v / ‖x‖ ^ 3 - deriv (uF t) ‖x‖) *
                partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (‖x‖, TauCeti.radialMomentum (x, v))) +
          (deriv uQ (R t ‖x‖ (TauCeti.radialMomentum (x, v))) -
              angMomSq x v / R t ‖x‖ (TauCeti.radialMomentum (x, v)) ^ 3) *
            (deriv (fun s ↦ R s ‖x‖ (TauCeti.radialMomentum (x, v))) t +
              TauCeti.radialMomentum (x, v) *
                partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (‖x‖, TauCeti.radialMomentum (x, v)) +
              (angMomSq x v / ‖x‖ ^ 3 - deriv (uF t) ‖x‖) *
                partialSnd (fun q : ℝ × ℝ ↦ R t q.1 q.2)
                  (‖x‖, TauCeti.radialMomentum (x, v)))) := by
  let r := ‖x‖; let pr := TauCeti.radialMomentum (x, v); let β := angMomSq x v
  let R₀ := R t r pr; let P₀ := P t r pr; let eVal := P₀ ^ 2 / 2 + uQ R₀ + β / (2 * R₀ ^ 2)
  have hnx : r ≠ 0 := norm_ne_zero_iff.mpr hx
  have hQe : deriv (fun e ↦ Qtilde e β) eVal =
      fderiv ℝ (Function.uncurry Qtilde) (eVal, β) (1, 0) := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq, eVal, R₀, P₀, r, pr, β]
      using (hQtilde.hasFDerivAt.comp_hasDerivAt eVal
        ((hasDerivAt_id eVal).prodMk (hasDerivAt_const eVal β))).deriv
  have hdt : deriv (fun s ↦ ansatzPhaseFunc Qtilde uQ R P s x v) t =
      deriv (fun e ↦ Qtilde e β) eVal * (P₀ * deriv (fun s ↦ P s r pr) t +
        (deriv uQ R₀ - β / R₀ ^ 3) * deriv (fun s ↦ R s r pr) t) := by
    have h1 := ((htP.hasDerivAt.pow 2).div_const 2).congr_deriv (by ring :
      (2 : ℕ) * P t r pr ^ (2 - 1) * deriv (fun s ↦ P s r pr) t / 2 =
        P₀ * deriv (fun s ↦ P s r pr) t)
    have hden := ((htR.hasDerivAt.pow 2).const_mul 2).congr_deriv (by ring :
      2 * ((2 : ℕ) * R t r pr ^ (2 - 1) * deriv (fun s ↦ R s r pr) t) =
        4 * R₀ * deriv (fun s ↦ R s r pr) t)
    have h3 : HasDerivAt (fun s ↦ β / (2 * R s r pr ^ 2))
        (-(β / R₀ ^ 3) * deriv (fun s ↦ R s r pr) t) t := by
      refine ((hasDerivAt_const t β).div hden
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hR₀))).congr_deriv ?_
      change (0 * (2 * R₀ ^ 2) - β * (4 * R₀ * deriv (fun s ↦ R s r pr) t)) /
        (2 * R₀ ^ 2) ^ 2 = _; dsimp only [R₀]; field_simp [hR₀]; ring
    have heTime : HasDerivAt (fun s ↦ P s r pr ^ 2 / 2 + uQ (R s r pr) + β / (2 * R s r pr ^ 2))
        (P₀ * deriv (fun s ↦ P s r pr) t +
          (deriv uQ R₀ - β / R₀ ^ 3) * deriv (fun s ↦ R s r pr) t) t := by
      refine ((h1.add (huQ.hasDerivAt.comp t htR.hasDerivAt)).add h3).congr_deriv ?_
      dsimp only [R₀, P₀]; rw [mul_comm (deriv uQ _) _]; ring
    have hdc := hQtilde.hasFDerivAt.comp_hasDerivAt t (heTime.prodMk (hasDerivAt_const t β))
    have hsm : ((P₀ * deriv (fun s ↦ P s r pr) t + (deriv uQ R₀ - β / R₀ ^ 3) *
        deriv (fun s ↦ R s r pr) t), (0 : ℝ)) = (P₀ * deriv (fun s ↦ P s r pr) t +
          (deriv uQ R₀ - β / R₀ ^ 3) * deriv (fun s ↦ R s r pr) t) • ((1 : ℝ), (0 : ℝ)) := by
      ext <;> simp
    rw [show (fun s ↦ ansatzPhaseFunc Qtilde uQ R P s x v) = Function.uncurry Qtilde ∘
        fun s ↦ (P s r pr ^ 2 / 2 + uQ (R s r pr) + β / (2 * R s r pr ^ 2), β) from rfl,
      hdc.deriv, hsm, map_smul, smul_eq_mul, ← hQe, mul_comm]
  have hx_term : ⟪v, gradient (fun y ↦ ansatzPhaseFunc Qtilde uQ R P t y v) x⟫_ℝ =
      deriv (fun e ↦ Qtilde e β) eVal * (P₀ * (pr * partialFst (fun q : ℝ × ℝ ↦ P t q.1 q.2)
          (r, pr) + (β / r ^ 3) * partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, pr)) +
        (deriv uQ R₀ - β / R₀ ^ 3) * (pr * partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, pr) +
          (β / r ^ 3) * partialSnd (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, pr))) := by
    have hdb0 : (2 • (‖v‖ ^ 2 • innerSL ℝ x - ⟪x, v⟫_ℝ • innerSL ℝ v)) v = 0 := by
      simp only [smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, real_inner_comm v x, real_inner_self_eq_norm_sq]; ring
    have hdr_v : (r⁻¹ • innerSL ℝ x) v = pr := by
      simp [r, pr, TauCeti.radialMomentum_apply, div_eq_inv_mul]
    have hdp_v : (r⁻¹ • (innerSL ℝ v - (pr / r) • innerSL ℝ x)) v = β / r ^ 3 := by
      simp only [smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul,
        real_inner_self_eq_norm_sq, pr, TauCeti.radialMomentum_apply, β, angMomSq_def, r]
      field_simp [hnx]
    have hcomp := hasFDerivAt_ansatz_comp (Qtilde := Qtilde) (uQ := uQ) (R := R) (P := P) (t := t)
      (rF := norm) (pF := fun y ↦ TauCeti.radialMomentum (y, v)) (bF := fun y ↦ angMomSq y v)
      rfl rfl rfl (TauCeti.hasFDerivAt_norm_of_ne hx) (hasFDerivAt_radialMomentum_fst hx v)
      (hasFDerivAt_angMomSq_fst x v) hR₀ hR hP huQ hQtilde hdb0
    change ⟪v, gradient (fun y ↦ ansatzPhaseFunc Qtilde uQ R P t y v) x⟫_ℝ = _
    rw [show (fun y ↦ ansatzPhaseFunc Qtilde uQ R P t y v) = fun y ↦ ansatzRadial Qtilde uQ R P t
      ‖y‖ (TauCeti.radialMomentum (y, v)) (angMomSq y v) from rfl, hcomp, hdr_v, hdp_v]
  have hv_term : ⟪gradient (fun y ↦ U t y) x,
        gradient (fun w ↦ ansatzPhaseFunc Qtilde uQ R P t x w) v⟫_ℝ =
      deriv (fun e ↦ Qtilde e β) eVal *
        (P₀ * (deriv (uF t) r * partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, pr)) +
          (deriv uQ R₀ - β / R₀ ^ 3) *
            (deriv (uF t) r * partialSnd (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, pr))) := by
    rw [gradient_radial_eq_of_ne_zero hU hx huF]
    have hdb0 : (2 • (r ^ 2 • innerSL ℝ v - ⟪x, v⟫_ℝ • innerSL ℝ x))
        ((deriv (uF t) r / r) • x) = 0 := by
      simp only [smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, real_inner_smul_right, real_inner_comm x v, real_inner_self_eq_norm_sq, r]
      ring
    have hdp_u : (r⁻¹ • innerSL ℝ x) ((deriv (uF t) r / r) • x) = deriv (uF t) r := by
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_right,
        real_inner_self_eq_norm_sq, r]; field_simp [hnx]
    have hcomp := hasFDerivAt_ansatz_comp (Qtilde := Qtilde) (uQ := uQ) (R := R) (P := P) (t := t)
      (rF := fun _ ↦ r) (pF := fun w ↦ TauCeti.radialMomentum (x, w))
      (bF := fun w ↦ angMomSq x w) rfl rfl rfl (hasFDerivAt_const (𝕜 := ℝ) r v)
      (hasFDerivAt_radialMomentum_snd hx v) (hasFDerivAt_angMomSq_snd x v) hR₀ hR hP huQ hQtilde
      hdb0
    rw [show (fun w ↦ ansatzPhaseFunc Qtilde uQ R P t x w) = fun w ↦ ansatzRadial Qtilde uQ R P t r
      (TauCeti.radialMomentum (x, w)) (angMomSq x w) from rfl, hcomp, hdp_u]
    simp only [zero_apply, zero_mul, zero_add]; rfl
  rw [vlasovResidual_def, hdt, hx_term, hv_term]; ring

/-- A quadratic polynomial `c₀ + c₁ β + c₂ β²` vanishing at three distinct real points has all
three coefficients equal to zero. -/
theorem beta_poly_coeffs_eq_zero_of_three_pts {c₀ c₁ c₂ β₁ β₂ β₃ : ℝ}
    (h12 : β₁ ≠ β₂) (h13 : β₁ ≠ β₃) (h23 : β₂ ≠ β₃)
    (h1 : c₀ + c₁ * β₁ + c₂ * β₁ ^ 2 = 0) (h2 : c₀ + c₁ * β₂ + c₂ * β₂ ^ 2 = 0)
    (h3 : c₀ + c₁ * β₃ + c₂ * β₃ ^ 2 = 0) : c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have hL12 : c₁ + c₂ * (β₂ + β₁) = 0 := (mul_eq_zero.mp
    (by linear_combination h2 - h1 : (β₂ - β₁) * _ = 0)).resolve_left (sub_ne_zero.mpr h12.symm)
  have hL13 : c₁ + c₂ * (β₃ + β₁) = 0 := (mul_eq_zero.mp
    (by linear_combination h3 - h1 : (β₃ - β₁) * _ = 0)).resolve_left (sub_ne_zero.mpr h13.symm)
  have hc2 : c₂ = 0 :=
    (mul_eq_zero.mp (by linear_combination hL13 - hL12 : (β₃ - β₂) * c₂ = 0)).resolve_left
      (sub_ne_zero.mpr h23.symm)
  have hc1 : c₁ = 0 := by linear_combination hL12 - (β₂ + β₁) * hc2
  exact ⟨by linear_combination h1 - β₁ * hc1 - β₁ ^ 2 * hc2, hc1, hc2⟩

/-- **Reduced radial Vlasov PDE system**: if `ansatzPhaseFunc Qtilde uQ R P` solves the Vlasov
equation at `(t, r, p_r)` across three distinct values `βᵢ > 0` where `Qtilde` is differentiable
with nonzero energy derivative, then `∂_{p_r} R = 0` and `(R, P)` satisfies the reduced radial
transport PDE and the angular-momentum balance `P ∂_{p_r} P / r³ - (∂_t R + p_r ∂_r R) / R³ = 0`.
-/
theorem reduced_pde_of_vlasov {Qtilde : ℝ → ℝ → ℝ} {uQ : ℝ → ℝ} {R P : ℝ → ℝ → ℝ → ℝ}
    {U : ℝ → Vec3 → ℝ} {uF : ℝ → ℝ → ℝ} {t r p_r : ℝ} (hr : 0 < r) (hR₀ : R t r p_r ≠ 0)
    (htR : DifferentiableAt ℝ (fun s ↦ R s r p_r) t)
    (htP : DifferentiableAt ℝ (fun s ↦ P s r p_r) t)
    (hR : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r))
    (hP : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r))
    (huQ : DifferentiableAt ℝ uQ (R t r p_r))
    (hU : ∀ y : Vec3, U t y = uF t ‖y‖) (huF : DifferentiableAt ℝ (uF t) r)
    {β : Fin 3 → ℝ} (hβ_pos : ∀ i, 0 < β i) (hβ_inj : Function.Injective β)
    (hQtilde : ∀ i, DifferentiableAt ℝ (Function.uncurry Qtilde)
      (P t r p_r ^ 2 / 2 + uQ (R t r p_r) + β i / (2 * R t r p_r ^ 2), β i))
    (hdQtilde : ∀ i, deriv (fun e ↦ Qtilde e (β i))
      (P t r p_r ^ 2 / 2 + uQ (R t r p_r) + β i / (2 * R t r p_r ^ 2)) ≠ 0)
    (hRes : ∀ i : Fin 3, ∀ x v : Vec3, ‖x‖ = r → TauCeti.radialMomentum (x, v) = p_r →
      angMomSq x v = β i →
      vlasovResidual (ansatzPhaseFunc Qtilde uQ R P) U t x v = 0) :
    partialSnd (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r) = 0 ∧
      (P t r p_r * (deriv (fun s ↦ P s r p_r) t + p_r * partialFst (fun q : ℝ × ℝ ↦ P t q.1 q.2)
        (r, p_r) - deriv (uF t) r * partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r)) +
        deriv uQ (R t r p_r) * (deriv (fun s ↦ R s r p_r) t +
          p_r * partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r)) = 0) ∧
      (P t r p_r * partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r) / r ^ 3 -
        (deriv (fun s ↦ R s r p_r) t +
          p_r * partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r)) / R t r p_r ^ 3 = 0) := by
  let R₀ := R t r p_r; let P₀ := P t r p_r; let dtP := deriv (fun s ↦ P s r p_r) t
  let drP := partialFst (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r)
  let dpP := partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r)
  let dtR := deriv (fun s ↦ R s r p_r) t
  let drR := partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r)
  let dpR := partialSnd (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r)
  let c₀ : ℝ := P₀ * (dtP + p_r * drP - deriv (uF t) r * dpP) +
    deriv uQ R₀ * (dtR + p_r * drR - deriv (uF t) r * dpR)
  let c₁ : ℝ := P₀ * dpP / r ^ 3 + deriv uQ R₀ * dpR / r ^ 3 -
    (dtR + p_r * drR - deriv (uF t) r * dpR) / R₀ ^ 3
  let c₂ : ℝ := -(dpR / (r ^ 3 * R₀ ^ 3))
  have hpoly : ∀ i : Fin 3, c₀ + c₁ * β i + c₂ * β i ^ 2 = 0 := fun i ↦ by
    obtain ⟨x, v, hxr, hxpr, hxb⟩ := exists_vec3_of_sphericalVars hr p_r (hβ_pos i).le
    have heq := vlasovResidual_ansatz_eq (norm_ne_zero_iff.mp (by rw [hxr]; exact hr.ne')) hU
      (hxr.symm ▸ huF) (hxr.symm ▸ hxpr.symm ▸ hR₀) (hxr.symm ▸ hxpr.symm ▸ htR)
      (hxr.symm ▸ hxpr.symm ▸ htP) (hxr.symm ▸ hxpr.symm ▸ hR) (hxr.symm ▸ hxpr.symm ▸ hP)
      (hxr.symm ▸ hxpr.symm ▸ huQ) (hxr.symm ▸ hxpr.symm ▸ hxb.symm ▸ hQtilde i)
    rw [hRes i x v hxr hxpr hxb] at heq
    have hfac := (mul_eq_zero.mp heq.symm).resolve_left
      (hxr.symm ▸ hxpr.symm ▸ hxb.symm ▸ hdQtilde i)
    rw [hxr, hxpr, hxb] at hfac
    have halg : c₀ + c₁ * β i + c₂ * β i ^ 2 =
        P₀ * (dtP + p_r * drP + (β i / r ^ 3 - deriv (uF t) r) * dpP) +
        (deriv uQ R₀ - β i / R₀ ^ 3) *
          (dtR + p_r * drR + (β i / r ^ 3 - deriv (uF t) r) * dpR) := by
      dsimp only [c₀, c₁, c₂, R₀, P₀, dtP, drP, dpP, dtR, drR, dpR]
      field_simp [hr.ne', hR₀]; ring
    exact halg.trans hfac
  obtain ⟨hc0, hc1, hc2⟩ := beta_poly_coeffs_eq_zero_of_three_pts
    (hβ_inj.ne (by decide : (0 : Fin 3) ≠ 1)) (hβ_inj.ne (by decide : (0 : Fin 3) ≠ 2))
    (hβ_inj.ne (by decide : (1 : Fin 3) ≠ 2)) (hpoly 0) (hpoly 1) (hpoly 2)
  have hdpR : dpR = 0 := (div_eq_zero_iff.mp (neg_eq_zero.mp hc2)).resolve_right
    (mul_ne_zero (pow_ne_zero 3 hr.ne') (pow_ne_zero 3 hR₀))
  exact ⟨hdpR, by simpa [c₀, hdpR] using hc0, by simpa [c₁, hdpR] using hc1⟩

/-- Combining `jacobianDet2 R P t r p_r = 1` with `∂_{p_r} R = 0` yields `∂_r R · ∂_{p_r} P = 1`. -/
theorem prod_partial_eq_one {R P : ℝ → ℝ → ℝ → ℝ} {t r p_r : ℝ}
    (hdet : jacobianDet2 R P t r p_r = 1)
    (hSnd : partialSnd (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r) = 0) :
    partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r) *
      partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r) = 1 := by
  rwa [jacobianDet2_eq_mul_of_partialSnd_eq_zero hSnd] at hdet

end VlasovAnsatzSubstitution

end Papers.arxiv_2107_01541

end
