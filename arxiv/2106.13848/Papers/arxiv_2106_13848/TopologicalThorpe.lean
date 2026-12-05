module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Klatt, "A Generalization of Thorpe's
   Inequality", arXiv:2106.13848, https://arxiv.org/abs/2106.13848. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.IndexTheory.ChernGaussBonnet
public import PaperLib.Geometry.IndexTheory.HodgeTheorem
public import Papers.arxiv_2106_13848.ThorpeInequality

import PaperLib.Geometry.IndexTheory.ModelReduction
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Continuity, Compact Integration, and Topological Thorpe Inequalities

Lean 4 formalization (under standard Lean axioms) of continuity of the generalized Euler and
Pontryagin densities, compact top-form integration, the global generalized Thorpe inequalities
(`\eqref{GThorpe1}`, `\eqref{GThorpe2}`, `\eqref{Thorpe}`), and the topological Thorpe and
Hitchin–Thorpe inequalities via Chern–Gauss–Bonnet for Brian Klatt, *A Generalization of Thorpe's
Inequality* (`main.tex`, `arXiv:2106.13848v1`, lines 69–77,
182–212).

## Main declarations (in `Papers.arxiv_2106_13848`)

* `continuous_eulerDensity`, `continuous_pontryaginDensity`: continuity of the generalized Euler
  and `k`-th Pontryagin densities on smooth oriented Riemannian manifolds and bundles.
* `integralTopForm_eulerForm_eq_integral_eulerDensity`,
  `integralTopForm_pontryaginForm_eq_integral_pontryaginDensity`: top-form integral identification
  against `riemannianVolume I M`.
* `generalized_thorpe_integral_add`, `generalized_thorpe_integral_sub`,
  `generalized_thorpe_integral_abs_le`: compact global generalized Thorpe inequalities.
* `integral_eulerDensity_tangent_eq_deRhamEulerChar`, `thorpe_inequality`,
  `hitchin_thorpe_inequality`: Chern–Gauss–Bonnet identification and topological Thorpe /
  Hitchin–Thorpe inequalities (`binom(2k, k) * χ(M) ≥ |p_k(M)|` and `2 * χ(M) ≥ |p_1(M)|`).

## Source correspondence

Corresponds to `main.tex`, Section 1 (`lines 69–77`) and
Section 3.2 (`lines 182–212`):
* Compact integration of `\eqref{GThorpe1}`, `\eqref{GThorpe2}`, `\eqref{Thorpe}`:
  `continuous_eulerDensity`, `continuous_pontryaginDensity`,
  `integralTopForm_eulerForm_eq_integral_eulerDensity`,
  `integralTopForm_pontryaginForm_eq_integral_pontryaginDensity`, `generalized_thorpe_integral_add`,
  `generalized_thorpe_integral_sub`, `generalized_thorpe_integral_abs_le`.
* Original Thorpe inequality and `4`-manifold Hitchin–Thorpe inequality (`lines 76, 205–212`):
  `integral_eulerDensity_tangent_eq_deRhamEulerChar`, `thorpe_inequality`,
  `hitchin_thorpe_inequality`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13848

open Bundle FiberBundle Module TauCeti exteriorPower DifferentialGeometry
open scoped ContDiff Manifold RealInnerProductSpace TensorProduct Topology

/-! ### Continuity of the Generalized Euler and Pontryagin Densities -/

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ξ : M → Type*} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, NormedAddCommGroup (ξ x)] [∀ x, InnerProductSpace ℝ (ξ x)]
  [FiberBundle F ξ] [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ I]
  [IsContMDiffRiemannianBundle I ∞ F ξ]
  (cov : CovariantDerivative I F ξ) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private lemma eventually_volumeForm_orthonormalFrame_const {F₀ : Type*} [NormedAddCommGroup F₀]
    [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀] {V : M → Type*}
    [TopologicalSpace (TotalSpace F₀ V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F₀ V] [VectorBundle ℝ F₀ V]
    [ContMDiffVectorBundle ∞ F₀ V I]
    {m : ℕ} (hdim : finrank ℝ F₀ = m) (oV : VectorBundleOrientation F₀ V (Fin m)) (x₀ : M)
    {U : Set M} (hU : IsOpen U) (hx₀U : x₀ ∈ U) {u : Fin (finrank ℝ F₀) → Π x : M, V x}
    (hloc : IsLocalFrameOn I F₀ ∞ u U) (horth : ∀ x ∈ U, Orthonormal ℝ (u · x)) :
    let bAt : ∀ x ∈ U, OrthonormalBasis (Fin m) ℝ (V x) := fun x hx ↦
      ((hloc.toBasisAt hx).toOrthonormalBasis (by
        simpa only [orthonormal_iff_ite, hloc.toBasisAt_coe hx] using
          orthonormal_iff_ite.mp (horth x hx))).reindex (finCongr hdim)
    ∃ ε : ℝ, ∀ᶠ x in 𝓝 x₀, ∃ hx : x ∈ U,
      ∀ [Fact (finrank ℝ (V x) = m)], (oV x).volumeForm (bAt x hx) = ε := by
  intro bAt
  let u' : Fin m → Π x : M, V x := fun i x ↦ u ((finCongr hdim).symm i) x
  let e := trivializationAt F₀ V x₀
  have hx₀e : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have htriv_nhds : ∀ᶠ x in 𝓝 x₀, x ∈ e.baseSet := e.open_baseSet.mem_nhds hx₀e
  have hU_nhds : ∀ᶠ x in 𝓝 x₀, x ∈ U := hU.mem_nhds hx₀U
  have ho_nhds := oV.eventually_mapOrientation_eq (by rw [Fintype.card_fin, hdim]) e hx₀e
  let o₀ := e.mapOrientation (Fin m) hx₀e (oV x₀)
  let b₀ : Module.Basis (Fin m) ℝ F₀ := (Module.finBasis ℝ F₀).reindex (finCongr hdim)
  let v : M → Fin m → F₀ := fun x i ↦ (e ⟨x, u' i x⟩).2
  have hv_cont (i : Fin m) : ContinuousAt (fun x ↦ v x i) x₀ := by
    have hsm := hloc.contMDiffAt hU hx₀U ((finCongr hdim).symm i)
    exact ((Bundle.Trivialization.contMDiffAt_section_iff e hx₀e).mp hsm).continuousAt
  have hf_cont : ContinuousAt (fun x ↦ b₀.det (v x)) x₀ := by
    have heq : (fun x ↦ b₀.det (v x)) =
        fun x ↦ Matrix.det (fun j i ↦ b₀.coord j (v x i)) := by
      ext x
      rw [b₀.det_apply]
      rfl
    rw [heq]
    refine (Continuous.matrix_det (continuous_id :
      Continuous (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A))).continuousAt.comp ?_
    exact continuousAt_pi.mpr fun j ↦ continuousAt_pi.mpr fun i ↦
      (b₀.coord j).continuous_of_finiteDimensional.continuousAt.comp (hv_cont i)
  have hmap_v {x : M} (hxU : x ∈ U) (hxe : x ∈ e.baseSet) :
      e.mapOrientation (Fin m) hxe (bAt x hxU).toBasis.orientation =
        ((bAt x hxU).toBasis.map (e.linearEquivAt ℝ x hxe)).orientation := by
    rw [e.mapOrientation_apply, ← Module.Basis.orientation_map]
  have hv_eq {x : M} (hxU : x ∈ U) (hxe : x ∈ e.baseSet) (i : Fin m) :
      ((bAt x hxU).toBasis.map (e.linearEquivAt ℝ x hxe)) i = v x i := by
    rw [Module.Basis.map_apply, OrthonormalBasis.coe_toBasis]
    have hbu : bAt x hxU i = u' i x := by
      simp only [bAt, OrthonormalBasis.reindex_apply, ← OrthonormalBasis.coe_toBasis,
        Module.Basis.toBasis_toOrthonormalBasis]
      exact hloc.toBasisAt_coe hxU _
    rw [hbu, e.linearEquivAt_apply x hxe]
  have hv_ne0 : b₀.det (v x₀) ≠ 0 := by
    let w₀ := (bAt x₀ hx₀U).toBasis.map (e.linearEquivAt ℝ x₀ hx₀e)
    have hw₀ : ⇑w₀ = v x₀ := funext (hv_eq hx₀U hx₀e)
    rw [← hw₀, b₀.det_apply]
    have hmul : (b₀.toMatrix ⇑w₀).det * (w₀.toMatrix ⇑b₀).det = 1 := by
      rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hmul
  have hneg_pos : ∀ (x : M) (hxU : x ∈ U) (hxe : x ∈ e.baseSet), b₀.det (v x) < 0 →
      ((bAt x hxU).toBasis.map (e.linearEquivAt ℝ x hxe)).orientation = -b₀.orientation := by
    intro x hxU hxe hxlt
    let w := (bAt x hxU).toBasis.map (e.linearEquivAt ℝ x hxe)
    have hne : w.orientation ≠ b₀.orientation := by
      intro heq
      have hpos := (b₀.orientation_eq_iff_det_pos w).mp heq.symm
      rw [show ⇑w = v x from funext (hv_eq hxU hxe)] at hpos
      linarith
    rcases Orientation.eq_or_eq_neg w.orientation b₀.orientation
      (by rw [Fintype.card_fin, hdim]) with h | h
    · exact absurd h hne
    · exact h
  have hpos_pos : ∀ (x : M) (hxU : x ∈ U) (hxe : x ∈ e.baseSet), 0 < b₀.det (v x) →
      ((bAt x hxU).toBasis.map (e.linearEquivAt ℝ x hxe)).orientation = b₀.orientation := by
    intro x hxU hxe hxgt
    let w := (bAt x hxU).toBasis.map (e.linearEquivAt ℝ x hxe)
    exact ((b₀.orientation_eq_iff_det_pos w).mpr (by
      simpa only [show ⇑w = v x from funext (hv_eq hxU hxe)] using hxgt)).symm
  have hvol_of_pos : (∀ᶠ x in 𝓝 x₀, ∃ hx : x ∈ U, (bAt x hx).toBasis.orientation = oV x) →
      ∃ ε : ℝ, ∀ᶠ x in 𝓝 x₀, ∃ hx : x ∈ U,
        ∀ [Fact (finrank ℝ (V x) = m)], (oV x).volumeForm (bAt x hx) = ε := by
    intro h
    refine ⟨1, h.mono fun x ⟨hxU, ho⟩ ↦ ⟨hxU, @fun _ ↦ ?_⟩⟩
    rw [← Orientation.volumeFormL_apply, (oV x).volumeFormL_apply_orthonormal _ ho]
  have hvol_of_neg : (∀ᶠ x in 𝓝 x₀, ∃ hx : x ∈ U, (bAt x hx).toBasis.orientation = -oV x) →
      ∃ ε : ℝ, ∀ᶠ x in 𝓝 x₀, ∃ hx : x ∈ U,
        ∀ [Fact (finrank ℝ (V x) = m)], (oV x).volumeForm (bAt x hx) = ε := by
    intro h
    refine ⟨-1, h.mono fun x ⟨hxU, ho⟩ ↦ ⟨hxU, @fun _ ↦ ?_⟩⟩
    have h1 : (-oV x).volumeForm (bAt x hxU) = 1 := by
      rw [← Orientation.volumeFormL_apply, (-oV x).volumeFormL_apply_orthonormal _ ho]
    rw [Orientation.volumeForm_neg_orientation, neg_apply] at h1
    linarith
  rcases Orientation.eq_or_eq_neg b₀.orientation o₀ (by rw [Fintype.card_fin, hdim]) with hb | hb
  · rcases lt_or_gt_of_ne hv_ne0 with hneg | hpos
    · refine hvol_of_neg ?_
      filter_upwards [hU_nhds, htriv_nhds, ho_nhds, hf_cont.eventually (isOpen_Iio.mem_nhds hneg)]
        with x hxU hxe ho hxlt
      refine ⟨hxU, (e.mapOrientation (Fin m) hxe).injective ?_⟩
      rw [e.mapOrientation_neg, ho hxe, hmap_v hxU hxe, hneg_pos x hxU hxe hxlt, hb]
    · refine hvol_of_pos ?_
      filter_upwards [hU_nhds, htriv_nhds, ho_nhds, hf_cont.eventually (isOpen_Ioi.mem_nhds hpos)]
        with x hxU hxe ho hxgt
      refine ⟨hxU, (e.mapOrientation (Fin m) hxe).injective ?_⟩
      rw [ho hxe, hmap_v hxU hxe, hpos_pos x hxU hxe hxgt, hb]
  · rcases lt_or_gt_of_ne hv_ne0 with hneg | hpos
    · refine hvol_of_pos ?_
      filter_upwards [hU_nhds, htriv_nhds, ho_nhds, hf_cont.eventually (isOpen_Iio.mem_nhds hneg)]
        with x hxU hxe ho hxlt
      refine ⟨hxU, (e.mapOrientation (Fin m) hxe).injective ?_⟩
      rw [ho hxe, hmap_v hxU hxe, hneg_pos x hxU hxe hxlt, hb, neg_neg]
    · refine hvol_of_neg ?_
      filter_upwards [hU_nhds, htriv_nhds, ho_nhds, hf_cont.eventually (isOpen_Ioi.mem_nhds hpos)]
        with x hxU hxe ho hxgt
      refine ⟨hxU, (e.mapOrientation (Fin m) hxe).injective ?_⟩
      rw [e.mapOrientation_neg, ho hxe, hmap_v hxU hxe, hpos_pos x hxU hxe hxgt, hb]

private lemma volumeEquiv_ofEq_eq_volumeForm_mul_inner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ} [Fact (finrank ℝ V = m)]
    (oV : _root_.Orientation ℝ V (Fin m)) (b : OrthonormalBasis (Fin m) ℝ V)
    {r : ℕ} (hr : r = finrank ℝ V) (w : ⋀[ℝ]^r V) :
    oV.volumeEquiv (LinearEquiv.ofEq _ _ (congrArg (⋀[ℝ]^· V) hr) w) =
      oV.volumeForm b * ⟪w, ιMulti ℝ r (b ∘ Fin.cast (hr.trans Fact.out))⟫ := by
  have hfact : finrank ℝ V = m := Fact.out
  let y : ⋀[ℝ]^(finrank ℝ V) V := ιMulti ℝ (finrank ℝ V) (b ∘ Fin.cast hfact)
  have hy : oV.volumeEquiv y = oV.volumeForm b := by
    rw [Orientation.volumeEquiv_ιMulti]
    congr 1
  have hsq : (oV.volumeForm b) ^ 2 = 1 := by
    rw [← sq_abs, oV.abs_volumeForm_apply_of_orthonormal b, one_pow]
  have hprod := oV.inner_eq_volumeEquiv_mul_volumeEquiv
    (LinearEquiv.ofEq _ _ (congrArg (⋀[ℝ]^· V) hr) w) y
  rw [hy] at hprod
  have hinner : ⟪LinearEquiv.ofEq _ _ (congrArg (⋀[ℝ]^· V) hr) w, y⟫ =
      ⟪w, ιMulti ℝ r (b ∘ Fin.cast (hr.trans Fact.out))⟫ := by
    subst hr
    rfl
  rw [hinner] at hprod
  calc oV.volumeEquiv (LinearEquiv.ofEq _ _ (congrArg (⋀[ℝ]^· V) hr) w)
      = (oV.volumeForm b) ^ 2 *
          oV.volumeEquiv (LinearEquiv.ofEq _ _ (congrArg (⋀[ℝ]^· V) hr) w) := by
        rw [hsq, one_mul]
    _ = oV.volumeForm b *
          (oV.volumeEquiv (LinearEquiv.ofEq _ _ (congrArg (⋀[ℝ]^· V) hr) w) *
            oV.volumeForm b) := by ring
    _ = oV.volumeForm b * ⟪w, ιMulti ℝ r (b ∘ Fin.cast (hr.trans Fact.out))⟫ := by rw [← hprod]

private lemma formVolumeCoeff_centerToForm_of_coe_eq_local {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d p : ℕ} [Fact (finrank ℝ V = d)]
    (oV : _root_.Orientation ℝ V (Fin d)) (hp : p = d)
    (z : Subalgebra.center ℝ (ExteriorAlgebra ℝ V)) (u : ⋀[ℝ]^p V)
    (hz : (z : ExteriorAlgebra ℝ V) = u) :
    formVolumeCoeff oV (centerToForm V d z) =
      oV.volumeEquiv (LinearEquiv.ofEq (⋀[ℝ]^p V) (⋀[ℝ]^(finrank ℝ V) V)
        (congrArg (fun n ↦ ⋀[ℝ]^n V) (hp.trans (Fact.out (p := finrank ℝ V = d)).symm)) u) := by
  subst hp
  rw [show z = ⟨u, hz ▸ z.2⟩ from Subtype.ext hz, centerToForm_coe_ofEq rfl,
    formVolumeCoeff_apply, LinearEquiv.symm_apply_apply]
  rfl

private lemma continuousAt_curvatureTensor_inner {p : ℕ} {x₀ : M}
    {u : Fin (2 * p) → Π x : M, TangentSpace I x} {w : Fin (2 * p) → Π x : M, ξ x}
    (hu : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun x ↦ TotalSpace.mk' E x (u i x)) x₀)
    (hw : ∀ j, ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (w j x)) x₀)
    (i₁ i₂ : Fin (2 * p)) (j₁ j₂ : Fin (2 * p)) :
    ContinuousAt (fun x ↦
      ⟪cov.curvatureTensor x (u i₁ x) (u i₂ x) (w j₁ x), w j₂ x⟫) x₀ := by
  let _ : NormedAddCommGroup (F →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (F →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (E →L[ℝ] F →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (E →L[ℝ] F →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  have hcurv := (CovariantDerivative.contMDiff_curvatureTensorCLM cov).contMDiffAt (x := x₀)
  have h1 := hcurv.clm_bundle_apply (F₁ := E) (F₂ := E →L[ℝ] F →L[ℝ] F) (hu i₁)
  have h2 := h1.clm_bundle_apply (F₁ := E) (F₂ := F →L[ℝ] F) (hu i₂)
  have h3 := h2.clm_bundle_apply (F₁ := F) (F₂ := F) (hw j₁)
  have h4 := (h3.inner_bundle (hw j₂)).continuousAt
  simpa only [CovariantDerivative.curvatureTensorCLM_apply] using h4

private lemma continuousAt_curvaturePower_eval
    [RiemannianBundle (TangentSpace I : M → Type _)]
    (hcov : cov.IsMetricCompatible) {p : ℕ} {x₀ : M}
    {u : Fin (2 * p) → Π x : M, TangentSpace I x} {w : Fin (2 * p) → Π x : M, ξ x}
    (hu : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun x ↦ TotalSpace.mk' E x (u i x)) x₀)
    (hw : ∀ j, ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (w j x)) x₀) :
    ContinuousAt (fun x ↦ let _ := VectorBundle.finiteDimensional ℝ F ξ x
      (curvaturePower cov hcov p x).eval (fun i ↦ u i x) (fun j ↦ w j x)) x₀ := by
  have heq : (fun x ↦ let _ := VectorBundle.finiteDimensional ℝ F ξ x
      (curvaturePower cov hcov p x).eval (fun i ↦ u i x) (fun j ↦ w j x)) =
      fun x ↦ (1 / (2 : ℝ) ^ (2 * p)) *
        ∑ σ : Equiv.Perm (Fin (2 * p)), ∑ τ : Equiv.Perm (Fin (2 * p)),
          (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * ∏ a : Fin p,
            ⟪cov.curvatureTensor x (u (σ ⟨2 * a.1, by omega⟩) x)
              (u (σ ⟨2 * a.1 + 1, by omega⟩) x)
              (w (τ ⟨2 * a.1 + 1, by omega⟩) x), w (τ ⟨2 * a.1, by omega⟩) x⟫ := by
    ext x
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    simp_rw [curvaturePower_eval, loweredCurvature_apply]
  rw [heq]
  refine continuousAt_const.mul (tendsto_finsetSum _ fun σ _ ↦
    tendsto_finsetSum _ fun τ _ ↦ continuousAt_const.mul
      (tendsto_finsetProd _ fun a _ ↦ continuousAt_curvatureTensor_inner cov hu hw _ _ _ _))

section DensityContinuity

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Continuity of the generalized Euler density `eulerDensity` on any smooth oriented
Riemannian manifold and oriented smooth Riemannian vector bundle. -/
theorem continuous_eulerDensity (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : Manifold.Orientation I M (Fin (4 * k)))
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) :
    Continuous (eulerDensity cov hcov oM oξ hdimF) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hdimE : finrank ℝ E = 4 * k := by simpa using oM.card_eq.symm
  obtain ⟨UM, hUM, hx₀UM, uM, hlocM, horthM⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x₀
  obtain ⟨Uξ, hUξ, hx₀Uξ, uξ, hlocξ, horthξ⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := F) (V := ξ) (n := ∞) x₀
  let bM : ∀ x (hx : x ∈ UM), OrthonormalBasis (Fin (4 * k)) ℝ (TangentSpace I x) := fun x hx ↦
    ((hlocM.toBasisAt hx).toOrthonormalBasis (by
      simpa only [orthonormal_iff_ite, hlocM.toBasisAt_coe hx] using
        orthonormal_iff_ite.mp (horthM x hx))).reindex (finCongr hdimE)
  let bξ : ∀ x (hx : x ∈ Uξ), OrthonormalBasis (Fin (4 * k)) ℝ (ξ x) := fun x hx ↦
    ((hlocξ.toBasisAt hx).toOrthonormalBasis (by
      simpa only [orthonormal_iff_ite, hlocξ.toBasisAt_coe hx] using
        orthonormal_iff_ite.mp (horthξ x hx))).reindex (finCongr hdimF)
  obtain ⟨εM, hεM⟩ := eventually_volumeForm_orthonormalFrame_const hdimE
    oM.toVectorBundleOrientation x₀ hUM hx₀UM hlocM horthM
  obtain ⟨εξ, hεξ⟩ := eventually_volumeForm_orthonormalFrame_const hdimF
    oξ x₀ hUξ hx₀Uξ hlocξ horthξ
  let u' : Fin (2 * (2 * k)) → Π x : M, TangentSpace I x :=
    fun i x ↦ uM ((finCongr hdimE).symm (Fin.cast (by omega) i)) x
  let w' : Fin (2 * (2 * k)) → Π x : M, ξ x :=
    fun j x ↦ uξ ((finCongr hdimF).symm (Fin.cast (by omega) j)) x
  have hu' (i : Fin (2 * (2 * k))) :
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (fun x ↦ TotalSpace.mk' E x (u' i x)) x₀ :=
    hlocM.contMDiffAt hUM hx₀UM _
  have hw' (j : Fin (2 * (2 * k))) :
      ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (w' j x)) x₀ :=
    hlocξ.contMDiffAt hUξ hx₀Uξ _
  have hval_cont : ContinuousAt (fun x ↦ (εM * εξ) *
      ((1 / ((2 * Real.pi) ^ (2 * k) * ((2 * k).factorial : ℝ))) *
        let _ := VectorBundle.finiteDimensional ℝ F ξ x
        (curvaturePower cov hcov (2 * k) x).eval (fun i ↦ u' i x) (fun j ↦ w' j x))) x₀ :=
    continuousAt_const.mul
      (continuousAt_const.mul (continuousAt_curvaturePower_eval cov hcov hu' hw'))
  refine hval_cont.congr ?_
  filter_upwards [hεM, hεξ] with x ⟨hxUM, hvM⟩ ⟨hxUξ, hvξ⟩
  let _ := oM.fact_finrank_tangentSpace x
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  let _ : Fact (finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
  have hdimMx : 2 * (2 * k) = finrank ℝ (TangentSpace I x) := by
    have := finrank_tangentSpace_four_mul oM x; omega
  let bxM := bM x hxUM
  let bxξ := bξ x hxUξ
  let hM := (isAlternating_curvatureMatrixCenter_of_orthonormal cov hcov x bxξ).submatrix
    (Fin.cast (by omega : 2 * (2 * k) = 4 * k))
  have heul : eulerDensity cov hcov oM oξ hdimF x =
      (1 / ((2 * Real.pi) ^ (2 * k) * ((2 * k).factorial : ℝ))) *
        ((oξ x).volumeForm bxξ * (oM.orientationAt x).volumeEquiv
          (LinearEquiv.ofEq _ _ (congrArg (⋀[ℝ]^· (TangentSpace I x)) hdimMx)
            ((curvaturePower cov hcov (2 * k) x).evalRight (bxξ ∘ Fin.cast (by omega))))) := by
    rw [eulerDensity_def, eulerForm_eq_centerToForm_of_orthonormal cov hcov oξ hdimF x bxξ,
      eulerElem_def, map_smul, map_smul, smul_eq_mul,
      formVolumeCoeff_centerToForm_of_coe_eq_local (oM.orientationAt x)
        (by omega : 2 * (2 * k) = 4 * k) hM.pfaffian _ (by
          rw [pfaffian_curvatureMatrixCenter_submatrix_eq_evalRight cov hcov x bxξ (2 * k) _ hM,
            SetLike.val_smul]),
      map_smul, map_smul, smul_eq_mul]
    ring
  have hbu_eq (i : Fin (2 * (2 * k))) : bxM (Fin.cast (by omega) i) = u' i x := by
    simp only [bxM, bM, OrthonormalBasis.reindex_apply, ← OrthonormalBasis.coe_toBasis,
      Module.Basis.toBasis_toOrthonormalBasis]
    exact hlocM.toBasisAt_coe hxUM _
  have hbw_eq (j : Fin (2 * (2 * k))) : bxξ (Fin.cast (by omega) j) = w' j x := by
    simp only [bxξ, bξ, OrthonormalBasis.reindex_apply, ← OrthonormalBasis.coe_toBasis,
      Module.Basis.toBasis_toOrthonormalBasis]
    exact hlocξ.toBasisAt_coe hxUξ _
  rw [heul, volumeEquiv_ofEq_eq_volumeForm_mul_inner (oM.orientationAt x) bxM hdimMx,
    BiForm.inner_evalRight_ιMulti]
  have hvM' : (oM.orientationAt x).volumeForm bxM = εM := by
    have h1 : (oM.toVectorBundleOrientation x).volumeForm bxM = εM := hvM
    rwa [Manifold.Orientation.toVectorBundleOrientation_apply] at h1
  have hvξ' : (oξ x).volumeForm bxξ = εξ := hvξ
  rw [hvM', hvξ']
  have hev_eq : (curvaturePower cov hcov (2 * k) x).eval
      (bxM ∘ Fin.cast (hdimMx.trans Fact.out)) (bxξ ∘ Fin.cast (by omega)) =
      (curvaturePower cov hcov (2 * k) x).eval (fun i ↦ u' i x) (fun j ↦ w' j x) := by
    congr 1 <;> ext i
    · exact hbu_eq i
    · exact hbw_eq i
  rw [hev_eq]
  ring

/-- Continuity of the `k`-th Pontryagin density `pontryaginDensity` on any smooth oriented
Riemannian manifold and smooth Riemannian vector bundle. -/
theorem continuous_pontryaginDensity (hcov : cov.IsMetricCompatible) {l : ℕ}
    (hdimF : finrank ℝ F = l) (k : ℕ) (oM : Manifold.Orientation I M (Fin (4 * k))) :
    Continuous (pontryaginDensity cov hdimF k oM) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hdimE : finrank ℝ E = 4 * k := by simpa using oM.card_eq.symm
  obtain ⟨UM, hUM, hx₀UM, uM, hlocM, horthM⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x₀
  obtain ⟨Uξ, hUξ, hx₀Uξ, uξ, hlocξ, horthξ⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := F) (V := ξ) (n := ∞) x₀
  let bM : ∀ x (hx : x ∈ UM), OrthonormalBasis (Fin (4 * k)) ℝ (TangentSpace I x) := fun x hx ↦
    ((hlocM.toBasisAt hx).toOrthonormalBasis (by
      simpa only [orthonormal_iff_ite, hlocM.toBasisAt_coe hx] using
        orthonormal_iff_ite.mp (horthM x hx))).reindex (finCongr hdimE)
  let bξ : ∀ x (hx : x ∈ Uξ), OrthonormalBasis (Fin l) ℝ (ξ x) := fun x hx ↦
    ((hlocξ.toBasisAt hx).toOrthonormalBasis (by
      simpa only [orthonormal_iff_ite, hlocξ.toBasisAt_coe hx] using
        orthonormal_iff_ite.mp (horthξ x hx))).reindex (finCongr hdimF)
  obtain ⟨εM, hεM⟩ := eventually_volumeForm_orthonormalFrame_const hdimE
    oM.toVectorBundleOrientation x₀ hUM hx₀UM hlocM horthM
  let u' : Fin (4 * k) → Π x : M, TangentSpace I x :=
    fun i x ↦ uM ((finCongr hdimE).symm i) x
  let w' : Fin l → Π x : M, ξ x :=
    fun j x ↦ uξ ((finCongr hdimF).symm j) x
  have hu' (i : Fin (4 * k)) :
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (fun x ↦ TotalSpace.mk' E x (u' i x)) x₀ :=
    hlocM.contMDiffAt hUM hx₀UM _
  have hw' (j : Fin l) :
      ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (w' j x)) x₀ :=
    hlocξ.contMDiffAt hUξ hx₀Uξ _
  let embM : Set.powersetCard (Fin (4 * k)) (2 * k) → Fin (2 * k) ↪o Fin (4 * k) :=
    Set.powersetCard.ofFinEmbEquiv.symm
  let embξ : Set.powersetCard (Fin l) (2 * k) → Fin (2 * k) ↪o Fin l :=
    Set.powersetCard.ofFinEmbEquiv.symm
  let complM : Set.powersetCard (Fin (4 * k)) (2 * k) →
      Set.powersetCard (Fin (4 * k)) (2 * k) :=
    Set.powersetCard.compl (by rw [Fintype.card_fin]; omega :
      2 * k + 2 * k = Fintype.card (Fin (4 * k)))
  have hval_cont : ContinuousAt (fun x ↦
      (1 / ((2 * Real.pi) ^ (2 * k) * (k.factorial : ℝ) ^ 2)) *
        (εM * ∑ J : Set.powersetCard (Fin l) (2 * k),
          ∑ A : Set.powersetCard (Fin (4 * k)) (2 * k),
            (Set.powersetCard.sign A : ℝ) *
              (let _ := VectorBundle.finiteDimensional ℝ F ξ x
               (curvaturePower cov hcov k x).eval (fun i ↦ u' (embM (complM A) i) x)
                 (fun j ↦ w' (embξ J j) x)) *
              (let _ := VectorBundle.finiteDimensional ℝ F ξ x
               (curvaturePower cov hcov k x).eval (fun i ↦ u' (embM A i) x)
                 (fun j ↦ w' (embξ J j) x)))) x₀ :=
    continuousAt_const.mul (continuousAt_const.mul (tendsto_finsetSum _ fun J _ ↦
      tendsto_finsetSum _ fun A _ ↦
        (continuousAt_const.mul (continuousAt_curvaturePower_eval cov hcov
          (fun i ↦ hu' _) (fun j ↦ hw' _))).mul
          (continuousAt_curvaturePower_eval cov hcov (fun i ↦ hu' _) (fun j ↦ hw' _))))
  refine hval_cont.congr ?_
  filter_upwards [hεM, hUξ.mem_nhds hx₀Uξ] with x ⟨hxUM, hvM⟩ hxUξ
  let _ := oM.fact_finrank_tangentSpace x
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  have hdimMx : 2 * k + 2 * k = finrank ℝ (TangentSpace I x) := finrank_tangentSpace_four_mul oM x
  let bxM := bM x hxUM
  let bxξ := bξ x hxUξ
  let o_b := bxM.toBasis.orientation
  have hbu_eq (i : Fin (4 * k)) : bxM i = u' i x := by
    simp only [bxM, bM, OrthonormalBasis.reindex_apply, ← OrthonormalBasis.coe_toBasis,
      Module.Basis.toBasis_toOrthonormalBasis]
    exact hlocM.toBasisAt_coe hxUM _
  have hbw_eq (j : Fin l) : bxξ j = w' j x := by
    simp only [bxξ, bξ, OrthonormalBasis.reindex_apply, ← OrthonormalBasis.coe_toBasis,
      Module.Basis.toBasis_toOrthonormalBasis]
    exact hlocξ.toBasisAt_coe hxUξ _
  rw [pontryaginDensity_eq_norm_posLeft_sub_negLeft cov hcov hdimF k oM x,
    ← curvaturePower_sum_volumeEquiv_wedge_evalRight cov hcov oM x bxξ]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  let w : ⋀[ℝ]^(2 * k) (TangentSpace I x) :=
    (curvaturePower cov hcov k x).evalRight (bxξ ∘ embξ J)
  have hinner_w (S : Set.powersetCard (Fin (4 * k)) (2 * k)) :
      ⟪w, bxM.exteriorPower (2 * k) S⟫ =
        (curvaturePower cov hcov k x).eval (fun i ↦ u' (embM S i) x) (fun j ↦ w' (embξ J j) x) := by
    rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
      exteriorPower.basis_apply, ιMulti_family, BiForm.inner_evalRight_ιMulti]
    congr 1 <;> ext i
    · exact hbu_eq _
    · exact hbw_eq _
  have hob_vol : o_b.volumeForm bxM = 1 := by
    rw [← Orientation.volumeFormL_apply, o_b.volumeFormL_apply_orthonormal bxM rfl]
  have hwedge_eq : (oM.orientationAt x).volumeEquiv
      (LinearEquiv.ofEq _ _ (congrArg (⋀[ℝ]^· (TangentSpace I x)) hdimMx)
        (exteriorPower.wedge ℝ (TangentSpace I x) (2 * k) (2 * k) w w)) =
      (oM.orientationAt x).volumeForm bxM * ⟪o_b.hodgeStar hdimMx w, w⟫ := by
    rw [volumeEquiv_ofEq_eq_volumeForm_mul_inner (oM.orientationAt x) bxM hdimMx,
      show ⟪exteriorPower.wedge ℝ (TangentSpace I x) (2 * k) (2 * k) w w,
          ιMulti ℝ (2 * k + 2 * k) (bxM ∘ Fin.cast (hdimMx.trans Fact.out))⟫ =
        o_b.volumeEquiv (LinearEquiv.ofEq _ _ (congrArg (⋀[ℝ]^· (TangentSpace I x)) hdimMx)
          (exteriorPower.wedge ℝ (TangentSpace I x) (2 * k) (2 * k) w w)) from by
        have h := volumeEquiv_ofEq_eq_volumeForm_mul_inner o_b bxM hdimMx
          (exteriorPower.wedge ℝ (TangentSpace I x) (2 * k) (2 * k) w w)
        rw [hob_vol, one_mul] at h
        exact h.symm,
      o_b.volumeEquiv_ofEq_wedge hdimMx, ← o_b.inner_hodgeStar_apply hdimMx]
  have hvM' : (oM.orientationAt x).volumeForm bxM = εM := by
    have h1 : (oM.toVectorBundleOrientation x).volumeForm bxM = εM := hvM
    rwa [Manifold.Orientation.toVectorBundleOrientation_apply] at h1
  rw [hwedge_eq, hvM']
  congr 1
  rw [← (bxM.exteriorPower (2 * k)).sum_inner_mul_inner (o_b.hodgeStar hdimMx w) w]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hsym : ⟪o_b.hodgeStar hdimMx w, bxM.exteriorPower (2 * k) A⟫ =
      ⟪w, o_b.hodgeStar hdimMx (bxM.exteriorPower (2 * k) A)⟫ :=
    o_b.isSymmetric_hodgeStar_of_even (even_two_mul k) hdimMx w _
  rw [hsym, ← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
    o_b.hodgeStar_basis bxM rfl hdimMx A, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ,
    real_inner_smul_right, ← OrthonormalBasis.toBasis_exteriorPower, OrthonormalBasis.coe_toBasis]
  rw [real_inner_comm w (bxM.exteriorPower (2 * k) A)]
  rw [hinner_w A, hinner_w (complM A)]

end DensityContinuity

end Continuity

/-! ### Compact Integration and Topological Thorpe Inequalities -/

section GlobalIntegration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

section ArbitraryBundle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ξ : M → Type*} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, NormedAddCommGroup (ξ x)] [∀ x, InnerProductSpace ℝ (ξ x)]
  [FiberBundle F ξ] [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ I]
  [IsContMDiffRiemannianBundle I ∞ F ξ]
  (cov : CovariantDerivative I F ξ) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- For `1 ≤ k`, the oriented top-form integral of `eulerForm` equals the Bochner integral of
`eulerDensity` against `riemannianVolume I M`. -/
theorem integralTopForm_eulerForm_eq_integral_eulerDensity (hcov : cov.IsMetricCompatible)
    {k : ℕ} (hk : 1 ≤ k) (oM : Manifold.Orientation I M (Fin (4 * k)))
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) :
    let _ : NeZero (4 * k) := ⟨by omega⟩
    integralTopForm oM (eulerForm cov hcov oξ hdimF) =
      ∫ x, eulerDensity cov hcov oM oξ hdimF x ∂riemannianVolume I M := by
  let _ : NeZero (4 * k) := ⟨by omega⟩
  rw [show (eulerForm cov hcov oξ hdimF : RoughForm I M ℝ (4 * k)) =
      fun x ↦ eulerDensity cov hcov oM oξ hdimF x • riemannianVolumeForm oM x from
    funext fun x ↦ eulerForm_eq_eulerDensity_smul_volumeForm cov hcov oM oξ hdimF x]
  exact integralTopForm_smul_riemannianVolumeForm oM (continuous_eulerDensity cov hcov oM oξ hdimF)

/-- For `1 ≤ k`, the oriented top-form integral of `pontryaginForm` equals the Bochner integral of
`pontryaginDensity` against `riemannianVolume I M`. -/
theorem integralTopForm_pontryaginForm_eq_integral_pontryaginDensity
    (hcov : cov.IsMetricCompatible) {l k : ℕ} (hk : 1 ≤ k) (hdimF : finrank ℝ F = l)
    (oM : Manifold.Orientation I M (Fin (4 * k))) :
    let _ : NeZero (4 * k) := ⟨by omega⟩
    integralTopForm oM (pontryaginForm cov hdimF k) =
      ∫ x, pontryaginDensity cov hdimF k oM x ∂riemannianVolume I M := by
  let _ : NeZero (4 * k) := ⟨by omega⟩
  rw [show (pontryaginForm cov hdimF k : RoughForm I M ℝ (4 * k)) =
      fun x ↦ pontryaginDensity cov hdimF k oM x • riemannianVolumeForm oM x from
    funext fun x ↦ pontryaginForm_eq_pontryaginDensity_smul_volumeForm cov hdimF k oM x]
  exact integralTopForm_smul_riemannianVolumeForm oM
    (continuous_pontryaginDensity cov hcov hdimF k oM)

/-- **Global First Generalized Thorpe Inequality** on compact `M`:
if `(R^k)⁻₊ = 0` everywhere, then `binom(2k, k) ∫ e(ξ) + ∫ p_k(ξ) ≥ 0`. -/
theorem generalized_thorpe_integral_add (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : Manifold.Orientation I M (Fin (4 * k)))
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k)
    (hnp : ∀ x, curvaturePowerNegPos cov hcov oM oξ hdimF x = 0) :
    0 ≤ (Nat.choose (2 * k) k : ℝ) *
        ∫ x, eulerDensity cov hcov oM oξ hdimF x ∂riemannianVolume I M +
      ∫ x, pontryaginDensity cov hdimF k oM x ∂riemannianVolume I M := by
  have he_int : MeasureTheory.Integrable (fun x ↦ eulerDensity cov hcov oM oξ hdimF x)
      (riemannianVolume I M) :=
    (continuous_eulerDensity cov hcov oM oξ hdimF).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp_int : MeasureTheory.Integrable (fun x ↦ pontryaginDensity cov hdimF k oM x)
      (riemannianVolume I M) :=
    (continuous_pontryaginDensity cov hcov hdimF k oM).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add (he_int.const_mul _) hp_int]
  exact MeasureTheory.integral_nonneg fun x ↦
    generalized_thorpe_add_nonneg_at cov hcov oM oξ hdimF x (hnp x)

/-- **Global Second Generalized Thorpe Inequality** on compact `M`:
if `(R^k)⁺₋ = 0` everywhere, then `binom(2k, k) ∫ e(ξ) - ∫ p_k(ξ) ≥ 0`. -/
theorem generalized_thorpe_integral_sub (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : Manifold.Orientation I M (Fin (4 * k)))
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k)
    (hpn : ∀ x, curvaturePowerPosNeg cov hcov oM oξ hdimF x = 0) :
    0 ≤ (Nat.choose (2 * k) k : ℝ) *
        ∫ x, eulerDensity cov hcov oM oξ hdimF x ∂riemannianVolume I M -
      ∫ x, pontryaginDensity cov hdimF k oM x ∂riemannianVolume I M := by
  have he_int : MeasureTheory.Integrable (fun x ↦ eulerDensity cov hcov oM oξ hdimF x)
      (riemannianVolume I M) :=
    (continuous_eulerDensity cov hcov oM oξ hdimF).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp_int : MeasureTheory.Integrable (fun x ↦ pontryaginDensity cov hdimF k oM x)
      (riemannianVolume I M) :=
    (continuous_pontryaginDensity cov hcov hdimF k oM).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub (he_int.const_mul _) hp_int]
  exact MeasureTheory.integral_nonneg fun x ↦
    generalized_thorpe_sub_nonneg_at cov hcov oM oξ hdimF x (hpn x)

/-- **Global Combined Generalized Thorpe Inequality** on compact `M`:
if `(R^k)⁻₊ = 0` and `(R^k)⁺₋ = 0` everywhere, then `|∫ p_k(ξ)| ≤ binom(2k, k) ∫ e(ξ)`. -/
theorem generalized_thorpe_integral_abs_le (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : Manifold.Orientation I M (Fin (4 * k)))
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k)
    (hnp : ∀ x, curvaturePowerNegPos cov hcov oM oξ hdimF x = 0)
    (hpn : ∀ x, curvaturePowerPosNeg cov hcov oM oξ hdimF x = 0) :
    |∫ x, pontryaginDensity cov hdimF k oM x ∂riemannianVolume I M| ≤
      (Nat.choose (2 * k) k : ℝ) *
        ∫ x, eulerDensity cov hcov oM oξ hdimF x ∂riemannianVolume I M :=
  abs_le.mpr ⟨by linarith [generalized_thorpe_integral_add cov hcov oM oξ hdimF hnp],
    by linarith [generalized_thorpe_integral_sub cov hcov oM oξ hdimF hpn]⟩

end ArbitraryBundle

section TopologicalThorpe

variable [BoundarylessManifold I M]

/-- **Chern–Gauss–Bonnet identification for the tangent bundle** (under standard Lean axioms):
on a closed oriented smooth Riemannian `4k`-manifold, the integral of `eulerDensity` equals
`deRhamEulerChar I M`. -/
theorem integral_eulerDensity_tangent_eq_deRhamEulerChar {k : ℕ}
    (hdim : finrank ℝ E = 4 * k) (oM : Manifold.Orientation I M (Fin (4 * k))) :
    ∫ x, eulerDensity (ξ := TangentSpace I) (CovariantDerivative.leviCivitaConnection I M)
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) oM
        oM.toVectorBundleOrientation hdim x ∂riemannianVolume I M =
      (deRhamEulerChar I M : ℝ) := by
  have hred := TauCeti.atiyahSinger_hodge_gaussBonnet_chern_reduce (I := I) (M := M)
    (fun m hm M₀ _ _ _ _ _ _ _ _ _ _ o₀ k l hkl ↦ by
      have : NeZero m := ⟨by omega⟩
      exact TauCeti.HodgeSobolev.hodge_theorem_model o₀ hkl)
    (fun r hr M₀ _ _ _ _ _ _ _ _ _ _ _o₀ hdim₀ ↦
      TauCeti.chernGaussBonnet_euclidean hr _o₀ hdim₀)
    oM
  have hcgb := hred.2 (2 * k) (by omega)
  have hpt : eulerDensity (ξ := TangentSpace I) (CovariantDerivative.leviCivitaConnection I M)
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) oM
      oM.toVectorBundleOrientation hdim =
      TauCeti.chernGaussBonnetDensity I M (2 * k) (by omega) :=
    funext fun x ↦ eulerDensity_tangent_eq_chernGaussBonnetDensity hdim oM x
  rwa [hpt]

/-- **Topological Thorpe Inequality (`\eqref{Thorpe}`, original theorem of Thorpe 1969)** under
standard Lean axioms: on a closed oriented smooth Riemannian `4k`-manifold whose Levi-Civita
curvature power satisfies `⋆(R^k) = R^k` (equivalently `(R^k)⁺₋ = 0`, equivalently
`(R^k)⁻₊ = 0`), we have `|∫ p_k(TM)| ≤ binom(2k, k) * χ(M)`. -/
theorem thorpe_inequality {k : ℕ} (hdim : finrank ℝ E = 4 * k)
    (oM : Manifold.Orientation I M (Fin (4 * k)))
    (hpn : ∀ x, curvaturePowerPosNeg (ξ := TangentSpace I)
      (CovariantDerivative.leviCivitaConnection I M)
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) oM
      oM.toVectorBundleOrientation hdim x = 0) :
    |∫ x, pontryaginDensity (ξ := TangentSpace I) (CovariantDerivative.leviCivitaConnection I M)
        hdim k oM x ∂riemannianVolume I M| ≤
      (Nat.choose (2 * k) k : ℝ) * (deRhamEulerChar I M : ℝ) := by
  have hnp : ∀ x, curvaturePowerNegPos (ξ := TangentSpace I)
      (CovariantDerivative.leviCivitaConnection I M)
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) oM
      oM.toVectorBundleOrientation hdim x = 0 := fun x ↦
    (curvaturePower_posNeg_eq_zero_iff_negPos hdim oM x).mp (hpn x)
  have hineq := generalized_thorpe_integral_abs_le (ξ := (TangentSpace I : M → Type _))
    (CovariantDerivative.leviCivitaConnection I M)
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) oM
    oM.toVectorBundleOrientation hdim hnp hpn
  rwa [integral_eulerDensity_tangent_eq_deRhamEulerChar hdim oM] at hineq

/-- **Hitchin–Thorpe Inequality (`k = 1`, dimension `4`, `main.tex:76`)**:
on a closed oriented smooth Riemannian `4`-manifold whose curvature satisfies `R⁺₋ = 0`
(equivalently `⋆R = R`, the Einstein condition), `|p_1(M)| ≤ 2 * χ(M)`. -/
theorem hitchin_thorpe_inequality (hdim : finrank ℝ E = 4)
    (oM : Manifold.Orientation I M (Fin 4))
    (hpn : ∀ x, curvaturePowerPosNeg (k := 1) (ξ := TangentSpace I)
      (CovariantDerivative.leviCivitaConnection I M)
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) oM
      oM.toVectorBundleOrientation hdim x = 0) :
    |∫ x, firstPontryaginDensity I M hdim oM x ∂riemannianVolume I M| ≤
      2 * (deRhamEulerChar I M : ℝ) := by
  have hpt : (fun x ↦ firstPontryaginDensity I M hdim oM x) =
      fun x ↦ pontryaginDensity (ξ := TangentSpace I)
        (CovariantDerivative.leviCivitaConnection I M) hdim 1 oM x :=
    funext fun x ↦ (pontryaginDensity_tangent_one_eq_firstPontryaginDensity hdim oM x).symm
  have h := thorpe_inequality (k := 1) hdim oM hpn
  rw [show (Nat.choose (2 * 1) 1 : ℝ) = 2 by norm_num, ← hpt] at h
  exact h

end TopologicalThorpe

end GlobalIntegration

end Papers.arxiv_2106_13848
