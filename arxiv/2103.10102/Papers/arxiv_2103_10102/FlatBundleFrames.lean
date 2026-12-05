module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiji Marugame, "The Bonnet theorem for
   statistical manifolds", arXiv:2103.10102 (v1), https://arxiv.org/abs/2103.10102. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor

import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Analysis.ODE.Frobenius
import TauCeti.Geometry.Manifold.DifferentialForm.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-!
# Local Parallel Frames for Flat Bundle Connections and Manifold Poincaré Lemma

Frobenius existence of local parallel sections and frames for flat smooth vector-bundle
connections, constancy of parallel pairings on connected open sets, and the local Poincaré
lemma for closed smooth `1`-forms on boundaryless manifolds (`arXiv:2103.10102v1`, §§2.2, 3.2).

## Source correspondence

- `exists_connected_open_subset_of_mem`: shrink any open neighborhood of `x₀` on a boundaryless
  manifold to a connected open chart-ball neighborhood.
- `exists_local_parallel_section`: local `cov`-parallel section through any prescribed fiber vector
  for a flat smooth vector-bundle connection on a boundaryless Hausdorff manifold (§2.2, §3.2).
- `exists_local_parallel_frame`: local `cov`-parallel frame on a connected open neighborhood
  extending any fiber basis at `x₀` (§3.2).
- `pairing_const_of_parallel`: constancy of a conjugate-compatible bilinear pairing along parallel
  sections on a connected open set (§3.2).
- `exists_local_primitive_of_isClosed`: local smooth primitive for a closed smooth `1`-form (§2.2,
  §3.2).

## Formalization notes

None.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2103_10102

/-- Any open neighborhood `U₀` of `x₀` on a boundaryless manifold contains a connected open
chart-ball neighborhood `U` of `x₀`. -/
theorem exists_connected_open_subset_of_mem
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace HM M]
    (U₀ : Opens M) {x₀ : M} (hx₀ : x₀ ∈ U₀) :
    ∃ U : Opens M, x₀ ∈ U ∧ (U : Set M) ⊆ U₀ ∧ IsConnected (U : Set M) := by
  let φ := extChartAt I x₀
  let z₀ : EM := φ x₀
  have hS_open : IsOpen (φ.target ∩ φ.symm ⁻¹' U₀) :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) U₀.isOpen
  have hz₀ : z₀ ∈ φ.target ∩ φ.symm ⁻¹' U₀ := by
    refine ⟨mem_extChartAt_target x₀, ?_⟩
    change φ.symm (φ x₀) ∈ U₀
    rw [φ.left_inv (mem_extChartAt_source x₀)]
    exact hx₀
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hS_open z₀ hz₀
  let U_set : Set M := φ.source ∩ φ ⁻¹' Metric.ball z₀ r
  have hU_open : IsOpen U_set :=
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
      Metric.isOpen_ball
  let U : Opens M := ⟨U_set, hU_open⟩
  have hU_im : (U : Set M) = φ.symm '' Metric.ball z₀ r := by
    ext x
    constructor
    · intro hx
      refine ⟨φ x, hx.2, ?_⟩
      exact φ.left_inv hx.1
    · rintro ⟨z, hz, rfl⟩
      have hzt : z ∈ φ.target := (hr_ball hz).1
      exact ⟨φ.map_target hzt, by change φ (φ.symm z) ∈ Metric.ball z₀ r; rwa [φ.right_inv hzt]⟩
  have hconn : IsConnected (U : Set M) := by
    rw [hU_im]
    exact IsConnected.image
      ⟨⟨z₀, Metric.mem_ball_self hr_pos⟩, (convex_ball z₀ r).isPreconnected⟩ _
      ((continuousOn_extChartAt_symm x₀).mono fun z hz ↦ (hr_ball hz).1)
  refine ⟨U, ⟨mem_extChartAt_source x₀, Metric.mem_ball_self hr_pos⟩, fun x hx ↦ ?_, hconn⟩
  have hmem := hr_ball hx.2
  have hsymm : φ.symm (φ x) ∈ (U₀ : Set M) := hmem.2
  rwa [φ.left_inv hx.1] at hsymm

section FrobeniusHetero

private lemma exists_contDiffOn_hasFDerivAt_of_isFrobeniusIntegrableAt_hetero.{uE, uF}
    {EM : Type uE} {F : Type uF}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {n : ℕ∞} {f : EM × F → EM →L[ℝ] F} {s : Set (EM × F)} {x₀ : EM} {y₀ : F}
    (hf : ContDiffOn ℝ (n + 1) f s) (hs : s ∈ 𝓝 (x₀, y₀))
    (hint : ∀ᶠ p in 𝓝 (x₀, y₀), TauCeti.IsFrobeniusIntegrableAt f p) :
    ∃ (u : EM → F) (W : Set EM), IsOpen W ∧ x₀ ∈ W ∧ u x₀ = y₀ ∧
      ContDiffOn ℝ (n + 1) u W ∧ ∀ x ∈ W, HasFDerivAt u (f (x, u x)) x := by
  let E' := Fin (Module.finrank ℝ EM) → ℝ
  let F' := Fin (Module.finrank ℝ F) → ℝ
  let eE : E' ≃L[ℝ] EM := (Module.finBasis ℝ EM).equivFunL.symm
  let eF : F' ≃L[ℝ] F := (Module.finBasis ℝ F).equivFunL.symm
  let eProd (p : E' × F') : EM × F := (eE p.1, eF p.2)
  let eProdM : E' × F' →L[ℝ] EM × F :=
    ((eE : E' →L[ℝ] EM).comp (ContinuousLinearMap.fst ℝ E' F')).prod
      ((eF : F' →L[ℝ] F).comp (ContinuousLinearMap.snd ℝ E' F'))
  let f' : E' × F' → E' →L[ℝ] F' := fun p ↦
    (eF.symm : F →L[ℝ] F').comp ((f (eProd p)).comp (eE : E' →L[ℝ] EM))
  let s' : Set (E' × F') := eProd ⁻¹' s
  let x₀' : E' := eE.symm x₀
  let y₀' : F' := eF.symm y₀
  have heProd_cont : Continuous eProd :=
    (eE.continuous.comp continuous_fst).prodMk (eF.continuous.comp continuous_snd)
  have heProd_cd : ContDiff ℝ (n + 1) eProd :=
    ((eE : E' →L[ℝ] EM).contDiff.comp contDiff_fst).prodMk
      ((eF : F' →L[ℝ] F).contDiff.comp contDiff_snd)
  have heProd_fderiv (p' : E' × F') : HasFDerivAt eProd eProdM p' :=
    (eE.hasFDerivAt.comp p' (ContinuousLinearMap.fst ℝ E' F').hasFDerivAt).prodMk
      (eF.hasFDerivAt.comp p' (ContinuousLinearMap.snd ℝ E' F').hasFDerivAt)
  have hs' : s' ∈ 𝓝 (x₀', y₀') := by
    refine heProd_cont.continuousAt.preimage_mem_nhds ?_
    simpa [eProd, x₀', y₀'] using hs
  have hf_comp : ContDiffOn ℝ (n + 1) (fun p : E' × F' ↦ f (eProd p)) s' :=
    hf.comp heProd_cd.contDiffOn fun _ hp ↦ hp
  have hf' : ContDiffOn ℝ (n + 1) f' s' :=
    contDiffOn_const.clm_comp (hf_comp.clm_comp contDiffOn_const)
  have hf_diff_at : ∀ᶠ p in 𝓝 (x₀, y₀), DifferentiableAt ℝ f p := by
    filter_upwards [eventually_mem_nhds_iff.mpr hs] with p hp
    exact (hf.contDiffAt hp).differentiableAt (by simp)
  have hint' : ∀ᶠ p' in 𝓝 (x₀', y₀'), TauCeti.IsFrobeniusIntegrableAt f' p' := by
    have hp_eq : eProd (x₀', y₀') = (x₀, y₀) := by simp [eProd, x₀', y₀']
    filter_upwards [heProd_cont.continuousAt.eventually (hp_eq ▸ hint),
      heProd_cont.continuousAt.eventually (hp_eq ▸ hf_diff_at)] with p' hp_int hp_diff
    rw [TauCeti.isFrobeniusIntegrableAt_iff] at hp_int ⊢
    have hf_map : HasFDerivAt (fun q : E' × F' ↦ f (eProd q))
        ((fderiv ℝ f (eProd p')).comp eProdM) p' :=
      hp_diff.hasFDerivAt.comp p' (heProd_fderiv p')
    have hf'_diff : DifferentiableAt ℝ f' p' :=
      DifferentiableAt.clm_comp (differentiableAt_const (c := _))
        (hf_map.differentiableAt.clm_comp (differentiableAt_const (c := _)))
    have hf'_ev (w : E') (v : E' × F') :
        fderiv ℝ f' p' v w = eF.symm (fderiv ℝ f (eProd p') (eProdM v) (eE w)) := by
      have h1 : HasFDerivAt (fun q : E' × F' ↦ f' q w) ((fderiv ℝ f' p').flip w) p' := by
        simpa using hf'_diff.hasFDerivAt.clm_apply (hasFDerivAt_const w p')
      have h2 : HasFDerivAt (fun q : E' × F' ↦ f' q w)
          ((eF.symm : F →L[ℝ] F').comp
            (((fderiv ℝ f (eProd p')).comp eProdM).flip (eE w))) p' := by
        have hstep : HasFDerivAt (fun q : E' × F' ↦ f (eProd q) (eE w))
            (((fderiv ℝ f (eProd p')).comp eProdM).flip (eE w)) p' := by
          simpa using hf_map.clm_apply (hasFDerivAt_const (eE w) p')
        exact (eF.symm : F →L[ℝ] F').hasFDerivAt.comp p' hstep
      have hu := congrArg (fun L : E' × F' →L[ℝ] F' ↦ L v) (h1.unique h2)
      simpa using hu
    intro v w
    have hprod_apply (a : E') (b : F') : eProdM (a, b) = (eE a, eF b) := rfl
    have h1 : eF (f' p' v) = f (eProd p') (eE v) := eF.apply_symm_apply _
    have h2 : eF (f' p' w) = f (eProd p') (eE w) := eF.apply_symm_apply _
    rw [hf'_ev w (v, f' p' v), hf'_ev v (w, f' p' w), hprod_apply, hprod_apply, h1, h2]
    exact congrArg eF.symm (hp_int (eE v) (eE w))
  obtain ⟨uFam, U', hU'_open, hp₀U', huFam_cd, huFam_0, -, huFam_sol⟩ :=
    TauCeti.exists_contDiffOn_solution_family_of_isFrobeniusIntegrableAt hf' hs' hint'
  let W' : Set E' := {x' | (x', y₀') ∈ U'}
  have hW'_open : IsOpen W' :=
    hU'_open.preimage (continuous_id.prodMk continuous_const)
  let W : Set EM := eE.symm ⁻¹' W'
  let u : EM → F := fun x ↦ eF (uFam (eE.symm x, y₀'))
  refine ⟨u, W, hW'_open.preimage eE.symm.continuous, hp₀U', ?_, ?_, ?_⟩
  · dsimp only [u]
    rw [show eE.symm x₀ = x₀' from rfl, huFam_0]
    exact eF.apply_symm_apply y₀
  · have hslice : ContDiffOn ℝ (n + 1) (fun x' : E' ↦ uFam (x', y₀')) W' :=
      huFam_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hx ↦ hx
    exact (eF : F' →L[ℝ] F).contDiff.comp_contDiffOn
      (hslice.comp (eE.symm : EM →L[ℝ] E').contDiff.contDiffOn fun _ hx ↦ hx)
  · intro x hx
    have hsol := huFam_sol (eE.symm x, y₀') hx
    have hdu := (eF.hasFDerivAt.comp (eE.symm x) hsol).comp x eE.symm.hasFDerivAt
    have heq : ((eF : F' →L[ℝ] F).comp (f' (eE.symm x, uFam (eE.symm x, y₀')))).comp
        (eE.symm : EM →L[ℝ] E') = f (x, u x) := by
      ext z
      dsimp only [ContinuousLinearMap.comp_apply, f', u]
      simp [eProd]
    rwa [heq] at hdu

end FrobeniusHetero

section ParallelFrames

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

omit [FiniteDimensional ℝ EM] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] in
private lemma contMDiffOn_trivialization_snd {s : Π x : M, V x} {u : Set M}
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [MemTrivializationAtlas e]
    (hopen : IsOpen u) (hu : u ⊆ e.baseSet) (hs : CMDiff[u] ∞ (T% s)) :
    ContMDiffOn I 𝓘(ℝ, F) ∞ (fun y ↦ (e ⟨y, s y⟩).2) u :=
  (e.contMDiffOn_section_iff (IB := I) (n := ∞) (a := u) (s := s) hopen hu).mp hs

omit [FiniteDimensional ℝ EM] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
private lemma contMDiffOn_symm_comp {g : M → F} {u : Set M}
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [MemTrivializationAtlas e]
    (hu : u ⊆ e.baseSet) (hg : ContMDiffOn I 𝓘(ℝ, F) ∞ g u) :
    CMDiff[u] ∞ (T% (fun y ↦ e.symm y (g y))) := by
  let b := Module.finBasis ℝ F
  have hsum : ∀ y ∈ u, e.symm y (g y) = ∑ i, b.coord i (g y) • e.localFrame b i y := by
    intro y hy
    have hy_base : y ∈ e.baseSet := hu hy
    rw [← e.symmL_apply (R := ℝ) hy_base]
    calc
      e.symmL ℝ y (g y) = e.symmL ℝ y (∑ i, b.coord i (g y) • b i) := by
          simp [Basis.sum_repr, Basis.coord_apply]
      _ = ∑ i, b.coord i (g y) • e.localFrame b i y := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [map_smul, TauCeti.Manifold.symmL_basis_eq_localFrame b hy_base i]
  have hsm : CMDiff[u] ∞
      (T% (fun y : M ↦ ∑ i, b.coord i (g y) • e.localFrame b i y)) := by
    refine ContMDiffOn.sum_section fun i _ ↦ ?_
    have hcoord : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ b.coord i (g y)) u :=
      (LinearMap.toContinuousLinearMap (b.coord i)).contDiff.contMDiff.comp_contMDiffOn hg
    exact hcoord.smul_section ((e.contMDiffOn_localFrame_baseSet ∞ b i).mono hu)
  exact hsm.congr (fun y hy ↦ congrArg (TotalSpace.mk' F y) (hsum y hy))

omit [FiniteDimensional ℝ EM] [I.Boundaryless] [T2Space M] in
private lemma mfderiv_extChartAt_comp_symmL {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source)
    (v : EM) :
    mfderiv I 𝓘(ℝ, EM) (extChartAt I x₀) y
      ((trivializationAt EM (TangentSpace I) x₀).symmL ℝ y v) = v := by
  rw [← TauCeti.Manifold.inverse_mfderiv_extChartAt x₀ hy,
    ContinuousLinearMap.inverse_eq
      (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' hy)
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hy)]
  exact ContinuousLinearMap.ext_iff.mp
    (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := I) (x := x₀) hy) v

omit [FiniteDimensional ℝ EM] [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ F] in
private lemma frameCovariantDerivative_chart_comp
    (b : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [MemTrivializationAtlas e]
    {x₀ y : M} (hy_src : y ∈ (extChartAt I x₀).source) (hy_base : y ∈ e.baseSet)
    {U : EM → F} {A : EM →L[ℝ] F} (hU : HasFDerivAt U A (extChartAt I x₀ y)) (v : EM) :
    TauCeti.Manifold.frameCovariantDerivative I b e
      (fun z ↦ e.symm z (U (extChartAt I x₀ z))) y
      ((trivializationAt EM (TangentSpace I) x₀).symmL ℝ y v) =
      e.symmL ℝ y (A v) := by
  let φ := extChartAt I x₀
  have hφ_src' : y ∈ (chartAt HM x₀).source := by rwa [extChartAt_source] at hy_src
  have hφ_mdiff : MDiffAt φ y := (contMDiffAt_extChartAt' hφ_src').mdifferentiableAt one_ne_zero
  have hg : HasMFDerivAt I 𝓘(ℝ, F) (U ∘ φ) y (A.comp (mfderiv I 𝓘(ℝ, EM) φ y)) :=
    (hU.hasMFDerivAt).comp y hφ_mdiff.hasMFDerivAt
  have hcoeff (i : Fin (Module.finrank ℝ F)) :
      (fun z ↦ e.localFrameCoeff I b i z (e.symm z (U (φ z)))) =ᶠ[𝓝 y]
        fun z ↦ b.coord i (U (φ z)) := by
    filter_upwards [e.open_baseSet.mem_nhds hy_base] with z hz
    rw [e.localFrameCoeff_eq_coeff (I := I) (b := b)
      (s := fun w ↦ e.symm w (U (φ w))) hz, e.apply_mk_symm hz]
    rfl
  rw [TauCeti.Manifold.frameCovariantDerivative_eq_symmL_comp b hg hcoeff hy_base]
  change e.symmL ℝ y (A (mfderiv I 𝓘(ℝ, EM) φ y
    ((trivializationAt EM (TangentSpace I) x₀).symmL ℝ y v))) = e.symmL ℝ y (A v)
  rw [mfderiv_extChartAt_comp_symmL hy_src v]

/-- Local **parallel section** through a prescribed fiber vector `w₀ : V x₀` for any smooth
flat vector-bundle connection `cov` on a boundaryless Hausdorff manifold. -/
theorem exists_local_parallel_section
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (hflat : ∀ x : M, cov.curvatureTensor x = 0) (x₀ : M) (w₀ : V x₀) :
    ∃ (U : Opens M), x₀ ∈ U ∧ ∃ σ : Π x : M, V x,
      CMDiff[(U : Set M)] ∞ (T% σ) ∧ σ x₀ = w₀ ∧ ∀ x ∈ U, cov σ x = 0 := by
  let e := trivializationAt F V x₀
  let b := Module.finBasis ℝ F
  let eT := trivializationAt EM (TangentSpace I) x₀
  let bT := Module.finBasis ℝ EM
  let φ := extChartAt I x₀
  let z₀ : EM := φ x₀
  have hx₀_src : x₀ ∈ φ.source := mem_extChartAt_source x₀
  have hx₀_base : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let U₀ : Set M := φ.source ∩ e.baseSet
  have hU₀_open : IsOpen U₀ := (isOpen_extChartAt_source x₀).inter e.open_baseSet
  let S_z : Set EM := φ.target ∩ φ.symm ⁻¹' e.baseSet
  have hS_z_open : IsOpen S_z :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target x₀) e.open_baseSet
  have hz₀_mem : z₀ ∈ S_z := by
    refine ⟨mem_extChartAt_target x₀, ?_⟩
    change φ.symm (φ x₀) ∈ e.baseSet
    rwa [φ.left_inv hx₀_src]
  have hcov_on : ContMDiffCovariantDerivativeOn F ∞ cov.toFun U₀ :=
    cov.contMDiffCovariantDerivativeOn_of_isOpen hU₀_open
  have hU₀_eT : U₀ ⊆ eT.baseSet := by
    intro y hy
    have hy1 : y ∈ φ.source := hy.1
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  let γ (i : Fin (Module.finrank ℝ F)) (j : Fin (Module.finrank ℝ EM)) : EM → F :=
    fun z ↦ (e ⟨φ.symm z, cov (e.localFrame b i) (φ.symm z) (eT.localFrame bT j (φ.symm z))⟩).2
  have hγ_smooth (i : Fin (Module.finrank ℝ F)) (j : Fin (Module.finrank ℝ EM)) :
      ContDiffOn ℝ ∞ (γ i j) S_z := by
    have hi : CMDiff[U₀] ∞ (T% (e.localFrame b i)) :=
      (e.contMDiffOn_localFrame_baseSet ∞ b i).mono inter_subset_right
    have hj : CMDiff[U₀] ∞ (T% (eT.localFrame bT j)) :=
      (eT.contMDiffOn_localFrame_baseSet ∞ bT j).mono hU₀_eT
    have hcov_i := hcov_on.contMDiff hi
    have hsec : CMDiff[U₀] ∞ (T% (fun y ↦ cov (e.localFrame b i) y (eT.localFrame bT j y))) :=
      ContMDiffOn.clm_bundle_apply hcov_i hj
    have htriv : ContMDiffOn I 𝓘(ℝ, F) ∞
        (fun y ↦ (e ⟨y, cov (e.localFrame b i) y (eT.localFrame bT j y)⟩).2) U₀ :=
      contMDiffOn_trivialization_snd e hU₀_open inter_subset_right hsec
    have hmaps : MapsTo φ.symm S_z U₀ := fun z hz ↦ ⟨φ.map_target hz.1, hz.2⟩
    exact contMDiffOn_iff_contDiffOn.mp
      (htriv.comp ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left) hmaps)
  let mkCoeff (i : Fin (Module.finrank ℝ F)) (j : Fin (Module.finrank ℝ EM)) (y₀ : F) :
      EM →L[ℝ] F →L[ℝ] F :=
    (LinearMap.toContinuousLinearMap (bT.coord j)).smulRight
      ((LinearMap.toContinuousLinearMap (b.coord i)).smulRight y₀)
  let L (z : EM) : EM →L[ℝ] F →L[ℝ] F :=
    ∑ j, ∑ i, mkCoeff i j (- γ i j z)
  have hL_apply (z : EM) (v : EM) (y₀ : F) :
      L z v y₀ = ∑ j, ∑ i, (bT.coord j v) • (b.coord i y₀) • (- γ i j z) := by
    simp only [L, FunLike.coe_sum, Finset.sum_apply, mkCoeff, ContinuousLinearMap.smulRight_apply]
    rfl
  have hmk_cd (i : Fin (Module.finrank ℝ F)) (j : Fin (Module.finrank ℝ EM)) :
      ContDiff ℝ ∞ (mkCoeff i j) := by
    refine IsBoundedLinearMap.contDiff ⟨⟨fun x y ↦ ?_, fun c x ↦ ?_⟩,
      ‖LinearMap.toContinuousLinearMap (bT.coord j)‖ *
        ‖LinearMap.toContinuousLinearMap (b.coord i)‖ + 1,
      add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_lt_one,
      fun w ↦ ?_⟩
    · ext v y₀; simp [mkCoeff, smul_add]
    · ext v y₀; simp [mkCoeff, smul_smul]; congr 1; ring
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y₀ ↦ ?_
      simp only [mkCoeff, ContinuousLinearMap.smulRight_apply, smul_apply]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |bT.coord j v| * (|b.coord i y₀| * ‖w‖)
        _ ≤ (‖LinearMap.toContinuousLinearMap (bT.coord j)‖ * ‖v‖) *
            ((‖LinearMap.toContinuousLinearMap (b.coord i)‖ * ‖y₀‖) * ‖w‖) :=
          mul_le_mul ((LinearMap.toContinuousLinearMap (bT.coord j)).le_opNorm v)
            (mul_le_mul_of_nonneg_right
              ((LinearMap.toContinuousLinearMap (b.coord i)).le_opNorm y₀) (norm_nonneg _))
            (by positivity) (by positivity)
        _ ≤ (((‖LinearMap.toContinuousLinearMap (bT.coord j)‖ *
              ‖LinearMap.toContinuousLinearMap (b.coord i)‖ + 1) * ‖w‖) * ‖v‖) * ‖y₀‖ := by
          have hnn : 0 ≤ ‖w‖ * ‖v‖ * ‖y₀‖ := by positivity
          have hbT := norm_nonneg (LinearMap.toContinuousLinearMap (bT.coord j))
          have hb := norm_nonneg (LinearMap.toContinuousLinearMap (b.coord i))
          nlinarith [mul_nonneg (mul_nonneg hbT hb) hnn]
  have hL_smooth : ContDiffOn ℝ ∞ L S_z := by
    refine ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun i _ ↦ ?_
    exact (hmk_cd i j).comp_contDiffOn (hγ_smooth i j).neg
  have hL_eq {z : EM} (hz : z ∈ S_z) (v : EM) (y₀ : F) :
      L z v y₀ = - e.continuousLinearMapAt ℝ (φ.symm z)
        (TauCeti.Manifold.christoffelForm (e := e) b
          (cov.isCovariantDerivativeOnUniv.mono (subset_univ _))
          (φ.symm z) (e.symmL ℝ (φ.symm z) y₀) (eT.symmL ℝ (φ.symm z) v)) := by
    let y := φ.symm z
    have hy_src : y ∈ φ.source := φ.map_target hz.1
    have hy_base : y ∈ e.baseSet := hz.2
    have hy_eT : y ∈ eT.baseSet := hU₀_eT ⟨hy_src, hy_base⟩
    have hv : eT.symmL ℝ y v = ∑ j, bT.coord j v • eT.localFrame bT j y := by
      calc
        eT.symmL ℝ y v = eT.symmL ℝ y (∑ j, bT.coord j v • bT j) := by
            simp [Basis.sum_repr, Basis.coord_apply]
        _ = ∑ j, bT.coord j v • eT.localFrame bT j y := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [map_smul, TauCeti.Manifold.symmL_basis_eq_localFrame bT hy_eT j]
    have hy₀ : e.symmL ℝ y y₀ = ∑ i, b.coord i y₀ • e.localFrame b i y := by
      calc
        e.symmL ℝ y y₀ = e.symmL ℝ y (∑ i, b.coord i y₀ • b i) := by
            simp [Basis.sum_repr, Basis.coord_apply]
        _ = ∑ i, b.coord i y₀ • e.localFrame b i y := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [map_smul, TauCeti.Manifold.symmL_basis_eq_localFrame b hy_base i]
    have hchris (i : Fin (Module.finrank ℝ F)) :
        TauCeti.Manifold.christoffelForm (e := e) b
          (cov.isCovariantDerivativeOnUniv.mono (subset_univ _))
          y (e.localFrame b i y) = cov (e.localFrame b i) y := by
      rw [TauCeti.Manifold.christoffelForm_apply b _ hy_base]
      simp [TauCeti.Manifold.localFrameCoeff_localFrame (b := b) hy_base]
    rw [hL_apply, hv, hy₀]
    change _ = -e.continuousLinearMapAt ℝ y
      (TauCeti.Manifold.christoffelForm (e := e) b
        (cov.isCovariantDerivativeOnUniv.mono (subset_univ _))
        y (∑ i, (b.coord i) y₀ • e.localFrame b i y)
        (∑ j, (bT.coord j) v • eT.localFrame bT j y))
    simp_rw [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, hchris]
    simp_rw [map_sum, map_smul]
    simp only [smul_neg, Finset.sum_neg_distrib, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [γ, y, e.continuousLinearMapAt_apply_of_mem ℝ hy_base]
  have hflip_bld : IsBoundedLinearMap ℝ (fun A : EM →L[ℝ] F →L[ℝ] F ↦ A.flip) :=
    ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, 1, zero_lt_one, fun A ↦ by
      rw [one_mul]; exact ((ContinuousLinearMap.flipₗᵢ ℝ EM F F).norm_map A).le⟩
  let flipCLM : (EM →L[ℝ] F →L[ℝ] F) →L[ℝ] (F →L[ℝ] EM →L[ℝ] F) :=
    hflip_bld.toContinuousLinearMap
  let fODE : EM × F → EM →L[ℝ] F := fun p ↦ (L p.1).flip p.2
  have hfODE_smooth : ContDiffOn ℝ ∞ fODE (S_z ×ˢ univ) := by
    have hflip : ContDiffOn ℝ ∞ (fun p : EM × F ↦ (L p.1).flip) (S_z ×ˢ univ) :=
      hflip_bld.contDiff.comp_contDiffOn
        (hL_smooth.comp (contDiffOn_fst (s := S_z ×ˢ univ)) fun _ hp ↦ hp.1)
    exact (hflip.clm_apply contDiffOn_snd).congr fun _ _ ↦ rfl
  have hfODE_int : ∀ᶠ p in 𝓝 (z₀, e.continuousLinearMapAt ℝ x₀ w₀),
      TauCeti.IsFrobeniusIntegrableAt fODE p := by
    have hmem : (S_z ×ˢ univ : Set (EM × F)) ∈ 𝓝 (z₀, e.continuousLinearMapAt ℝ x₀ w₀) :=
      (hS_z_open.prod isOpen_univ).mem_nhds ⟨hz₀_mem, Set.mem_univ _⟩
    filter_upwards [hmem] with p hp
    rcases p with ⟨z, y₀⟩
    have hz : z ∈ S_z := hp.1
    let y := φ.symm z
    have hy_src : y ∈ φ.source := φ.map_target hz.1
    have hy_base : y ∈ e.baseSet := hz.2
    have hy_U₀ : y ∈ U₀ := ⟨hy_src, hy_base⟩
    have hy_eT : y ∈ eT.baseSet := hU₀_eT hy_U₀
    have hL_at : ContDiffAt ℝ ∞ L z := hL_smooth.contDiffAt (hS_z_open.mem_nhds hz)
    have hL_diff : DifferentiableAt ℝ L z := hL_at.differentiableAt (by simp)
    rw [TauCeti.isFrobeniusIntegrableAt_iff]
    intro v w
    let U_aff : EM → F := fun z' ↦ y₀ + L z (z' - z) y₀
    have hU_aff_diff (z' : EM) : HasFDerivAt U_aff ((L z).flip y₀) z' := by
      have hsub : HasFDerivAt (fun w' : EM ↦ w' - z) (ContinuousLinearMap.id ℝ EM) z' :=
        (hasFDerivAt_id z').sub_const z
      have hlin : HasFDerivAt (fun w' : EM ↦ ((L z).flip y₀) (w' - z)) ((L z).flip y₀) z' := by
        simpa [Function.comp_def] using ((L z).flip y₀).hasFDerivAt.comp z' hsub
      exact hlin.const_add y₀
    let τ : Π q : M, V q := fun q ↦ e.symm q (U_aff (φ q))
    have hτ_smooth : CMDiff[U₀] ∞ (T% τ) := by
      have hφ_cd := contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞)
      rw [← extChartAt_source I x₀] at hφ_cd
      refine contMDiffOn_symm_comp e inter_subset_right ?_
      exact (contDiff_const.add (((L z).flip y₀).contDiff.comp (contDiff_id.sub contDiff_const))
        ).contMDiff.comp_contMDiffOn (hφ_cd.mono inter_subset_left)
    let X (u : EM) : Π q : M, TangentSpace I q := fun q ↦ eT.symm q u
    have hX_smooth (u : EM) : CMDiff[U₀] ∞ (T% (X u)) := by
      have heq : ∀ q ∈ U₀, X u q = ∑ j, bT.coord j u • eT.localFrame bT j q := by
        intro q hq
        dsimp only [X]
        rw [← eT.symmL_apply (R := ℝ) (hU₀_eT hq)]
        calc
          eT.symmL ℝ q u = eT.symmL ℝ q (∑ j, bT.coord j u • bT j) := by
              simp [Basis.sum_repr, Basis.coord_apply]
          _ = ∑ j, bT.coord j u • eT.localFrame bT j q := by
              rw [map_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by
                rw [map_smul, TauCeti.Manifold.symmL_basis_eq_localFrame bT (hU₀_eT hq) j]
      have hsum : CMDiff[U₀] ∞
          (T% (fun q : M ↦ ∑ j, bT.coord j u • eT.localFrame bT j q)) :=
        ContMDiffOn.sum_section fun j _ ↦
          contMDiffOn_const.smul_section ((eT.contMDiffOn_localFrame_baseSet ∞ bT j).mono hU₀_eT)
      exact hsum.congr fun q hq ↦ congrArg (TotalSpace.mk' EM q) (heq q hq)
    let σ (u : EM) : Π q : M, V q := fun q ↦ cov τ q (X u q)
    have hσ_smooth (u : EM) : CMDiff[U₀] ∞ (T% (σ u)) :=
      ContMDiffOn.clm_bundle_apply (hcov_on.contMDiff hτ_smooth) (hX_smooth u)
    have hcov_formula (u : EM) {z' : EM} (hz' : z' ∈ S_z) :
        e.continuousLinearMapAt ℝ (φ.symm z') (σ u (φ.symm z')) =
          L z u y₀ - L z' u (U_aff z') := by
      let q := φ.symm z'
      have hq_src : q ∈ φ.source := φ.map_target hz'.1
      have hq_base : q ∈ e.baseSet := hz'.2
      have hq_eT : q ∈ eT.baseSet := hU₀_eT ⟨hq_src, hq_base⟩
      have hτ_mdiff : MDiffAt (T% τ) q :=
        ((hτ_smooth q ⟨hq_src, hq_base⟩).contMDiffAt (hU₀_open.mem_nhds ⟨hq_src, hq_base⟩)
          ).mdifferentiableAt (by simp)
      have hσ_val : σ u q =
          e.symmL ℝ q (L z u y₀) +
            TauCeti.Manifold.christoffelForm (e := e) b
              (cov.isCovariantDerivativeOnUniv.mono (subset_univ _)) q (τ q) (X u q) := by
        dsimp only [σ]
        rw [TauCeti.Manifold.covariantDerivative_eq_add_christoffelForm (e := e) b
          (cov.isCovariantDerivativeOnUniv.mono (subset_univ _)) hq_base
          hτ_mdiff, add_apply]
        congr 1
        have hX_symm : X u q = eT.symmL ℝ q u := (eT.symmL_apply (R := ℝ) hq_eT u).symm
        rw [hX_symm]
        have hU_at : HasFDerivAt U_aff ((L z).flip y₀) (φ q) := hU_aff_diff (φ q)
        exact frameCovariantDerivative_chart_comp b e hq_src hq_base hU_at u
      rw [hσ_val, map_add, e.continuousLinearMapAt_symmL hq_base]
      have hτq : τ q = e.symmL ℝ q (U_aff z') := by
        dsimp only [τ]
        rw [φ.right_inv hz'.1, ← e.symmL_apply (R := ℝ) hq_base]
      have hXq : X u q = eT.symmL ℝ q u := (eT.symmL_apply (R := ℝ) hq_eT u).symm
      rw [hτq, hXq]
      have hL_neg := hL_eq hz' u (U_aff z')
      have hchris_pos :
          e.continuousLinearMapAt ℝ q
            (TauCeti.Manifold.christoffelForm (e := e) b
              (cov.isCovariantDerivativeOnUniv.mono (subset_univ _))
              q (e.symmL ℝ q (U_aff z')) (eT.symmL ℝ q u)) = - L z' u (U_aff z') := by
        have h' := congrArg (- ·) hL_neg
        rw [neg_neg] at h'
        exact h'.symm
      rw [hchris_pos, sub_eq_add_neg]
    have hσ_zero (u : EM) : σ u y = 0 := by
      have heval : e.continuousLinearMapAt ℝ y (σ u y) = 0 := by
        have h := hcov_formula u hz
        dsimp only [U_aff] at h
        rw [sub_self, map_zero, zero_apply, add_zero, sub_self] at h
        exact h
      have h0 := congrArg (e.symmL ℝ y) heval
      rwa [e.symmL_continuousLinearMapAt hy_base, map_zero] at h0
    have hderiv_σ (u a : EM) :
        e.continuousLinearMapAt ℝ y (cov (σ u) y (X a y)) =
          - (fderiv ℝ L z a u y₀ + L z u (L z a y₀)) := by
      let G : EM → F := fun z' ↦ (e ⟨φ.symm z', σ u (φ.symm z')⟩).2
      have hG_eq : G =ᶠ[𝓝 z] fun z' ↦
          L z u y₀ - (ContinuousLinearMap.apply ℝ F u) (flipCLM (L z') (U_aff z')) := by
        filter_upwards [hS_z_open.mem_nhds hz] with z' hz'
        dsimp only [G]
        rw [← e.continuousLinearMapAt_apply_of_mem ℝ hz'.2]
        exact hcov_formula u hz'
      have h1 : HasFDerivAt (fun z' ↦ flipCLM (L z'))
          (flipCLM.comp (fderiv ℝ L z)) z :=
        flipCLM.hasFDerivAt.comp z hL_diff.hasFDerivAt
      have hG_prod := h1.clm_apply (hU_aff_diff z)
      have hG_comp := (ContinuousLinearMap.apply ℝ F u).hasFDerivAt.comp z hG_prod
      have hG_sub := (hasFDerivAt_const (L z u y₀) z).sub hG_comp
      have hG_at := hG_sub.congr_of_eventuallyEq hG_eq
      have hσ_eq : ∀ᶠ q in 𝓝 y, σ u q = e.symm q (G (φ q)) := by
        filter_upwards [hU₀_open.mem_nhds hy_U₀] with q hq
        have hq_mem : q ∈ e.baseSet := hq.2
        have hφq : φ.symm (φ q) = q := φ.left_inv hq.1
        dsimp only [G]
        rw [hφq, ← e.continuousLinearMapAt_apply_of_mem ℝ hq_mem,
          ← e.symmL_apply (R := ℝ) hq_mem, e.symmL_continuousLinearMapAt hq_mem]
      have hσ_mdiff : MDiffAt (T% (σ u)) y :=
        ((hσ_smooth u y hy_U₀).contMDiffAt (hU₀_open.mem_nhds hy_U₀)
          ).mdifferentiableAt (by simp)
      have hG_mdiff : MDiffAt (T% (fun q ↦ e.symm q (G (φ q)))) y :=
        hσ_mdiff.congr_of_eventuallyEq (hσ_eq.mono fun q hq ↦ congrArg (TotalSpace.mk' F q) hq.symm)
      rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσ_mdiff hG_mdiff
        Filter.univ_mem hσ_eq]
      rw [TauCeti.Manifold.covariantDerivative_eq_add_christoffelForm (e := e) b
        (cov.isCovariantDerivativeOnUniv.mono (subset_univ _)) hy_base
        hG_mdiff, add_apply]
      have hG_zero : e.symm y (G (φ y)) = 0 := by
        have hq : σ u y = e.symm y (G (φ y)) := hσ_eq.self_of_nhds
        rw [← hq, hσ_zero u]
      rw [hG_zero, map_zero, zero_apply, add_zero]
      have hXa : X a y = eT.symmL ℝ y a := (eT.symmL_apply (R := ℝ) hy_eT a).symm
      have hφy : extChartAt I x₀ y = z := by
        dsimp only [y]
        exact φ.right_inv hz.1
      rw [hXa, frameCovariantDerivative_chart_comp b e hy_src hy_base
        (hφy.symm ▸ hG_at) a, e.continuousLinearMapAt_symmL hy_base]
      have hflip_app (A : EM →L[ℝ] F →L[ℝ] F) : flipCLM A = A.flip := rfl
      simp only [hφy, zero_sub, neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, add_apply, hflip_app, ContinuousLinearMap.flip_apply,
        U_aff, sub_self, map_zero, zero_apply, add_zero]
      change -(((L z) u) (((L z) a) y₀) + (((fderiv ℝ L z) a) u) y₀) = _
      rw [add_comm]
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    have hcurv : cov.curvatureTensor y (X v y) (X w y) (τ y) = 0 := by
      rw [hflat y]
      rfl
    rw [cov.curvatureTensor_apply_of_contMDiffOn y hU₀_open hy_U₀
      (hX_smooth v) (hX_smooth w) hτ_smooth,
      cov.curvatureOperator_apply] at hcurv
    have hbr : mlieBracket I (X v) (X w) y = 0 :=
      TauCeti.Manifold.mlieBracket_symm_trivializationAt x₀ hy_src v w
    rw [hbr, map_zero, sub_zero] at hcurv
    have hcurv_eq : e.continuousLinearMapAt ℝ y (cov (σ w) y (X v y)) =
        e.continuousLinearMapAt ℝ y (cov (σ v) y (X w y)) :=
      congrArg (e.continuousLinearMapAt ℝ y) (sub_eq_zero.mp hcurv)
    rw [hderiv_σ w v, hderiv_σ v w] at hcurv_eq
    have h1 := (flipCLM.hasFDerivAt.comp z hL_diff.hasFDerivAt).comp (z, y₀)
      (ContinuousLinearMap.fst ℝ EM F).hasFDerivAt
    have hfODE_at : HasFDerivAt fODE
        ((flipCLM (L z)).comp (ContinuousLinearMap.snd ℝ EM F) +
          ((flipCLM.comp (fderiv ℝ L z)).comp (ContinuousLinearMap.fst ℝ EM F)).flip y₀)
        (z, y₀) :=
      h1.clm_apply (ContinuousLinearMap.snd ℝ EM F).hasFDerivAt
    rw [hfODE_at.fderiv]
    dsimp only [flipCLM]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    change L z w (fODE (z, y₀) v) + fderiv ℝ L z v w y₀ =
      L z v (fODE (z, y₀) w) + fderiv ℝ L z w v y₀
    have hlhs : L z w (fODE (z, y₀) v) + fderiv ℝ L z v w y₀ =
        fderiv ℝ L z v w y₀ + L z w (L z v y₀) := add_comm _ _
    have hrhs : L z v (fODE (z, y₀) w) + fderiv ℝ L z w v y₀ =
        fderiv ℝ L z w v y₀ + L z v (L z w y₀) := add_comm _ _
    rw [hlhs, hrhs]
    exact neg_inj.mp hcurv_eq
  have hfODE_hs : (S_z ×ˢ univ : Set (EM × F)) ∈
      𝓝 (z₀, e.continuousLinearMapAt ℝ x₀ w₀) :=
    (hS_z_open.prod isOpen_univ).mem_nhds ⟨hz₀_mem, Set.mem_univ _⟩
  have hfODE_smooth' :
      ContDiffOn ℝ (((⊤ : ℕ∞) : ℕ∞ω) + 1) fODE (S_z ×ˢ univ) := by
    simpa using hfODE_smooth
  obtain ⟨u, W_fam, hW_fam_open, hz₀_W_fam, hu₀, hu_cd, hu_sol⟩ :=
    exists_contDiffOn_hasFDerivAt_of_isFrobeniusIntegrableAt_hetero (n := (⊤ : ℕ∞))
      hfODE_smooth' hfODE_hs hfODE_int
  let W_z : Set EM := S_z ∩ W_fam
  have hW_open : IsOpen W_z := hS_z_open.inter hW_fam_open
  have hz₀_W : z₀ ∈ W_z := ⟨hz₀_mem, hz₀_W_fam⟩
  let U_M : Set M := φ.source ∩ φ ⁻¹' W_z
  have hU_M_open : IsOpen U_M :=
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀) hW_open
  have hx₀_U : x₀ ∈ U_M := ⟨hx₀_src, hz₀_W⟩
  let U : Opens M := ⟨U_M, hU_M_open⟩
  let σ : Π x : M, V x := fun x ↦ e.symm x (u (φ x))
  refine ⟨U, hx₀_U, σ, ?_, ?_, ?_⟩
  · refine contMDiffOn_symm_comp e (fun x hx ↦ ?_) ?_
    · have h := hx.2.1.2
      change φ.symm (φ x) ∈ e.baseSet at h
      rwa [φ.left_inv hx.1] at h
    · have hu_on : ContDiffOn ℝ ∞ u W_z := (hu_cd.of_le (by simp)).mono inter_subset_right
      have hφ_cd := contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞)
      rw [← extChartAt_source I x₀] at hφ_cd
      exact hu_on.contMDiffOn.comp (hφ_cd.mono inter_subset_left) (fun _ hx ↦ hx.2)
  · dsimp only [σ]
    rw [hu₀, ← e.symmL_apply (R := ℝ) hx₀_base, e.symmL_continuousLinearMapAt hx₀_base w₀]
  · intro y hy
    have hy_src : y ∈ φ.source := hy.1
    have hy_Wz : φ y ∈ W_z := hy.2
    have hy_Sz : φ y ∈ S_z := hy_Wz.1
    have hy_base : y ∈ e.baseSet := by
      have h := hy_Sz.2
      change φ.symm (φ y) ∈ e.baseSet at h
      rwa [φ.left_inv hy_src] at h
    have hy_eT : y ∈ eT.baseSet := hU₀_eT ⟨hy_src, hy_base⟩
    have hu_at : HasFDerivAt u (fODE (φ y, u (φ y))) (φ y) := hu_sol (φ y) hy_Wz.2
    have hσ_mdiff : MDiffAt (T% σ) y := by
      have hU_sub : U_M ⊆ U₀ := fun q hq ↦ ⟨hq.1, by
        have h := hq.2.1.2
        change φ.symm (φ q) ∈ e.baseSet at h
        rwa [φ.left_inv hq.1] at h⟩
      have hφ_cd := contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞)
      rw [← extChartAt_source I x₀] at hφ_cd
      have hu_on : ContDiffOn ℝ ∞ u W_z := (hu_cd.of_le (by simp)).mono inter_subset_right
      have hsm := contMDiffOn_symm_comp e (fun q hq ↦ (hU_sub hq).2)
        (hu_on.contMDiffOn.comp (hφ_cd.mono inter_subset_left) (fun _ hq ↦ hq.2))
      exact ((hsm y hy).contMDiffAt (hU_M_open.mem_nhds hy)).mdifferentiableAt (by simp)
    ext w
    let v : EM := eT.continuousLinearMapAt ℝ y w
    have hw : w = eT.symmL ℝ y v := (eT.symmL_continuousLinearMapAt hy_eT w).symm
    rw [hw, TauCeti.Manifold.covariantDerivative_eq_add_christoffelForm (e := e) b
      (cov.isCovariantDerivativeOnUniv.mono (subset_univ _)) hy_base
      hσ_mdiff, add_apply, frameCovariantDerivative_chart_comp b e hy_src hy_base hu_at v]
    have hσy : σ y = e.symmL ℝ y (u (φ y)) := by
      dsimp only [σ]
      rw [← e.symmL_apply (R := ℝ) hy_base]
    rw [hσy]
    have hchris := hL_eq hy_Sz v (u (φ y))
    rw [φ.left_inv hy_src] at hchris
    have hchris_eq : TauCeti.Manifold.christoffelForm (e := e) b
        (cov.isCovariantDerivativeOnUniv.mono (subset_univ _))
        y (e.symmL ℝ y (u (φ y))) (eT.symmL ℝ y v) =
        - e.symmL ℝ y (L (φ y) v (u (φ y))) := by
      have h' := congrArg (fun a ↦ e.symmL ℝ y (-a)) hchris
      rw [neg_neg, e.symmL_continuousLinearMapAt hy_base, map_neg] at h'
      exact h'.symm
    rw [hchris_eq]
    have hode : fODE (φ y, u (φ y)) v = L (φ y) v (u (φ y)) := rfl
    rw [hode, add_neg_cancel]
    rfl

/-- Local **parallel frame** extending any fiber basis `v₀ : Module.Basis ι ℝ (V x₀)` on a
connected open neighborhood `U` of `x₀` for a smooth flat connection `cov`. -/
theorem exists_local_parallel_frame
    {ι : Type*} [Finite ι]
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (hflat : ∀ x : M, cov.curvatureTensor x = 0) (x₀ : M)
    (v₀ : Module.Basis ι ℝ (V x₀)) :
    ∃ (U : Opens M), x₀ ∈ U ∧ IsConnected (U : Set M) ∧ ∃ s : ι → Π x : M, V x,
      (∀ i, CMDiff[(U : Set M)] ∞ (T% (s i))) ∧ (∀ i, s i x₀ = v₀ i) ∧
      (∀ x ∈ U, LinearIndependent ℝ (fun i ↦ s i x)) ∧
      (∀ x ∈ U, Submodule.span ℝ (Set.range (fun i ↦ s i x)) = ⊤) ∧
      (∀ i x, x ∈ U → cov (s i) x = 0) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsec := fun i ↦ exists_local_parallel_section cov hflat x₀ (v₀ i)
  choose Ui hUi_mem s hsi_smooth hsi_x0 hsi_par using hsec
  let e := trivializationAt F V x₀
  have hx₀_base : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let U₁_set : Set M := (⋂ i : ι, (Ui i : Set M)) ∩ e.baseSet
  have hU₁_open : IsOpen U₁_set :=
    (isOpen_iInter_of_finite fun i ↦ (Ui i).isOpen).inter e.open_baseSet
  have hx₀_U₁ : x₀ ∈ U₁_set := ⟨mem_iInter.mpr hUi_mem, hx₀_base⟩
  let B₀ : Module.Basis ι ℝ F := v₀.map (e.linearEquivAt ℝ x₀ hx₀_base)
  let term (i : ι) (x : M) : F →L[ℝ] F :=
    (LinearMap.toContinuousLinearMap (B₀.coord i)).smulRight (e ⟨x, s i x⟩).2
  let T (x : M) : F →L[ℝ] F := ∑ i : ι, term i x
  have hT_apply (x : M) (y : F) :
      T x y = ∑ i : ι, B₀.coord i y • (e ⟨x, s i x⟩).2 := by
    simp only [T, term, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  have hT_x₀ : T x₀ = ContinuousLinearMap.id ℝ F := by
    ext y
    rw [hT_apply, ContinuousLinearMap.id_apply]
    have hcoord (i : ι) : (e ⟨x₀, s i x₀⟩).2 = B₀ i := by
      rw [hsi_x0 i]
      rfl
    simp_rw [hcoord, Basis.coord_apply]
    exact B₀.sum_repr y
  have hT_cont : ContinuousAt T x₀ := by
    refine ContinuousOn.continuousAt ?_ (hU₁_open.mem_nhds hx₀_U₁)
    have hterm (i : ι) : ContinuousOn (term i) U₁_set := by
      have hs_on : ContMDiffOn I 𝓘(ℝ, F) ∞ (fun x ↦ (e ⟨x, s i x⟩).2) U₁_set :=
        contMDiffOn_trivialization_snd e hU₁_open inter_subset_right
          ((hsi_smooth i).mono (inter_subset_left.trans (iInter_subset _ i)))
      have hL : Continuous fun w : F ↦
          (LinearMap.toContinuousLinearMap (B₀.coord i)).smulRight w :=
        (ContinuousLinearMap.smulRightL ℝ F F
          (LinearMap.toContinuousLinearMap (B₀.coord i))).continuous
      exact hL.comp_continuousOn hs_on.continuousOn
    change ContinuousOn (fun x ↦ ∑ i ∈ (Finset.univ : Finset ι), term i x) U₁_set
    refine Finset.induction_on (Finset.univ : Finset ι) ?_ fun i S hiS hS ↦ ?_
    · simpa using continuousOn_const
    · exact ((hterm i).add hS).congr fun x _ ↦ Finset.sum_insert hiS
  have hT_inv : (T x₀).IsInvertible := by
    rw [hT_x₀]
    exact ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩
  obtain ⟨U₂, hU₂_sub, hU₂_open, hx₀_U₂⟩ :=
    mem_nhds_iff.mp (hT_cont.eventually hT_inv.eventually_nhds)
  let U₀ : Opens M := ⟨U₁_set ∩ U₂, hU₁_open.inter hU₂_open⟩
  obtain ⟨U, hx₀_U, hU_sub, hU_conn⟩ :=
    exists_connected_open_subset_of_mem (I := I) U₀ ⟨hx₀_U₁, hx₀_U₂⟩
  refine ⟨U, hx₀_U, hU_conn, s, ?_, hsi_x0, ?_, ?_, ?_⟩
  · exact fun i ↦ (hsi_smooth i).mono fun x hx ↦ mem_iInter.mp (hU_sub hx).1.1 i
  · intro x hx
    have hmem := hU_sub hx
    have hx_base : x ∈ e.baseSet := hmem.1.2
    have hTx_inv : (T x).IsInvertible := hU₂_sub hmem.2
    let eqTx : F ≃L[ℝ] F := hTx_inv.choose
    have heqTx : (eqTx : F →L[ℝ] F) = T x := hTx_inv.choose_spec
    have hBi (i : ι) : (e ⟨x, s i x⟩).2 = eqTx (B₀ i) := by
      change (e ⟨x, s i x⟩).2 = (eqTx : F →L[ℝ] F) (B₀ i)
      rw [heqTx, hT_apply]
      simp [Basis.coord_apply, Finsupp.single_apply]
    have hli_F : LinearIndependent ℝ (fun i ↦ (e ⟨x, s i x⟩).2) := by
      convert B₀.linearIndependent.map' (eqTx : F →ₗ[ℝ] F) eqTx.ker using 1
      exact funext hBi
    have heq_V (i : ι) : s i x = e.symmL ℝ x (e ⟨x, s i x⟩).2 := by
      rw [← e.continuousLinearMapAt_apply_of_mem ℝ hx_base, e.symmL_continuousLinearMapAt hx_base]
    have hker : LinearMap.ker (e.symmL ℝ x).toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.mpr fun a b hab ↦ by
        have h' := congrArg (e.continuousLinearMapAt ℝ x) hab
        simpa only [ContinuousLinearMap.coe_coe, e.continuousLinearMapAt_symmL hx_base] using h'
    convert hli_F.map' (e.symmL ℝ x).toLinearMap hker using 1
    exact funext heq_V
  · intro x hx
    have hmem := hU_sub hx
    have hx_base : x ∈ e.baseSet := hmem.1.2
    have hTx_inv : (T x).IsInvertible := hU₂_sub hmem.2
    let eqTx : F ≃L[ℝ] F := hTx_inv.choose
    have heqTx : (eqTx : F →L[ℝ] F) = T x := hTx_inv.choose_spec
    have hBi (i : ι) : (e ⟨x, s i x⟩).2 = eqTx (B₀ i) := by
      change (e ⟨x, s i x⟩).2 = (eqTx : F →L[ℝ] F) (B₀ i)
      rw [heqTx, hT_apply]
      simp [Basis.coord_apply, Finsupp.single_apply]
    have hspan_F : Submodule.span ℝ (Set.range (fun i ↦ (e ⟨x, s i x⟩).2)) = ⊤ := by
      rw [show (fun i ↦ (e ⟨x, s i x⟩).2) = (eqTx : F →ₗ[ℝ] F) ∘ B₀ from funext hBi,
        Set.range_comp, ← Submodule.map_span, B₀.span_eq, Submodule.map_top]
      exact LinearEquiv.range eqTx.toLinearEquiv
    have heq_V (i : ι) : s i x = e.symmL ℝ x (e ⟨x, s i x⟩).2 := by
      rw [← e.continuousLinearMapAt_apply_of_mem ℝ hx_base, e.symmL_continuousLinearMapAt hx_base]
    rw [show (fun i ↦ s i x) = (e.symmL ℝ x : F →ₗ[ℝ] V x) ∘ (fun i ↦ (e ⟨x, s i x⟩).2) from
      funext heq_V, Set.range_comp, ← Submodule.map_span, hspan_F, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr fun w ↦
      ⟨e.continuousLinearMapAt ℝ x w, e.symmL_continuousLinearMapAt hx_base w⟩
  · exact fun i x hx ↦ hsi_par i x (mem_iInter.mp (hU_sub hx).1.1 i)

omit [FiniteDimensional ℝ EM] [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ F]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] in
/-- A bilinear pairing `G` satisfying the conjugate Leibniz rule for `(cov, covDual)` is constant
along `cov`-parallel and `covDual`-parallel sections on any connected open set `U`. -/
theorem pairing_const_of_parallel
    (G : Π x : M, V x →L[ℝ] V x →L[ℝ] ℝ) (cov covDual : CovariantDerivative I F V)
    {U : Opens M} (hU : IsPreconnected (U : Set M)) {x₀ x : M} (hx₀ : x₀ ∈ U) (hx : x ∈ U)
    {s₁ s₂ : Π y : M, V y}
    (hG_diff : ∀ y ∈ U, MDiffAt (fun z ↦ G z (s₁ z) (s₂ z)) y)
    (hconj : ∀ y ∈ U, ∀ v : TangentSpace I y,
      mvfderiv I (fun z ↦ G z (s₁ z) (s₂ z)) y v =
        G y (cov s₁ y v) (s₂ y) + G y (s₁ y) (covDual s₂ y v))
    (hpar₁ : ∀ y ∈ U, cov s₁ y = 0) (hpar₂ : ∀ y ∈ U, covDual s₂ y = 0) :
    G x (s₁ x) (s₂ x) = G x₀ (s₁ x₀) (s₂ x₀) := by
  let f : U → ℝ := fun y ↦ G (y : M) (s₁ (y : M)) (s₂ (y : M))
  have hf_diff : MDifferentiable I 𝓘(ℝ, ℝ) f := fun y ↦
    (hG_diff y.1 y.2).comp y (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
  have hmv_zero : ∀ y : U, mvfderiv I f y = 0 := fun y ↦ by
    ext v
    have hcomp : mvfderiv I f y v =
        mvfderiv I (fun z ↦ G z (s₁ z) (s₂ z)) y.1 (mfderiv I I (Subtype.val : U → M) y v) :=
      mvfderiv_comp_apply y (hG_diff y.1 y.2)
        (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) v
    rw [hcomp, hconj y.1 y.2 _, hpar₁ y.1 y.2, hpar₂ y.1 y.2]
    simp only [zero_apply, map_zero, add_zero]
  have hmext : TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I f) = 0 := by
    funext y
    exact TauCeti.mextDeriv_ofFunction_apply_eq_zero_iff.mpr
      (TauCeti.mvfderiv_eq_zero_iff.mp (hmv_zero y))
  have hloc : IsLocallyConstant f :=
    (TauCeti.mextDeriv_ofFunction_eq_zero_iff hf_diff).mp hmext
  have : PreconnectedSpace U := Subtype.preconnectedSpace hU
  exact congrArg (fun g : U → ℝ ↦ g ⟨x, hx⟩) (hloc.eq_const ⟨x₀, hx₀⟩)

end ParallelFrames

section PoincareLemma

/-- Local Poincaré lemma on a boundaryless manifold: every closed `C^∞` `1`-form `eta` with values
in a Banach space `F` admits a local `C^∞` primitive `f` on an open neighborhood `U` of `x₀`. -/
theorem exists_local_primitive_of_isClosed
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (eta : TauCeti.SmoothForm I M F 1) (heta : eta.IsClosed) (x₀ : M) :
    ∃ (U : Opens M), x₀ ∈ U ∧ ∃ f : M → F, ContMDiffOn I 𝓘(ℝ, F) ∞ f U ∧
      ∀ x ∈ U, ∀ v : TangentSpace I x, mvfderiv I f x v = eta.1 x ![v] := by
  let φ := extChartAt I x₀
  let z₀ : EM := φ x₀
  have hopen_t : IsOpen φ.target := isOpen_extChartAt_target x₀
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen_t z₀ (mem_extChartAt_target x₀)
  let s : Set EM := Metric.ball z₀ r
  have hs_star : StarConvex ℝ z₀ s := (convex_ball z₀ r).starConvex (Metric.mem_ball_self hr_pos)
  let etaRough : TauCeti.RoughForm I M F 1 := eta.1
  have heta_cd : ContDiffOn ℝ ∞ (etaRough.inChartAt x₀) s := by
    have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
    have hcd := eta.isSmoothForm.contDiffOn_inChartAt_interior_target (n := ∞) x₀
    rw [hopen_t.interior_eq] at hcd
    exact hcd.mono hr_ball
  have hclosed_s : ∀ z ∈ s, extDeriv (etaRough.inChartAt x₀) z = 0 := fun z hz ↦
    heta.extDeriv_inChartAt_eq_zero x₀ (hopen_t.interior_eq.symm ▸ hr_ball hz)
  let α : EM → EM [⋀^Fin 0]→L[ℝ] F := TauCeti.poincareHomotopy z₀ (etaRough.inChartAt x₀)
  have hα_cd : ContDiffOn ℝ ∞ α s :=
    hs_star.contDiffOn_poincareHomotopy Metric.isOpen_ball heta_cd
  have hα_ext : ∀ z ∈ s, extDeriv α z = etaRough.inChartAt x₀ z := fun z hz ↦
    hs_star.extDeriv_poincareHomotopy Metric.isOpen_ball (heta_cd.of_le (by simp)) hclosed_s hz
  let ev0 : (EM [⋀^Fin 0]→L[ℝ] F) →L[ℝ] F :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE (𝕜 := ℝ) (E := EM) (ι := Fin 0) (F := F)
      ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let f₀ : EM → F := ev0 ∘ α
  have hf₀_cd : ContDiffOn ℝ ∞ f₀ s := ev0.contDiff.comp_contDiffOn hα_cd
  let U_set : Set M := φ.source ∩ φ ⁻¹' s
  have hU_open : IsOpen U_set :=
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
      Metric.isOpen_ball
  let U : Opens M := ⟨U_set, hU_open⟩
  let f : M → F := f₀ ∘ φ
  refine ⟨U, ⟨mem_extChartAt_source x₀, Metric.mem_ball_self hr_pos⟩, f, ?_, ?_⟩
  · have hφ_cd := contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞)
    rw [← extChartAt_source I x₀] at hφ_cd
    exact hf₀_cd.contMDiffOn.comp (hφ_cd.mono inter_subset_left) fun _ hx ↦ hx.2
  · intro x hx v
    have hx_src : x ∈ φ.source := hx.1
    have hx_s : φ x ∈ s := hx.2
    have hφ_src' : x ∈ (chartAt HM x₀).source := by rwa [extChartAt_source] at hx_src
    have hφ_mdiff : MDiffAt φ x := (contMDiffAt_extChartAt' hφ_src').mdifferentiableAt one_ne_zero
    have hf₀_at : ContDiffAt ℝ ∞ f₀ (φ x) := hf₀_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx_s)
    have hf₀_diff : DifferentiableAt ℝ f₀ (φ x) := hf₀_at.differentiableAt (by simp)
    have hα_diff : DifferentiableAt ℝ α (φ x) :=
      (hα_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx_s)).differentiableAt (by simp)
    let w : EM := mfderiv I 𝓘(ℝ, EM) φ x v
    have hcomp : mvfderiv I f x v = fderiv ℝ f₀ (φ x) w := by
      rw [show f = f₀ ∘ φ from rfl,
        TauCeti.mvfderiv_comp_apply_of_differentiableAt hf₀_diff hφ_mdiff v,
        mvfderiv_apply_eq_mfderiv_apply]
    have hev0 : fderiv ℝ f₀ (φ x) w = fderiv ℝ α (φ x) w ![] := by
      rw [show f₀ = ev0 ∘ α from rfl, (ev0.hasFDerivAt.comp (φ x) hα_diff.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply]
      change fderiv ℝ α (φ x) w 0 = fderiv ℝ α (φ x) w ![]
      congr 1
      exact Subsingleton.elim 0 ![]
    have hext : fderiv ℝ α (φ x) w ![] = etaRough.inChartAt x₀ (φ x) ![w] := by
      rw [← TauCeti.extDeriv_apply_fin_one, hα_ext (φ x) hx_s]
    have hchart : etaRough.inChartAt x₀ (φ x) ![w] = eta.1 x ![v] := by
      rw [TauCeti.RoughForm.inChartAt_apply, φ.left_inv hx_src]
      congr 1
      funext i
      fin_cases i
      exact ContinuousLinearMap.ext_iff.mp
        (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) (x := x₀) hx_src) v
    rw [hcomp, hev0, hext, hchart]

end PoincareLemma

end Papers.arxiv_2103_10102
