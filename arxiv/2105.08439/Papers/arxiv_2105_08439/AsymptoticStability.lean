module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Kalosha, Alexander Zuyev, "Asymptotic
   Stabilization of a Flexible Beam with an Attached Mass", arXiv:2105.08439,
   https://arxiv.org/abs/2105.08439, DOI: https://doi.org/10.1007/s11253-022-02012-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.NonUniformStability
public import Papers.arxiv_2105_08439.CompactnessAndSemigroup
public import Papers.arxiv_2105_08439.ComplexSpectrum
public import Papers.arxiv_2105_08439.Defs
public import Papers.arxiv_2105_08439.EnergyAndLaSalle
public import Papers.arxiv_2105_08439.IntegrationByParts
public import Papers.arxiv_2105_08439.Operators
public import Papers.arxiv_2105_08439.StateSpace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness

/-!
# Modal Bohr-Mean Projection and Strong Asymptotic Stability (Theorem 2)

This module projects invariant trajectories in `ker K` onto complexified eigenspaces of `A_ℂ` via
Bohr means and proves Theorem 2 (`arXiv:2105.08439`, ``, lines 477–479) in both the
sharp eigenvector-observability form and the simple-spectrum form.

## Main declarations

* `Papers.arxiv_2105_08439.toComplexState`: canonical isometric embedding `X₀ → X_{0,ℂ}`.
* `Papers.arxiv_2105_08439.eigenspaceIndexSet`,
  `Papers.arxiv_2105_08439.eigenspaceIndexSet_finite`,
  `Papers.arxiv_2105_08439.eigenspaceProj`,
  `Papers.arxiv_2105_08439.eigenspaceProj_mem_ker_feedback_of_orbit_ker`: finite-dimensionality
  of nonzero eigenspaces of `A_ℂ` and Bohr-mean annihilation of eigenspace projections along
  `ker K`-invariant orbits.
* `Papers.arxiv_2105_08439.IsComplexBeamEigenvector`,
  `Papers.arxiv_2105_08439.IsObservableBeamState`,
  `Papers.arxiv_2105_08439.isObservableBeamState_iff_beamFeedbackComplexCLM_ne_zero`: modal
  observability characterization `IsObservableBeamState P z ↔ K_ℂ z ≠ 0`.
* `Papers.arxiv_2105_08439.isStronglyStable_dampedBeamSemigroup_of_eigenvector_observable`,
  `Papers.arxiv_2105_08439.isStronglyStable_dampedBeamSemigroup_of_simple_spectrum`: Theorem 2
  (``, sharp eigenvector-observability and simple-spectrum forms).

## Source correspondence

* `Asymptotic.tex`:
  * Section 5 (`lines 474–522`, Theorem 2 ``): `eigenspaceProj`,
    `eigenspaceProj_mem_ker_feedback_of_orbit_ker`,
    `isStronglyStable_dampedBeamSemigroup_of_eigenvector_observable`,
    `isStronglyStable_dampedBeamSemigroup_of_simple_spectrum`.

## Formalization Notes

Theorem 2 (``, lines 477–479) requires either testing observability on every nonzero
eigenvector of `A_ℂ` (`IsObservableBeamState`) or simplicity of the eigenvalues of `A_ℂ`; see
`Counterexamples.lean` for a concrete multiplicity-`2` counterexample at `l = 2, l₀ = 1`.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2105_08439

open TauCeti

public section

section ModalBohrAndTheorem2

variable {k : ℕ} (P : BeamShaker k)

private lemma hilbertBasis_ext {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e : HilbertBasis ι ℂ E) {x y : E}
    (h : ∀ i : ι, ⟪e i, x⟫_ℂ = ⟪e i, y⟫_ℂ) : x = y := by
  apply e.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  exact h i

/-- Canonical embedding of a real state `x ∈ X₀` into the complexified state space `X_{0,ℂ}`. -/
def toComplexState (x : BeamStateSpace P) : BeamStateComplex P :=
  WithLp.toLp 2 (TauCeti.Complexification.ofReal x)

theorem toComplexState_injective : Function.Injective (toComplexState P) := by
  intro x y h
  have h1 := congrArg (fun z : BeamStateComplex P ↦ z.ofLp.re) h
  dsimp only [toComplexState] at h1
  rw [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_re] at h1
  exact h1

private lemma undampedGenerator_apply {x : BeamStateSpace P}
    (hx : x ∈ (undampedBeamSemigroup P).toStronglyContinuousSemigroup.generator.domain) :
    ((undampedBeamSemigroup P).toStronglyContinuousSemigroup.generator ⟨x, hx⟩ :
      BeamStateSpace P) =
      undampedBeamOp P ⟨x, (undampedBeamSemigroup_generator P) ▸ hx⟩ := by
  obtain ⟨_, hval⟩ := LinearPMap.ext_iff.mp (undampedBeamSemigroup_generator P)
  exact @hval x hx ((undampedBeamSemigroup_generator P) ▸ hx)

private lemma mem_undampedGenerator_domain_iff (x : BeamStateSpace P) :
    x ∈ (undampedBeamSemigroup P).toStronglyContinuousSemigroup.generator.domain ↔
      x ∈ beamDomain P := by
  rw [undampedBeamSemigroup_generator, undampedBeamOp_domain]

theorem toComplexState_undampedBeamSemigroup (x : BeamStateSpace P) {t : ℝ} (ht : 0 ≤ t) :
    WithLp.toLp 2
        ((undampedBeamSemigroup P).complexify (⟨t, ht⟩ : ℝ≥0) (toComplexState P x).ofLp) =
      toComplexState P
        ((undampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator t x) := by
  let S := (undampedBeamSemigroup P).toStronglyContinuousSemigroup
  let tt : ℝ≥0 := ⟨t, ht⟩
  apply WithLp.ofLp_injective 2
  dsimp only [toComplexState]
  change ((undampedBeamSemigroup P).complexify tt (TauCeti.Complexification.ofReal x)) =
    TauCeti.Complexification.ofReal (S.realOperator t x)
  rw [TauCeti.Semigroups.ContractionSemigroup.complexify_apply_ofReal]
  have hcoe : (undampedBeamSemigroup P tt) = S tt :=
    ((undampedBeamSemigroup P).toStronglyContinuousSemigroup_apply tt).symm
  rw [hcoe, ← S.realOperator_coe tt]
  rfl

/-- Norm preservation along the undamped open-loop semigroup `S(t)` on `BeamStateSpace P`. -/
theorem norm_undampedBeamSemigroup_realOperator (x : BeamStateSpace P) {t : ℝ} (ht : 0 ≤ t) :
    ‖(undampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator t x‖ = ‖x‖ := by
  let S := (undampedBeamSemigroup P).toStronglyContinuousSemigroup
  suffices hdom : ∀ η ∈ beamDomain P, ‖S.realOperator t η‖ = ‖η‖ by
    let F : BeamStateSpace P → ℝ := fun y ↦ ‖S.realOperator t y‖ - ‖y‖
    have hF_cont : Continuous F := (S.realOperator t).continuous.norm.sub continuous_norm
    have hcl : (beamDomain P : Set (BeamStateSpace P)) ⊆ {y | F y = 0} :=
      fun η hη ↦ sub_eq_zero.mpr (hdom η hη)
    have hsub := closure_minimal hcl (isClosed_eq hF_cont continuous_const)
    rw [(dense_beamDomain P).closure_eq] at hsub
    exact sub_eq_zero.mp (hsub (Set.mem_univ x))
  intro η hη
  have hdomS : η ∈ S.domain := by
    rw [← S.generator_domain]
    exact (mem_undampedGenerator_domain_iff P η).mpr hη
  have hcl := S.isClassicalSolution_realOperator ⟨η, hdomS⟩
  let u : ℝ → BeamStateSpace P := fun s ↦ S.realOperator s η
  let φ : ℝ → ℝ := fun s ↦ ‖u s‖ ^ 2
  have hderiv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt φ 0 (Icc (0 : ℝ) t) s := by
    intro s hs
    have hd1 : HasDerivWithinAt u
        (S.generator ⟨u s, hcl.mem_domain hs.1⟩ : BeamStateSpace P) (Icc (0 : ℝ) t) s :=
      (hcl.hasDerivWithinAt hs.1).mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0)
    have hd_inner : HasDerivWithinAt (fun r : ℝ ↦ ⟪u r, u r⟫_ℝ)
        (⟪u s, (S.generator ⟨u s, hcl.mem_domain hs.1⟩ : BeamStateSpace P)⟫_ℝ +
          ⟪(S.generator ⟨u s, hcl.mem_domain hs.1⟩ : BeamStateSpace P), u s⟫_ℝ)
        (Icc (0 : ℝ) t) s :=
      HasDerivWithinAt.inner ℝ hd1 hd1
    have hnorm_eq : (fun r : ℝ ↦ ⟪u r, u r⟫_ℝ) = φ :=
      funext fun r ↦ real_inner_self_eq_norm_sq (u r)
    rw [hnorm_eq] at hd_inner
    have hgen_eq : (S.generator ⟨u s, hcl.mem_domain hs.1⟩ : BeamStateSpace P) =
        undampedBeamOp P ⟨u s, (undampedBeamOp_domain P).symm ▸
          ((mem_undampedGenerator_domain_iff P (u s)).mp (hcl.mem_domain hs.1))⟩ :=
      undampedGenerator_apply P (hcl.mem_domain hs.1)
    have hskew : ⟪(S.generator ⟨u s, hcl.mem_domain hs.1⟩ : BeamStateSpace P), u s⟫_ℝ = 0 := by
      rw [hgen_eq]
      exact inner_undampedBeamOp_self P _
    have hcomm : ⟪u s, (S.generator ⟨u s, hcl.mem_domain hs.1⟩ : BeamStateSpace P)⟫_ℝ = 0 := by
      rw [real_inner_comm, hskew]
    have hzero : ⟪u s, (S.generator ⟨u s, hcl.mem_domain hs.1⟩ : BeamStateSpace P)⟫_ℝ +
        ⟪(S.generator ⟨u s, hcl.mem_domain hs.1⟩ : BeamStateSpace P), u s⟫_ℝ = 0 := by
      rw [hcomm, hskew, add_zero]
    exact hd_inner.congr_deriv hzero
  have hconst : φ t = φ 0 := by
    have hdiff : DifferentiableOn ℝ φ (Icc 0 t) := fun s hs ↦
      (hderiv s hs).differentiableWithinAt
    have h0mem : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
    have htmem : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
    by_cases ht0 : t = 0
    · subst ht0; rfl
    · have hlt : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hfderiv' : ∀ s ∈ Icc (0 : ℝ) t, fderivWithin ℝ φ (Icc 0 t) s = 0 := fun s hs ↦ by
        rw [(hderiv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt s hs)]
        simp
      exact (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero hdiff hfderiv' htmem h0mem
  dsimp only [φ, u] at hconst
  rw [S.realOperator_zero_apply] at hconst
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hconst

/-- Pairing of the complexified open-loop semigroup `S_ℂ(t) w` with an eigenvector `z` of `A_ℂ`
having eigenvalue `i freq`: `⟪S_ℂ(t) w, z⟫_ℂ = exp(-i freq t) * ⟪w, z⟫_ℂ`. -/
theorem inner_undampedBeamComplexSemigroup_eigenvector (w : BeamStateComplex P)
    {z : BeamStateComplex P} (hz : z ∈ beamComplexDomain P) {freq : ℝ}
    (heig : undampedBeamComplexOp P ⟨z, (undampedBeamComplexOp_domain P).symm ▸ hz⟩ =
      (Complex.I * (freq : ℂ)) • z) {t : ℝ} (ht : 0 ≤ t) :
    ⟪WithLp.toLp 2 ((undampedBeamSemigroup P).complexify (⟨t, ht⟩ : ℝ≥0) w.ofLp), z⟫_ℂ =
      Complex.exp (-Complex.I * (freq : ℂ) * (t : ℂ)) * ⟪w, z⟫_ℂ := by
  let S := (undampedBeamSemigroup P).toStronglyContinuousSemigroup
  let tt : ℝ≥0 := ⟨t, ht⟩
  let actCLM : BeamStateComplex P →L[ℂ] BeamStateComplex P :=
    (undampedBeamSemigroup P tt).complexifyL2
  have hact_eq : ∀ y : BeamStateComplex P,
      WithLp.toLp 2 ((undampedBeamSemigroup P).complexify tt y.ofLp) = actCLM y := fun y ↦ by
    apply WithLp.ofLp_injective 2
    rw [ContinuousLinearMap.ofLp_complexifyL2_apply]
    apply TauCeti.Complexification.ext
    · rw [TauCeti.Semigroups.ContractionSemigroup.complexify_apply_re,
        ContinuousLinearMap.complexify_apply_re]
    · rw [TauCeti.Semigroups.ContractionSemigroup.complexify_apply_im,
        ContinuousLinearMap.complexify_apply_im]
  let F : BeamStateComplex P → ℂ := fun y ↦
    ⟪actCLM y, z⟫_ℂ - Complex.exp (-Complex.I * (freq : ℂ) * (t : ℂ)) * ⟪y, z⟫_ℂ
  suffices hF : F w = 0 by
    rw [hact_eq w]
    exact sub_eq_zero.mp hF
  have hF_cont : Continuous F :=
    (actCLM.continuous.inner continuous_const).sub
      (continuous_const.mul (continuous_id.inner continuous_const))
  have hdense : Dense (beamComplexDomain P : Set (BeamStateComplex P)) := by
    have hsub : beamComplexDomain P = (beamDomain P).complexifyL2 :=
      Submodule.ext fun y ↦
        (mem_beamComplexDomain_iff P y).trans ((beamDomain P).mem_complexifyL2 y).symm
    rw [hsub, Submodule.dense_complexifyL2_iff]
    exact dense_beamDomain P
  have hsub := closure_minimal (s := (beamComplexDomain P : Set (BeamStateComplex P)))
    (t := {y | F y = 0}) (fun y hy ↦ by
      rw [Set.mem_ofPred_eq, sub_eq_zero, ← hact_eq y]
      have hy_re : y.ofLp.re ∈ S.domain := by
        rw [← S.generator_domain]
        exact (mem_undampedGenerator_domain_iff P y.ofLp.re).mpr
          ((mem_beamComplexDomain_iff P y).mp hy).1
      have hy_im : y.ofLp.im ∈ S.domain := by
        rw [← S.generator_domain]
        exact (mem_undampedGenerator_domain_iff P y.ofLp.im).mpr
          ((mem_beamComplexDomain_iff P y).mp hy).2
      have hcl_re := S.isClassicalSolution_realOperator ⟨y.ofLp.re, hy_re⟩
      have hcl_im := S.isClassicalSolution_realOperator ⟨y.ofLp.im, hy_im⟩
      have hz_re : z.ofLp.re ∈ (undampedBeamOp P).domain := by
        rw [undampedBeamOp_domain]
        exact ((mem_beamComplexDomain_iff P z).mp hz).1
      have hz_im : z.ofLp.im ∈ (undampedBeamOp P).domain := by
        rw [undampedBeamOp_domain]
        exact ((mem_beamComplexDomain_iff P z).mp hz).2
      have heig_re : undampedBeamOp P ⟨z.ofLp.re, hz_re⟩ = -(freq • z.ofLp.im) := by
        have h1 := congrArg (fun q : BeamStateComplex P ↦ q.ofLp.re) heig
        rw [undampedBeamComplexOp_apply_re, WithLp.ofLp_smul,
          TauCeti.Complexification.smul_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im] at h1
        dsimp only at h1
        simpa [neg_smul] using h1
      have heig_im : undampedBeamOp P ⟨z.ofLp.im, hz_im⟩ = freq • z.ofLp.re := by
        have h1 := congrArg (fun q : BeamStateComplex P ↦ q.ofLp.im) heig
        rw [undampedBeamComplexOp_apply_im, WithLp.ofLp_smul,
          TauCeti.Complexification.smul_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im] at h1
        dsimp only at h1
        simpa using h1
      let u_re : ℝ → BeamStateSpace P := fun s ↦ S.realOperator s y.ofLp.re
      let u_im : ℝ → BeamStateSpace P := fun s ↦ S.realOperator s y.ofLp.im
      let a : ℝ → ℝ := fun s ↦ ⟪u_re s, z.ofLp.re⟫_ℝ + ⟪u_im s, z.ofLp.im⟫_ℝ
      let b : ℝ → ℝ := fun s ↦ ⟪u_re s, z.ofLp.im⟫_ℝ - ⟪u_im s, z.ofLp.re⟫_ℝ
      have ha_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt a (freq * b s) (Ici 0) s := by
        intro s hs
        have hd_re : HasDerivWithinAt (fun r ↦ ⟪u_re r, z.ofLp.re⟫_ℝ)
            ⟪(S.generator ⟨u_re s, hcl_re.mem_domain hs⟩ : BeamStateSpace P), z.ofLp.re⟫_ℝ
            (Ici 0) s := by
          simpa using (hcl_re.hasDerivWithinAt hs).inner ℝ
            (hasDerivWithinAt_const s (Ici 0) z.ofLp.re)
        have hd_im : HasDerivWithinAt (fun r ↦ ⟪u_im r, z.ofLp.im⟫_ℝ)
            ⟪(S.generator ⟨u_im s, hcl_im.mem_domain hs⟩ : BeamStateSpace P), z.ofLp.im⟫_ℝ
            (Ici 0) s := by
          simpa using (hcl_im.hasDerivWithinAt hs).inner ℝ
            (hasDerivWithinAt_const s (Ici 0) z.ofLp.im)
        have hgen_re : (S.generator ⟨u_re s, hcl_re.mem_domain hs⟩ : BeamStateSpace P) =
            undampedBeamOp P ⟨u_re s, (undampedBeamOp_domain P).symm ▸
              ((mem_undampedGenerator_domain_iff P (u_re s)).mp (hcl_re.mem_domain hs))⟩ :=
          undampedGenerator_apply P (hcl_re.mem_domain hs)
        have hgen_im : (S.generator ⟨u_im s, hcl_im.mem_domain hs⟩ : BeamStateSpace P) =
            undampedBeamOp P ⟨u_im s, (undampedBeamOp_domain P).symm ▸
              ((mem_undampedGenerator_domain_iff P (u_im s)).mp (hcl_im.mem_domain hs))⟩ :=
          undampedGenerator_apply P (hcl_im.mem_domain hs)
        have hsk1 := inner_undampedBeamOp_skew P
          ⟨u_re s, (undampedBeamOp_domain P).symm ▸
            ((mem_undampedGenerator_domain_iff P (u_re s)).mp (hcl_re.mem_domain hs))⟩
          ⟨z.ofLp.re, hz_re⟩
        have hsk2 := inner_undampedBeamOp_skew P
          ⟨u_im s, (undampedBeamOp_domain P).symm ▸
            ((mem_undampedGenerator_domain_iff P (u_im s)).mp (hcl_im.mem_domain hs))⟩
          ⟨z.ofLp.im, hz_im⟩
        rw [heig_re, inner_neg_right, real_inner_smul_right, neg_neg] at hsk1
        rw [heig_im, real_inner_smul_right] at hsk2
        have hsum : ⟪(S.generator ⟨u_re s, hcl_re.mem_domain hs⟩ : BeamStateSpace P), z.ofLp.re⟫_ℝ +
            ⟪(S.generator ⟨u_im s, hcl_im.mem_domain hs⟩ : BeamStateSpace P), z.ofLp.im⟫_ℝ =
            freq * b s := by
          rw [hgen_re, hgen_im, hsk1, hsk2]
          dsimp only [b]
          ring
        exact (hd_re.add hd_im).congr_deriv hsum
      have hb_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt b (-freq * a s) (Ici 0) s := by
        intro s hs
        have hd_re : HasDerivWithinAt (fun r ↦ ⟪u_re r, z.ofLp.im⟫_ℝ)
            ⟪(S.generator ⟨u_re s, hcl_re.mem_domain hs⟩ : BeamStateSpace P), z.ofLp.im⟫_ℝ
            (Ici 0) s := by
          simpa using (hcl_re.hasDerivWithinAt hs).inner ℝ
            (hasDerivWithinAt_const s (Ici 0) z.ofLp.im)
        have hd_im : HasDerivWithinAt (fun r ↦ ⟪u_im r, z.ofLp.re⟫_ℝ)
            ⟪(S.generator ⟨u_im s, hcl_im.mem_domain hs⟩ : BeamStateSpace P), z.ofLp.re⟫_ℝ
            (Ici 0) s := by
          simpa using (hcl_im.hasDerivWithinAt hs).inner ℝ
            (hasDerivWithinAt_const s (Ici 0) z.ofLp.re)
        have hgen_re : (S.generator ⟨u_re s, hcl_re.mem_domain hs⟩ : BeamStateSpace P) =
            undampedBeamOp P ⟨u_re s, (undampedBeamOp_domain P).symm ▸
              ((mem_undampedGenerator_domain_iff P (u_re s)).mp (hcl_re.mem_domain hs))⟩ :=
          undampedGenerator_apply P (hcl_re.mem_domain hs)
        have hgen_im : (S.generator ⟨u_im s, hcl_im.mem_domain hs⟩ : BeamStateSpace P) =
            undampedBeamOp P ⟨u_im s, (undampedBeamOp_domain P).symm ▸
              ((mem_undampedGenerator_domain_iff P (u_im s)).mp (hcl_im.mem_domain hs))⟩ :=
          undampedGenerator_apply P (hcl_im.mem_domain hs)
        have hsk1 := inner_undampedBeamOp_skew P
          ⟨u_re s, (undampedBeamOp_domain P).symm ▸
            ((mem_undampedGenerator_domain_iff P (u_re s)).mp (hcl_re.mem_domain hs))⟩
          ⟨z.ofLp.im, hz_im⟩
        have hsk2 := inner_undampedBeamOp_skew P
          ⟨u_im s, (undampedBeamOp_domain P).symm ▸
            ((mem_undampedGenerator_domain_iff P (u_im s)).mp (hcl_im.mem_domain hs))⟩
          ⟨z.ofLp.re, hz_re⟩
        rw [heig_im, real_inner_smul_right] at hsk1
        rw [heig_re, inner_neg_right, real_inner_smul_right, neg_neg] at hsk2
        have hsub_eq :
            ⟪(S.generator ⟨u_re s, hcl_re.mem_domain hs⟩ : BeamStateSpace P), z.ofLp.im⟫_ℝ -
              ⟪(S.generator ⟨u_im s, hcl_im.mem_domain hs⟩ : BeamStateSpace P), z.ofLp.re⟫_ℝ =
              -freq * a s := by
          rw [hgen_re, hgen_im, hsk1, hsk2]
          dsimp only [a]
          ring
        exact (hd_re.sub hd_im).congr_deriv hsub_eq
      let g : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (freq : ℂ) * (s : ℂ)) *
        ((a s : ℂ) + Complex.I * (b s : ℂ))
      have hg_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) s := by
        intro s hs
        have hcexp : HasDerivWithinAt
            (fun r : ℝ ↦ Complex.exp (Complex.I * (freq : ℂ) * (r : ℂ)))
            (Complex.exp (Complex.I * (freq : ℂ) * (s : ℂ)) * (Complex.I * (freq : ℂ)))
            (Ici 0) s := by
          have hlin : HasDerivAt (fun r : ℝ ↦ Complex.I * (freq : ℂ) * (r : ℂ))
              (Complex.I * (freq : ℂ)) s := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Complex.I * (freq : ℂ))
          exact hlin.cexp.hasDerivWithinAt
        have ha_c : HasDerivWithinAt (fun r : ℝ ↦ (a r : ℂ)) ((freq * b s : ℝ) : ℂ) (Ici 0) s :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt s (ha_deriv s hs)
        have hb_c : HasDerivWithinAt (fun r : ℝ ↦ Complex.I * (b r : ℂ))
            (Complex.I * ((-freq * a s : ℝ) : ℂ)) (Ici 0) s :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt s
            (hb_deriv s hs)).const_mul Complex.I
        have hprod := hcexp.mul (ha_c.add hb_c)
        have hzero_c :
            Complex.exp (Complex.I * (freq : ℂ) * (s : ℂ)) * (Complex.I * (freq : ℂ)) *
              ((a s : ℂ) + Complex.I * (b s : ℂ)) +
            Complex.exp (Complex.I * (freq : ℂ) * (s : ℂ)) *
              (((freq * b s : ℝ) : ℂ) + Complex.I * ((-freq * a s : ℝ) : ℂ)) = 0 := by
          push_cast
          linear_combination
            (Complex.exp (Complex.I * (freq : ℂ) * (s : ℂ)) * (freq : ℂ) * (b s : ℂ)) *
              Complex.I_sq
        exact hzero_c ▸ hprod
      have hg_const : g t = g 0 := by
        have hdiff : DifferentiableOn ℝ g (Ici 0) := fun s hs ↦
          (hg_deriv s hs).differentiableWithinAt
        have hfderiv : ∀ s ∈ Ici (0 : ℝ), fderivWithin ℝ g (Ici 0) s = 0 := by
          intro s hs
          rw [(hg_deriv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]
          simp
        exact (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero hdiff hfderiv ht self_mem_Ici
      have hpair_t :
          ⟪WithLp.toLp 2 ((undampedBeamSemigroup P).complexify tt y.ofLp), z⟫_ℂ =
            (a t : ℂ) + Complex.I * (b t : ℂ) := by
        have hcoe : (undampedBeamSemigroup P tt) = S tt :=
          ((undampedBeamSemigroup P).toStronglyContinuousSemigroup_apply tt).symm
        apply Complex.ext
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_self, add_zero]
          rw [WithLp.complexification_re_inner]
          dsimp only [a, u_re, u_im]
          rw [TauCeti.Semigroups.ContractionSemigroup.complexify_apply_re,
            TauCeti.Semigroups.ContractionSemigroup.complexify_apply_im, hcoe,
            ← S.realOperator_coe tt]
          rfl
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
          rw [WithLp.complexification_im_inner]
          dsimp only [b, u_re, u_im]
          rw [TauCeti.Semigroups.ContractionSemigroup.complexify_apply_re,
            TauCeti.Semigroups.ContractionSemigroup.complexify_apply_im, hcoe,
            ← S.realOperator_coe tt]
          rfl
      have hpair_0 : ⟪y, z⟫_ℂ = (a 0 : ℂ) + Complex.I * (b 0 : ℂ) := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_self, add_zero]
          rw [WithLp.complexification_re_inner]
          dsimp only [a, u_re, u_im]
          rw [S.realOperator_zero_apply, S.realOperator_zero_apply]
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
          rw [WithLp.complexification_im_inner]
          dsimp only [b, u_re, u_im]
          rw [S.realOperator_zero_apply, S.realOperator_zero_apply]
      dsimp only [g] at hg_const
      rw [← hpair_t, ← hpair_0] at hg_const
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hg_const
      calc ⟪WithLp.toLp 2 ((undampedBeamSemigroup P).complexify tt y.ofLp), z⟫_ℂ
          = (Complex.exp (-Complex.I * (freq : ℂ) * (t : ℂ)) *
              Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ))) *
              ⟪WithLp.toLp 2 ((undampedBeamSemigroup P).complexify tt y.ofLp), z⟫_ℂ := by
            rw [← Complex.exp_add]
            have harg :
                -Complex.I * (freq : ℂ) * (t : ℂ) + Complex.I * (freq : ℂ) * (t : ℂ) = 0 := by
              ring
            rw [harg, Complex.exp_zero, one_mul]
        _ = Complex.exp (-Complex.I * (freq : ℂ) * (t : ℂ)) *
              (Complex.exp (Complex.I * (freq : ℂ) * (t : ℂ)) *
                ⟪WithLp.toLp 2 ((undampedBeamSemigroup P).complexify tt y.ofLp), z⟫_ℂ) := by ring
        _ = Complex.exp (-Complex.I * (freq : ℂ) * (t : ℂ)) * ⟪y, z⟫_ℂ := by rw [hg_const])
    (isClosed_eq hF_cont continuous_const)
  rw [hdense.closure_eq] at hsub
  exact hsub (Set.mem_univ w)

/-- Index set `{n : ℕ | freq n = μ}` of basis eigenvectors sharing the frequency `μ`. -/
def eigenspaceIndexSet (freq : ℕ → ℝ) (μ : ℝ) : Set ℕ := {n : ℕ | freq n = μ}

/-- Every nonzero eigenspace of `undampedBeamComplexOp P` has finite dimension, because
`(A⁻¹)_ℂ` is compact. -/
theorem eigenspaceIndexSet_finite (e : HilbertBasis ℕ ℂ (BeamStateComplex P))
    (freq : ℕ → ℝ) (hfreq_ne : ∀ n : ℕ, freq n ≠ 0)
    (hdom : ∀ n : ℕ, e n ∈ beamComplexDomain P)
    (heig : ∀ n : ℕ, undampedBeamComplexOp P ⟨e n, (undampedBeamComplexOp_domain P).symm ▸ hdom n⟩ =
      (Complex.I * (freq n : ℂ)) • e n) (μ : ℝ) :
    (eigenspaceIndexSet freq μ).Finite := by
  by_cases hμ0 : μ = 0
  · subst hμ0
    have hemp : eigenspaceIndexSet freq 0 = ∅ := by
      ext n
      exact ⟨fun h ↦ hfreq_ne n h, False.elim⟩
    rw [hemp]
    exact Set.finite_empty
  · by_contra hinf
    rw [Set.not_finite] at hinf
    let emb := Set.Infinite.natEmbedding (eigenspaceIndexSet freq μ) hinf
    let f : ℕ → ℕ := fun k ↦ (emb k).1
    have hf_inj : Function.Injective f := Subtype.val_injective.comp emb.injective
    have hf_mem : ∀ k : ℕ, freq (f k) = μ := fun k ↦ (emb k).2
    let T := undampedBeamComplexInvCLM P
    have hcomp : IsCompact (closure ((T : BeamStateComplex P → BeamStateComplex P) ''
        Metric.closedBall 0 1)) :=
      (isCompactOperator_undampedBeamComplexInvCLM P).isCompact_closure_image_closedBall 1
    have hball : ∀ k : ℕ, T (e (f k)) ∈ closure ((T : BeamStateComplex P → BeamStateComplex P) ''
        Metric.closedBall 0 1) := fun k ↦ by
      apply subset_closure
      refine ⟨e (f k), ?_, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact (e.orthonormal.1 (f k)).le
    obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hball
    have hcauchy := hφ_lim.cauchySeq
    rw [Metric.cauchySeq_iff] at hcauchy
    have hpos : 0 < |μ|⁻¹ := inv_pos.mpr (abs_pos.mpr hμ0)
    obtain ⟨N, hN⟩ := hcauchy (|μ|⁻¹) hpos
    have hne : φ N ≠ φ (N + 1) := hφ_mono.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N))
    have hfk_ne : f (φ N) ≠ f (φ (N + 1)) := hf_inj.ne hne
    have hTeq : ∀ n : ℕ, freq n = μ → T (e n) = (Complex.I * (μ : ℂ))⁻¹ • e n := by
      intro n hn
      have hinv_mem : T (e n) ∈ beamComplexDomain P := by
        rw [mem_beamComplexDomain_iff]
        refine ⟨?_, ?_⟩
        · dsimp only [T]
          rw [undampedBeamComplexInvCLM_ofLp_re]
          exact undampedBeamInvCLM_mem_domain P _
        · dsimp only [T]
          rw [undampedBeamComplexInvCLM_ofLp_im]
          exact undampedBeamInvCLM_mem_domain P _
      have hAT :
          undampedBeamComplexOp P ⟨T (e n), (undampedBeamComplexOp_domain P).symm ▸ hinv_mem⟩ =
            e n := by
        apply WithLp.ofLp_injective 2
        apply TauCeti.Complexification.ext
        · rw [undampedBeamComplexOp_apply_re]
          have hre_eq : (T (e n)).ofLp.re = undampedBeamInvCLM P (e n).ofLp.re := by
            dsimp only [T]
            rw [undampedBeamComplexInvCLM_ofLp_re]
          have hsub : (⟨(T (e n)).ofLp.re, (undampedBeamOp_domain P).symm ▸
              ((mem_beamComplexDomain_iff P (T (e n))).mp hinv_mem).1⟩ :
              (undampedBeamOp P).domain) =
              ⟨undampedBeamInvCLM P (e n).ofLp.re,
                (undampedBeamOp_domain P).symm ▸ undampedBeamInvCLM_mem_domain P (e n).ofLp.re⟩ :=
            Subtype.ext hre_eq
          rw [hsub, undampedBeamOp_undampedBeamInvCLM]
        · rw [undampedBeamComplexOp_apply_im]
          have him_eq : (T (e n)).ofLp.im = undampedBeamInvCLM P (e n).ofLp.im := by
            dsimp only [T]
            rw [undampedBeamComplexInvCLM_ofLp_im]
          have hsub : (⟨(T (e n)).ofLp.im, (undampedBeamOp_domain P).symm ▸
              ((mem_beamComplexDomain_iff P (T (e n))).mp hinv_mem).2⟩ :
              (undampedBeamOp P).domain) =
              ⟨undampedBeamInvCLM P (e n).ofLp.im,
                (undampedBeamOp_domain P).symm ▸ undampedBeamInvCLM_mem_domain P (e n).ofLp.im⟩ :=
            Subtype.ext him_eq
          rw [hsub, undampedBeamOp_undampedBeamInvCLM]
      have hA_inj : Function.Injective (undampedBeamComplexOp P) := by
        intro z₁ z₂ h12
        have hre12 := congrArg (fun q : BeamStateComplex P ↦ q.ofLp.re) h12
        have him12 := congrArg (fun q : BeamStateComplex P ↦ q.ofLp.im) h12
        rw [undampedBeamComplexOp_apply_re, undampedBeamComplexOp_apply_re] at hre12
        rw [undampedBeamComplexOp_apply_im, undampedBeamComplexOp_apply_im] at him12
        have hre_sub := undampedBeamOp_injective P hre12
        have him_sub := undampedBeamOp_injective P him12
        apply Subtype.ext
        apply WithLp.ofLp_injective 2
        exact TauCeti.Complexification.ext
          (congrArg Subtype.val hre_sub) (congrArg Subtype.val him_sub)
      have hdom_eq : (⟨T (e n), (undampedBeamComplexOp_domain P).symm ▸ hinv_mem⟩ :
          (undampedBeamComplexOp P).domain) =
          (Complex.I * (μ : ℂ))⁻¹ • ⟨e n, (undampedBeamComplexOp_domain P).symm ▸ hdom n⟩ := by
        apply hA_inj
        rw [hAT, (undampedBeamComplexOp P).map_smul, heig n, hn, smul_smul,
          inv_mul_cancel₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hμ0)),
          one_smul]
      exact congrArg Subtype.val hdom_eq
    have hdist_lt : ‖T (e (f (φ N))) - T (e (f (φ (N + 1))))‖ < |μ|⁻¹ := by
      simpa only [dist_eq_norm, Function.comp_apply] using hN N le_rfl (N + 1) (Nat.le_succ N)
    rw [hTeq (f (φ N)) (hf_mem (φ N)), hTeq (f (φ (N + 1))) (hf_mem (φ (N + 1))),
      ← smul_sub, norm_smul, norm_inv, Complex.norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs] at hdist_lt
    have horth_dist : ‖e (f (φ N)) - e (f (φ (N + 1)))‖ = Real.sqrt 2 := by
      have h1 := orthonormal_iff_ite.mp e.orthonormal (f (φ N)) (f (φ N))
      have h2 := orthonormal_iff_ite.mp e.orthonormal (f (φ (N + 1))) (f (φ (N + 1)))
      have h12 := orthonormal_iff_ite.mp e.orthonormal (f (φ N)) (f (φ (N + 1)))
      have h21 := orthonormal_iff_ite.mp e.orthonormal (f (φ (N + 1))) (f (φ N))
      simp only [↓reduceIte, hfk_ne, hfk_ne.symm] at h1 h2 h12 h21
      have hsq : ‖e (f (φ N)) - e (f (φ (N + 1)))‖ ^ 2 = 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
          h1, h2, h12]
        norm_num
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [horth_dist] at hdist_lt
    have hsqrt_gt : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    nlinarith

/-- Orthogonal projection of `w : BeamStateComplex P` onto the `i μ`-eigenspace of `A_ℂ`. -/
def eigenspaceProj (e : HilbertBasis ℕ ℂ (BeamStateComplex P))
    (freq : ℕ → ℝ) (hfreq_ne : ∀ n : ℕ, freq n ≠ 0)
    (hdom : ∀ n : ℕ, e n ∈ beamComplexDomain P)
    (heig : ∀ n : ℕ, undampedBeamComplexOp P ⟨e n, (undampedBeamComplexOp_domain P).symm ▸ hdom n⟩ =
      (Complex.I * (freq n : ℂ)) • e n) (μ : ℝ) (w : BeamStateComplex P) :
    BeamStateComplex P :=
  ∑ n ∈ (eigenspaceIndexSet_finite P e freq hfreq_ne hdom heig μ).toFinset, ⟪e n, w⟫_ℂ • e n

/-- Every eigenspace projection `eigenspaceProj ... μ w` lies in the operator domain `D(A_ℂ)`. -/
theorem eigenspaceProj_mem_domain (e : HilbertBasis ℕ ℂ (BeamStateComplex P))
    (freq : ℕ → ℝ) (hfreq_ne : ∀ n : ℕ, freq n ≠ 0)
    (hdom : ∀ n : ℕ, e n ∈ beamComplexDomain P)
    (heig : ∀ n : ℕ, undampedBeamComplexOp P ⟨e n, (undampedBeamComplexOp_domain P).symm ▸ hdom n⟩ =
      (Complex.I * (freq n : ℂ)) • e n) (μ : ℝ) (w : BeamStateComplex P) :
    eigenspaceProj P e freq hfreq_ne hdom heig μ w ∈ beamComplexDomain P :=
  (beamComplexDomain P).sum_mem fun n _ ↦ (beamComplexDomain P).smul_mem _ (hdom n)

/-- `eigenspaceProj ... μ w` is an eigenvector of `A_ℂ` with eigenvalue `i μ` whenever nonzero. -/
theorem undampedBeamComplexOp_eigenspaceProj (e : HilbertBasis ℕ ℂ (BeamStateComplex P))
    (freq : ℕ → ℝ) (hfreq_ne : ∀ n : ℕ, freq n ≠ 0)
    (hdom : ∀ n : ℕ, e n ∈ beamComplexDomain P)
    (heig : ∀ n : ℕ, undampedBeamComplexOp P ⟨e n, (undampedBeamComplexOp_domain P).symm ▸ hdom n⟩ =
      (Complex.I * (freq n : ℂ)) • e n) (μ : ℝ) (w : BeamStateComplex P) :
    undampedBeamComplexOp P ⟨eigenspaceProj P e freq hfreq_ne hdom heig μ w,
        (undampedBeamComplexOp_domain P).symm ▸
          eigenspaceProj_mem_domain P e freq hfreq_ne hdom heig μ w⟩ =
      (Complex.I * (μ : ℂ)) • eigenspaceProj P e freq hfreq_ne hdom heig μ w := by
  let S := (eigenspaceIndexSet_finite P e freq hfreq_ne hdom heig μ).toFinset
  have hsub : (⟨eigenspaceProj P e freq hfreq_ne hdom heig μ w,
      (undampedBeamComplexOp_domain P).symm ▸
        eigenspaceProj_mem_domain P e freq hfreq_ne hdom heig μ w⟩ :
      (undampedBeamComplexOp P).domain) =
      ∑ n ∈ S, ⟪e n, w⟫_ℂ • ⟨e n, (undampedBeamComplexOp_domain P).symm ▸ hdom n⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    rfl
  change (undampedBeamComplexOp P).toFun ⟨eigenspaceProj P e freq hfreq_ne hdom heig μ w, _⟩ = _
  rw [hsub, map_sum, eigenspaceProj, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hfreqn : freq n = μ := by
    simpa [S, eigenspaceIndexSet] using hn
  change undampedBeamComplexOp P
      (⟪e n, w⟫_ℂ • ⟨e n, (undampedBeamComplexOp_domain P).symm ▸ hdom n⟩) = _
  rw [(undampedBeamComplexOp P).map_smul, heig n, hfreqn, smul_smul, smul_smul, mul_comm]

/-- If `eigenspaceProj ... μ w = 0`, then `⟪e n, w⟫_ℂ = 0` for all `n` with `freq n = μ`. -/
theorem inner_basis_eq_zero_of_eigenspaceProj_eq_zero (e : HilbertBasis ℕ ℂ (BeamStateComplex P))
    (freq : ℕ → ℝ) (hfreq_ne : ∀ n : ℕ, freq n ≠ 0)
    (hdom : ∀ n : ℕ, e n ∈ beamComplexDomain P)
    (heig : ∀ n : ℕ, undampedBeamComplexOp P ⟨e n, (undampedBeamComplexOp_domain P).symm ▸ hdom n⟩ =
      (Complex.I * (freq n : ℂ)) • e n) (μ : ℝ) (w : BeamStateComplex P)
    (h0 : eigenspaceProj P e freq hfreq_ne hdom heig μ w = 0) {n : ℕ} (hn : freq n = μ) :
    ⟪e n, w⟫_ℂ = 0 := by
  let S := (eigenspaceIndexSet_finite P e freq hfreq_ne hdom heig μ).toFinset
  have hnS : n ∈ S := by simpa [S, eigenspaceIndexSet] using hn
  have hip : ⟪e n, eigenspaceProj P e freq hfreq_ne hdom heig μ w⟫_ℂ = 0 := by
    rw [h0, inner_zero_right]
  rw [eigenspaceProj, inner_sum, Finset.sum_eq_single n] at hip
  · have hnn := orthonormal_iff_ite.mp e.orthonormal n n
    simp only [↓reduceIte] at hnn
    rw [inner_smul_right, hnn, mul_one] at hip
    exact hip
  · intro m _ hmn
    have hnm := orthonormal_iff_ite.mp e.orthonormal n m
    simp only [hmn.symm, ↓reduceIte] at hnm
    rw [inner_smul_right, hnm, mul_zero]
  · intro hnot
    exact absurd hnS hnot

private lemma bohrMean_cexp_tendsto_zero {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun T : ℝ ↦ ((T : ℂ))⁻¹ *
      ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))) atTop (𝓝 0) := by
  have hc : Complex.I * (a : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha)
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_atTop]
  refine ⟨2 / (|a| * ε) + 1, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := by
    have : 0 < 2 / (|a| * ε) := by positivity
    linarith
  have hfeq : (fun t : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ Complex.exp ((Complex.I * (a : ℂ)) * (t : ℂ)) := by
    ext t; ring_nf
  rw [dist_zero_right, hfeq, integral_exp_mul_complex hc]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [norm_mul, norm_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT_pos,
    Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hnum : ‖Complex.exp (Complex.I * (a : ℂ) * (T : ℂ)) - 1‖ ≤ 2 := by
    calc ‖Complex.exp (Complex.I * (a : ℂ) * (T : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (a : ℂ) * (T : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by
          have hre : (Complex.I * (a : ℂ) * (T : ℂ)).re = 0 := by simp
          rw [Complex.norm_exp, hre, Real.exp_zero, norm_one]
      _ = 2 := by norm_num
  have hbound : T⁻¹ * (‖Complex.exp (Complex.I * (a : ℂ) * (T : ℂ)) - 1‖ / |a|) ≤
      2 / (|a| * T) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_comm (|a|⁻¹) T⁻¹]
    have hnonneg : 0 ≤ T⁻¹ * |a|⁻¹ := by positivity
    calc T⁻¹ * (‖Complex.exp (Complex.I * (a : ℂ) * (T : ℂ)) - 1‖ * |a|⁻¹)
        = (T⁻¹ * |a|⁻¹) * ‖Complex.exp (Complex.I * (a : ℂ) * (T : ℂ)) - 1‖ := by ring
      _ ≤ (T⁻¹ * |a|⁻¹) * 2 := mul_le_mul_of_nonneg_left hnum hnonneg
      _ = 2 * (T⁻¹ * |a|⁻¹) := by ring
  have hlt : 2 / (|a| * T) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 2 < (|a| * ε) * (2 / (|a| * ε) + 1) := by
      have : (|a| * ε) * (2 / (|a| * ε)) = 2 := mul_div_cancel₀ 2 (by positivity)
      nlinarith [abs_pos.mpr ha]
    have h2 : (|a| * ε) * (2 / (|a| * ε) + 1) ≤ (|a| * ε) * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    linarith
  exact hbound.trans_lt hlt

private lemma norm_sub_finset_proj_sq {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ι → E} (hv : Orthonormal ℂ v) (x : E) (s : Finset ι) :
    ‖x - ∑ i ∈ s, ⟪v i, x⟫_ℂ • v i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 := by
  let y : E := ∑ i ∈ s, ⟪v i, x⟫_ℂ • v i
  have hre_sq : ∀ z : ℂ, (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [mul_comm, Complex.mul_conj]
    simp [Complex.sq_norm]
  have hyy : ‖y‖ ^ 2 = ∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 := by
    have h1 := hv.inner_sum (fun i ↦ ⟪v i, x⟫_ℂ) (fun i ↦ ⟪v i, x⟫_ℂ) s
    change ⟪y, y⟫_ℂ = ∑ i ∈ s, starRingEnd ℂ ⟪v i, x⟫_ℂ * ⟪v i, x⟫_ℂ at h1
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), h1]
    simp only [RCLike.re_to_complex, map_sum, hre_sq]
  have hxy : RCLike.re ⟪x, y⟫_ℂ = ∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 := by
    have h1 : ⟪x, y⟫_ℂ = ∑ i ∈ s, starRingEnd ℂ ⟪v i, x⟫_ℂ * ⟪v i, x⟫_ℂ := by
      dsimp only [y]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, ← inner_conj_symm x (v i), mul_comm]
    rw [h1]
    simp only [RCLike.re_to_complex, map_sum, hre_sq]
  change ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2
  rw [norm_sub_sq (𝕜 := ℂ), hxy, hyy]
  ring

/-- **Bohr-mean modal annihilation:** If an undamped trajectory `S(t) ζ` remains in `ker K` for
all `t ≥ 0`, then for every frequency `μ : ℝ`, the eigenspace projection
`eigenspaceProj ... μ (toComplexState P ζ)` lies in `ker K_ℂ`. -/
theorem eigenspaceProj_mem_ker_feedback_of_orbit_ker
    (e : HilbertBasis ℕ ℂ (BeamStateComplex P))
    (freq : ℕ → ℝ) (hfreq_ne : ∀ n : ℕ, freq n ≠ 0)
    (hdom : ∀ n : ℕ, e n ∈ beamComplexDomain P)
    (heig : ∀ n : ℕ, undampedBeamComplexOp P ⟨e n, (undampedBeamComplexOp_domain P).symm ▸ hdom n⟩ =
      (Complex.I * (freq n : ℂ)) • e n)
    {ζ : BeamStateSpace P}
    (hker : ∀ t : ℝ, 0 ≤ t →
      beamFeedbackCLM P
        ((undampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator t ζ) = 0)
    (μ : ℝ) :
    beamFeedbackComplexCLM P
      (eigenspaceProj P e freq hfreq_ne hdom heig μ (toComplexState P ζ)) = 0 := by
  let S := (undampedBeamSemigroup P).toStronglyContinuousSemigroup
  let w : BeamStateComplex P := toComplexState P ζ
  let w_t : ℝ → BeamStateComplex P := fun t ↦ toComplexState P (S.realOperator t ζ)
  let K_c : BeamStateComplex P →L[ℂ] BeamStateComplex P := beamFeedbackComplexCLM P
  let E_μ : Finset ℕ := (eigenspaceIndexSet_finite P e freq hfreq_ne hdom heig μ).toFinset
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hsum_w : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, e.repr w n • e n) atTop (𝓝 w) :=
    (e.hasSum_repr w).tendsto_sum_nat
  have htail_lim : Tendsto
      (fun N : ℕ ↦ ‖w - ∑ n ∈ Finset.range N, e.repr w n • e n‖) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := w)).sub hsum_w
    simpa using h1.norm
  have hC_pos : 0 < ‖K_c‖ + 1 := by linarith [norm_nonneg K_c]
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp htail_lim (ε / (2 * (‖K_c‖ + 1))) (by positivity))
  let N : ℕ := max N₁ (E_μ.sup id + 1)
  have hN_ge : N₁ ≤ N := le_max_left _ _
  have hE_sub : E_μ ⊆ Finset.range N := by
    intro n hn
    rw [Finset.mem_range]
    have hle : n ≤ E_μ.sup id := Finset.le_sup (f := id) hn
    have hlt : E_μ.sup id + 1 ≤ N := le_max_right _ _
    omega
  have htail_w : (‖K_c‖ + 1) * ‖w - ∑ n ∈ Finset.range N, e.repr w n • e n‖ ≤ ε / 2 := by
    have h1 := hN₁ N hN_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    have h2 : (‖K_c‖ + 1) * ‖w - ∑ n ∈ Finset.range N, e.repr w n • e n‖ ≤
        (‖K_c‖ + 1) * (ε / (2 * (‖K_c‖ + 1))) :=
      mul_le_mul_of_nonneg_left h1.le hC_pos.le
    have h3 : (‖K_c‖ + 1) * (ε / (2 * (‖K_c‖ + 1))) = ε / 2 := by
      field_simp [hC_pos.ne']
    linarith
  have hcoeff_t : ∀ (t : ℝ) (ht : 0 ≤ t) (n : ℕ),
      e.repr (w_t t) n = Complex.exp (Complex.I * (freq n : ℂ) * (t : ℂ)) * e.repr w n := by
    intro t ht n
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
    have hwt : w_t t =
        WithLp.toLp 2 ((undampedBeamSemigroup P).complexify (⟨t, ht⟩ : ℝ≥0) w.ofLp) :=
      (toComplexState_undampedBeamSemigroup P ζ ht).symm
    rw [hwt, ← inner_conj_symm (e n),
      inner_undampedBeamComplexSemigroup_eigenvector P w (hdom n) (heig n) ht,
      map_mul, ← Complex.exp_conj, inner_conj_symm]
    congr 2
    simp [mul_comm]
  have htail_t : ∀ (t : ℝ) (ht : 0 ≤ t),
      ‖w_t t - ∑ n ∈ Finset.range N,
          (Complex.exp (Complex.I * (freq n : ℂ) * (t : ℂ)) * e.repr w n) • e n‖ =
        ‖w - ∑ n ∈ Finset.range N, e.repr w n • e n‖ := by
    intro t ht
    have hsq_t : ‖w_t t - ∑ n ∈ Finset.range N,
        (Complex.exp (Complex.I * (freq n : ℂ) * (t : ℂ)) * e.repr w n) • e n‖ ^ 2 =
        ‖w_t t‖ ^ 2 - ∑ n ∈ Finset.range N, ‖e.repr (w_t t) n‖ ^ 2 := by
      have horth := norm_sub_finset_proj_sq e.orthonormal (w_t t) (Finset.range N)
      have hsum_eq : ∑ n ∈ Finset.range N,
          (Complex.exp (Complex.I * (freq n : ℂ) * (t : ℂ)) * e.repr w n) • e n =
          ∑ n ∈ Finset.range N, ⟪e n, w_t t⟫_ℂ • e n := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← hcoeff_t t ht n, HilbertBasis.repr_apply_apply]
      rw [hsum_eq]
      simp only [HilbertBasis.repr_apply_apply]
      exact horth
    have hsq_0 : ‖w - ∑ n ∈ Finset.range N, e.repr w n • e n‖ ^ 2 =
        ‖w‖ ^ 2 - ∑ n ∈ Finset.range N, ‖e.repr w n‖ ^ 2 := by
      simp only [HilbertBasis.repr_apply_apply]
      exact norm_sub_finset_proj_sq e.orthonormal w (Finset.range N)
    have hnorm_wt : ‖w_t t‖ = ‖w‖ := by
      dsimp only [w_t, w, toComplexState]
      rw [WithLp.complexification_norm_toLp_ofReal, WithLp.complexification_norm_toLp_ofReal,
        norm_undampedBeamSemigroup_realOperator P ζ ht]
    have hsum_norm : ∑ n ∈ Finset.range N, ‖e.repr (w_t t) n‖ ^ 2 =
        ∑ n ∈ Finset.range N, ‖e.repr w n‖ ^ 2 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hcoeff_t t ht n, norm_mul]
      have hexp1 : ‖Complex.exp (Complex.I * (freq n : ℂ) * (t : ℂ))‖ = 1 := by
        have hre : (Complex.I * (freq n : ℂ) * (t : ℂ)).re = 0 := by simp
        rw [Complex.norm_exp, hre, Real.exp_zero]
      rw [hexp1, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hsq_t, hsq_0, hnorm_wt, hsum_norm])
  let target : BeamStateComplex P :=
    ∑ n ∈ Finset.range N, (if freq n = μ then (1 : ℂ) else 0) • (e.repr w n • K_c (e n))
  have htarget_eq : target = K_c (eigenspaceProj P e freq hfreq_ne hdom heig μ w) := by
    dsimp only [target]
    simp_rw [ite_smul, one_smul, zero_smul]
    rw [eigenspaceProj, map_sum, ← Finset.sum_filter]
    have hfilt : (Finset.range N).filter (fun n ↦ freq n = μ) = E_μ := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨fun h ↦ by simpa [E_μ, eigenspaceIndexSet] using h.2, fun h ↦ ⟨?_, ?_⟩⟩
      · exact Finset.mem_range.mp (hE_sub h)
      · simpa [E_μ, eigenspaceIndexSet] using h
    rw [hfilt]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, HilbertBasis.repr_apply_apply]
  let avg : ℝ → BeamStateComplex P := fun T ↦
    ∑ n ∈ Finset.range N,
      (((T : ℂ))⁻¹ * ∫ t in (0 : ℝ)..T,
        Complex.exp (Complex.I * ((freq n - μ : ℝ) : ℂ) * (t : ℂ))) •
        (e.repr w n • K_c (e n))
  have havg_lim : Tendsto avg atTop (𝓝 target) := by
    refine tendsto_finsetSum (Finset.range N) fun n _ ↦ ?_
    refine Tendsto.smul_const ?_ _
    by_cases hfreqμ : freq n = μ
    · have hconst : ∀ᶠ T : ℝ in atTop,
          ((T : ℂ))⁻¹ * ∫ t in (0 : ℝ)..T,
            Complex.exp (Complex.I * ((freq n - μ : ℝ) : ℂ) * (t : ℂ)) = 1 := by
        rw [Filter.eventually_atTop]
        refine ⟨1, fun T hT ↦ ?_⟩
        have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        simp [hfreqμ, inv_mul_cancel₀ hT0]
      simp only [hfreqμ, ↓reduceIte]
      rw [hfreqμ] at hconst
      exact tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)
    · have ha : freq n - μ ≠ 0 := sub_ne_zero.mpr hfreqμ
      simp only [hfreqμ, ↓reduceIte]
      exact bohrMean_cexp_tendsto_zero ha
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp havg_lim (ε / 2) (by positivity))
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have havg_close : ‖target - avg T‖ ≤ ε / 2 := by
    have h1 := hT₀ T (le_max_left _ _)
    rw [dist_comm, dist_eq_norm] at h1
    exact h1.le
  have hK_wt : ∀ t : ℝ, 0 ≤ t → K_c (w_t t) = 0 := by
    intro t ht
    dsimp only [K_c, w_t, toComplexState]
    rw [beamFeedbackComplexCLM_apply_toLp_ofReal, hker t ht]
    simp
  let sN : ℝ → BeamStateComplex P := fun t ↦
    ∑ n ∈ Finset.range N, (Complex.exp (Complex.I * (freq n : ℂ) * (t : ℂ)) * e.repr w n) • e n
  have havg_eq_int : avg T =
      ((T : ℂ))⁻¹ • ∫ t in (0 : ℝ)..T,
        Complex.exp (-Complex.I * (μ : ℂ) * (t : ℂ)) • K_c (sN t) := by
    dsimp only [avg, sN]
    have hsum_fn : (fun t : ℝ ↦ Complex.exp (-Complex.I * (μ : ℂ) * (t : ℂ)) •
        K_c (∑ n ∈ Finset.range N,
          (Complex.exp (Complex.I * (freq n : ℂ) * (t : ℂ)) * e.repr w n) • e n)) =
        fun t : ℝ ↦ ∑ n ∈ Finset.range N,
          Complex.exp (Complex.I * ((freq n - μ : ℝ) : ℂ) * (t : ℂ)) •
            (e.repr w n • K_c (e n)) := by
      ext t
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_smul, smul_smul, ← mul_assoc, ← Complex.exp_add, ← smul_smul]
      congr 2
      push_cast
      ring
    rw [hsum_fn, intervalIntegral.integral_finsetSum]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [intervalIntegral.integral_smul_const]
      simp only [smul_smul, mul_assoc]
    · intro n _
      have hce : Continuous fun t : ℝ ↦
          Complex.exp (Complex.I * ((freq n - μ : ℝ) : ℂ) * (t : ℂ)) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      exact (hce.smul continuous_const).intervalIntegrable 0 T
  have hnorm_avg : ‖avg T‖ ≤ ε / 2 := by
    rw [havg_eq_int, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hT_pos]
    have hint_bound : ‖∫ t in (0 : ℝ)..T,
        Complex.exp (-Complex.I * (μ : ℂ) * (t : ℂ)) • K_c (sN t)‖ ≤
        (ε / 2) * T := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_).trans_eq
        (by rw [sub_zero, abs_of_pos hT_pos])
      rw [uIoc_of_le hT_pos.le] at ht
      have hK0 : K_c (sN t) = -K_c (w_t t - sN t) := by
        rw [map_sub, hK_wt t ht.1.le, zero_sub, neg_neg]
      rw [norm_smul, hK0, norm_neg]
      have hexp1 : ‖Complex.exp (-Complex.I * (μ : ℂ) * (t : ℂ))‖ = 1 := by
        have hre : (-Complex.I * (μ : ℂ) * (t : ℂ)).re = 0 := by simp
        rw [Complex.norm_exp, hre, Real.exp_zero]
      rw [hexp1, one_mul]
      calc ‖K_c (w_t t - sN t)‖
          ≤ ‖K_c‖ * ‖w_t t - sN t‖ := K_c.le_opNorm _
        _ ≤ (‖K_c‖ + 1) * ‖w_t t - sN t‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ = (‖K_c‖ + 1) * ‖w - ∑ n ∈ Finset.range N, e.repr w n • e n‖ := by
            rw [htail_t t ht.1.le]
        _ ≤ ε / 2 := htail_w
    calc T⁻¹ * ‖∫ t in (0 : ℝ)..T,
          Complex.exp (-Complex.I * (μ : ℂ) * (t : ℂ)) • K_c (sN t)‖
        ≤ T⁻¹ * ((ε / 2) * T) := mul_le_mul_of_nonneg_left hint_bound (by positivity)
      _ = ε / 2 := by field_simp [hT_pos.ne']
  rw [← htarget_eq]
  calc ‖target‖
      = ‖(target - avg T) + avg T‖ := by abel_nf
    _ ≤ ‖target - avg T‖ + ‖avg T‖ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add havg_close hnorm_avg
    _ = ε := add_halves ε

/-- Predicate asserting that `z : BeamStateComplex P` is a nonzero eigenvector of the complexified
open-loop operator `A_ℂ` with purely imaginary eigenvalue `i freq`. -/
def IsComplexBeamEigenvector (z : BeamStateComplex P) : Prop :=
  z ≠ 0 ∧ ∃ (hz : z ∈ beamComplexDomain P) (freq : ℝ),
    undampedBeamComplexOp P ⟨z, (undampedBeamComplexOp_domain P).symm ▸ hz⟩ =
      (Complex.I * (freq : ℂ)) • z

/-- Characterization lemma unfolding `IsComplexBeamEigenvector`. -/
theorem isComplexBeamEigenvector_iff (z : BeamStateComplex P) :
    IsComplexBeamEigenvector P z ↔
      z ≠ 0 ∧ ∃ (hz : z ∈ beamComplexDomain P) (freq : ℝ),
        undampedBeamComplexOp P ⟨z, (undampedBeamComplexOp_domain P).symm ▸ hz⟩ =
          (Complex.I * (freq : ℂ)) • z :=
  Iff.rfl

/-- Modal observability predicate (`Asymptotic.tex`, Theorem 2, line 478): either the shaker
velocity component `v(l₀)` (`q`) is nonzero or at least one actuator inner product
`∫₀ˡ ψⱼ''(x) v(x) dx` is nonzero on the real or imaginary part of `z`. -/
def IsObservableBeamState (z : BeamStateComplex P) : Prop :=
  z.ofLp.re.1.q ≠ 0 ∨ z.ofLp.im.1.q ≠ 0 ∨
    (∃ j : Fin k, ∫ x in Ioo 0 P.l, P.secondDeriv j x * z.ofLp.re.1.v x ≠ 0) ∨
    (∃ j : Fin k, ∫ x in Ioo 0 P.l, P.secondDeriv j x * z.ofLp.im.1.v x ≠ 0)

/-- Characterization lemma unfolding `IsObservableBeamState`. -/
theorem isObservableBeamState_iff (z : BeamStateComplex P) :
    IsObservableBeamState P z ↔
      z.ofLp.re.1.q ≠ 0 ∨ z.ofLp.im.1.q ≠ 0 ∨
        (∃ j : Fin k, ∫ x in Ioo 0 P.l, P.secondDeriv j x * z.ofLp.re.1.v x ≠ 0) ∨
        (∃ j : Fin k, ∫ x in Ioo 0 P.l, P.secondDeriv j x * z.ofLp.im.1.v x ≠ 0) :=
  Iff.rfl

/-- Characterization of `IsObservableBeamState P z` as non-annihilation by `K_ℂ`. -/
theorem isObservableBeamState_iff_beamFeedbackComplexCLM_ne_zero (z : BeamStateComplex P) :
    IsObservableBeamState P z ↔ beamFeedbackComplexCLM P z ≠ 0 := by
  have hiff : ¬ IsObservableBeamState P z ↔ beamFeedbackComplexCLM P z = 0 := by
    rw [isObservableBeamState_iff]
    push Not
    constructor
    · rintro ⟨hq_re, hq_im, hv_re, hv_im⟩
      have hKre : beamFeedbackCLM P z.ofLp.re = 0 := by
        apply Subtype.ext; apply BeamAmbientSpace.ext
        · exact beamFeedbackCLM_apply_u P _
        · rw [beamFeedbackCLM_apply_v]; simp [hv_re]
        · exact beamFeedbackCLM_apply_p P _
        · rw [beamFeedbackCLM_apply_q, hq_re, mul_zero]; rfl
      have hKim : beamFeedbackCLM P z.ofLp.im = 0 := by
        apply Subtype.ext; apply BeamAmbientSpace.ext
        · exact beamFeedbackCLM_apply_u P _
        · rw [beamFeedbackCLM_apply_v]; simp [hv_im]
        · exact beamFeedbackCLM_apply_p P _
        · rw [beamFeedbackCLM_apply_q, hq_im, mul_zero]; rfl
      apply WithLp.ofLp_injective 2
      apply TauCeti.Complexification.ext
      · rw [beamFeedbackComplexCLM_ofLp_re, hKre]; rfl
      · rw [beamFeedbackComplexCLM_ofLp_im, hKim]; rfl
    · intro hK0
      have hKre : beamFeedbackCLM P z.ofLp.re = 0 := by
        have h1 := congrArg (fun w : BeamStateComplex P ↦ w.ofLp.re) hK0
        rw [beamFeedbackComplexCLM_ofLp_re] at h1
        exact h1
      have hKim : beamFeedbackCLM P z.ofLp.im = 0 := by
        have h1 := congrArg (fun w : BeamStateComplex P ↦ w.ofLp.im) hK0
        rw [beamFeedbackComplexCLM_ofLp_im] at h1
        exact h1
      have h_re_inner : ⟪beamFeedbackCLM P z.ofLp.re, z.ofLp.re⟫_ℝ = 0 := by
        rw [hKre, inner_zero_left]
      have h_im_inner : ⟪beamFeedbackCLM P z.ofLp.im, z.ofLp.im⟫_ℝ = 0 := by
        rw [hKim, inner_zero_left]
      rw [inner_beamFeedbackCLM] at h_re_inner h_im_inner
      simp_rw [mul_assoc, ← sq] at h_re_inner h_im_inner
      have hq_re : z.ofLp.re.1.q = 0 := by
        let f : Fin k → ℝ := fun j ↦ P.alpha j *
          (∫ x in Ioo 0 P.l, P.secondDeriv j x * z.ofLp.re.1.v x) ^ 2
        have hsum : 0 ≤ ∑ j : Fin k, f j :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.alpha_pos j).le (sq_nonneg _)
        have hqnn : 0 ≤ P.alpha0 * z.ofLp.re.1.q ^ 2 := mul_nonneg P.alpha0_pos.le (sq_nonneg _)
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
          change -(∑ j : Fin k, f j) - P.alpha0 * z.ofLp.re.1.q ^ 2 = 0 at h_re_inner
          linarith only [h_re_inner, hsum, hqnn])).resolve_left P.alpha0_pos.ne')
      have hq_im : z.ofLp.im.1.q = 0 := by
        let f : Fin k → ℝ := fun j ↦ P.alpha j *
          (∫ x in Ioo 0 P.l, P.secondDeriv j x * z.ofLp.im.1.v x) ^ 2
        have hsum : 0 ≤ ∑ j : Fin k, f j :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.alpha_pos j).le (sq_nonneg _)
        have hqnn : 0 ≤ P.alpha0 * z.ofLp.im.1.q ^ 2 := mul_nonneg P.alpha0_pos.le (sq_nonneg _)
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
          change -(∑ j : Fin k, f j) - P.alpha0 * z.ofLp.im.1.q ^ 2 = 0 at h_im_inner
          linarith only [h_im_inner, hsum, hqnn])).resolve_left P.alpha0_pos.ne')
      refine ⟨hq_re, hq_im, fun j ↦ ?_, fun j ↦ ?_⟩
      · let f : Fin k → ℝ := fun i ↦ P.alpha i *
          (∫ x in Ioo 0 P.l, P.secondDeriv i x * z.ofLp.re.1.v x) ^ 2
        have hle : f j ≤ ∑ i : Fin k, f i :=
          Finset.single_le_sum (f := f) (fun i _ ↦ mul_nonneg (P.alpha_pos i).le (sq_nonneg _))
            (Finset.mem_univ j)
        have hge : 0 ≤ f j := mul_nonneg (P.alpha_pos j).le (sq_nonneg _)
        have hqnn : 0 ≤ P.alpha0 * z.ofLp.re.1.q ^ 2 := mul_nonneg P.alpha0_pos.le (sq_nonneg _)
        have hfj0 : f j = 0 := by
          change -(∑ i : Fin k, f i) - P.alpha0 * z.ofLp.re.1.q ^ 2 = 0 at h_re_inner
          linarith only [h_re_inner, hle, hge, hqnn]
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hfj0).resolve_left (P.alpha_pos j).ne')
      · let f : Fin k → ℝ := fun i ↦ P.alpha i *
          (∫ x in Ioo 0 P.l, P.secondDeriv i x * z.ofLp.im.1.v x) ^ 2
        have hle : f j ≤ ∑ i : Fin k, f i :=
          Finset.single_le_sum (f := f) (fun i _ ↦ mul_nonneg (P.alpha_pos i).le (sq_nonneg _))
            (Finset.mem_univ j)
        have hge : 0 ≤ f j := mul_nonneg (P.alpha_pos j).le (sq_nonneg _)
        have hqnn : 0 ≤ P.alpha0 * z.ofLp.im.1.q ^ 2 := mul_nonneg P.alpha0_pos.le (sq_nonneg _)
        have hfj0 : f j = 0 := by
          change -(∑ i : Fin k, f i) - P.alpha0 * z.ofLp.im.1.q ^ 2 = 0 at h_im_inner
          linarith only [h_im_inner, hle, hge, hqnn]
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hfj0).resolve_left (P.alpha_pos j).ne')
  exact not_iff_not.mp (by simpa using hiff)

/-- **Theorem 2 (`Asymptotic.tex`, ``, lines 477–479, sharp eigenvector-observability
form):** If every nonzero eigenvector `z` of the complexified open-loop operator `A_ℂ` satisfies
the modal observability condition `IsObservableBeamState P z` (either `v(l₀) ≠ 0` or
`∫₀ˡ ψⱼ''(x) v(x) dx ≠ 0` for some `j`), then the closed-loop `C₀`-semigroup
`{\tilde{S}(t)}_{t ≥ 0}` is strongly asymptotically stable on `X₀`. -/
theorem isStronglyStable_dampedBeamSemigroup_of_eigenvector_observable
    (hobs : ∀ z : BeamStateComplex P, IsComplexBeamEigenvector P z → IsObservableBeamState P z) :
    (dampedBeamSemigroup P).toStronglyContinuousSemigroup.IsStronglyStable := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isStronglyStable_iff]
  intro ξ₀
  refine tendsto_dampedBeamSemigroup_zero_of_omegaLimit_subset_zero P ξ₀ ?_
  intro ζ hζ
  rw [Set.mem_singleton_iff]
  obtain ⟨e, freq, hfreq_ne, hdom, heig⟩ := exists_hilbertBasis_undampedBeamComplexOp P
  have horbit_ker : ∀ t : ℝ, 0 ≤ t →
      beamFeedbackCLM P
        ((undampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator t ζ) = 0 := by
    intro t ht
    rw [← dampedBeamSemigroup_eq_undamped_of_mem_dampedBeamOmegaLimit P ξ₀ hζ ht]
    exact beamFeedbackCLM_eq_zero_of_mem_dampedBeamOmegaLimit P ξ₀ hζ ht
  have hw0 : toComplexState P ζ = 0 := by
    refine hilbertBasis_ext e fun n ↦ ?_
    rw [inner_zero_right]
    let z_μ := eigenspaceProj P e freq hfreq_ne hdom heig (freq n) (toComplexState P ζ)
    have hK_zμ : beamFeedbackComplexCLM P z_μ = 0 :=
      eigenspaceProj_mem_ker_feedback_of_orbit_ker P e freq hfreq_ne hdom heig horbit_ker (freq n)
    have hzμ0 : z_μ = 0 := by
      by_contra hne
      have heig_vec : IsComplexBeamEigenvector P z_μ :=
        ⟨hne, eigenspaceProj_mem_domain P e freq hfreq_ne hdom heig (freq n) (toComplexState P ζ),
          freq n,
          undampedBeamComplexOp_eigenspaceProj P e freq hfreq_ne hdom heig (freq n)
            (toComplexState P ζ)⟩
      exact (isObservableBeamState_iff_beamFeedbackComplexCLM_ne_zero P z_μ).mp
        (hobs z_μ heig_vec) hK_zμ
    exact inner_basis_eq_zero_of_eigenspaceProj_eq_zero P e freq hfreq_ne hdom heig (freq n)
      (toComplexState P ζ) hzμ0 rfl
  exact toComplexState_injective P (hw0.trans (by simp [toComplexState]))

/-- **Theorem 2 (`Asymptotic.tex`, ``, lines 477–479, simple-spectrum form):** If
an orthonormal eigenbasis `{e_n}_{n ∈ ℕ}` of `A_ℂ` has distinct eigenvalues
(`Function.Injective freq`) and each basis eigenvector satisfies `IsObservableBeamState P (e n)`,
then the closed-loop `C₀`-semigroup `{\tilde{S}(t)}_{t ≥ 0}` is strongly asymptotically stable on
`X₀`. -/
theorem isStronglyStable_dampedBeamSemigroup_of_simple_spectrum
    (e : HilbertBasis ℕ ℂ (BeamStateComplex P))
    (freq : ℕ → ℝ)
    (hdom : ∀ n : ℕ, e n ∈ beamComplexDomain P)
    (heig : ∀ n : ℕ, undampedBeamComplexOp P ⟨e n, (undampedBeamComplexOp_domain P).symm ▸ hdom n⟩ =
      (Complex.I * (freq n : ℂ)) • e n)
    (hsimp : Function.Injective freq)
    (hobs : ∀ n : ℕ, IsObservableBeamState P (e n)) :
    (dampedBeamSemigroup P).toStronglyContinuousSemigroup.IsStronglyStable := by
  refine isStronglyStable_dampedBeamSemigroup_of_eigenvector_observable P ?_
  rintro z ⟨hz_ne, hz_dom, μ, hz_eig⟩
  have hcoeff_zero : ∀ n : ℕ, freq n ≠ μ → ⟪e n, z⟫_ℂ = 0 := by
    intro n hne
    have h1 : (Complex.I * (μ : ℂ)) * ⟪e n, z⟫_ℂ =
        ⟪e n, undampedBeamComplexOp P ⟨z, (undampedBeamComplexOp_domain P).symm ▸ hz_dom⟩⟫_ℂ := by
      rw [hz_eig, inner_smul_right]
    have h2 : ⟪e n, undampedBeamComplexOp P ⟨z, (undampedBeamComplexOp_domain P).symm ▸ hz_dom⟩⟫_ℂ =
        (Complex.I * (freq n : ℂ)) * ⟪e n, z⟫_ℂ := by
      have hen_re_dom : (e n).ofLp.re ∈ (undampedBeamOp P).domain := by
        rw [undampedBeamOp_domain]
        exact ((mem_beamComplexDomain_iff P (e n)).mp (hdom n)).1
      have hen_im_dom : (e n).ofLp.im ∈ (undampedBeamOp P).domain := by
        rw [undampedBeamOp_domain]
        exact ((mem_beamComplexDomain_iff P (e n)).mp (hdom n)).2
      have hz_re_dom : z.ofLp.re ∈ (undampedBeamOp P).domain := by
        rw [undampedBeamOp_domain]
        exact ((mem_beamComplexDomain_iff P z).mp hz_dom).1
      have hz_im_dom : z.ofLp.im ∈ (undampedBeamOp P).domain := by
        rw [undampedBeamOp_domain]
        exact ((mem_beamComplexDomain_iff P z).mp hz_dom).2
      have hre_sk := inner_undampedBeamOp_skew P
        ⟨(e n).ofLp.re, hen_re_dom⟩ ⟨z.ofLp.re, hz_re_dom⟩
      have him_sk := inner_undampedBeamOp_skew P
        ⟨(e n).ofLp.im, hen_im_dom⟩ ⟨z.ofLp.im, hz_im_dom⟩
      have hri_sk := inner_undampedBeamOp_skew P
        ⟨(e n).ofLp.re, hen_re_dom⟩ ⟨z.ofLp.im, hz_im_dom⟩
      have hir_sk := inner_undampedBeamOp_skew P
        ⟨(e n).ofLp.im, hen_im_dom⟩ ⟨z.ofLp.re, hz_re_dom⟩
      have hen_re : undampedBeamOp P ⟨(e n).ofLp.re, hen_re_dom⟩ =
          -(freq n • (e n).ofLp.im) := by
        have h := congrArg (fun q : BeamStateComplex P ↦ q.ofLp.re) (heig n)
        rw [undampedBeamComplexOp_apply_re, WithLp.ofLp_smul,
          TauCeti.Complexification.smul_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im] at h
        dsimp only at h
        simpa [neg_smul] using h
      have hen_im : undampedBeamOp P ⟨(e n).ofLp.im, hen_im_dom⟩ =
          freq n • (e n).ofLp.re := by
        have h := congrArg (fun q : BeamStateComplex P ↦ q.ofLp.im) (heig n)
        rw [undampedBeamComplexOp_apply_im, WithLp.ofLp_smul,
          TauCeti.Complexification.smul_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im] at h
        dsimp only at h
        simpa using h
      rw [hen_re, inner_neg_left, real_inner_smul_left] at hre_sk
      rw [hen_im, real_inner_smul_left] at him_sk
      rw [hen_re, inner_neg_left, real_inner_smul_left] at hri_sk
      rw [hen_im, real_inner_smul_left] at hir_sk
      dsimp only at hre_sk him_sk hri_sk hir_sk
      apply Complex.ext
      · rw [WithLp.complexification_re_inner, undampedBeamComplexOp_apply_re,
          undampedBeamComplexOp_apply_im]
        have h_rhs : ((Complex.I * (freq n : ℂ)) * ⟪e n, z⟫_ℂ).re =
            -(freq n * (⟪e n, z⟫_ℂ).im) := by
          simp [Complex.mul_re]
        rw [h_rhs, WithLp.complexification_im_inner]
        dsimp only
        linarith
      · rw [WithLp.complexification_im_inner, undampedBeamComplexOp_apply_re,
          undampedBeamComplexOp_apply_im]
        have h_rhs : ((Complex.I * (freq n : ℂ)) * ⟪e n, z⟫_ℂ).im =
            freq n * (⟪e n, z⟫_ℂ).re := by
          simp [Complex.mul_im]
        rw [h_rhs, WithLp.complexification_re_inner]
        dsimp only
        linarith
    have hdiff : (Complex.I * ((μ - freq n : ℝ) : ℂ)) * ⟪e n, z⟫_ℂ = 0 := by
      have h12 : (Complex.I * (μ : ℂ)) * ⟪e n, z⟫_ℂ = (Complex.I * (freq n : ℂ)) * ⟪e n, z⟫_ℂ :=
        h1.trans h2
      push_cast
      linear_combination h12
    have hfac : Complex.I * ((μ - freq n : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne)))
    exact (mul_eq_zero.mp hdiff).resolve_left hfac
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ⟪e n₀, z⟫_ℂ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hz_ne (hilbertBasis_ext e fun n ↦ by rw [inner_zero_right]; exact hall n)
  have hfreqn₀ : freq n₀ = μ := by
    by_contra hne
    exact hn₀ (hcoeff_zero n₀ hne)
  have hz_eq : z = ⟪e n₀, z⟫_ℂ • e n₀ := by
    refine hilbertBasis_ext e fun n ↦ ?_
    rw [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal n n₀]
    split_ifs with hnn₀
    · subst hnn₀; rw [mul_one]
    · rw [mul_zero]
      exact hcoeff_zero n fun hfreqn ↦ hnn₀ (hsimp (hfreqn.trans hfreqn₀.symm))
  rw [isObservableBeamState_iff_beamFeedbackComplexCLM_ne_zero, hz_eq, map_smul]
  exact smul_ne_zero hn₀
    ((isObservableBeamState_iff_beamFeedbackComplexCLM_ne_zero P (e n₀)).mp (hobs n₀))

end ModalBohrAndTheorem2

end

end Papers.arxiv_2105_08439

end
