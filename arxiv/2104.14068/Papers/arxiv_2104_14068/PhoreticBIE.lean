module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Kohl, Eduardo Corona, Vani Cheruvu,
   Shravan Veerapaneni, "Fast and accurate solvers for simulating Janus particle suspensions in
   Stokes flow", arXiv:2104.14068 (v1), https://arxiv.org/abs/2104.14068. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Electromagnetism.DipoleKernel
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SolidHarmonics
public import Papers.arxiv_2104_14068.Defs

import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Phoretic Particles: Concentration BVP, Annulus Compatibility, and Stokes Slip BIE

Formalizes Section 6.1–6.2 (`phoretic.tex:6-122`) of `arXiv:2104.14068v1` under standard Lean
axioms: chemical concentration Neumann BVP (`IsPhoreticConcentrationBVP`), smooth concentric
annulus divergence theorem and compatibility (`annulus_divVec_eq_sphereIntegrals`,
`phoretic_annulus_compatibility`, `confiningShell_mean_flux`), tangential slip velocity
(`phoreticSlipVelocity`), rigid-body Stokes slip problem (`IsPhoreticStokesSolution`), completion
flows (`shellCompletionV`, `particleCompletionV`), and `StokesBIEsystem_Phoretic`.

## Source correspondence & errata

* `phoretic.tex:6-122` (`eq:concentration`, `eq:governing`, `eq:Phoretic_u`,
  `eq:forcetorqueconstraints`, `StokesBIEsystem_Phoretic`), `phoretic.tex:146`.
* `phoretic.tex:18`: trailing `= 0` fails for nonzero total particle flux; Gauss–Green gives
  `∫_{Γ_∞} A_∞ + ∑ k, ∫_{Γ_k} A_k = 0`.
* `phoretic.tex:146`: prescribes `+` sign in `A_∞ = +(4π R_∞²)⁻¹ ∑ k, ∫_{Γ_k} A_k` opposite to
  the outward-normal compatibility `∫_{Γ_∞} A_∞ + ∑ k, ∫_{Γ_k} A_k = 0`; repaired in
  `confiningShell_mean_flux`.
* `phoretic.tex:102`: writes `∫_{Γ_k} μ × (x - c^k)` opposite to `phoretic.tex:37, 94`; repaired
  in `stokesBIE_H`.
* `phoretic.tex:108-109`: writes `∓(1/2) I` in rows 1 and 2 of `StokesBIEsystem_Phoretic`; with
  `stressletKernel` and outward normals `R_∞⁻¹ • y` / `particleNormal`, the fluid-side limits
  give `+(1/2) I` on `Γ_∞` and `-(1/2) I` on `Γ_k`, repaired in `phoreticStokesBIEOp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductGeometry InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
open TauCeti.PDE
open scoped ContDiff Gradient Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma integrable_toSphere_of_continuous {F : Type*} [NormedAddCommGroup F]
    {f : S² → F} (hf : Continuous f) :
    Integrable f (volume : Measure ℝ³).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_on_sphere_param {F : Type*} [TopologicalSpace F] {r : ℝ} (hr : 0 ≤ r)
    {f : ℝ³ → F} (hf : ContinuousOn f (Metric.sphere (0 : ℝ³) r)) :
    Continuous (fun z : S² ↦ f (0 + r • (z : ℝ³))) :=
  hf.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul r))
    fun z ↦ by simp [norm_smul, Real.norm_of_nonneg hr, norm_eq_of_mem_sphere z]

private lemma setIntegral_eq_zero_of_forall {s : Set ℝ³} (hs : MeasurableSet s) {f : ℝ³ → ℝ}
    (hf : ∀ x ∈ s, f x = 0) : ∫ x in s, f x = 0 := by
  rw [setIntegral_congr_fun hs hf, integral_zero]

/-! ### Concentration Neumann BVP and Smooth Annulus Compatibility -/

section ConcentrationBVP

/-- Chemical concentration Neumann BVP (`eq:concentration`, `phoretic.tex:10-18`). -/
def IsPhoreticConcentrationBVP {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (rInf : Option ℝ) (A : Fin M → ℝ³ → ℝ) (AInf : ℝ) (C : ℝ³ → ℝ) : Prop :=
  ContDiffOn ℝ 2 C (exteriorDomain c r rInf) ∧ (∀ x ∈ exteriorDomain c r rInf, Δ C x = 0) ∧
    rInf.elim (Tendsto C (Filter.cocompact ℝ³) (𝓝 0))
      (fun RInf ↦ ∀ x ∈ confiningShell (some RInf), ⟪∇ C x, RInf⁻¹ • x⟫_ℝ = AInf) ∧
    (∀ k x, x ∈ particleSurface (c k) (r k) → ⟪∇ C x, particleNormal (c k) (r k) x⟫_ℝ = -(A k x))

theorem isPhoreticConcentrationBVP_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (rInf : Option ℝ) (A : Fin M → ℝ³ → ℝ) (AInf : ℝ) (C : ℝ³ → ℝ) :
    IsPhoreticConcentrationBVP c r rInf A AInf C =
      (ContDiffOn ℝ 2 C (exteriorDomain c r rInf) ∧ (∀ x ∈ exteriorDomain c r rInf, Δ C x = 0) ∧
        rInf.elim (Tendsto C (Filter.cocompact ℝ³) (𝓝 0))
          (fun RInf ↦ ∀ x ∈ confiningShell (some RInf), ⟪∇ C x, RInf⁻¹ • x⟫_ℝ = AInf) ∧
        (∀ k x, x ∈ particleSurface (c k) (r k) →
          ⟪∇ C x, particleNormal (c k) (r k) x⟫_ℝ = -(A k x))) := by
  rw [IsPhoreticConcentrationBVP]

/-- Open spherical shell annulus `{x : ℝ³ | R < ‖x‖ ∧ ‖x‖ < R_big}`. -/
def annulusDomain (R R_big : ℝ) : Set ℝ³ := {x : ℝ³ | R < ‖x‖ ∧ ‖x‖ < R_big}

theorem annulusDomain_def (R R_big : ℝ) :
    annulusDomain R R_big = {x : ℝ³ | R < ‖x‖ ∧ ‖x‖ < R_big} := by rw [annulusDomain]

theorem isOpen_annulusDomain (R R_big : ℝ) : IsOpen (annulusDomain R R_big) := by
  rw [annulusDomain_def]
  exact (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

theorem closure_annulusDomain {R R_big : ℝ} (hR : 0 < R) (hRb : R < R_big) :
    closure (annulusDomain R R_big) = {x : ℝ³ | R ≤ ‖x‖ ∧ ‖x‖ ≤ R_big} := by
  refine Subset.antisymm (closure_minimal (fun x hx ↦ by
    rw [annulusDomain_def] at hx; exact ⟨hx.1.le, hx.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))) fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]; intro ε hε
  let s : ℝ := (R + R_big) / 2
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hx_pos : 0 < ‖x‖ := hR.trans_le hx.1
  let t : ℝ := min (1 / 2) (ε / (2 * (‖x‖ + s)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have hα_pos : 0 < 1 - t + t * (s / ‖x‖) := by
    have : t ≤ 1 / 2 := min_le_left _ _
    have : 0 ≤ t * (s / ‖x‖) := by positivity
    linarith
  refine ⟨(1 - t + t * (s / ‖x‖)) • x, ?_, ?_⟩
  · rw [annulusDomain_def, mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hα_pos.le,
      show (1 - t + t * (s / ‖x‖)) * ‖x‖ = (1 - t) * ‖x‖ + t * s by field_simp [hx_pos.ne']]
    constructor <;> nlinarith [hx.1, hx.2, min_le_left (1 / 2) (ε / (2 * (‖x‖ + s))),
      show R < s by dsimp [s]; linarith, show s < R_big by dsimp [s]; linarith]
  · rw [dist_eq_norm, show x - (1 - t + t * (s / ‖x‖)) • x = (t * (1 - s / ‖x‖)) • x by module,
      norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos, mul_assoc,
      show |1 - s / ‖x‖| * ‖x‖ = |‖x‖ - s| by
        rw [← abs_of_pos hx_pos, ← abs_mul, abs_of_pos hx_pos]; congr 1; field_simp [hx_pos.ne']]
    have hbd : |‖x‖ - s| ≤ ‖x‖ + s :=
      (abs_sub _ _).trans_eq (by rw [abs_of_pos hx_pos, abs_of_pos hs_pos])
    have hle : t * |‖x‖ - s| ≤ ε / 2 :=
      (mul_le_mul (min_le_right (1 / 2) (ε / (2 * (‖x‖ + s)))) hbd (abs_nonneg _)
        (by positivity)).trans_eq (show (ε / (2 * (‖x‖ + s))) * (‖x‖ + s) = ε / 2 by
          field_simp [hs_pos.ne', hx_pos.ne'])
    linarith

theorem frontier_annulusDomain {R R_big : ℝ} (hR : 0 < R) (hRb : R < R_big) :
    frontier (annulusDomain R R_big) =
      Metric.sphere (0 : ℝ³) R ∪ Metric.sphere (0 : ℝ³) R_big := by
  rw [frontier, closure_annulusDomain hR hRb, (isOpen_annulusDomain R R_big).interior_eq,
    annulusDomain_def]
  ext x; simp only [Set.mem_sdiff, mem_union, Metric.mem_sphere, dist_zero_right]
  refine ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ by_contra fun hne ↦ by
    push Not at hne; exact hn ⟨lt_of_le_of_ne h1 (Ne.symm hne.1), lt_of_le_of_ne h2 hne.2⟩, ?_⟩
  rintro (h | h)
  · exact ⟨⟨h.symm.le, h.le.trans hRb.le⟩, fun ⟨hlt, _⟩ ↦ by linarith⟩
  · exact ⟨⟨hRb.le.trans h.symm.le, h.le⟩, fun ⟨_, hlt⟩ ↦ by linarith⟩

theorem isSmoothBoundedDomain_annulusDomain {R R_big : ℝ} (hR : 0 < R) (hRb : R < R_big) :
    IsSmoothBoundedDomain (annulusDomain R R_big) := by
  let φ : ℝ³ → ℝ := fun x ↦ (‖x‖ ^ 2 - R ^ 2) * (‖x‖ ^ 2 - R_big ^ 2)
  have hsub : annulusDomain R R_big = {x | φ x < 0} := by
    ext x; rw [annulusDomain_def, mem_ofPred_eq, mem_ofPred_eq]
    have hRRb : R ^ 2 < R_big ^ 2 := by nlinarith
    exact ⟨fun ⟨h1, h2⟩ ↦ mul_neg_of_pos_of_neg (by nlinarith) (by nlinarith [norm_nonneg x]),
      fun h ↦ by rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        [exact ⟨by nlinarith [norm_nonneg x], by nlinarith [norm_nonneg x]⟩; linarith]⟩
  have hbdd : Bornology.IsBounded (annulusDomain R R_big) :=
    (Metric.isBounded_ball (x := (0 : ℝ³)) (r := R_big)).subset fun x hx ↦ by
      rw [annulusDomain_def] at hx; simpa [Metric.mem_ball, dist_zero_right] using hx.2
  rw [hsub]
  refine isSmoothBoundedDomain_of_sublevel (hsub ▸ hbdd)
    (((contDiff_id.norm_sq ℝ).sub contDiff_const).mul
      ((contDiff_id.norm_sq ℝ).sub contDiff_const)) fun x hx ↦ ?_
  have hgn : HasFDerivAt (fun y : ℝ³ ↦ ‖y‖ ^ 2) (toDual ℝ ℝ³ ((2 : ℝ) • x)) x := by
    simpa using (TauCeti.hasGradientAt_norm_sq_sub (0 : ℝ³) x).hasFDerivAt
  have hgp : gradient φ x = (2 * (2 * ‖x‖ ^ 2 - R ^ 2 - R_big ^ 2)) • x := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr
      (((hgn.sub (hasFDerivAt_const (R ^ 2) x)).mul
        (hgn.sub (hasFDerivAt_const (R_big ^ 2) x))).congr_fderiv ?_)).gradient
    ext w; simp [toDual_apply_apply]; ring
  rw [hgp]
  rcases mul_eq_zero.mp hx with h0 | h0 <;>
    exact smul_ne_zero (by have := sub_eq_zero.mp h0; nlinarith) (norm_ne_zero_iff.mp fun hz ↦ by
      have := sub_eq_zero.mp h0; rw [hz, zero_pow two_ne_zero] at this; nlinarith)

private def annulusDefiningFun (R R_big : ℝ) (x : ℝ³) : ℝ :=
  (‖x‖ ^ 2 - R ^ 2) * (R_big ^ 2 - ‖x‖ ^ 2) *
    (((R_big ^ 2 - ‖x‖ ^ 2) / (2 * R) + (‖x‖ ^ 2 - R ^ 2) / (2 * R_big)) /
      (R_big ^ 2 - R ^ 2) ^ 2)

private lemma contDiff_annulusDefiningFun (R R_big : ℝ) :
    ContDiff ℝ ∞ (annulusDefiningFun R R_big) := by
  have hn : ContDiff ℝ ∞ (fun x : ℝ³ ↦ ‖x‖ ^ 2) := contDiff_id.norm_sq ℝ
  exact (((hn.sub contDiff_const).mul (contDiff_const.sub hn)).mul
    ((((contDiff_const.sub hn).div_const _).add
      ((hn.sub contDiff_const).div_const _)).div_const _))

private lemma gradient_annulusDefiningFun_boundary {R R_big : ℝ} (hR : 0 < R) (hRb : R < R_big)
    {x : ℝ³} :
    (‖x‖ = R → gradient (annulusDefiningFun R R_big) x = R⁻¹ • x) ∧
      (‖x‖ = R_big → gradient (annulusDefiningFun R R_big) x = -(R_big⁻¹ • x)) := by
  let a := R ^ 2; let b := R_big ^ 2; let c := (b - a) ^ 2
  let w : ℝ → ℝ := fun s ↦ ((b - s) / (2 * R) + (s - a) / (2 * R_big)) / c
  let w' : ℝ := (-(1 / (2 * R)) + 1 / (2 * R_big)) / c
  have h1 : HasDerivAt (fun s : ℝ ↦ s - a) 1 (‖x‖ ^ 2) := (hasDerivAt_id _).sub_const _
  have h2 : HasDerivAt (fun s : ℝ ↦ b - s) (-1) (‖x‖ ^ 2) := (hasDerivAt_id _).const_sub b
  have h12 : HasDerivAt (fun s ↦ (s - a) * (b - s)) ((b - ‖x‖ ^ 2) - (‖x‖ ^ 2 - a))
      (‖x‖ ^ 2) := by convert h1.mul h2 using 1; ring
  have hw : HasDerivAt w w' (‖x‖ ^ 2) :=
    (((h2.div_const (2 * R)).add (h1.div_const (2 * R_big))).div_const c).congr_deriv
      (by dsimp [w']; ring)
  have hgn : HasGradientAt (fun y : ℝ³ ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : ℝ³) x
  have hgrad : gradient (annulusDefiningFun R R_big) x =
      (2 * (((b - ‖x‖ ^ 2) - (‖x‖ ^ 2 - a)) * w (‖x‖ ^ 2) +
        (‖x‖ ^ 2 - a) * (b - ‖x‖ ^ 2) * w')) • x := by
    have hcomp := (h12.mul hw).comp_hasGradientAt (g := fun y : ℝ³ ↦ ‖y‖ ^ 2) hgn
    have heq : annulusDefiningFun R R_big =
        ((fun s ↦ (s - a) * (b - s)) * w) ∘ fun y : ℝ³ ↦ ‖y‖ ^ 2 := funext fun _ ↦ rfl
    rw [heq, hcomp.gradient, smul_smul, mul_comm _ 2]
  have hne : R_big ^ 2 - R ^ 2 ≠ 0 := by nlinarith
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [hgrad, hx]; congr 1; dsimp [a, b, c, w, w']
    field_simp [hne, hR.ne', (hR.trans hRb).ne']; ring
  · rw [hgrad, hx, ← neg_smul]; congr 1; dsimp [a, b, c, w, w']
    field_simp [hne, hR.ne', (hR.trans hRb).ne']; ring

/-- Gauss–Green divergence theorem on an annulus `R < ‖x‖ < R_big`. -/
theorem annulus_divVec_eq_sphereIntegrals {R R_big : ℝ} (hR : 0 < R) (hRb : R < R_big)
    {U : Set ℝ³} (hU : IsOpen U) (hsub : closure (annulusDomain R R_big) ⊆ U)
    {F : ℝ³ → ℝ³} (hF : ContDiffOn ℝ 1 F U) :
    ∫ x in annulusDomain R R_big, divVec F x =
      sphereIntegral 0 R (fun x ↦ -⟪F x, R⁻¹ • x⟫_ℝ) +
        sphereIntegral 0 R_big (fun x ↦ ⟪F x, R_big⁻¹ • x⟫_ℝ) := by
  have hD := isSmoothBoundedDomain_annulusDomain hR hRb
  have hRb_pos : 0 < R_big := hR.trans hRb
  obtain ⟨G, hG_cd, -, -, -, hG_ev⟩ :=
    hF.exists_contDiff_eventuallyEq_on_isCompact hD.isCompact_closure hU hsub
  have hpos : ∀ x ∈ annulusDomain R R_big, 0 < annulusDefiningFun R R_big x := fun x hx ↦ by
    rw [annulusDomain_def] at hx
    have h1 : 0 < ‖x‖ ^ 2 - R ^ 2 := by nlinarith [hx.1]
    have h2 : 0 < R_big ^ 2 - ‖x‖ ^ 2 := by nlinarith [hx.2, norm_nonneg x]
    have h3 : 0 < (R_big ^ 2 - R ^ 2) ^ 2 := pow_pos (by nlinarith) 2
    dsimp [annulusDefiningFun]; positivity
  have hz : ∀ x ∈ frontier (annulusDomain R R_big),
      annulusDefiningFun R R_big x = 0 := fun x hx ↦ by
    rw [frontier_annulusDomain hR hRb] at hx
    rcases hx with h | h <;> rw [Metric.mem_sphere, dist_zero_right] at h <;>
      simp [annulusDefiningFun, h]
  have hgrad1 : ∀ x ∈ frontier (annulusDomain R R_big),
      ‖gradient (annulusDefiningFun R R_big) x‖ = 1 := fun x hx ↦ by
    rw [frontier_annulusDomain hR hRb] at hx
    rcases hx with h | h <;> rw [Metric.mem_sphere, dist_zero_right] at h
    · rw [(gradient_annulusDefiningFun_boundary hR hRb).1 h, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR.le), h, inv_mul_cancel₀ hR.ne']
    · rw [(gradient_annulusDefiningFun_boundary hR hRb).2 h, norm_neg, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hRb_pos.le), h, inv_mul_cancel₀ hRb_pos.ne']
  have hgg := TauCeti.PDE.gaussGreen_smoothDomain (by decide : 2 ≤ 3) hD
    (contDiff_annulusDefiningFun R R_big) hpos hz hgrad1 hG_cd
  have hdiv : ∫ x in annulusDomain R R_big, divVec F x =
      ∫ x in annulusDomain R R_big, divVec G x := by
    refine setIntegral_congr_fun (isOpen_annulusDomain R R_big).measurableSet fun x hx ↦ ?_
    have hFd := (hF.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds (hsub (subset_closure hx)))
    rw [divVec_eq_sum_single hFd, divVec_eq_sum_single (hG_cd.differentiable (by simp) x)]
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (fun L : ℝ³ →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
        ((hG_ev x (subset_closure hx)).symm.fun_comp (fun v : ℝ³ ↦ v i)).fderiv_eq
  rw [hdiv, hgg, surfaceMeasure_def, frontier_annulusDomain hR hRb]
  have hG_cont : Continuous (fun x ↦ ⟪G x, gradient (annulusDefiningFun R R_big) x⟫_ℝ) :=
    hG_cd.continuous.inner ((InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp
      ((contDiff_annulusDefiningFun R R_big).continuous_fderiv (by simp)))
  have hI : ∀ r : ℝ, 0 < r →
      IntegrableOn (fun x ↦ ⟪G x, gradient (annulusDefiningFun R R_big) x⟫_ℝ)
        (Metric.sphere (0 : ℝ³) r) (μHE[2] : Measure ℝ³) := fun r hr ↦ by
    have hfin : (μHE[2] : Measure ℝ³) (Metric.sphere (0 : ℝ³) r) < ⊤ := by
      have h := TauCeti.euclideanHausdorffMeasure_sphere (0 : ℝ³) hr
      rw [show Module.finrank ℝ ℝ³ - 1 = 2 by simp] at h; rw [h]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) Metric.isBounded_ball.measure_lt_top)
        (ENNReal.pow_lt_top ENNReal.coe_lt_top)
    have hfm : IsFiniteMeasure ((μHE[2] : Measure ℝ³).restrict (Metric.sphere (0 : ℝ³) r)) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
    obtain ⟨C, hC⟩ :=
      (isCompact_sphere (0 : ℝ³) r).exists_bound_of_continuousOn hG_cont.continuousOn
    exact Integrable.of_bound
      (hG_cont.continuousOn.aestronglyMeasurable isClosed_sphere.measurableSet) C
      (by filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with x hx; exact hC x hx)
  have hdisj : Disjoint (Metric.sphere (0 : ℝ³) R) (Metric.sphere (0 : ℝ³) R_big) :=
    Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at h1 h2; linarith
  change -(∫ x in Metric.sphere (0 : ℝ³) R ∪ Metric.sphere (0 : ℝ³) R_big,
      ⟪G x, gradient (annulusDefiningFun R R_big) x⟫_ℝ ∂(μHE[2] : Measure ℝ³)) = _
  rw [setIntegral_union hdisj isClosed_sphere.measurableSet (hI R hR) (hI R_big hRb_pos), neg_add]
  have hbd : ∀ r : ℝ, 0 < r → ∀ (φ : ℝ³ → ℝ),
      (∀ x ∈ Metric.sphere (0 : ℝ³) r,
        -(⟪G x, gradient (annulusDefiningFun R R_big) x⟫_ℝ) = φ x) →
      -(∫ x in Metric.sphere (0 : ℝ³) r,
        ⟪G x, gradient (annulusDefiningFun R R_big) x⟫_ℝ ∂(μHE[2] : Measure ℝ³)) =
      sphereIntegral 0 r φ := fun r hr φ hpt ↦ by
    rw [← integral_neg, setIntegral_congr_fun isClosed_sphere.measurableSet hpt,
      TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one 2 0 hr φ, sphereIntegral_def]
    congr 1
    have hmeas := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := ℝ³)
    rw [show Module.finrank ℝ ℝ³ - 1 = 2 by simp] at hmeas
    rw [hmeas, (MeasurableEmbedding.subtype_coe
      (isClosed_sphere (x := (0 : ℝ³)) (ε := 1)).measurableSet).integral_map]
  rw [hbd R hR (fun x ↦ -⟪F x, R⁻¹ • x⟫_ℝ) (fun x hx ↦ by
      have hxcl := frontier_subset_closure
        (by rw [frontier_annulusDomain hR hRb]; exact Or.inl hx)
      rw [Metric.mem_sphere, dist_zero_right] at hx
      rw [(hG_ev x hxcl).eq_of_nhds, (gradient_annulusDefiningFun_boundary hR hRb).1 hx]),
    hbd R_big hRb_pos (fun x ↦ ⟪F x, R_big⁻¹ • x⟫_ℝ) (fun x hx ↦ by
      have hxcl := frontier_subset_closure
        (by rw [frontier_annulusDomain hR hRb]; exact Or.inr hx)
      rw [Metric.mem_sphere, dist_zero_right] at hx
      rw [(hG_ev x hxcl).eq_of_nhds, (gradient_annulusDefiningFun_boundary hR hRb).2 hx,
        inner_neg_right, neg_neg])]

/-- Divergence-theorem flux compatibility on a concentric shell `R < ‖x‖ < R_big`. -/
theorem annulus_laplacian_compatibility {R R_big : ℝ} (hR : 0 < R) (hRb : R < R_big)
    {U : Set ℝ³} (hU : IsOpen U) (hsub : closure (annulusDomain R R_big) ⊆ U)
    {C : ℝ³ → ℝ} (hC : ContDiffOn ℝ 2 C U)
    (hhar : ∀ x ∈ annulusDomain R R_big, Δ C x = 0) :
    sphereIntegral 0 R_big (fun x ↦ ⟪∇ C x, R_big⁻¹ • x⟫_ℝ) =
      sphereIntegral 0 R (fun x ↦ ⟪∇ C x, R⁻¹ • x⟫_ℝ) := by
  have hgrad_cd : ContDiffOn ℝ 1 (∇ C) U := fun x hx ↦
    ((hC x hx).contDiffAt (hU.mem_nhds hx)).gradient_right (by norm_num) |>.contDiffWithinAt
  have hgg := annulus_divVec_eq_sphereIntegrals hR hRb hU hsub hgrad_cd
  have hzero : ∫ x in annulusDomain R R_big, divVec (∇ C) x = 0 :=
    setIntegral_eq_zero_of_forall (isOpen_annulusDomain R R_big).measurableSet fun x hx ↦ by
      have hxU : x ∈ U := hsub (subset_closure hx)
      rw [divVec_gradient_eq_laplacian ((hC x hxU).contDiffAt (hU.mem_nhds hxU)), hhar x hx]
  have hneg : sphereIntegral 0 R (fun x ↦ -⟪∇ C x, R⁻¹ • x⟫_ℝ) =
      -sphereIntegral 0 R (fun x ↦ ⟪∇ C x, R⁻¹ • x⟫_ℝ) := by
    simp only [sphereIntegral_def, integral_neg, smul_neg]
  linarith [hgg, hzero, hneg]

/-- Compatibility condition for a centered particle in a shell solving
`IsPhoreticConcentrationBVP`: outward-from-`Ω_∞` flux sums to zero
(repairing `phoretic.tex:18`). -/
theorem phoretic_annulus_compatibility {R R_big : ℝ} (hR : 0 < R) (hRb : R < R_big)
    {U : Set ℝ³} (hU : IsOpen U) (hsub : closure (annulusDomain R R_big) ⊆ U)
    {A : ℝ³ → ℝ} {AInf : ℝ} {C : ℝ³ → ℝ} (hC : ContDiffOn ℝ 2 C U)
    (hbvp : IsPhoreticConcentrationBVP (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ R)
      (some R_big) (fun _ ↦ A) AInf C) :
    sphereIntegral 0 R_big (fun _ ↦ AInf) + sphereIntegral 0 R A = 0 := by
  rw [isPhoreticConcentrationBVP_def] at hbvp
  have hext : annulusDomain R R_big =
      exteriorDomain (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ R) (some R_big) := by
    ext x; rw [annulusDomain_def, exteriorDomain_def]
    simp [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, and_comm]
  have hcomp :=
    annulus_laplacian_compatibility hR hRb hU hsub hC (fun x hx ↦ hbvp.2.1 x (hext ▸ hx))
  have houter : sphereIntegral 0 R_big (fun x ↦ ⟪∇ C x, R_big⁻¹ • x⟫_ℝ) =
      sphereIntegral 0 R_big (fun _ ↦ AInf) := by
    simp only [sphereIntegral_def]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hz : (0 : ℝ³) + R_big • (z : ℝ³) ∈ confiningShell (some R_big) := by
      rw [confiningShell_some, Metric.mem_sphere, dist_zero_right, zero_add, norm_smul,
        Real.norm_of_nonneg (hR.trans hRb).le, norm_eq_of_mem_sphere z, mul_one]
    simpa [zero_add] using hbvp.2.2.1 _ hz
  have hinner : sphereIntegral 0 R (fun x ↦ ⟪∇ C x, R⁻¹ • x⟫_ℝ) = -sphereIntegral 0 R A := by
    have hpt : ∀ z : S²,
        ⟪∇ C (0 + R • (z : ℝ³)), R⁻¹ • (0 + R • (z : ℝ³))⟫_ℝ = -A (0 + R • (z : ℝ³)) := fun z ↦ by
      have hz : (0 : ℝ³) + R • (z : ℝ³) ∈ particleSurface 0 R := by
        rw [particleSurface_def, Metric.mem_sphere, dist_zero_right, zero_add, norm_smul,
          Real.norm_of_nonneg hR.le, norm_eq_of_mem_sphere z, mul_one]
      simpa [particleNormal_def] using hbvp.2.2.2 0 _ hz
    simp only [sphereIntegral_def, hpt]; rw [integral_neg, smul_neg]
  linarith [hcomp, houter, hinner]

/-- Repaired confining shell mean flux compatibility (`phoretic.tex:146`): setting
`A_∞ = -(4π R_∞²)⁻¹ ∑_k ∫_{Γ_k} A_k` yields zero total outward boundary flux
`∫_{Γ_∞} A_∞ + ∑_k ∫_{Γ_k} A_k = 0`. -/
theorem confiningShell_mean_flux {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) {RInf : ℝ}
    (hRInf : 0 < RInf) (A : Fin M → ℝ³ → ℝ) :
    let AInf : ℝ := -(4 * Real.pi * RInf ^ 2)⁻¹ * ∑ k : Fin M, sphereIntegral (c k) (r k) (A k)
    sphereIntegral 0 RInf (fun _ ↦ AInf) + ∑ k : Fin M, sphereIntegral (c k) (r k) (A k) = 0 := by
  intro AInf
  dsimp [AInf]
  rw [sphereIntegral_const, smul_eq_mul]
  have hpos : (4 * Real.pi * RInf ^ 2) ≠ 0 := by positivity
  field_simp [hpos]
  ring

end ConcentrationBVP

/-! ### Phoretic Tangential Slip, Rigid-Body Stokes Slip Problem, and BIE -/

section StokesSlipAndBIE

/-- Phoretic tangential slip velocity `M_k(x) (I - n(x) n(x)ᵀ) ∇C(x)` (`phoretic.tex:22`). -/
def phoreticSlipVelocity (M_k : ℝ³ → ℝ) (n : ℝ³ → ℝ³) (C : ℝ³ → ℝ) (x : ℝ³) : ℝ³ :=
  M_k x • Electromagnetism.projPerp (n x) (∇ C x)

theorem phoreticSlipVelocity_def (M_k : ℝ³ → ℝ) (n : ℝ³ → ℝ³) (C : ℝ³ → ℝ) (x : ℝ³) :
    phoreticSlipVelocity M_k n C x = M_k x • Electromagnetism.projPerp (n x) (∇ C x) := by
  rw [phoreticSlipVelocity]

theorem inner_phoreticSlipVelocity_normal_eq_zero (M_k : ℝ³ → ℝ) (n : ℝ³ → ℝ³) (C : ℝ³ → ℝ)
    (x : ℝ³) : ⟪phoreticSlipVelocity M_k n C x, n x⟫_ℝ = 0 := by
  rw [phoreticSlipVelocity_def, real_inner_smul_left, real_inner_comm]
  have horth := Electromagnetism.inner_projParallel_projPerp (n x) (n x) (∇ C x)
  rw [Electromagnetism.projParallel_apply_self] at horth; rw [horth, mul_zero]

/-- Rigid-body Stokes slip BVP (`eq:governing`, `phoretic.tex:27-40`) with viscosity `1`. -/
def IsPhoreticStokesSolution {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (rInf : Option ℝ)
    (u_slip : Fin M → ℝ³ → ℝ³) (F T v angVel : Fin M → ℝ³)
    (u : ℝ³ → ℝ³) (p : ℝ³ → ℝ) : Prop :=
  TauCeti.PDE.IsHomogeneousStokesOn (exteriorDomain c r rInf) 1 u p ∧
    rInf.elim (Tendsto u (Filter.cocompact ℝ³) (𝓝 0))
      (fun RInf ↦ ∀ x ∈ confiningShell (some RInf), u x = 0) ∧
    (∀ k x, x ∈ particleSurface (c k) (r k) →
      u x = u_slip k x + v k + cross3 (angVel k) (x - c k)) ∧
    (∀ k, netForce (TauCeti.PDE.cauchyStress 1 u p) (c k) (r k) = -(F k)) ∧
    (∀ k, netTorque (TauCeti.PDE.cauchyStress 1 u p) (c k) (r k) = -(T k))

theorem isPhoreticStokesSolution_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (rInf : Option ℝ) (u_slip : Fin M → ℝ³ → ℝ³) (F T v angVel : Fin M → ℝ³)
    (u : ℝ³ → ℝ³) (p : ℝ³ → ℝ) :
    IsPhoreticStokesSolution c r rInf u_slip F T v angVel u p =
      (TauCeti.PDE.IsHomogeneousStokesOn (exteriorDomain c r rInf) 1 u p ∧
        rInf.elim (Tendsto u (Filter.cocompact ℝ³) (𝓝 0))
          (fun RInf ↦ ∀ x ∈ confiningShell (some RInf), u x = 0) ∧
        (∀ k x, x ∈ particleSurface (c k) (r k) →
          u x = u_slip k x + v k + cross3 (angVel k) (x - c k)) ∧
        (∀ k, netForce (TauCeti.PDE.cauchyStress 1 u p) (c k) (r k) = -(F k)) ∧
        (∀ k, netTorque (TauCeti.PDE.cauchyStress 1 u p) (c k) (r k) = -(T k))) := by
  rw [IsPhoreticStokesSolution]

/-- 3D rotlet kernel `(8π)⁻¹ ‖x - y‖⁻³ (q × (x - y))` (`phoretic.tex:94`). -/
def rotletKernel (x y q : ℝ³) : ℝ³ :=
  (8 * Real.pi)⁻¹ • (‖x - y‖ ^ (-3 : ℝ) • cross3 q (x - y))

theorem rotletKernel_def (x y q : ℝ³) :
    rotletKernel x y q = (8 * Real.pi)⁻¹ • (‖x - y‖ ^ (-3 : ℝ) • cross3 q (x - y)) := by
  rw [rotletKernel]

/-- Outer shell completion `V_∞[μ](x)` (`phoretic.tex:88`). -/
def shellCompletionV (RInf : ℝ) (μInf : ℝ³ → ℝ³) (x : ℝ³) : ℝ³ :=
  (4 * Real.pi)⁻¹ • (sphereIntegral 0 RInf (fun y ↦ ⟪μInf y, ‖y‖⁻¹ • y⟫_ℝ) • (‖x‖⁻¹ • x))

theorem shellCompletionV_def (RInf : ℝ) (μInf : ℝ³ → ℝ³) (x : ℝ³) :
    shellCompletionV RInf μInf x = (4 * Real.pi)⁻¹ •
      (sphereIntegral 0 RInf (fun y ↦ ⟪μInf y, ‖y‖⁻¹ • y⟫_ℝ) • (‖x‖⁻¹ • x)) := by
  rw [shellCompletionV]

/-- Particle completion flow `V_k[μ](x)` (`phoretic.tex:94`). -/
def particleCompletionV (c : ℝ³) (r : ℝ) (μk : ℝ³ → ℝ³) (x : ℝ³) : ℝ³ :=
  stokesletKernel x c (sphereIntegral c r μk) +
    rotletKernel x c (sphereIntegral c r (fun y ↦ cross3 (y - c) (μk y)))

theorem particleCompletionV_def (c : ℝ³) (r : ℝ) (μk : ℝ³ → ℝ³) (x : ℝ³) :
    particleCompletionV c r μk x = stokesletKernel x c (sphereIntegral c r μk) +
      rotletKernel x c (sphereIntegral c r (fun y ↦ cross3 (y - c) (μk y))) := by
  rw [particleCompletionV]

/-- Confining shell Stokes double-layer potential `D_∞[μ_∞](x)`. -/
def shellStokesDL (RInf : ℝ) (μInf : ℝ³ → ℝ³) (x : ℝ³) : ℝ³ :=
  sphereIntegral 0 RInf (fun y ↦ stressletKernel x y (RInf⁻¹ • y) (μInf y))

theorem shellStokesDL_def (RInf : ℝ) (μInf : ℝ³ → ℝ³) (x : ℝ³) :
    shellStokesDL RInf μInf x = sphereIntegral 0 RInf
      (fun y ↦ stressletKernel x y (RInf⁻¹ • y) (μInf y)) := by rw [shellStokesDL]

/-- Block-diagonal rigid-body velocity operator `G` (`phoretic.tex:109, 119`). -/
def stokesBIE_G {M : ℕ} (c v angVel : Fin M → ℝ³) (k : Fin M) (x : ℝ³) : ℝ³ :=
  v k + cross3 (angVel k) (x - c k)

theorem stokesBIE_G_def {M : ℕ} (c v angVel : Fin M → ℝ³) (k : Fin M) (x : ℝ³) :
    stokesBIE_G c v angVel k x = v k + cross3 (angVel k) (x - c k) := by rw [stokesBIE_G]

/-- Repaired constraint operator `H` (`phoretic.tex:102, 110, 119`), using `(x - c_k) × μ(x)`
matching `phoretic.tex:37, 94` and `netTorque`. -/
def stokesBIE_H {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (μ : ℝ³ → ℝ³) (k : Fin M) : ℝ³ × ℝ³ :=
  (sphereIntegral (c k) (r k) μ, sphereIntegral (c k) (r k) (fun x ↦ cross3 (x - c k) (μ x)))

theorem stokesBIE_H_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (μ : ℝ³ → ℝ³) (k : Fin M) :
    stokesBIE_H c r μ k = (sphereIntegral (c k) (r k) μ,
      sphereIntegral (c k) (r k) (fun x ↦ cross3 (x - c k) (μ x))) := by rw [stokesBIE_H]

/-- Repaired 3x3 block linear operator for `StokesBIEsystem_Phoretic` (`phoretic.tex:107-116`),
using fluid-side double-layer jump signs `+(1/2) I` on `Γ_∞` and `-(1/2) I` on `Γ_k` matching
`stressletKernel` with outward normals `RInf⁻¹ • y` and `particleNormal`. -/
def phoreticStokesBIEOp {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (RInf : ℝ)
    (μInf μRB : ℝ³ → ℝ³) (v angVel : Fin M → ℝ³) :
    (ℝ³ → ℝ³) × (Fin M → ℝ³ → ℝ³) × (Fin M → ℝ³ × ℝ³) :=
  (fun x ↦ (1 / 2 : ℝ) • μInf x + shellStokesDL RInf μInf x + shellCompletionV RInf μInf x +
      stokesDL c r μRB x + ∑ k : Fin M, particleCompletionV (c k) (r k) μRB x,
    fun k x ↦ shellStokesDL RInf μInf x - (1 / 2 : ℝ) • μRB x + stokesDL c r μRB x +
      ∑ j : Fin M, particleCompletionV (c j) (r j) μRB x - stokesBIE_G c v angVel k x,
    stokesBIE_H c r μRB)

theorem phoreticStokesBIEOp_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (RInf : ℝ)
    (μInf μRB : ℝ³ → ℝ³) (v angVel : Fin M → ℝ³) :
    phoreticStokesBIEOp c r RInf μInf μRB v angVel =
      (fun x ↦ (1 / 2 : ℝ) • μInf x + shellStokesDL RInf μInf x + shellCompletionV RInf μInf x +
          stokesDL c r μRB x + ∑ k : Fin M, particleCompletionV (c k) (r k) μRB x,
        fun k x ↦ shellStokesDL RInf μInf x - (1 / 2 : ℝ) • μRB x + stokesDL c r μRB x +
          ∑ j : Fin M, particleCompletionV (c j) (r j) μRB x - stokesBIE_G c v angVel k x,
        stokesBIE_H c r μRB) := by rw [phoreticStokesBIEOp]

/-- 3x3 block BIE system `StokesBIEsystem_Phoretic` (`phoretic.tex:107-116`). -/
def StokesBIEsystem_Phoretic {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (RInf : ℝ)
    (u_slip : Fin M → ℝ³ → ℝ³) (F T : Fin M → ℝ³)
    (μInf μRB : ℝ³ → ℝ³) (v angVel : Fin M → ℝ³) : Prop :=
  (∀ x ∈ confiningShell (some RInf), (phoreticStokesBIEOp c r RInf μInf μRB v angVel).1 x = 0) ∧
    (∀ k x, x ∈ particleSurface (c k) (r k) →
      (phoreticStokesBIEOp c r RInf μInf μRB v angVel).2.1 k x = u_slip k x) ∧
    (∀ k, (phoreticStokesBIEOp c r RInf μInf μRB v angVel).2.2 k = (F k, T k))

theorem stokesBIEsystem_Phoretic_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (RInf : ℝ)
    (u_slip : Fin M → ℝ³ → ℝ³) (F T : Fin M → ℝ³)
    (μInf μRB : ℝ³ → ℝ³) (v angVel : Fin M → ℝ³) :
    StokesBIEsystem_Phoretic c r RInf u_slip F T μInf μRB v angVel =
      ((∀ x ∈ confiningShell (some RInf),
          (phoreticStokesBIEOp c r RInf μInf μRB v angVel).1 x = 0) ∧
        (∀ k x, x ∈ particleSurface (c k) (r k) →
          (phoreticStokesBIEOp c r RInf μInf μRB v angVel).2.1 k x = u_slip k x) ∧
        (∀ k, (phoreticStokesBIEOp c r RInf μInf μRB v angVel).2.2 k = (F k, T k))) := by
  rw [StokesBIEsystem_Phoretic]

end StokesSlipAndBIE

end Papers.arxiv_2104_14068

end
