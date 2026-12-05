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

public import Papers.arxiv_2104_14068.Amphiphilic
public import Papers.arxiv_2104_14068.Bipolar
public import Papers.arxiv_2104_14068.Discretization
public import Papers.arxiv_2104_14068.SaturnSwimmer
public import Papers.arxiv_2104_14068.StokesBIE

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Joint Domain Non-Vacuity Witnesses

Verifies joint hypothesis satisfiability on non-degenerate intended-domain objects across all
major boundary integral, PDE, variational, and optimization formulations of `arXiv:2104.14068v1`:

* `witness_validationSuspension_nonempty`: the 3-sphere validation geometry of Section 3.4 inside
  a confining shell `R_∞ = 5`.
* `witness_dirichletBIE_nonzero`: nonzero exterior Dirichlet BIE and PDE solution (`M = 1, λ = 1`).
* `witness_amphiphilic_joint`: smooth bounded domain `ball 0 2`, screened-Laplace field
  `φ(x) = exp (x 0)`, divergence-free stress `T_J`, and variational minimality.
* `witness_confiningShellBIE_nonzero`: nonzero dipolar shell density solving `IsConfiningShellBIE`.
* `witness_bipolarBIE_joint`: coupled two-phase bipolar transmission BVP and BIE (`M = 1, ε = 2`).
* `witness_phoretic_and_saturn_joint`: compatible phoretic annulus BVP and exact Saturn velocity.
* `witness_collisionLCP_unique`: non-diagonal strictly diagonally dominant collision LCP uniqueness.
* `witness_stokesMobility_nonzero`: translating unit sphere (`M = 1, F = 6π e₀`) solving
  `IsStokesMobilitySolution`.
* `witness_phoreticStokes_nonzero` & `witness_phoreticStokesBIE_nonzero`: confined rotating
  Couette phoretic suspension (`M = 1, R_∞ = 2, T = (8π/3) e₂, ω = (1/4) e₂`) jointly inhabiting
  `IsPhoreticStokesSolution` and `StokesBIEsystem_Phoretic` together with
  `stokesBIEsystem_Phoretic_solves_interior`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductGeometry InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
open TauCeti.PDE
open scoped ContDiff Gradient Matrix.Norms.L2Operator Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private def e0 : ℝ³ := EuclideanSpace.single (0 : Fin 3) 1

private def e2 : ℝ³ := EuclideanSpace.single (2 : Fin 3) 1

private lemma norm_e0 : ‖e0‖ = 1 := by simp [e0]

private lemma norm_e2 : ‖e2‖ = 1 := by simp [e2]

private lemma e0_mem_unitSphere : e0 ∈ Metric.sphere (0 : ℝ³) 1 := by
  simp [norm_e0]

private def u0 : S² := ⟨e0, e0_mem_unitSphere⟩

private def cross3CLM_nv (q : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
    { toFun := cross3 q
      map_add' := fun a b ↦ InnerProductGeometry.cross3_add_right q a b
      map_smul' := fun c a ↦ InnerProductGeometry.cross3_smul_right c q a }

/-- Positivity of `i_0'(1)`. -/
theorem deriv_modSphBesselI_zero_one_pos : 0 < deriv (modSphBesselI 0) 1 := by
  rw [deriv_modSphBesselI_zero zero_lt_one, one_mul, one_pow, div_one, Real.cosh_sub_sinh]
  exact Real.exp_pos (-1)

/-- Negativity of `k_1(1) + k_1'(1)`. -/
theorem modSphBesselK_one_add_deriv_neg :
    modSphBesselK 1 1 + deriv (modSphBesselK 1) 1 < 0 := by
  let s : ℝ := Real.sqrt (Real.pi / 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_deriv : HasDerivAt (fun y ↦ Real.sqrt (Real.pi / (2 * y))) (-(1 / 2 : ℝ) * s) 1 := by
    let g : ℝ → ℝ := fun y ↦ s * y ^ (-1 / 2 : ℝ)
    have hev : (fun y ↦ Real.sqrt (Real.pi / (2 * y))) =ᶠ[𝓝 1] g := by
      filter_upwards [eventually_gt_nhds zero_lt_one] with y hy
      have hinv : Real.sqrt y⁻¹ = y ^ (-1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le]; norm_num
      rw [show Real.pi / (2 * y) = (Real.pi / 2) * y⁻¹ by ring, Real.sqrt_mul (by positivity),
        hinv]
    have hd : HasDerivAt g (s * ((-1 / 2 : ℝ) * (1 : ℝ) ^ ((-1 / 2 : ℝ) - 1))) 1 :=
      (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).const_mul s
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    simp [s]; ring
  have hk_deriv : HasDerivAt (Real.besselK ((1 : ℕ) + 1 / 2 : ℝ))
      (-(Real.besselK (((1 : ℕ) + 1 / 2 : ℝ) - 1) 1 +
          Real.besselK (((1 : ℕ) + 1 / 2 : ℝ) + 1) 1) / 2) 1 := by
    simpa [← (Real.hasDerivAt_besselK _ zero_lt_one).deriv] using
      Real.hasDerivAt_besselK ((1 : ℕ) + 1 / 2 : ℝ) zero_lt_one
  have hmul : HasDerivAt (modSphBesselK 1)
      (-(1 / 2 : ℝ) * s * Real.besselK (3 / 2) 1 -
        s * (Real.besselK (1 / 2) 1 + Real.besselK (5 / 2) 1) / 2) 1 := by
    have hprod := hs_deriv.mul hk_deriv
    have hfun : (fun y ↦ Real.sqrt (Real.pi / (2 * y))) * Real.besselK ((1 : ℕ) + 1 / 2 : ℝ) =
        modSphBesselK 1 := funext fun y ↦ (modSphBesselK_def 1 y).symm
    rw [hfun] at hprod
    refine hprod.congr_deriv ?_
    simp only [Nat.cast_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num,
      mul_one]
    ring
  have hk_val : modSphBesselK 1 1 = s * Real.besselK (3 / 2) 1 := by
    rw [modSphBesselK_def, Nat.cast_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, mul_one]
  have hmono : Real.besselK (3 / 2) 1 ≤ Real.besselK (5 / 2) 1 :=
    Real.besselK_mono_left zero_lt_one (by norm_num) (by norm_num)
  have hk12 : 0 < Real.besselK (1 / 2) 1 := Real.besselK_pos (1 / 2) zero_lt_one
  rw [hk_val, hmul.deriv]
  nlinarith

/-- Negativity of `k_0'(1)`. -/
theorem deriv_modSphBesselK_zero_one_neg : deriv (modSphBesselK 0) 1 < 0 := by
  rw [deriv_modSphBesselK_zero zero_lt_one]
  exact neg_neg_of_pos (div_pos (mul_pos (mul_pos Real.pi_pos (by norm_num)) (Real.exp_pos _))
    (by positivity))

/-- Vanishing of `particlesHadDL'` for the zero density. -/
theorem particlesHadDL'_zero {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (k : Fin M) (x : ℝ³) : particlesHadDL' lam c r (fun _ ↦ 0) k x = 0 := by
  rw [particlesHadDL'_def]
  have heq : (fun t : ℝ ↦ particlesDL' lam c r (fun _ ↦ 0) (c k + t • (x - c k))
      (particleNormal (c k) (r k) x)) = fun _ ↦ 0 := by
    ext t
    simp [particlesDL'_def, sphereDL'_def, sphereIntegral_def]
  rw [heq]
  exact tendsto_const_nhds.limUnder_eq

/-- Vanishing of `particlesHadDL' 0` on the constant density `1` on the centered unit sphere. -/
theorem particlesHadDL'_unit_zero_const_one (u : S²) :
    particlesHadDL' 0 (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) 0 (u : ℝ³) = 0 := by
  let c : Fin 1 → ℝ³ := fun _ ↦ 0
  let r : Fin 1 → ℝ := fun _ ↦ 1
  have hdisj : IsDisjointParticles c r := by
    rw [isDisjointParticles_iff]
    exact ⟨fun _ ↦ zero_lt_one, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have hlim : Tendsto (fun t : ℝ ↦ particlesDL' 0 c r (fun _ ↦ 1) (c 0 + (t * r 0) • (u : ℝ³))
      (u : ℝ³)) (𝓝[>] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
    have hx : t • (u : ℝ³) ∉ Metric.sphere (0 : ℝ³) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (zero_lt_one.trans ht).le, norm_eq_of_mem_sphere u, mul_one]
      exact ht.ne'
    obtain ⟨hd_dl, hfd_dl⟩ := fderiv_sphereDL 0 0 zero_le_one
      (continuousOn_const : ContinuousOn (fun _ : ℝ³ ↦ (1 : ℝ)) (Metric.sphere 0 1)) hx (u : ℝ³)
    have hpt : c 0 + (t * r 0) • (u : ℝ³) = t • (u : ℝ³) := by simp [c, r]
    rw [particlesDL'_def, Fin.sum_univ_one, hpt]
    change 0 = sphereDL' 0 0 1 (fun _ ↦ 1) (t • (u : ℝ³)) (u : ℝ³)
    rw [← hfd_dl]
    have hev : (fun s : ℝ ↦ sphereDL 0 0 1 (fun _ ↦ 1) (s • (u : ℝ³))) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 1 < s)
      have hdl : sphereDL 0 0 1 (fun _ ↦ 1) (s • (u : ℝ³)) =
          unitDL 0 (fun _ ↦ 1) (s • (u : ℝ³)) := (unitDL_def _ _ _).symm
      rw [hdl, unitDL_const_eq 0 1 (zero_lt_one.trans hs).le hs.ne' u, dlRad_zero_gt_one 0 hs]
      simp
    have hγ : HasDerivAt (fun s : ℝ ↦ s • (u : ℝ³)) (u : ℝ³) t := by
      simpa using (hasDerivAt_id t).smul_const (u : ℝ³)
    have hcomp := (hd_dl.hasFDerivAt.comp_hasDerivAt t hγ).deriv
    change deriv (fun s : ℝ ↦ sphereDL 0 0 1 (fun _ ↦ 1) (s • (u : ℝ³))) t =
      fderiv ℝ (sphereDL 0 0 1 (fun _ ↦ 1)) (t • (u : ℝ³)) (u : ℝ³) at hcomp
    rw [← hcomp, hev.deriv_eq, deriv_const]
  have heq := tendsto_nhds_unique hlim (tendsto_particlesDL'_nhdsGT_hadDL' le_rfl hdisj
    (fun _ ↦ continuousOn_const) 0 u contDiffAt_const)
  simpa [c, r] using heq.symm

/-- Radial symmetry of `particlesHadDL' 1` on the constant density `1` on the unit sphere. -/
theorem particlesHadDL'_unit_one_const_one (u : S²) :
    particlesHadDL' 1 (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) 0 (u : ℝ³) =
      particlesHadDL' 1 (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) 0
        (EuclideanSpace.single (0 : Fin 3) 1) := by
  let c : Fin 1 → ℝ³ := fun _ ↦ 0
  let r : Fin 1 → ℝ := fun _ ↦ 1
  have hdisj : IsDisjointParticles c r := by
    rw [isDisjointParticles_iff]
    exact ⟨fun _ ↦ zero_lt_one, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  let c1 : ℝ := (2 * deriv (modSphBesselI 0) 1 / Real.pi) * deriv (modSphBesselK 0) 1
  have hlim_v : ∀ v : S²,
      Tendsto (fun t : ℝ ↦ particlesDL' 1 c r (fun _ ↦ 1) (c 0 + (t * r 0) • (v : ℝ³)) (v : ℝ³))
        (𝓝[>] 1) (𝓝 c1) := fun v ↦ by
    have hev : (fun t : ℝ ↦ particlesDL' 1 c r (fun _ ↦ 1) (c 0 + (t * r 0) • (v : ℝ³)) (v : ℝ³))
        =ᶠ[𝓝[>] 1] fun t : ℝ ↦ (2 * deriv (modSphBesselI 0) 1 / Real.pi) *
          deriv (modSphBesselK 0) t := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      have hx : t • (v : ℝ³) ∉ Metric.sphere (0 : ℝ³) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (zero_lt_one.trans ht).le, norm_eq_of_mem_sphere v, mul_one]
        exact ht.ne'
      obtain ⟨hd_dl, hfd_dl⟩ := fderiv_sphereDL 1 0 zero_le_one
        (continuousOn_const : ContinuousOn (fun _ : ℝ³ ↦ (1 : ℝ)) (Metric.sphere 0 1)) hx (v : ℝ³)
      have hpt : c 0 + (t * r 0) • (v : ℝ³) = t • (v : ℝ³) := by simp [c, r]
      rw [particlesDL'_def, Fin.sum_univ_one, hpt]
      change sphereDL' 1 0 1 (fun _ ↦ 1) (t • (v : ℝ³)) (v : ℝ³) = _
      rw [← hfd_dl]
      have hev_ray : (fun s : ℝ ↦ sphereDL 1 0 1 (fun _ ↦ 1) (s • (v : ℝ³))) =ᶠ[𝓝 t]
          fun s : ℝ ↦ (2 * deriv (modSphBesselI 0) 1 / Real.pi) * modSphBesselK 0 s := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 1 < s)
        have hdl : sphereDL 1 0 1 (fun _ ↦ 1) (s • (v : ℝ³)) =
            unitDL 1 (fun _ ↦ 1) (s • (v : ℝ³)) := (unitDL_def _ _ _).symm
        rw [hdl, unitDL_const_eq 1 1 (zero_lt_one.trans hs).le hs.ne' v,
          dlRad_eq_outer 0 zero_lt_one hs]
        simp
      have hγ : HasDerivAt (fun s : ℝ ↦ s • (v : ℝ³)) (v : ℝ³) t := by
        simpa using (hasDerivAt_id t).smul_const (v : ℝ³)
      have hd_k : DifferentiableAt ℝ (modSphBesselK 0) t :=
        differentiableAt_modSphBesselK 0 (zero_lt_one.trans ht)
      have hcomp := (hd_dl.hasFDerivAt.comp_hasDerivAt t hγ).deriv
      change deriv (fun s : ℝ ↦ sphereDL 1 0 1 (fun _ ↦ 1) (s • (v : ℝ³))) t =
        fderiv ℝ (sphereDL 1 0 1 (fun _ ↦ 1)) (t • (v : ℝ³)) (v : ℝ³) at hcomp
      rw [← hcomp, hev_ray.deriv_eq, deriv_const_mul _ hd_k]
    have hcd_k : ContDiffOn ℝ ∞ (deriv (modSphBesselK 0)) (Set.Ioi 0) :=
      (contDiffOn_modSphBesselK 0).deriv_of_isOpen isOpen_Ioi (by simp)
    have hc_at : ContinuousAt (deriv (modSphBesselK 0)) 1 :=
      hcd_k.continuousOn.continuousAt (isOpen_Ioi.mem_nhds zero_lt_one)
    exact ((continuousAt_const.mul hc_at).tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
  have hu := tendsto_nhds_unique (hlim_v u) (tendsto_particlesDL'_nhdsGT_hadDL' zero_le_one hdisj
    (fun _ ↦ continuousOn_const) 0 u contDiffAt_const)
  have he := tendsto_nhds_unique (hlim_v u0) (tendsto_particlesDL'_nhdsGT_hadDL' zero_le_one hdisj
    (fun _ ↦ continuousOn_const) 0 u0 contDiffAt_const)
  have heq : particlesHadDL' 1 c r (fun _ ↦ 1) 0 (c 0 + r 0 • (u : ℝ³)) =
      particlesHadDL' 1 c r (fun _ ↦ 1) 0 (c 0 + r 0 • (u0 : ℝ³)) := hu.symm.trans he
  simpa [c, r, u0, e0] using heq

/-- Directional derivative of `x ↦ a + b * (‖x‖ ^ 2 - 1)` along `x`. -/
theorem quadraticRadial_fderiv_self (a b : ℝ) (x : ℝ³) :
    fderiv ℝ (fun y : ℝ³ ↦ a + b * (‖y‖ ^ 2 - 1)) x x = 2 * b * ‖x‖ ^ 2 := by
  have h0 : HasFDerivAt (fun y : ℝ³ ↦ ‖y‖ ^ 2) (toDual ℝ ℝ³ ((2 : ℝ) • x)) x := by
    have h := (TauCeti.hasGradientAt_norm_sq_sub (0 : ℝ³) x).hasFDerivAt
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)).congr_fderiv
      (by ext w; simp)
  have h1 : HasFDerivAt (fun y : ℝ³ ↦ a + b * (‖y‖ ^ 2 - 1))
      (b • toDual ℝ ℝ³ ((2 : ℝ) • x)) x :=
    ((h0.sub_const 1).const_mul b).const_add a
  rw [h1.fderiv]
  simp
  ring

section JointNonVacuity

/-- Three-sphere validation geometry inside a confining shell `R_∞ = 5` is admissible and has
nonempty fluid domain `Ω_∞`. -/
theorem witness_validationSuspension_nonempty :
    IsParticleSuspension validationCenters validationRadii (some 5) ∧
      (exteriorDomain validationCenters validationRadii (some 5)).Nonempty := by
  have hS : IsParticleSuspension validationCenters validationRadii (some 5) := by
    refine isParticleSuspension_iff.mpr ⟨validation_isDisjointParticles, ?_⟩
    rw [isConfinedParticles_some]
    refine ⟨by norm_num, fun i ↦ ?_⟩
    have hsq : ∀ v : ℝ³, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 16 → ‖v‖ < 4 := fun v hv ↦ by
      have hnv : ‖v‖ ^ 2 < 4 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        linarith
      nlinarith [norm_nonneg v]
    fin_cases i
    · have hnorm : ‖validationCenters 0‖ < 4 := by
        refine hsq _ ?_; rw [validationCenters_def]; simp; norm_num
      rw [validationRadii_def]; simp; linarith
    · have hnorm : ‖validationCenters 1‖ < 4 := by
        refine hsq _ ?_; rw [validationCenters_def]; simp; norm_num
      rw [validationRadii_def]; simp; linarith
    · have hnorm : ‖validationCenters 2‖ < 4 := by
        refine hsq _ ?_; rw [validationCenters_def]; simp; norm_num
      rw [validationRadii_def]; simp; linarith
  refine ⟨hS, ⟨WithLp.toLp 2 ![4, 0, 0], ?_⟩⟩
  rw [exteriorDomain_def, shellInterior_some, Set.mem_sdiff, Metric.mem_ball, dist_zero_right,
    Set.mem_iUnion]
  have hxnorm : ‖WithLp.toLp 2 (![4, 0, 0] : Fin 3 → ℝ)‖ = 4 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp
  refine ⟨by rw [hxnorm]; norm_num, ?_⟩
  rintro ⟨i, hi⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hi
  have hnorm_sq : ∀ (a b c : ℝ),
      ‖WithLp.toLp 2 ![4 - a, 0 - b, 0 - c]‖ ^ 2 = (4 - a) ^ 2 + b ^ 2 + c ^ 2 := by
    intro a b c
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, Fin.isValue]
    simp
  fin_cases i
  · have h55 : (5.5 : ℝ) ^ 2 ≤
        ‖WithLp.toLp 2 (![4, 0, 0] : Fin 3 → ℝ) - validationCenters 0‖ ^ 2 := by
      have hvec : WithLp.toLp 2 (![4, 0, 0] : Fin 3 → ℝ) - validationCenters 0 =
          WithLp.toLp 2 ![4 - (-1.5), 0 - 1, 0 - 0] := by
        rw [validationCenters_def]
        ext k; fin_cases k <;> simp
      rw [hvec, hnorm_sq]; norm_num
    have hge : 5.5 ≤ ‖WithLp.toLp 2 (![4, 0, 0] : Fin 3 → ℝ) - validationCenters 0‖ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (![4, 0, 0] : Fin 3 → ℝ) - validationCenters 0)]
    rw [validationRadii_def] at hi
    dsimp at hi
    norm_num at hi
    linarith
  · have h7 : (7 : ℝ) ^ 2 ≤
        ‖WithLp.toLp 2 (![4, 0, 0] : Fin 3 → ℝ) - validationCenters 1‖ ^ 2 := by
      have hvec : WithLp.toLp 2 (![4, 0, 0] : Fin 3 → ℝ) - validationCenters 1 =
          WithLp.toLp 2 ![4 - (-3), 0 - 0, 0 - 0] := by
        rw [validationCenters_def]
        ext k; fin_cases k <;> simp
      rw [hvec, hnorm_sq]; norm_num
    have hge : 7 ≤ ‖WithLp.toLp 2 (![4, 0, 0] : Fin 3 → ℝ) - validationCenters 1‖ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (![4, 0, 0] : Fin 3 → ℝ) - validationCenters 1)]
    rw [validationRadii_def] at hi
    dsimp at hi
    linarith
  · have h5 : (5 : ℝ) ^ 2 ≤
        ‖WithLp.toLp 2 (![4, 0, 0] : Fin 3 → ℝ) - validationCenters 2‖ ^ 2 := by
      have hvec : WithLp.toLp 2 (![4, 0, 0] : Fin 3 → ℝ) - validationCenters 2 =
          WithLp.toLp 2 ![4 - (-1), 0 - 0, 0 - 2] := by
        rw [validationCenters_def]
        ext k; fin_cases k <;> simp
      rw [hvec, hnorm_sq]; norm_num
    have hge : 5 ≤ ‖WithLp.toLp 2 (![4, 0, 0] : Fin 3 → ℝ) - validationCenters 2‖ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (![4, 0, 0] : Fin 3 → ℝ) - validationCenters 2)]
    rw [validationRadii_def] at hi
    dsimp at hi
    norm_num at hi
    linarith

/-- Non-degenerate exterior Dirichlet BIE witness (`M = 1, λ = 1, μ = 1`) satisfying all
hypotheses of `isDirichletBIE_solves_exterior_problem` with nonzero boundary data `g > 0`. -/
theorem witness_dirichletBIE_nonzero :
    let c : Fin 1 → ℝ³ := fun _ ↦ 0
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let g0 : ℝ := 1 / 2 + slRad 0 1 1 + dlRad 0 1 1
    0 < g0 ∧ IsDisjointParticles c r ∧
      IsDirichletBIE 1 c r (fun _ ↦ g0) (fun _ ↦ 1) ∧
      ∀ x ∈ exteriorDomain c r none,
        Δ (fun y ↦ particlesSL 1 c r (fun _ ↦ 1) y + particlesDL 1 c r (fun _ ↦ 1) y) x =
          1 ^ 2 * (particlesSL 1 c r (fun _ ↦ 1) x + particlesDL 1 c r (fun _ ↦ 1) x) := by
  intro c r g0
  have hdisj : IsDisjointParticles c r := by
    rw [isDisjointParticles_iff]
    exact ⟨fun _ ↦ zero_lt_one, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have hg0 : 0 < g0 := by
    dsimp [g0]
    have hsl : 0 < slRad 0 1 1 := by
      rw [slRad_one_eq 0 zero_lt_one]
      exact div_pos (mul_pos (mul_pos (by norm_num) (modSphBesselK_pos 0 zero_lt_one))
        (modSphBesselI_pos 0 zero_lt_one)) Real.pi_pos
    have hdl : 0 < dlRad 0 1 1 + 1 / 2 := by
      rw [dlRad_one_plus_half_eq 0 zero_lt_one]
      exact div_pos (mul_pos (mul_pos (by norm_num) deriv_modSphBesselI_zero_one_pos)
        (modSphBesselK_pos 0 zero_lt_one)) Real.pi_pos
    linarith
  have hbie : IsDirichletBIE 1 c r (fun _ ↦ g0) (fun _ ↦ 1) := by
    rw [isDirichletBIE_iff]
    intro x hx
    rw [unionSurfaces_def, Set.mem_iUnion] at hx
    rcases hx with ⟨i, hi⟩
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    rw [particleSurface_def, Metric.mem_sphere, dist_zero_right] at hi
    let u : S² := ⟨x, by simpa [Metric.mem_sphere, dist_zero_right] using hi⟩
    have hc0 : c 0 = 0 := rfl
    have hr0 : r 0 = 1 := rfl
    have hxu : x = (u : ℝ³) := rfl
    rw [particlesSL_def, particlesDL_def, Fin.sum_univ_one, Fin.sum_univ_one, hc0, hr0, hxu,
      ← unitSL_def, ← unitDL_def, unitSL_const_one_eq 1 1 zero_le_one u,
      unitDL_const_one_eq 1 1 zero_le_one u]
    dsimp [g0]; ring
  have hsol := isDirichletBIE_solves_exterior_problem zero_le_one hdisj
    (fun _ ↦ continuousOn_const) hbie
  exact ⟨hg0, hdisj, hbie, hsol.2.1⟩

/-- Joint non-vacuity witness for amphiphilic variational minimality, screened-Laplace PDE, and
divergence-free stress tensor `T_J` on `D = ball 0 2` with `φ(x) = exp (x 0)`. -/
theorem witness_amphiphilic_joint :
    let D : Set ℝ³ := Metric.ball 0 2
    let φ : ℝ³ → ℝ := fun x ↦ Real.exp (x 0)
    let w : ℝ³ → ℝ := fun x ↦ Real.exp (x 0) + (4 - ‖x‖ ^ 2)
    IsSmoothBoundedDomain D ∧ ContDiff ℝ 2 φ ∧
      (∀ x ∈ D, -(1 ^ 2 : ℝ) * Laplacian.laplacian φ x + φ x = 0) ∧
      (∀ x v, TauCeti.PDE.divVec (fun y ↦ amphiphilicStressTensor 1 1 φ y v) x = 0) ∧
      hydrophobicEnergyOn D 1 φ ≤ hydrophobicEnergyOn D 1 w := by
  intro D φ w
  have hD : IsSmoothBoundedDomain D := TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos
  let proj0 : ℝ³ →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  have hφ_inf : ContDiff ℝ ∞ φ := by
    have hrew : φ = fun x ↦ Real.exp (proj0 x) := funext fun x ↦ by simp [φ, proj0]
    rw [hrew]; exact proj0.contDiff.exp
  have hφ : ContDiff ℝ 2 φ := hφ_inf.of_le (by simp)
  have hw : ContDiff ℝ 1 w := (hφ_inf.add (contDiff_const.sub (contDiff_id.norm_sq ℝ))).of_le
    (by simp)
  have hpde_all : ∀ x : ℝ³, -(1 ^ 2 : ℝ) * Laplacian.laplacian φ x + φ x = 0 := by
    intro x
    have hgrad : ∀ y : ℝ³, ∇ φ y = Real.exp (y 0) • e0 := fun y ↦ by
      have hfd : HasFDerivAt φ (Real.exp (y 0) • proj0) y :=
        ((Real.hasDerivAt_exp (y 0)).comp_hasFDerivAt y proj0.hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by simp [φ, proj0])
      refine (hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv ?_)).gradient
      ext z; simp [proj0, e0, EuclideanSpace.inner_single_left]
    have hdiv : divVec (∇ φ) x = Real.exp (x 0) := by
      let b := EuclideanSpace.basisFun (Fin 3) ℝ
      have hcomp : HasFDerivAt (fun y : ℝ³ ↦ Real.exp (y 0)) (Real.exp (x 0) • proj0) x :=
        ((Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x proj0.hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by simp [proj0])
      have hfd : HasFDerivAt (∇ φ) ((Real.exp (x 0) • proj0).smulRight e0) x := by
        rw [funext hgrad]; exact hcomp.smul_const e0
      rw [divVec_eq_sum_orthonormalBasis b, hfd.fderiv]
      simp [b, Fin.sum_univ_three, EuclideanSpace.basisFun_apply, proj0, e0,
        EuclideanSpace.inner_single_right]
    rw [← divVec_gradient_eq_laplacian (hφ_inf.contDiffAt.of_le (by simp)), hdiv]
    dsimp [φ]; ring
  have hbdry : ∀ x ∈ frontier D, w x = φ x := fun x hx ↦ by
    have hfr : frontier D = Metric.sphere (0 : ℝ³) 2 := frontier_ball 0 two_ne_zero
    rw [hfr, Metric.mem_sphere, dist_zero_right] at hx
    simp [w, φ, hx]; norm_num
  exact ⟨hD, hφ, fun x _ ↦ hpde_all x,
    fun x v ↦ divVec_amphiphilicStressTensor_eq_zero 1 one_ne_zero (hφ.contDiffAt)
      (hpde_all x) v,
    hydrophobicEnergyOn_le_of_screenedLaplace hD one_ne_zero hφ hw (fun x _ ↦ hpde_all x) hbdry⟩

/-- Non-degenerate confining-shell BIE witness (`λ = 1, R_∞ = 1, E₀ = e₀ ≠ 0`) solving
`IsConfiningShellBIE` and all hypotheses of `isConfiningShellBIE_solves_interior`. -/
theorem witness_confiningShellBIE_nonzero :
    let eig : ℝ := -(1 / 2 : ℝ) + slRad 1 1 1 + dlRad 1 1 1
    let μInf : ℝ³ → ℝ := fun x ↦ eig⁻¹ * x 0
    eig ≠ 0 ∧ IsConfiningShellBIE 1 1 (EuclideanSpace.single (0 : Fin 3) 1) μInf ∧
      (∀ u : S², Tendsto (fun t : ℝ ↦ confiningShellField 1 1 μInf ((t * 1) • (u : ℝ³)))
        (𝓝[<] 1)
        (𝓝 ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), (1 : ℝ) • (u : ℝ³)⟫_ℝ)) := by
  intro eig μInf
  have heig_eq : eig = (2 * modSphBesselI 1 1 / Real.pi) *
      (modSphBesselK 1 1 + deriv (modSphBesselK 1) 1) := by
    dsimp [eig]
    have hsl := slRad_one_eq 1 zero_lt_one
    have hdl := dlRad_one_sub_half_eq 1 zero_lt_one
    rw [one_pow, mul_one] at hdl
    rw [hsl]
    linear_combination hdl
  have heig_neg : eig < 0 := by
    rw [heig_eq]
    exact mul_neg_of_pos_of_neg (div_pos (mul_pos two_pos (modSphBesselI_pos 1 zero_lt_one))
      Real.pi_pos) modSphBesselK_one_add_deriv_neg
  have heig_ne : eig ≠ 0 := heig_neg.ne
  let Y1 : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) 1 :=
    ⟨MvPolynomial.sphereEval (MvPolynomial.X 0),
      MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule (by
        rw [MvPolynomial.harmonicSubmodule_eq_of_le_one le_rfl]
        exact MvPolynomial.isHomogeneous_X (R := ℝ) (0 : Fin 3))⟩
  let Z1 : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) 1 :=
    ⟨eig⁻¹ • (Y1 : C(S², ℝ)), Submodule.smul_mem _ eig⁻¹ Y1.2⟩
  have hZ1 : ∀ y : S², μInf (y : ℝ³) = (Z1 : C(S², ℝ)) y := fun y ↦ by
    change eig⁻¹ * (y : ℝ³) 0 = eig⁻¹ * MvPolynomial.sphereEval (MvPolynomial.X 0) y
    simp [MvPolynomial.sphereEval_apply]
  have hbie : IsConfiningShellBIE 1 1 (EuclideanSpace.single (0 : Fin 3) 1) μInf := by
    rw [isConfiningShellBIE_iff]
    intro x hx
    rw [confiningShell_some, Metric.mem_sphere, dist_zero_right] at hx
    let u : S² := ⟨x, by simpa [Metric.mem_sphere, dist_zero_right] using hx⟩
    have hsl : sphereSL 1 0 1 μInf (u : ℝ³) = slRad 1 1 1 * μInf (u : ℝ³) := by
      simpa [unitSL_def, hZ1 u] using unitSL_sphericalHarmonic_eq_one 1 Z1 zero_le_one hZ1 u
    have hdl : sphereDL 1 0 1 μInf (u : ℝ³) = dlRad 1 1 1 * μInf (u : ℝ³) := by
      simpa [unitDL_def, hZ1 u] using unitDL_sphericalHarmonic_eq_one 1 Z1 zero_le_one hZ1 u
    change -(1 / 2 : ℝ) * μInf (u : ℝ³) +
        (sphereSL 1 0 1 μInf (u : ℝ³) + sphereDL 1 0 1 μInf (u : ℝ³)) =
      ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), (u : ℝ³)⟫_ℝ
    rw [hsl, hdl, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
    have hmul : -(1 / 2 : ℝ) * μInf (u : ℝ³) +
        (slRad 1 1 1 * μInf (u : ℝ³) + dlRad 1 1 1 * μInf (u : ℝ³)) = eig * μInf (u : ℝ³) := by
      dsimp [eig]; ring
    rw [hmul]
    dsimp [μInf]
    rw [← mul_assoc, mul_inv_cancel₀ heig_ne, one_mul]
  have hcont : ContinuousOn μInf (Metric.sphere 0 1) :=
    (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).continuousOn
  exact ⟨heig_ne, hbie,
    (isConfiningShellBIE_solves_interior zero_le_one zero_lt_one hcont hbie).2.2⟩

/-- Joint witness for `isBipolarBIE_solves_transmissionBVP` (`M = 1, λ = 1, ε = 2, μ = 1, ψ = 0,
E = 0`) together with `dielectricSpherePotential_isBipolarTransmissionBVP`. -/
theorem witness_bipolarBIE_joint :
    let c : Fin 1 → ℝ³ := fun _ ↦ 0
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let e₀ : ℝ³ := EuclideanSpace.single (0 : Fin 3) 1
    let Q0 : ℝ := 1 + dlRad 0 1 1 - dlRad 0 0 1
    let Q2 : ℝ :=
      (particlesHadDL' 1 c r (fun _ ↦ 1) 0 e₀ - 2 * particlesHadDL' 0 c r (fun _ ↦ 1) 0 e₀) / 4
    let Q : ℝ³ → ℝ := fun x ↦ Q0 + Q2 * (‖x‖ ^ 2 - 1)
    0 < Q0 ∧ IsParticleSuspension c r (some 5) ∧
      IsBipolarBIE 1 2 c r Q 0 (fun _ ↦ 0) (fun _ ↦ 1) ∧
      IsBipolarTransmissionBVP c r 5 1 2 (fun _ ↦ 12 * Q2)
        (bipolarPotential 1 c r Q 0 (fun _ ↦ 0) (fun _ ↦ 1)) := by
  intro c r e₀ Q0 Q2 Q
  have hS : IsParticleSuspension c r (some 5) :=
    dielectricSphere_isParticleSuspension zero_lt_one (by norm_num)
  have hQ0 : 0 < Q0 := by
    dsimp [Q0]
    rw [dlRad_zero_one 0, Nat.cast_zero, mul_zero, zero_add, mul_one]
    have hdl : 0 < dlRad 0 1 1 + 1 / 2 := by
      rw [dlRad_one_plus_half_eq 0 zero_lt_one]
      exact div_pos (mul_pos (mul_pos (by norm_num) deriv_modSphBesselI_zero_one_pos)
        (modSphBesselK_pos 0 zero_lt_one)) Real.pi_pos
    linarith
  have hQ_cd : ContDiff ℝ ∞ Q :=
    contDiff_const.add (contDiff_const.mul ((contDiff_id.norm_sq ℝ).sub contDiff_const))
  have hQ_pde : ∀ x : ℝ³, Δ Q x = (12 * Q2) / 2 := fun x ↦ by
    have hgrad : ∀ y : ℝ³, ∇ Q y = (2 * Q2) • y := fun y ↦ by
      have h0 : HasFDerivAt (fun z : ℝ³ ↦ ‖z‖ ^ 2) (toDual ℝ ℝ³ ((2 : ℝ) • y)) y := by
        have h := (TauCeti.hasGradientAt_norm_sq_sub (0 : ℝ³) y).hasFDerivAt
        exact (h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp)).congr_fderiv
          (by ext w; simp)
      have hfd : HasFDerivAt Q (Q2 • toDual ℝ ℝ³ ((2 : ℝ) • y)) y :=
        ((h0.sub_const 1).const_mul Q2).const_add Q0
      refine (hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv ?_)).gradient
      ext w; simp; ring
    have hdiv : divVec (∇ Q) x = 6 * Q2 := by
      let b := EuclideanSpace.basisFun (Fin 3) ℝ
      have hfd : HasFDerivAt (∇ Q) ((2 * Q2) • ContinuousLinearMap.id ℝ ℝ³) x := by
        rw [funext hgrad]; exact (hasFDerivAt_id x).const_smul (2 * Q2)
      rw [divVec_eq_sum_orthonormalBasis b, hfd.fderiv]
      simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
      ring
    rw [← divVec_gradient_eq_laplacian (hQ_cd.contDiffAt.of_le (by simp)), hdiv]; ring
  have hbie : IsBipolarBIE 1 2 c r Q 0 (fun _ ↦ 0) (fun _ ↦ 1) := by
    rw [isBipolarBIE_iff]
    intro k x hx
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    rw [particleSurface_def, Metric.mem_sphere, dist_zero_right] at hx
    have hx1 : ‖x‖ = 1 := by simpa [r] using hx
    let u : S² := ⟨x, by simpa [Metric.mem_sphere, dist_zero_right] using hx1⟩
    have hc0 : c 0 = 0 := rfl
    have hr0 : r 0 = 1 := rfl
    have hxu : x = (u : ℝ³) := rfl
    have hν : particleNormal (c 0) (r 0) x = x := by
      rw [hc0, hr0, particleNormal_def, sub_zero, inv_one, one_smul]
    have hsl0 : ∀ lam : ℝ, particlesSL lam c r (fun _ ↦ 0) x = 0 := fun lam ↦ by
      simp [particlesSL_def, sphereSL_def, sphereIntegral_def]
    have hsl'0 : ∀ lam : ℝ, particlesSL' lam c r (fun _ ↦ 0) x x = 0 := fun lam ↦ by
      simp [particlesSL'_def, sphereSL'_def, sphereIntegral_def]
    have hdl1 : particlesDL 1 c r (fun _ ↦ 1) x = dlRad 0 1 1 := by
      rw [particlesDL_def, Fin.sum_univ_one, hc0, hr0, hxu, ← unitDL_def,
        unitDL_const_one_eq 1 1 zero_le_one u, one_mul]
    have hdl0 : particlesDL 0 c r (fun _ ↦ 1) x = dlRad 0 0 1 := by
      rw [particlesDL_def, Fin.sum_univ_one, hc0, hr0, hxu, ← unitDL_def,
        unitDL_const_one_eq 0 1 le_rfl u, one_mul]
    have hQ_val : Q x = Q0 := by dsimp [Q]; rw [hx1]; ring
    have hQ_fd : fderiv ℝ Q x x = 2 * Q2 := by
      dsimp [Q]; rw [quadraticRadial_fderiv_self Q0 Q2 x, hx1]; ring
    have hhad0 := particlesHadDL'_unit_zero_const_one u
    have hhad0_e0 : particlesHadDL' 0 c r (fun _ ↦ 1) 0 e₀ = 0 :=
      particlesHadDL'_unit_zero_const_one u0
    have hhad1 := particlesHadDL'_unit_one_const_one u
    constructor
    · rw [hsl0 1, hsl0 0, sub_zero, add_zero, hdl1, hdl0, hQ_val]
      dsimp [Q0]; ring
    · rw [hν, hsl'0 1, hsl'0 0, show particlesHadDL' 1 c r (fun _ ↦ 1) 0 x =
          particlesHadDL' 1 c r (fun _ ↦ 1) 0 e₀ from hhad1,
        show particlesHadDL' 0 c r (fun _ ↦ 1) 0 x = 0 from hhad0, hQ_fd,
        show fderiv ℝ (0 : ℝ³ → ℝ) x = 0 from (hasFDerivAt_const (0 : ℝ) x).fderiv]
      dsimp [Q2]; rw [hhad0_e0]; simp; ring
  have hE0_pde : ∀ x : ℝ³, Δ (0 : ℝ³ → ℝ) x = 1 ^ 2 * (0 : ℝ³ → ℝ) x := fun x ↦ by
    rw [show (0 : ℝ³ → ℝ) = fun _ ↦ (0 : ℝ) from rfl, InnerProductSpace.laplacian_const]
    simp
  have hbvp := isBipolarBIE_solves_transmissionBVP zero_le_one hS (hQ_cd.contDiffOn.of_le (by simp))
    (fun x _ ↦ hQ_pde x) (fun _ _ _ ↦ hQ_cd.contDiffAt.of_le (by simp))
    (contDiffOn_const) (fun x _ ↦ hE0_pde x)
    (fun _ _ _ ↦ contDiffAt_const) (fun _ ↦ continuousOn_const) (fun _ ↦ continuousOn_const)
    (fun _ _ _ ↦ contDiffAt_const) hbie
  exact ⟨hQ0, hS, hbie, hbvp⟩

/-- Joint non-vacuity witness for phoretic annulus compatibility (`A = 1`, `A_∞ = -1 / 16` on
`1 < ‖x‖ < 4` with `C(x) = ‖x‖⁻¹`) and Saturn swimmer velocity `(4/3) e₂`. -/
theorem witness_phoretic_and_saturn_joint :
    let C : ℝ³ → ℝ := fun x ↦ ‖x‖ ^ (-1 : ℝ)
    IsPhoreticConcentrationBVP (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1) (some 4)
      (fun _ _ ↦ 1) (-(1 / 16 : ℝ)) C ∧
      sphereIntegral 0 4 (fun _ ↦ -(1 / 16 : ℝ)) + sphereIntegral 0 1 (fun _ ↦ (1 : ℝ)) = 0 ∧
      andersonVelocity 1 (saturnSlip 3 5 1) = WithLp.toLp 2 ![0, 0, (4 / 3 : ℝ)] := by
  intro C
  have hC_cd : ContDiffOn ℝ 2 C ({0}ᶜ : Set ℝ³) := by
    have hns : ContDiffOn ℝ ∞ (fun x : ℝ³ ↦ ‖x‖ ^ 2) ({0}ᶜ : Set ℝ³) :=
      (contDiff_id.norm_sq ℝ).contDiffOn
    exact ((ContDiffOn.rpow_const_of_ne (p := -(1 / 2 : ℝ)) hns
      fun x hx ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)).congr fun x _ ↦ by
      dsimp [C]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x), Nat.cast_ofNat]
      norm_num).of_le (by simp)
  have hsub : closure (annulusDomain 1 4) ⊆ ({0}ᶜ : Set ℝ³) := fun x hx h0 ↦ by
    rw [closure_annulusDomain one_pos (by norm_num : (1 : ℝ) < 4), Set.mem_ofPred_eq, h0,
      norm_zero] at hx
    linarith [hx.1]
  have hext : exteriorDomain (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1) (some 4) =
      annulusDomain 1 4 := by
    ext x; rw [exteriorDomain_def, annulusDomain_def]
    simp [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, and_comm]
  have hC_grad : ∀ {x : ℝ³}, x ≠ 0 → ∇ C x = -(‖x‖ ^ (-3 : ℝ)) • x := fun hx ↦ by
    refine (hasGradientAt_iff_hasFDerivAt.mpr
      ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-1 : ℝ) hx).congr_fderiv ?_)).gradient
    ext w; simp [show (-1 : ℝ) - 2 = -3 by norm_num, toDual_apply_apply]
  have hbvp : IsPhoreticConcentrationBVP (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1) (some 4)
      (fun _ _ ↦ 1) (-(1 / 16 : ℝ)) C := by
    rw [isPhoreticConcentrationBVP_def]
    refine ⟨hC_cd.mono (hext.symm ▸ subset_closure.trans hsub), fun x hx ↦ ?_, fun x hx ↦ ?_,
      fun k x hx ↦ ?_⟩
    · have hx0 : x ≠ 0 := hsub (subset_closure (hext ▸ hx))
      rw [TauCeti.laplacian_norm_rpow_of_ne (-1 : ℝ) hx0, finrank_euclideanSpace_fin]
      norm_num
    · rw [confiningShell_some, Metric.mem_sphere, dist_zero_right] at hx
      have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
      rw [hC_grad hx0, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hx]
      norm_num
    · rw [particleSurface_def, Metric.mem_sphere, dist_zero_right] at hx
      have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
      rw [particleNormal_def, sub_zero, inv_one, one_smul, hC_grad hx0, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hx]
      norm_num
  have hcomp := phoretic_annulus_compatibility one_pos (by norm_num) isOpen_ne hsub
    (hC_cd.mono subset_rfl) hbvp
  have hvel := andersonVelocity_saturn 3 5 one_pos
  norm_num at hvel
  exact ⟨hbvp, hcomp, hvel⟩

/-- Non-diagonal strictly diagonally dominant 3x3 collision LCP witness (`IsCollisionLCP`) with
proved uniqueness via `collisionLCP_unique_of_strictDiagDom`. -/
theorem witness_collisionLCP_unique :
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 1 / 2, 0], ![1 / 2, 2, 0], ![0, 0, 2]]
    let q : Fin 3 → ℝ := ![-1, -1, 1]
    let f : Fin 3 → ℝ := ![2 / 5, 2 / 5, 0]
    IsCollisionLCP M q f ∧ ∀ g : Fin 3 → ℝ, IsCollisionLCP M q g → g = f := by
  intro M q f
  have hsol : IsCollisionLCP M q f := by
    rw [isCollisionLCP_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> simp [f] <;> norm_num
    · fin_cases i <;> simp [M, f, q] <;> norm_num
    · fin_cases i <;> simp [M, f, q] <;> norm_num
  have hdom : M.IsStrictlyRowDiagDominant := by
    rw [Matrix.isStrictlyRowDiagDominant_iff]
    intro i
    rw [Matrix.offDiagRowSum_def]
    fin_cases i <;> simp [M, Fin.sum_univ_three]
    all_goals norm_num
  have hdiag : ∀ i, 0 < M i i := fun i ↦ by fin_cases i <;> simp [M]
  exact ⟨hsol, fun g hg ↦ collisionLCP_unique_of_strictDiagDom hdom hdiag hg hsol⟩

/-- Non-degenerate Stokes mobility witness (`M = 1`, translating unit sphere via
`TauCeti.PDE.stokesSphereVel`) inhabiting `IsStokesMobilitySolution` with nonzero drag `F 0`
and nonzero translation velocity `v 0`. -/
theorem witness_stokesMobility_nonzero :
    let e₀ : ℝ³ := EuclideanSpace.single (0 : Fin 3) 1
    let c : Fin 1 → ℝ³ := fun _ ↦ 0
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let F : Fin 1 → ℝ³ := fun _ ↦ (6 * Real.pi) • e₀
    let T : Fin 1 → ℝ³ := fun _ ↦ 0
    let v : Fin 1 → ℝ³ := fun _ ↦ e₀
    let angVel : Fin 1 → ℝ³ := fun _ ↦ 0
    let u : ℝ³ → ℝ³ := fun x ↦ TauCeti.PDE.stokesSphereVel 1 (-e₀) x + e₀
    let p : ℝ³ → ℝ := TauCeti.PDE.stokesSpherePress 1 1 (-e₀)
    IsDisjointParticles c r ∧ F 0 ≠ 0 ∧ v 0 ≠ 0 ∧
      IsStokesMobilitySolution c r F T v angVel u p := by
  intro e₀ c r F T v angVel u p
  have he0_eq : e₀ = e0 := rfl
  have hdisj : IsDisjointParticles c r := by
    rw [isDisjointParticles_iff]
    exact ⟨fun _ ↦ zero_lt_one, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have he0_ne : e₀ ≠ 0 := by
    intro h; have hn := norm_e0; rw [← he0_eq, h, norm_zero] at hn; norm_num at hn
  have hF0 : F 0 ≠ 0 :=
    smul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) he0_ne
  refine ⟨hdisj, hF0, he0_ne, ?_⟩
  rw [isStokesMobilitySolution_def]
  have hsub : exteriorDomain c r none ⊆ ({0}ᶜ : Set ℝ³) := fun x hx hm ↦ by
    rw [exteriorDomain_def, shellInterior_none, Set.mem_sdiff, Set.mem_iUnion] at hx
    refine hx.2 ⟨0, ?_⟩
    rw [Set.mem_singleton_iff] at hm
    rw [Metric.mem_closedBall, dist_eq_norm, hm, show c 0 = 0 from rfl, sub_zero, norm_zero]
    exact zero_le_one
  have hst_ne : IsHomogeneousStokesOn ({0}ᶜ : Set ℝ³) 1 u p := by
    have h1 := isHomogeneousStokesOn_iff.mp
      (TauCeti.PDE.isHomogeneousStokesOn_stokesSphere 1 zero_lt_one (-e₀))
    have h2 := isHomogeneousStokesOn_iff.mp
      (TauCeti.PDE.isHomogeneousStokesOn_const ({0}ᶜ : Set ℝ³) 1 e₀ 0)
    have hadd := h1.add isOpen_ne h2
    have h0_eq : (0 : ℝ³ → ℝ³) + 0 = 0 := add_zero 0
    have hu_eq : TauCeti.PDE.stokesSphereVel 1 (-e₀) + (fun _ ↦ e₀) = u := rfl
    have hp_eq : TauCeti.PDE.stokesSpherePress 1 1 (-e₀) + (fun _ ↦ (0 : ℝ)) = p :=
      funext fun x ↦ add_zero _
    have hset : ({y : ℝ³ | y ≠ 0} : Set ℝ³) = ({0}ᶜ : Set ℝ³) := rfl
    rw [h0_eq, hu_eq, hp_eq, hset] at hadd
    exact isHomogeneousStokesOn_iff.mpr hadd
  have hdec : Tendsto u (Filter.cocompact ℝ³) (𝓝 0) := by
    have h := (TauCeti.PDE.tendsto_stokesSphereVel_cocompact 1 (-e₀)).add
      (tendsto_const_nhds (x := e₀))
    simpa [u] using h
  have hbc : ∀ k x, x ∈ particleSurface (c k) (r k) →
      u x = v k + cross3 (angVel k) (x - c k) := fun k x hx ↦ by
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    rw [particleSurface_def, Metric.mem_sphere, dist_eq_norm, show c 0 = 0 from rfl,
      show r 0 = 1 from rfl, sub_zero] at hx
    simp only [u, v, angVel, InnerProductGeometry.cross3_zero_left, add_zero]
    rw [TauCeti.PDE.stokesSphereVel_eq_zero_of_norm_eq zero_lt_one (-e₀) hx, zero_add]
  have hcs_eq : ∀ {x : ℝ³}, x ≠ 0 → cauchyStress 1 u p x =
      cauchyStress 1 (TauCeti.PDE.stokesSphereVel 1 (-e₀)) p x := fun {x} hx ↦ by
    have hd : DifferentiableAt ℝ (TauCeti.PDE.stokesSphereVel 1 (-e₀)) x :=
      ((TauCeti.PDE.contDiffOn_stokesSphereVel 1 (-e₀)).differentiableOn
        (by simp)).differentiableAt (isOpen_ne.mem_nhds hx)
    have hfd : fderiv ℝ u x = fderiv ℝ (TauCeti.PDE.stokesSphereVel 1 (-e₀)) x := by
      rw [show u = TauCeti.PDE.stokesSphereVel 1 (-e₀) + fun _ ↦ e₀ from rfl,
        (hd.hasFDerivAt.add (hasFDerivAt_const e₀ x)).fderiv, add_zero]
    ext w; simp only [cauchyStress_apply, hfd]
  have hnf : ∀ k, netForce (cauchyStress 1 u p) (c k) (r k) = -(F k) := fun k ↦ by
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    rw [netForce_def, sphereIntegral_def, show c 0 = 0 from rfl, show r 0 = 1 from rfl]
    simp only [one_pow, one_smul, zero_add]
    have hpt : ∀ z : S²,
        cauchyStress 1 u p (z : ℝ³) (particleNormal 0 1 (z : ℝ³)) =
          cauchyStress 1 (TauCeti.PDE.stokesSphereVel 1 (-e₀))
            (TauCeti.PDE.stokesSpherePress 1 1 (-e₀)) (z : ℝ³) (z : ℝ³) :=
      fun z ↦ by
        have hz0 : (z : ℝ³) ≠ 0 := fun h ↦ by
          have hn := norm_eq_of_mem_sphere z; rw [h, norm_zero] at hn; norm_num at hn
        rw [hcs_eq hz0, particleNormal_def, sub_zero, inv_one, one_smul]
    simp_rw [hpt]
    have hi := TauCeti.PDE.integral_sphere_cauchyStress_stokesSphere zero_lt_one 1 (-e₀)
    simp only [one_pow, one_smul, mul_one] at hi
    rw [hi, smul_neg]
  have hnt : ∀ k, netTorque (cauchyStress 1 u p) (c k) (r k) = -(T k) := fun k ↦ by
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    rw [netTorque_def, sphereIntegral_def, show c 0 = 0 from rfl, show r 0 = 1 from rfl]
    simp only [one_pow, one_smul, zero_add]
    have hpt : ∀ z : S²,
        cross3 ((z : ℝ³) - 0) (cauchyStress 1 u p (z : ℝ³) (particleNormal 0 1 (z : ℝ³))) =
          cross3 (z : ℝ³) ((3 * (1 : ℝ) / (2 * 1)) • (-e₀)) := fun z ↦ by
      have hz1 : ‖(z : ℝ³)‖ = 1 := norm_eq_of_mem_sphere z
      have hz0 : (z : ℝ³) ≠ 0 := fun h ↦ by
        rw [h, norm_zero] at hz1; norm_num at hz1
      rw [sub_zero, hcs_eq hz0, particleNormal_def, sub_zero, inv_one, one_smul]
      congr 1
      have hcsn := TauCeti.PDE.cauchyStress_stokesSphere_normal zero_lt_one 1 (-e₀) hz1
      simpa only [inv_one, one_smul] using hcsn
    simp_rw [hpt]
    have hodd : ∀ z : ℝ³, cross3 (-z) ((3 * (1 : ℝ) / (2 * 1)) • (-e₀)) =
        -cross3 z ((3 * (1 : ℝ) / (2 * 1)) • (-e₀)) := fun z ↦
      InnerProductGeometry.cross3_neg_left _ _
    rw [integral_toSphere_odd_eq_zero
      (f := fun z ↦ cross3 z ((3 * (1 : ℝ) / (2 * 1)) • (-e₀))) hodd]
    simp [T]
  exact ⟨hst_ne.mono hsub, hdec, hbc, hnf, hnt⟩

private lemma sphereIntegral_cross3_e2_eq_zero :
    sphereIntegral 0 1 (fun y ↦ cross3 e2 y) = 0 := by
  rw [sphereIntegral_def, one_pow, one_smul]
  simp only [zero_add, one_smul]
  exact integral_toSphere_odd_eq_zero (fun z ↦ InnerProductGeometry.cross3_neg_right e2 z)

private lemma sphereIntegral_cross3_e2_self :
    sphereIntegral 0 1 (fun y ↦ cross3 (y - 0) (cross3 e2 y)) = (8 * Real.pi / 3 : ℝ) • e2 := by
  rw [sphereIntegral_def, one_pow, one_smul]
  simp only [zero_add, one_smul]
  have hpt : ∀ z : S²,
      cross3 ((z : ℝ³) - 0) (cross3 e2 (z : ℝ³)) = e2 - ⟪(z : ℝ³), e2⟫_ℝ • (z : ℝ³) :=
    fun z ↦ by
      rw [sub_zero, cross3_cross3_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z,
        one_pow, one_smul]
  simp_rw [hpt]
  have hi1 : Integrable (fun _ : S² ↦ e2) (volume : Measure ℝ³).toSphere :=
    continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun z : S² ↦ ⟪(z : ℝ³), e2⟫_ℝ • (z : ℝ³))
      (volume : Measure ℝ³).toSphere :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hi1 hi2, integral_const, Measure.toSphere_real_apply_univ,
    finrank_euclideanSpace_fin, ← TauCeti.PDE.unitSphereArea_def, TauCeti.PDE.unitSphereArea_three,
    integral_toSphere_inner_self, ← sub_smul]
  congr 1; ring

private lemma rotlet_cross3_e2_eq {x : ℝ³} (hx : x ≠ 0) :
    rotletKernel x 0 ((8 * Real.pi / 3 : ℝ) • e2) = (3 * ‖x‖ ^ 3)⁻¹ • cross3 e2 x := by
  rw [rotletKernel_def, sub_zero, InnerProductGeometry.cross3_smul_left, smul_smul, smul_smul,
    Real.rpow_neg (norm_nonneg x), Real.rpow_ofNat]
  congr 1; field_simp [Real.pi_ne_zero, norm_ne_zero_iff.mpr hx]

private lemma isHomogeneousStokesOn_rigidRot (c₀ : ℝ) (q : ℝ³) :
    IsHomogeneousStokesOn univ 1 (fun x ↦ c₀ • cross3 q x) 0 := by
  let L : ℝ³ →L[ℝ] ℝ³ := c₀ • cross3CLM_nv q
  have hL : (fun x ↦ c₀ • cross3 q x) = L := rfl
  rw [hL, isHomogeneousStokesOn_iff, isClassicalStokesSolutionOn_iff]
  refine ⟨L.contDiff.contDiffOn, differentiableOn_const (0 : ℝ), fun x _ ↦ ?_,
    fun x _ ↦ ?_⟩
  · let b := EuclideanSpace.basisFun (Fin 3) ℝ
    rw [pointwiseDiv_apply, L.fderiv, LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [b.coe_toBasis_repr_apply, b.repr_apply_apply]
    change ⟪b i, c₀ • cross3 q (b i)⟫_ℝ = 0
    rw [real_inner_smul_right, real_inner_comm, InnerProductGeometry.inner_cross3_right_self,
      mul_zero]
  · let b := EuclideanSpace.basisFun (Fin 3) ℝ
    have hfd : fderiv ℝ (⇑L) = fun _ ↦ L := funext fun y ↦ L.hasFDerivAt.fderiv
    have hlap : Δ (⇑L) x = 0 := by
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        (by rw [hfd]; exact (hasFDerivAt_const L x).differentiableAt)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have heq : (fun y ↦ fderiv ℝ (⇑L) y (b i)) = fun _ ↦ L (b i) :=
        funext fun y ↦ by rw [hfd]
      rw [heq, fderiv_const_apply]; simp
    have hgrad : ∇ (0 : ℝ³ → ℝ) x = 0 := by simp [gradient]
    rw [stokesResidual_def, hlap, hgrad, smul_zero, neg_zero, add_zero, Pi.zero_apply]

private lemma cauchyStress_rigidRot (c₀ : ℝ) (q x : ℝ³) :
    cauchyStress 1 (fun y ↦ c₀ • cross3 q y) 0 x = 0 := by
  let L : ℝ³ →L[ℝ] ℝ³ := c₀ • cross3CLM_nv q
  have hL : (fun y ↦ c₀ • cross3 q y) = L := rfl
  have hfd : fderiv ℝ L x = L := L.hasFDerivAt.fderiv
  have hadj : L.adjoint = -L := by
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
    change ⟪v, c₀ • cross3 q w⟫_ℝ = -⟪c₀ • cross3 q v, w⟫_ℝ
    rw [real_inner_smul_right, real_inner_smul_left, ← inner_cross3_swap,
      InnerProductGeometry.cross3_anticomm v q, inner_neg_left, mul_neg]
  ext v
  rw [hL, cauchyStress_apply, Pi.zero_apply, zero_smul, neg_zero, zero_add, one_smul, hfd, hadj]
  simp

/-- Non-degenerate phoretic Stokes slip BVP witness (`M = 1, R_∞ = 2`, rotating Couette flow with
nonzero tangential slip, nonzero angular velocity `ω = (1/4) e₂`, and nonzero torque
`T = (8π/3) e₂`) inhabiting `IsPhoreticStokesSolution`. -/
theorem witness_phoreticStokes_nonzero :
    let e₂ : ℝ³ := EuclideanSpace.single (2 : Fin 3) 1
    let c : Fin 1 → ℝ³ := fun _ ↦ 0
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let u_slip : Fin 1 → ℝ³ → ℝ³ := fun _ x ↦ (1 / 24 : ℝ) • cross3 e₂ x
    let F : Fin 1 → ℝ³ := fun _ ↦ 0
    let T : Fin 1 → ℝ³ := fun _ ↦ (8 * Real.pi / 3 : ℝ) • e₂
    let v : Fin 1 → ℝ³ := fun _ ↦ 0
    let angVel : Fin 1 → ℝ³ := fun _ ↦ (1 / 4 : ℝ) • e₂
    let u₀ : ℝ³ → ℝ³ :=
      fun x ↦ rotletKernel x 0 ((8 * Real.pi / 3 : ℝ) • e₂) - (1 / 24 : ℝ) • cross3 e₂ x
    IsParticleSuspension c r (some 2) ∧ T 0 ≠ 0 ∧ angVel 0 ≠ 0 ∧
      (∀ k x, ⟪u_slip k x, particleNormal (c k) (r k) x⟫_ℝ = 0) ∧
      IsPhoreticStokesSolution c r (some 2) u_slip F T v angVel u₀ 0 := by
  intro e₂ c r u_slip F T v angVel u₀
  have he2_eq : e₂ = e2 := rfl
  have hdisj : IsDisjointParticles c r := by
    rw [isDisjointParticles_iff]
    exact ⟨fun _ ↦ zero_lt_one, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have hS : IsParticleSuspension c r (some 2) := by
    refine isParticleSuspension_iff.mpr ⟨hdisj, (isConfinedParticles_some c r 2).mpr
      ⟨two_pos, fun i ↦ by have hi0 := Subsingleton.elim i 0; subst hi0; simp [c, r]⟩⟩
  have he2_ne : e₂ ≠ 0 := fun h ↦ by
    have hn := norm_e2; rw [← he2_eq, h, norm_zero] at hn; norm_num at hn
  have hT0 : T 0 ≠ 0 :=
    smul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (by norm_num)) he2_ne
  have hang0 : angVel 0 ≠ 0 := smul_ne_zero (by norm_num) he2_ne
  have hslip_n : ∀ k x, ⟪u_slip k x, particleNormal (c k) (r k) x⟫_ℝ = 0 := fun k x ↦ by
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    rw [show c 0 = 0 from rfl, show r 0 = 1 from rfl, particleNormal_def, sub_zero, inv_one,
      one_smul]
    dsimp [u_slip]
    rw [real_inner_smul_left, InnerProductGeometry.inner_cross3_right_self, mul_zero]
  refine ⟨hS, hT0, hang0, hslip_n, ?_⟩
  rw [isPhoreticStokesSolution_def]
  have hsub : exteriorDomain c r (some 2) ⊆ ({y : ℝ³ | y ≠ 0}) := fun x hx hm ↦ by
    rw [exteriorDomain_def, shellInterior_some, Set.mem_sdiff, Set.mem_iUnion] at hx
    refine hx.2 ⟨0, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, hm, show c 0 = 0 from rfl, sub_zero, norm_zero]
    exact zero_le_one
  have hu_eq : u₀ = (fun x ↦ rotletKernel x 0 ((8 * Real.pi / 3 : ℝ) • e₂)) +
      fun x ↦ -(1 / 24 : ℝ) • cross3 e₂ x := by
    ext x i; simp [u₀, sub_eq_add_neg]
  have hst : IsHomogeneousStokesOn (exteriorDomain c r (some 2)) 1 u₀ 0 := by
    have h1 := isHomogeneousStokesOn_iff.mp
      (isHomogeneousStokesOn_rotletKernel 1 0 ((8 * Real.pi / 3 : ℝ) • e₂))
    have h2 := isHomogeneousStokesOn_iff.mp
      ((isHomogeneousStokesOn_rigidRot (-(1 / 24 : ℝ)) e₂).mono
        (subset_univ {y : ℝ³ | y ≠ 0}))
    have hadd := h1.add isOpen_ne h2
    have h0eq : (0 : ℝ³ → ℝ) + (0 : ℝ³ → ℝ) = 0 := by ext x; simp
    have h0eq' : (0 : ℝ³ → ℝ³) + (0 : ℝ³ → ℝ³) = 0 := by ext x; simp
    rw [← hu_eq, h0eq, h0eq'] at hadd
    exact (isHomogeneousStokesOn_iff.mpr hadd).mono hsub
  have hsh : ∀ x ∈ confiningShell (some 2), u₀ x = 0 := fun x hx ↦ by
    rw [confiningShell_some, Metric.mem_sphere, dist_zero_right] at hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    dsimp [u₀]
    rw [he2_eq, rotlet_cross3_e2_eq hx0, hx]
    norm_num
  have hpart : ∀ k x, x ∈ particleSurface (c k) (r k) →
      u₀ x = u_slip k x + v k + cross3 (angVel k) (x - c k) := fun k x hx ↦ by
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    rw [particleSurface_def, Metric.mem_sphere, dist_eq_norm, show c 0 = 0 from rfl,
      show r 0 = 1 from rfl, sub_zero] at hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    dsimp [u₀, u_slip, v, angVel]
    rw [he2_eq, rotlet_cross3_e2_eq hx0, hx, one_pow, mul_one, add_zero, sub_zero,
      InnerProductGeometry.cross3_smul_left]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hcs_eq : ∀ {x : ℝ³}, x ≠ 0 → cauchyStress 1 u₀ 0 x =
      cauchyStress 1 (fun y ↦ rotletKernel y 0 ((8 * Real.pi / 3 : ℝ) • e₂)) 0 x :=
    fun {x} hx ↦ by
      have hrot_st := isHomogeneousStokesOn_iff.mp
        (isHomogeneousStokesOn_rotletKernel 1 0 ((8 * Real.pi / 3 : ℝ) • e₂))
      have hd1 : DifferentiableAt ℝ (fun y ↦ rotletKernel y 0 ((8 * Real.pi / 3 : ℝ) • e₂)) x :=
        (hrot_st.contDiffOn_vel.differentiableOn (by simp)).differentiableAt
          (isOpen_ne.mem_nhds hx)
      have hd2 : DifferentiableAt ℝ (fun y ↦ -(1 / 24 : ℝ) • cross3 e₂ y) x :=
        (-(1 / 24 : ℝ) • cross3CLM_nv e₂).differentiableAt
      have hfd : fderiv ℝ u₀ x =
          fderiv ℝ (fun y ↦ rotletKernel y 0 ((8 * Real.pi / 3 : ℝ) • e₂)) x +
            fderiv ℝ (fun y ↦ -(1 / 24 : ℝ) • cross3 e₂ y) x := by
        rw [hu_eq, fderiv_add hd1 hd2]
      have hcs_lin := cauchyStress_rigidRot (-(1 / 24 : ℝ)) e₂ x
      ext w i
      have hlin_w := congrArg (fun M : ℝ³ →L[ℝ] ℝ³ ↦ M w i) hcs_lin
      simp only [cauchyStress_apply, Pi.zero_apply, zero_smul, neg_zero, zero_add, one_smul,
        zero_apply, PiLp.zero_apply] at hlin_w ⊢
      rw [hfd, map_add]
      simp only [add_apply, PiLp.add_apply] at hlin_w ⊢
      linarith
  have hnf : ∀ k, netForce (cauchyStress 1 u₀ 0) (c k) (r k) = -(F k) := fun k ↦ by
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    have hrot_nf := netForce_rotlet_sphere 0 ((8 * Real.pi / 3 : ℝ) • e₂) zero_lt_one
    have hF0 : -(F 0) = 0 := by simp [F]
    rw [hF0, ← hrot_nf, netForce_def, netForce_def, sphereIntegral_def, sphereIntegral_def,
      show c 0 = 0 from rfl, show r 0 = 1 from rfl]
    simp only [one_pow, one_smul, zero_add]
    refine congrArg (fun I ↦ I) (integral_congr_ae (Eventually.of_forall fun z ↦ ?_))
    have hz0 : (z : ℝ³) ≠ 0 := fun h ↦ by
      have hn := norm_eq_of_mem_sphere z; rw [h, norm_zero] at hn; norm_num at hn
    dsimp only; rw [hcs_eq hz0]
  have hnt : ∀ k, netTorque (cauchyStress 1 u₀ 0) (c k) (r k) = -(T k) := fun k ↦ by
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    have hrot_nt := netTorque_rotlet_sphere 0 ((8 * Real.pi / 3 : ℝ) • e₂) zero_lt_one
    rw [← hrot_nt, netTorque_def, netTorque_def, sphereIntegral_def, sphereIntegral_def,
      show c 0 = 0 from rfl, show r 0 = 1 from rfl]
    simp only [one_pow, one_smul, zero_add]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hz0 : (z : ℝ³) ≠ 0 := fun h ↦ by
      have hn := norm_eq_of_mem_sphere z; rw [h, norm_zero] at hn; norm_num at hn
    dsimp only; rw [hcs_eq hz0]
  exact ⟨hst, hsh, hpart, hnf, hnt⟩

/-- Joint phoretic Stokes BIE witness (`M = 1, R_∞ = 2`) inhabiting `StokesBIEsystem_Phoretic`,
matching `stokesBIEsystem_Phoretic_solves_interior`, and proving that `phoreticStokesAnsatz`
agrees identically on `exteriorDomain` with the rotating Couette solution `u₀` of
`witness_phoreticStokes_nonzero`. -/
theorem witness_phoreticStokesBIE_nonzero :
    let e₂ : ℝ³ := EuclideanSpace.single (2 : Fin 3) 1
    let c : Fin 1 → ℝ³ := fun _ ↦ 0
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let μInf : ℝ³ → ℝ³ := fun y ↦ -(1 / 24 : ℝ) • cross3 e₂ y
    let μRB : ℝ³ → ℝ³ := fun y ↦ cross3 e₂ y
    let u_slip : Fin 1 → ℝ³ → ℝ³ := fun _ x ↦ (1 / 24 : ℝ) • cross3 e₂ x
    let F : Fin 1 → ℝ³ := fun _ ↦ 0
    let T : Fin 1 → ℝ³ := fun _ ↦ (8 * Real.pi / 3 : ℝ) • e₂
    let v : Fin 1 → ℝ³ := fun _ ↦ 0
    let angVel : Fin 1 → ℝ³ := fun _ ↦ (1 / 4 : ℝ) • e₂
    let u₀ : ℝ³ → ℝ³ :=
      fun x ↦ rotletKernel x 0 ((8 * Real.pi / 3 : ℝ) • e₂) - (1 / 24 : ℝ) • cross3 e₂ x
    IsParticleSuspension c r (some 2) ∧
      ContinuousOn μInf (confiningShell (some 2)) ∧
      (∀ i, ContinuousOn μRB (particleSurface (c i) (r i))) ∧
      T 0 ≠ 0 ∧
      StokesBIEsystem_Phoretic c r 2 u_slip F T μInf μRB v angVel ∧
      TauCeti.PDE.IsHomogeneousStokesOn (exteriorDomain c r (some 2)) 1
        (phoreticStokesAnsatz c r 2 μInf μRB) (phoreticStokesAnsatzPress c r 2 μInf μRB) ∧
      (∀ x ∈ exteriorDomain c r (some 2), phoreticStokesAnsatz c r 2 μInf μRB x = u₀ x) ∧
      IsPhoreticStokesSolution c r (some 2) u_slip F T v angVel u₀ 0 := by
  intro e₂ c r μInf μRB u_slip F T v angVel u₀
  have he2_eq : e₂ = e2 := rfl
  obtain ⟨hS, hT0, _, _, hsol⟩ := witness_phoreticStokes_nonzero
  have hμInf_cont : ContinuousOn μInf (confiningShell (some 2)) :=
    ((cross3CLM_nv e₂).continuous.const_smul (-(1 / 24 : ℝ))).continuousOn
  have hμRB_cont : ∀ i, ContinuousOn μRB (particleSurface (c i) (r i)) := fun _ ↦
    (cross3CLM_nv e₂).continuous.continuousOn
  have hshV : ∀ x : ℝ³, shellCompletionV 2 μInf x = 0 := fun x ↦ by
    have h0 : sphereIntegral 0 2 (fun y ↦ ⟪μInf y, ‖y‖⁻¹ • y⟫_ℝ) = 0 := by
      rw [sphereIntegral_def]
      have hpt : ∀ z : S², ⟪μInf (0 + (2 : ℝ) • (z : ℝ³)), ‖0 + (2 : ℝ) • (z : ℝ³)‖⁻¹ •
          (0 + (2 : ℝ) • (z : ℝ³))⟫_ℝ = 0 := fun z ↦ by
        dsimp [μInf]
        rw [zero_add, InnerProductGeometry.cross3_smul_right, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
          InnerProductGeometry.inner_cross3_right_self]
        simp only [mul_zero]
      simp_rw [hpt, integral_zero, smul_zero]
    rw [shellCompletionV_def, h0, zero_smul, smul_zero]
  have hpartV : ∀ x : ℝ³, x ≠ 0 →
      particleCompletionV 0 1 μRB x = rotletKernel x 0 ((8 * Real.pi / 3 : ℝ) • e₂) :=
    fun x _ ↦ by
      have hμRB_eq : μRB = fun y ↦ cross3 e2 y := funext fun y ↦ by simp [μRB, he2_eq]
      rw [particleCompletionV_def, hμRB_eq, sphereIntegral_cross3_e2_eq_zero, map_zero, zero_add,
        sphereIntegral_cross3_e2_self, he2_eq]
  have hshDL_eq : ∀ x : ℝ³, shellStokesDL 2 μInf x =
      sphereStokesDL 0 2 (fun y ↦ cross3 (-(1 / 24 : ℝ) • e₂) (y - 0)) x := fun x ↦ by
    rw [shellStokesDL_eq_sphereStokesDL]
    congr 1; funext y
    rw [sub_zero, InnerProductGeometry.cross3_smul_left]
  have hdlRB : ∀ x : ℝ³,
      stokesDL c r μRB x = sphereStokesDL 0 1 (fun y ↦ cross3 e₂ (y - 0)) x := fun x ↦ by
    rw [stokesDL_eq_sum_sphereStokesDL, Fin.sum_univ_one]
    rw [show c 0 = 0 from rfl, show r 0 = 1 from rfl]
    congr 1; funext y; simp [μRB]
  have hbie : StokesBIEsystem_Phoretic c r 2 u_slip F T μInf μRB v angVel := by
    rw [stokesBIEsystem_Phoretic_def, phoreticStokesBIEOp_def]
    refine ⟨fun x hx ↦ ?_, fun k x hx ↦ ?_, fun k ↦ ?_⟩
    · rw [confiningShell_some, Metric.mem_sphere, dist_zero_right] at hx
      have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
      have hgt : (1 : ℝ) < ‖x - 0‖ := by simpa [sub_zero] using show (1 : ℝ) < ‖x‖ by linarith
      have heq : ‖x - 0‖ = 2 := by simpa [sub_zero] using hx
      dsimp only
      rw [hshDL_eq, sphereStokesDL_cross3_of_eq 0 two_pos (-(1 / 24 : ℝ) • e₂) heq,
        hshV x, add_zero, hdlRB, sphereStokesDL_cross3_of_gt 0 one_pos e₂ hgt, add_zero,
        Fin.sum_univ_one, hpartV x hx0, he2_eq, rotlet_cross3_e2_eq hx0, hx, sub_zero,
        InnerProductGeometry.cross3_smul_left]
      dsimp [μInf]; rw [he2_eq]; ext i
      simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · have hk0 : k = 0 := Subsingleton.elim k 0
      subst hk0
      rw [particleSurface_def, Metric.mem_sphere, dist_eq_norm, show c 0 = 0 from rfl,
        show r 0 = 1 from rfl, sub_zero] at hx
      have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
      have hlt : ‖x - 0‖ < 2 := by simpa [sub_zero] using show ‖x‖ < 2 by linarith
      have heq : ‖x - 0‖ = 1 := by simpa [sub_zero] using hx
      dsimp only
      rw [hshDL_eq, sphereStokesDL_cross3_of_lt 0 two_pos (-(1 / 24 : ℝ) • e₂) hlt,
        hdlRB, sphereStokesDL_cross3_of_eq 0 one_pos e₂ heq, Fin.sum_univ_one, hpartV x hx0,
        he2_eq, rotlet_cross3_e2_eq hx0, hx, one_pow, mul_one, stokesBIE_G_def,
        show c 0 = 0 from rfl, sub_zero, InnerProductGeometry.cross3_smul_left]
      dsimp [μRB, u_slip, v, angVel]
      rw [he2_eq, InnerProductGeometry.cross3_smul_left]
      ext i; simp only [PiLp.zero_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    · have hk0 : k = 0 := Subsingleton.elim k 0
      subst hk0
      dsimp only
      rw [stokesBIE_H_def, show c 0 = 0 from rfl, show r 0 = 1 from rfl]
      refine Prod.ext ?_ ?_
      · change sphereIntegral 0 1 (fun y ↦ cross3 e₂ y) = 0
        rw [he2_eq]; exact sphereIntegral_cross3_e2_eq_zero
      · change sphereIntegral 0 1 (fun y ↦ cross3 (y - 0) (cross3 e₂ y)) = _
        rw [he2_eq]; exact sphereIntegral_cross3_e2_self
  have hansatz : ∀ x ∈ exteriorDomain c r (some 2),
      phoreticStokesAnsatz c r 2 μInf μRB x = u₀ x := fun x hx ↦ by
    rw [exteriorDomain_def, shellInterior_some, Set.mem_sdiff, Metric.mem_ball, dist_zero_right,
      Set.mem_iUnion] at hx
    have hlt2 : ‖x - 0‖ < 2 := by simpa [sub_zero] using hx.1
    have hgt1 : 1 < ‖x‖ := by
      rw [← not_le]; intro hle
      exact hx.2 ⟨0, by simpa [Metric.mem_closedBall, dist_eq_norm, c, r] using hle⟩
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    have hgt1' : 1 < ‖x - 0‖ := by simpa [sub_zero] using hgt1
    rw [phoreticStokesAnsatz_def, hshDL_eq,
      sphereStokesDL_cross3_of_lt 0 two_pos (-(1 / 24 : ℝ) • e₂) hlt2, hdlRB,
      sphereStokesDL_cross3_of_gt 0 one_pos e₂ hgt1', add_zero, Fin.sum_univ_one, hpartV x hx0,
      sub_zero, InnerProductGeometry.cross3_smul_left]
    dsimp [u₀]; ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hslip0 : ∀ k,
      sphereIntegral (c k) (r k) (fun x ↦ ⟪u_slip k x, particleNormal (c k) (r k) x⟫_ℝ) = 0 :=
    fun k ↦ by
      have hpt : ∀ x : ℝ³, ⟪u_slip k x, particleNormal (c k) (r k) x⟫_ℝ = 0 := fun x ↦ by
        have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0
        rw [show c 0 = 0 from rfl, show r 0 = 1 from rfl, particleNormal_def, sub_zero, inv_one,
          one_smul]
        dsimp [u_slip]
        rw [real_inner_smul_left, InnerProductGeometry.inner_cross3_right_self, mul_zero]
      rw [sphereIntegral_def]; simp_rw [hpt, integral_zero, smul_zero]
  have hsolves := stokesBIEsystem_Phoretic_solves_interior hS hμInf_cont hμRB_cont hslip0 hbie
  exact ⟨hS, hμInf_cont, hμRB_cont, hT0, hbie, hsolves.1, hansatz, hsol⟩

end JointNonVacuity

end Papers.arxiv_2104_14068

end
