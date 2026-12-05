module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Akerson, Blaise Bourdin, Kaushik
   Bhattacharya, "Optimal Design of Responsive Structures", arXiv:2107.08895 (v1),
   https://arxiv.org/abs/2107.08895. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08895.AdjointWeak

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Equilibrium State Sensitivity and Adjoint Sensitivity Theorem (Section 3.5, Part 3)

Directional differentiability `hasDerivWithinAt_regEquilibrium` of the SIMP equilibrium
displacement `u(φ)` and the full adjoint sensitivity theorem
`hasDerivWithinAt_adjointSensitivity` (`eq:derivativeResponsiveSensitivity`) with compliance
corollary `hasDerivWithinAt_regCompliance` (`responsive.tex`,
Section 3.5).

## Main declarations

* `Papers.«arxiv-2107.08895».regEquilibriumDeriv`,
  `Papers.«arxiv-2107.08895».hasDerivWithinAt_regEquilibrium`.
* `Papers.«arxiv-2107.08895».adjointSensitivityDeriv`,
  `Papers.«arxiv-2107.08895».hasDerivWithinAt_adjointSensitivity`,
  `Papers.«arxiv-2107.08895».hasDerivAt_adjointSensitivity`,
  `Papers.«arxiv-2107.08895».hasDerivAt_adjointSensitivity_of_interior`,
  `Papers.«arxiv-2107.08895».hasDerivWithinAt_regCompliance`.

## Source correspondence

* `responsive.tex`, Section 3.5
  (`eq:derivativeResponsiveSensitivity`).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08895

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. State Sensitivity (`hasDerivWithinAt_regEquilibrium`) -/

section StateSensitivity

variable {d : ℕ} (D : ElasticDomain d)

/-- Unique directional sensitivity `u' ∈ U₀` of the regularized equilibrium displacement,
solving the linearized PDE `a_φ(u', v) + Q_{f,φ}(φ, u, v, S)(dφ) = 0` for all `v ∈ U₀`. -/
def regEquilibriumDeriv (F : FilterKernel d) {p : ℝ} (hp : 1 ≤ p)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom)
    {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (u : TauCeti.PDE.SobolevH1Vec D.dom) (dφ : DensityField D) : D.TestSpace :=
  adjointState D F (zero_le_one.trans hp) C_s C_r hφ
    (regWeakFormDerivPhiDual D F hp C_s C_r epsStar φ u dφ)

theorem regEquilibriumDeriv_def (F : FilterKernel d) {p : ℝ} (hp : 1 ≤ p)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom)
    {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (u : TauCeti.PDE.SobolevH1Vec D.dom) (dφ : DensityField D) :
    regEquilibriumDeriv D F hp C_s C_r epsStar hφ u dφ =
      adjointState D F (zero_le_one.trans hp) C_s C_r hφ
        (regWeakFormDerivPhiDual D F hp C_s C_r epsStar φ u dφ) := by rfl

theorem regEquilibriumDeriv_spec (F : FilterKernel d) {p : ℝ} (hp : 1 ≤ p)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom)
    {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (u : TauCeti.PDE.SobolevH1Vec D.dom) (dφ : DensityField D) (v : D.TestSpace) :
    simpElasticBilin D F (zero_le_one.trans hp) C_s C_r hφ
        (regEquilibriumDeriv D F hp C_s C_r epsStar hφ u dφ :
          TauCeti.PDE.SobolevH1Vec D.dom)
        (v : TauCeti.PDE.SobolevH1Vec D.dom) +
      regWeakFormDerivPhi D F p C_s C_r epsStar φ u
        (v : TauCeti.PDE.SobolevH1Vec D.dom) dφ = 0 := by
  have hsp := adjointState_spec D F (zero_le_one.trans hp) C_s C_r hφ
    (regWeakFormDerivPhiDual D F hp C_s C_r epsStar φ u dφ) v
  rw [regWeakFormDerivPhiDual_apply] at hsp
  rw [regEquilibriumDeriv_def]
  linarith only [hsp]

theorem regEquilibriumDeriv_unique (F : FilterKernel d) {p : ℝ} (hp : 1 ≤ p)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom)
    {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (u : TauCeti.PDE.SobolevH1Vec D.dom) (dφ : DensityField D) {u' : D.TestSpace}
    (hu' : ∀ v : D.TestSpace,
      simpElasticBilin D F (zero_le_one.trans hp) C_s C_r hφ
          (u' : TauCeti.PDE.SobolevH1Vec D.dom) (v : TauCeti.PDE.SobolevH1Vec D.dom) +
        regWeakFormDerivPhi D F p C_s C_r epsStar φ u
          (v : TauCeti.PDE.SobolevH1Vec D.dom) dφ = 0) :
    u' = regEquilibriumDeriv D F hp C_s C_r epsStar hφ u dφ := by
  refine adjointState_unique D F (zero_le_one.trans hp) C_s C_r hφ
    (regWeakFormDerivPhiDual D F hp C_s C_r epsStar φ u dφ) fun v ↦ ?_
  rw [regWeakFormDerivPhiDual_apply]
  linarith only [hu' v]

private lemma real_bilin_diff_id {bt b0 swt sw0 wrt wr0 dr ds wst ws0 : ℝ}
    (h1 : bt = swt + wrt) (h2 : b0 = sw0 + wr0)
    (hr : dr = wrt - wr0) (hsw : swt - sw0 = -(wst - ws0)) (hs : ds = wst - ws0) :
    bt - b0 = dr - ds := by linarith

private lemma real_symmStrain_diff_bound {val ε Ms Mr S nu nv su : ℝ}
    (hε : 0 < ε) (hMs : 0 ≤ Ms) (hMr : 0 ≤ Mr) (hS : 0 ≤ S) (hnu : 0 ≤ nu) (hnv : 0 ≤ nv)
    (hsu : su ≤ S * nu)
    (hval : val ≤ (ε / ((Ms + Mr) * S ^ 2 * nu + 1)) * (Ms * su + Mr * su) * S * nv) :
    val ≤ ε * nv := by
  let C_b : ℝ := (Ms + Mr) * S ^ 2 * nu + 1
  have hCb_pos : 0 < C_b := by positivity
  have h1 : (Ms * su + Mr * su) * S ≤ C_b := by
    have hsu' : (Ms + Mr) * su ≤ (Ms + Mr) * (S * nu) :=
      mul_le_mul_of_nonneg_left hsu (add_nonneg hMs hMr)
    have hS' : (Ms + Mr) * su * S ≤ (Ms + Mr) * (S * nu) * S :=
      mul_le_mul_of_nonneg_right hsu' hS
    have hid1 : (Ms * su + Mr * su) * S = (Ms + Mr) * su * S := by ring
    have hid2 : (Ms + Mr) * (S * nu) * S = (Ms + Mr) * S ^ 2 * nu := by ring
    dsimp only [C_b]
    linarith only [hS', hid1, hid2]
  have h2 : (ε / C_b) * (Ms * su + Mr * su) * S * nv ≤ (ε / C_b) * C_b * nv := by
    have hec : 0 ≤ ε / C_b := by positivity
    have hmul : (ε / C_b) * ((Ms * su + Mr * su) * S) ≤ (ε / C_b) * C_b :=
      mul_le_mul_of_nonneg_left h1 hec
    have hid : (ε / C_b) * (Ms * su + Mr * su) * S = (ε / C_b) * ((Ms * su + Mr * su) * S) := by
      ring
    rw [hid]
    exact mul_le_mul_of_nonneg_right hmul hnv
  have h3 : (ε / C_b) * C_b * nv = ε * nv := by
    rw [div_mul_cancel₀ ε hCb_pos.ne']
  exact hval.trans (h2.trans_eq h3)

private lemma simpElasticBilin_sub_diff_bound (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r : HookeModulus d) {φ dφ : DensityField D}
    (hφ₀ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (u' : TauCeti.PDE.SobolevH1Vec D.dom) :
    ∀ ε > 0, ∃ δ > 0, ∀ (t : ℝ), |t| < δ →
      ∀ (hφt : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
        (φ + t • dφ) y ∈ Icc 0 1),
      ∀ v : TauCeti.PDE.SobolevH1Vec D.dom,
        |simpElasticBilin D F hp C_s C_r hφt u' v -
          simpElasticBilin D F hp C_s C_r hφ₀ u' v| ≤ ε * ‖v‖ := by
  let S : ℝ := ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖
  let C_b : ℝ := (C_s.upperBound + C_r.upperBound) * S ^ 2 * ‖u'‖ + 1
  have hMs : 0 ≤ C_s.upperBound := C_s.lower_pos.le.trans C_s.lower_le_upper
  have hMr : 0 ≤ C_r.upperBound := C_r.lower_pos.le.trans C_r.lower_le_upper
  have hC_pos : 0 < C_b := by positivity
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := simpRespWeight_uniform_diff_bound D F hp zero_le_one φ dφ
    (fun x _ ↦ filterConv_mem_Icc D F hφ₀ x) (ε / C_b) (by positivity)
  refine ⟨δ, hδ_pos, fun t ht hφt v ↦ ?_⟩
  let diff : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    simpRespWeight D F p (φ + t • dφ) x - simpRespWeight D F p φ x
  have hcont_t := continuous_simpRespWeight D F hp (φ + t • dφ)
  have hcont_0 := continuous_simpRespWeight D F hp φ
  have hdiff_cont : Continuous diff := hcont_t.sub hcont_0
  have hdiff_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      |diff x| ≤ ε / C_b := by
    filter_upwards [ae_restrict_mem D.dom.isOpen.measurableSet] with x hx
    exact hδ t ht x (subset_closure hx) (filterConv_mem_Icc D F hφt x)
  have hdiff_fn : diff = fun x ↦
      simpRespWeight D F p (φ + t • dφ) x - simpRespWeight D F p φ x := rfl
  have hsw := weightedHookePairing_simpStruct_diff D F hp C_s.tensor (φ + t • dφ) φ
    (TauCeti.PDE.sobolevSymmStrainL u') (TauCeti.PDE.sobolevSymmStrainL v)
  have hr : weightedHookePairing C_r.tensor diff
        (TauCeti.PDE.sobolevSymmStrainL u') (TauCeti.PDE.sobolevSymmStrainL v) =
      weightedHookePairing C_r.tensor (simpRespWeight D F p (φ + t • dφ))
          (TauCeti.PDE.sobolevSymmStrainL u') (TauCeti.PDE.sobolevSymmStrainL v) -
        weightedHookePairing C_r.tensor (simpRespWeight D F p φ)
          (TauCeti.PDE.sobolevSymmStrainL u') (TauCeti.PDE.sobolevSymmStrainL v) := by
    rw [hdiff_fn]
    exact weightedHookePairing_sub_weight D C_r.tensor hcont_t hcont_0 _ _
  have hs : weightedHookePairing C_s.tensor diff
        (TauCeti.PDE.sobolevSymmStrainL u') (TauCeti.PDE.sobolevSymmStrainL v) =
      weightedHookePairing C_s.tensor (simpRespWeight D F p (φ + t • dφ))
          (TauCeti.PDE.sobolevSymmStrainL u') (TauCeti.PDE.sobolevSymmStrainL v) -
        weightedHookePairing C_s.tensor (simpRespWeight D F p φ)
          (TauCeti.PDE.sobolevSymmStrainL u') (TauCeti.PDE.sobolevSymmStrainL v) := by
    rw [hdiff_fn]
    exact weightedHookePairing_sub_weight D C_s.tensor hcont_t hcont_0 _ _
  have h_id : simpElasticBilin D F hp C_s C_r hφt u' v -
      simpElasticBilin D F hp C_s C_r hφ₀ u' v =
      weightedHookePairing C_r.tensor diff
          (TauCeti.PDE.sobolevSymmStrainL u') (TauCeti.PDE.sobolevSymmStrainL v) -
        weightedHookePairing C_s.tensor diff
          (TauCeti.PDE.sobolevSymmStrainL u') (TauCeti.PDE.sobolevSymmStrainL v) :=
    real_bilin_diff_id
      (simpElasticBilin_apply D F hp C_s C_r hφt u' v)
      (simpElasticBilin_apply D F hp C_s C_r hφ₀ u' v) hr hsw hs
  rw [h_id]
  have hbd := abs_twoPhase_pairing_sub_le D C_s C_r hdiff_cont (by positivity) hdiff_bdd
    (TauCeti.PDE.sobolevSymmStrainL u') (TauCeti.PDE.sobolevSymmStrainL u') v
  exact real_symmStrain_diff_bound hε hMs hMr (norm_nonneg _) (norm_nonneg u') (norm_nonneg v)
    (TauCeti.PDE.sobolevSymmStrainL.le_opNorm u') hbd

private lemma regEquilibrium_add_zero_smul (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) {φ dφ : DensityField D}
    (hφ₀ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (hφ0 : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      (φ + (0 : ℝ) • dφ) y ∈ Icc 0 1) :
    regEquilibrium D F hp C_s C_r epsStar f u₀ hφ0 =
      regEquilibrium D F hp C_s C_r epsStar f u₀ hφ₀ := by
  have hsp := regEquilibrium_spec D F hp C_s C_r epsStar f u₀ hφ0
  refine regEquilibrium_unique D F hp C_s C_r epsStar f u₀ hφ₀ hsp.1 fun v ↦ ?_
  simpa only [zero_smul, add_zero] using hsp.2 v

private lemma real_state_sens_id {bzz but bu0 btup b0up qt q0 q0t qphi P T t : ℝ}
    (hBt_lin : bzz = but - bu0 - t * btup)
    (h1 : qt = but - P - T) (h2 : q0t = bu0 - P - T)
    (hqt : qt = 0) (hq0 : q0 = 0) (hlin : b0up + qphi = 0) :
    bzz = -(q0t - q0 - t * qphi) - t * (btup - b0up) := by
  linear_combination hBt_lin - h1 + h2 + hqt - hq0 - t * hlin

private lemma bilin_sub_smul_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (a b c d : E) (t : ℝ) :
    B (a - b - t • c) d = B a d - B b d - t * B c d := by
  rw [map_sub, sub_apply, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]

private lemma real_state_abs_le {x a b t m nv : ℝ}
    (hx : x = -a - t * b) (ha : |a| ≤ m * |t| * nv) (hb : |b| ≤ m * nv) :
    x ≤ (2 * m) * |t| * nv := by
  have ha' : -a ≤ m * |t| * nv := (neg_le_abs a).trans ha
  have htb' : -(t * b) ≤ m * |t| * nv := by
    calc -(t * b) ≤ |t * b| := neg_le_abs _
      _ = |t| * |b| := abs_mul t b
      _ ≤ |t| * (m * nv) := mul_le_mul_of_nonneg_left hb (abs_nonneg t)
      _ = m * |t| * nv := by ring
  linarith only [hx, ha', htb']

/-- Directional differentiability along `s` of the regularized equilibrium map
`t ↦ regEquilibrium ... (φ + t dφ)` at `t = 0` in `H¹(Ω; ℝ^d)`, with derivative
`u' = regEquilibriumDeriv ... ∈ U₀`. -/
theorem hasDerivWithinAt_regEquilibrium (F : FilterKernel d) {p : ℝ} (hp : 1 < p)
    (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) {φ dφ : DensityField D} {s : Set ℝ} (hs0 : 0 ∈ s)
    (hφs : ∀ t ∈ s, ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      (φ + t • dφ) y ∈ Icc 0 1)
    {u : ℝ → TauCeti.PDE.SobolevH1Vec D.dom}
    (hu : ∀ (t : ℝ) (ht : t ∈ s),
      u t = regEquilibrium D F (zero_le_one.trans hp.le) C_s C_r epsStar f u₀ (hφs t ht)) :
    let hφ₀ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1 :=
      (by simpa only [zero_smul, add_zero] using hφs 0 hs0);
    HasDerivWithinAt u
      (regEquilibriumDeriv D F hp.le C_s C_r epsStar hφ₀
        (regEquilibrium D F (zero_le_one.trans hp.le) C_s C_r epsStar f u₀ hφ₀) dφ :
        TauCeti.PDE.SobolevH1Vec D.dom)
      s 0 := by
  intro hφ₀
  have hp₀ : 0 ≤ p := zero_le_one.trans hp.le
  let u_at0 := regEquilibrium D F hp₀ C_s C_r epsStar f u₀ hφ₀
  let u' : D.TestSpace := regEquilibriumDeriv D F hp.le C_s C_r epsStar hφ₀ u_at0 dφ
  have hu0 : u 0 = u_at0 :=
    (hu 0 hs0).trans (regEquilibrium_add_zero_smul D F hp₀ C_s C_r epsStar f u₀ hφ₀ (hφs 0 hs0))
  obtain ⟨cK, hcK, hkorn⟩ := D.exists_korn_clamped
  let α : ℝ := min C_s.lowerBound C_r.lowerBound * cK
  have hm0 : 0 < min C_s.lowerBound C_r.lowerBound := lt_min C_s.lower_pos C_r.lower_pos
  have hα : 0 < α := mul_pos hm0 hcK
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := regWeakForm_taylor_diff_bound D F hp C_s C_r epsStar f zero_le_one
    (fun x _ ↦ filterConv_mem_Icc D F hφ₀ x) u_at0 (α * ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := simpElasticBilin_sub_diff_bound D F hp₀ C_s C_r hφ₀
    (u' : TauCeti.PDE.SobolevH1Vec D.dom) (α * ε / 2) (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht_ball hts ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht_ball
  have ht₁ : |t| < δ₁ := ht_ball.trans_le (min_le_left _ _)
  have ht₂ : |t| < δ₂ := ht_ball.trans_le (min_le_right _ _)
  let z : TauCeti.PDE.SobolevH1Vec D.dom := u t - u 0 - t • (u' : TauCeti.PDE.SobolevH1Vec D.dom)
  have hz_mem : z ∈ D.testSubmodule := by
    have hadm_t : D.InAdmissibleDisp u₀ (u t) := by
      rw [hu t hts]; exact (regEquilibrium_spec D F hp₀ C_s C_r epsStar f u₀ (hφs t hts)).1
    have hadm_0 : D.InAdmissibleDisp u₀ (u 0) := by
      rw [hu0]; exact (regEquilibrium_spec D F hp₀ C_s C_r epsStar f u₀ hφ₀).1
    exact Submodule.sub_mem _ (D.sub_mem_testSubmodule hadm_t hadm_0)
      (Submodule.smul_mem _ t u'.property)
  let z_sub : D.TestSpace := ⟨z, hz_mem⟩
  have hcoerc := simpElasticBilin_coercive_of_korn D F hp₀ C_s C_r (hφs t hts) hcK hkorn z_sub
  have hz_id : simpElasticBilin D F hp₀ C_s C_r (hφs t hts) z z =
      -(regWeakForm D F p C_s C_r epsStar f (φ + t • dφ) u_at0 z -
          regWeakForm D F p C_s C_r epsStar f φ u_at0 z -
          t * regWeakFormDerivPhi D F p C_s C_r epsStar φ u_at0 z dφ) -
        t * (simpElasticBilin D F hp₀ C_s C_r (hφs t hts)
              (u' : TauCeti.PDE.SobolevH1Vec D.dom) z -
            simpElasticBilin D F hp₀ C_s C_r hφ₀ (u' : TauCeti.PDE.SobolevH1Vec D.dom) z) := by
    have hBt_lin : simpElasticBilin D F hp₀ C_s C_r (hφs t hts) z z =
        simpElasticBilin D F hp₀ C_s C_r (hφs t hts) (u t) z -
          simpElasticBilin D F hp₀ C_s C_r (hφs t hts) u_at0 z -
          t * simpElasticBilin D F hp₀ C_s C_r (hφs t hts)
            (u' : TauCeti.PDE.SobolevH1Vec D.dom) z := by
      have hz_eq : z = (u t - u_at0) - t • (u' : TauCeti.PDE.SobolevH1Vec D.dom) := by
        dsimp only [z]; rw [hu0]
      have hlin := bilin_sub_smul_sub (simpElasticBilin D F hp₀ C_s C_r (hφs t hts))
        (u t) u_at0 (u' : TauCeti.PDE.SobolevH1Vec D.dom) z t
      rwa [← hz_eq] at hlin
    have hq_t : regWeakForm D F p C_s C_r epsStar f (φ + t • dφ) (u t) z = 0 := by
      rw [hu t hts]; exact (regEquilibrium_spec D F hp₀ C_s C_r epsStar f u₀ (hφs t hts)).2 z_sub
    have hq_0 : regWeakForm D F p C_s C_r epsStar f φ u_at0 z = 0 :=
      (regEquilibrium_spec D F hp₀ C_s C_r epsStar f u₀ hφ₀).2 z_sub
    have h1 := regWeakForm_eq_bilin_sub D F hp₀ C_s C_r epsStar f (hφs t hts) (u t) z
    have h2 := regWeakForm_eq_bilin_sub D F hp₀ C_s C_r epsStar f (hφs t hts) u_at0 z
    have hlin := regEquilibriumDeriv_spec D F hp.le C_s C_r epsStar hφ₀ u_at0 dφ z_sub
    exact real_state_sens_id hBt_lin h1 h2 hq_t hq_0 hlin
  have hb1 := hδ₁ t ht₁ (fun x _ ↦ filterConv_mem_Icc D F (hφs t hts) x) z
  have hb2 := hδ₂ t ht₂ (hφs t hts) z
  have hB_le : simpElasticBilin D F hp₀ C_s C_r (hφs t hts) z z ≤ (α * (ε * |t|)) * ‖z‖ := by
    have h2m : 2 * (α * ε / 2) * |t| * ‖z‖ = (α * (ε * |t|)) * ‖z‖ := by ring
    exact (real_state_abs_le hz_id hb1 hb2).trans_eq h2m
  have hnorm_z : ‖z‖ ≤ ε * |t| := by
    by_cases hz0 : ‖z‖ = 0
    · rw [hz0]; positivity
    · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
      have hcoerc' : α * ‖z‖ ^ 2 ≤ simpElasticBilin D F hp₀ C_s C_r (hφs t hts) z z := hcoerc
      have hmul : α * ‖z‖ * ‖z‖ ≤ (α * (ε * |t|)) * ‖z‖ := by
        calc α * ‖z‖ * ‖z‖ = α * ‖z‖ ^ 2 := by ring
          _ ≤ simpElasticBilin D F hp₀ C_s C_r (hφs t hts) z z := hcoerc'
          _ ≤ (α * (ε * |t|)) * ‖z‖ := hB_le
      exact le_of_mul_le_mul_left (le_of_mul_le_mul_right hmul hz_pos) hα
  dsimp only [z, u', u_at0] at hnorm_z
  simpa only [sub_zero, Real.norm_eq_abs] using hnorm_z

end StateSensitivity

/-! ### 2. Adjoint Sensitivity Theorem (`eq:derivativeResponsiveSensitivity`) & Corollaries -/

section AdjointSensitivity

variable {d : ℕ} (D : ElasticDomain d)

/-- Adjoint directional derivative expression
`DF_φ(dφ) + Q_{f,φ}(φ, u₁, λ₁*, S₁)(dφ) + Q_{f,φ}(φ, u₂, λ₂*, S₂)(dφ)`
(`eq:derivativeResponsiveSensitivity`, `responsive.tex:492`). -/
def adjointSensitivityDeriv (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₁ epsStar₂ : L2TensorField D.dom)
    (f : D.TractionSpace) (u₀₁ u₀₂ : TauCeti.PDE.SobolevH1Vec D.dom)
    {φ : DensityField D}
    (hφ₀ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (Dobj : StrongDual ℝ
      (DensityField D × TauCeti.PDE.SobolevH1Vec D.dom × TauCeti.PDE.SobolevH1Vec D.dom))
    (dφ : DensityField D) : ℝ :=
  let u₁₀ := regEquilibrium D F hp C_s C_r₁ epsStar₁ f u₀₁ hφ₀
  let u₂₀ := regEquilibrium D F hp C_s C_r₂ epsStar₂ f u₀₂ hφ₀
  let DF_u1 : StrongDual ℝ (TauCeti.PDE.SobolevH1Vec D.dom) :=
    Dobj.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _))
  let DF_u2 : StrongDual ℝ (TauCeti.PDE.SobolevH1Vec D.dom) :=
    Dobj.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _))
  let lam₁ := adjointState D F hp C_s C_r₁ hφ₀ DF_u1
  let lam₂ := adjointState D F hp C_s C_r₂ hφ₀ DF_u2
  Dobj (dφ, 0, 0) +
    regWeakFormDerivPhi D F p C_s C_r₁ epsStar₁ φ u₁₀
      (lam₁ : TauCeti.PDE.SobolevH1Vec D.dom) dφ +
    regWeakFormDerivPhi D F p C_s C_r₂ epsStar₂ φ u₂₀
      (lam₂ : TauCeti.PDE.SobolevH1Vec D.dom) dφ

theorem adjointSensitivityDeriv_def (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₁ epsStar₂ : L2TensorField D.dom)
    (f : D.TractionSpace) (u₀₁ u₀₂ : TauCeti.PDE.SobolevH1Vec D.dom)
    {φ : DensityField D}
    (hφ₀ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (Dobj : StrongDual ℝ
      (DensityField D × TauCeti.PDE.SobolevH1Vec D.dom × TauCeti.PDE.SobolevH1Vec D.dom))
    (dφ : DensityField D) :
    adjointSensitivityDeriv D F hp C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f u₀₁ u₀₂ hφ₀ Dobj dφ =
      Dobj (dφ, 0, 0) +
        regWeakFormDerivPhi D F p C_s C_r₁ epsStar₁ φ
          (regEquilibrium D F hp C_s C_r₁ epsStar₁ f u₀₁ hφ₀)
          (adjointState D F hp C_s C_r₁ hφ₀
            (Dobj.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _))) :
            TauCeti.PDE.SobolevH1Vec D.dom) dφ +
        regWeakFormDerivPhi D F p C_s C_r₂ epsStar₂ φ
          (regEquilibrium D F hp C_s C_r₂ epsStar₂ f u₀₂ hφ₀)
          (adjointState D F hp C_s C_r₂ hφ₀
            (Dobj.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _))) :
            TauCeti.PDE.SobolevH1Vec D.dom) dφ := by rfl

private lemma real_adjoint_step {df a_lu b_ul q_phi : ℝ}
    (hsp : df + b_ul = 0) (hlin : a_lu + q_phi = 0) (hsym : b_ul = a_lu) :
    df = q_phi := by linarith

/-- Adjoint directional sensitivity theorem (`eq:derivativeResponsiveSensitivity`,
`responsive.tex:492`): for any Frechet differentiable objective `obj(φ, u₁, u₂)`,
`(d/dt)|_{t=0} obj(φ + t dφ, u₁(t), u₂(t)) = DF_φ(dφ) + Q_{f,φ}(φ, u₁, λ₁*, S₁)dφ +
Q_{f,φ}(φ, u₂, λ₂*, S₂)dφ` along `s`. -/
theorem hasDerivWithinAt_adjointSensitivity (F : FilterKernel d) {p : ℝ} (hp : 1 < p)
    (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₁ epsStar₂ : L2TensorField D.dom)
    (f : D.TractionSpace) (u₀₁ u₀₂ : TauCeti.PDE.SobolevH1Vec D.dom)
    {φ dφ : DensityField D} {s : Set ℝ} (hs0 : 0 ∈ s)
    (hφs : ∀ t ∈ s, ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      (φ + t • dφ) y ∈ Icc 0 1)
    {u₁ u₂ : ℝ → TauCeti.PDE.SobolevH1Vec D.dom}
    (hu₁ : ∀ (t : ℝ) (ht : t ∈ s),
      u₁ t = regEquilibrium D F (zero_le_one.trans hp.le) C_s C_r₁ epsStar₁ f u₀₁ (hφs t ht))
    (hu₂ : ∀ (t : ℝ) (ht : t ∈ s),
      u₂ t = regEquilibrium D F (zero_le_one.trans hp.le) C_s C_r₂ epsStar₂ f u₀₂ (hφs t ht))
    (obj : DensityField D → TauCeti.PDE.SobolevH1Vec D.dom →
      TauCeti.PDE.SobolevH1Vec D.dom → ℝ)
    (Dobj : StrongDual ℝ
      (DensityField D × TauCeti.PDE.SobolevH1Vec D.dom × TauCeti.PDE.SobolevH1Vec D.dom))
    (hobj :
      let hφ₀ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
          φ y ∈ Icc 0 1 := (by simpa only [zero_smul, add_zero] using hφs 0 hs0);
      HasFDerivAt (fun q : DensityField D × TauCeti.PDE.SobolevH1Vec D.dom ×
          TauCeti.PDE.SobolevH1Vec D.dom ↦ obj q.1 q.2.1 q.2.2)
        Dobj (φ,
          regEquilibrium D F (zero_le_one.trans hp.le) C_s C_r₁ epsStar₁ f u₀₁ hφ₀,
          regEquilibrium D F (zero_le_one.trans hp.le) C_s C_r₂ epsStar₂ f u₀₂ hφ₀)) :
    let hφ₀ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
        φ y ∈ Icc 0 1 := (by simpa only [zero_smul, add_zero] using hφs 0 hs0);
    HasDerivWithinAt (fun t ↦ obj (φ + t • dφ) (u₁ t) (u₂ t))
      (adjointSensitivityDeriv D F (zero_le_one.trans hp.le) C_s C_r₁ C_r₂ epsStar₁ epsStar₂
        f u₀₁ u₀₂ hφ₀ Dobj dφ) s 0 := by
  intro hφ₀
  have hp₀ : 0 ≤ p := zero_le_one.trans hp.le
  rw [adjointSensitivityDeriv_def]
  let u₁₀ := regEquilibrium D F hp₀ C_s C_r₁ epsStar₁ f u₀₁ hφ₀
  let u₂₀ := regEquilibrium D F hp₀ C_s C_r₂ epsStar₂ f u₀₂ hφ₀
  let DF_u1 : StrongDual ℝ (TauCeti.PDE.SobolevH1Vec D.dom) :=
    Dobj.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _))
  let DF_u2 : StrongDual ℝ (TauCeti.PDE.SobolevH1Vec D.dom) :=
    Dobj.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _))
  let lam₁ := adjointState D F hp₀ C_s C_r₁ hφ₀ DF_u1
  let lam₂ := adjointState D F hp₀ C_s C_r₂ hφ₀ DF_u2
  have hdu₁ := hasDerivWithinAt_regEquilibrium D F hp C_s C_r₁ epsStar₁ f u₀₁ hs0 hφs hu₁
  have hdu₂ := hasDerivWithinAt_regEquilibrium D F hp C_s C_r₂ epsStar₂ f u₀₂ hs0 hφs hu₂
  have hu₁0 : u₁ 0 = u₁₀ :=
    (hu₁ 0 hs0).trans (regEquilibrium_add_zero_smul D F hp₀ C_s C_r₁ epsStar₁ f u₀₁ hφ₀ (hφs 0 hs0))
  have hu₂0 : u₂ 0 = u₂₀ :=
    (hu₂ 0 hs0).trans (regEquilibrium_add_zero_smul D F hp₀ C_s C_r₂ epsStar₂ f u₀₂ hφ₀ (hφs 0 hs0))
  have hdφ : HasDerivWithinAt (fun t : ℝ ↦ φ + t • dφ) dφ s 0 := by
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const dφ).const_add φ).hasDerivWithinAt
  let u₁' := regEquilibriumDeriv D F hp.le C_s C_r₁ epsStar₁ hφ₀ u₁₀ dφ
  let u₂' := regEquilibriumDeriv D F hp.le C_s C_r₂ epsStar₂ hφ₀ u₂₀ dφ
  have hpath : HasDerivWithinAt (fun t : ℝ ↦ (φ + t • dφ, u₁ t, u₂ t))
      (dφ, (u₁' : TauCeti.PDE.SobolevH1Vec D.dom),
        (u₂' : TauCeti.PDE.SobolevH1Vec D.dom)) s 0 :=
    hdφ.prodMk (hdu₁.prodMk hdu₂)
  have hpt : (φ, u₁₀, u₂₀) = (φ + (0 : ℝ) • dφ, u₁ 0, u₂ 0) := by
    rw [zero_smul, add_zero, hu₁0, hu₂0]
  have hobj' : HasFDerivAt (fun q : DensityField D × TauCeti.PDE.SobolevH1Vec D.dom ×
        TauCeti.PDE.SobolevH1Vec D.dom ↦ obj q.1 q.2.1 q.2.2)
      Dobj (φ + (0 : ℝ) • dφ, u₁ 0, u₂ 0) := by
    change HasFDerivAt (fun q : DensityField D × TauCeti.PDE.SobolevH1Vec D.dom ×
        TauCeti.PDE.SobolevH1Vec D.dom ↦ obj q.1 q.2.1 q.2.2)
      Dobj (φ, u₁₀, u₂₀) at hobj
    rwa [← hpt]
  have hcomp := hobj'.comp_hasDerivWithinAt (0 : ℝ) hpath
  have hadj₁ : DF_u1 (u₁' : TauCeti.PDE.SobolevH1Vec D.dom) =
      regWeakFormDerivPhi D F p C_s C_r₁ epsStar₁ φ u₁₀
        (lam₁ : TauCeti.PDE.SobolevH1Vec D.dom) dφ :=
    real_adjoint_step
      (adjointState_spec D F hp₀ C_s C_r₁ hφ₀ DF_u1 u₁')
      (regEquilibriumDeriv_spec D F hp.le C_s C_r₁ epsStar₁ hφ₀ u₁₀ dφ lam₁)
      (simpElasticBilin_symm D F hp₀ C_s C_r₁ hφ₀
        (lam₁ : TauCeti.PDE.SobolevH1Vec D.dom) (u₁' : TauCeti.PDE.SobolevH1Vec D.dom))
  have hadj₂ : DF_u2 (u₂' : TauCeti.PDE.SobolevH1Vec D.dom) =
      regWeakFormDerivPhi D F p C_s C_r₂ epsStar₂ φ u₂₀
        (lam₂ : TauCeti.PDE.SobolevH1Vec D.dom) dφ :=
    real_adjoint_step
      (adjointState_spec D F hp₀ C_s C_r₂ hφ₀ DF_u2 u₂')
      (regEquilibriumDeriv_spec D F hp.le C_s C_r₂ epsStar₂ hφ₀ u₂₀ dφ lam₂)
      (simpElasticBilin_symm D F hp₀ C_s C_r₂ hφ₀
        (lam₂ : TauCeti.PDE.SobolevH1Vec D.dom) (u₂' : TauCeti.PDE.SobolevH1Vec D.dom))
  have hD_split : Dobj (dφ, (u₁' : TauCeti.PDE.SobolevH1Vec D.dom),
        (u₂' : TauCeti.PDE.SobolevH1Vec D.dom)) =
      Dobj (dφ, 0, 0) + DF_u1 (u₁' : TauCeti.PDE.SobolevH1Vec D.dom) +
        DF_u2 (u₂' : TauCeti.PDE.SobolevH1Vec D.dom) := by
    have hvec : (dφ, (u₁' : TauCeti.PDE.SobolevH1Vec D.dom),
          (u₂' : TauCeti.PDE.SobolevH1Vec D.dom)) =
        (dφ, 0, 0) + (0, (u₁' : TauCeti.PDE.SobolevH1Vec D.dom), 0) +
          (0, 0, (u₂' : TauCeti.PDE.SobolevH1Vec D.dom)) := by
      ext <;> simp
    conv_lhs => rw [hvec, map_add, map_add]
    rfl
  rw [hD_split, hadj₁, hadj₂] at hcomp; exact hcomp

/-- Full `HasDerivAt` specialization of the adjoint sensitivity theorem when `(φ + t dφ)` remains
in `[0, 1]` a.e. on an open neighborhood of `t = 0`. -/
theorem hasDerivAt_adjointSensitivity (F : FilterKernel d) {p : ℝ} (hp : 1 < p)
    (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₁ epsStar₂ : L2TensorField D.dom)
    (f : D.TractionSpace) (u₀₁ u₀₂ : TauCeti.PDE.SobolevH1Vec D.dom)
    {φ dφ : DensityField D}
    (hφ_nhd : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
        (φ + t • dφ) y ∈ Icc 0 1)
    {u₁ u₂ : ℝ → TauCeti.PDE.SobolevH1Vec D.dom}
    (hu₁ : ∀ (t : ℝ) (ht : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
        (φ + t • dφ) y ∈ Icc 0 1),
      u₁ t = regEquilibrium D F (zero_le_one.trans hp.le) C_s C_r₁ epsStar₁ f u₀₁ ht)
    (hu₂ : ∀ (t : ℝ) (ht : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
        (φ + t • dφ) y ∈ Icc 0 1),
      u₂ t = regEquilibrium D F (zero_le_one.trans hp.le) C_s C_r₂ epsStar₂ f u₀₂ ht)
    (obj : DensityField D → TauCeti.PDE.SobolevH1Vec D.dom →
      TauCeti.PDE.SobolevH1Vec D.dom → ℝ)
    (Dobj : StrongDual ℝ
      (DensityField D × TauCeti.PDE.SobolevH1Vec D.dom × TauCeti.PDE.SobolevH1Vec D.dom))
    (hobj :
      let hφ₀ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
          φ y ∈ Icc 0 1 := (by simpa only [zero_smul, add_zero] using hφ_nhd.self_of_nhds);
      HasFDerivAt (fun q : DensityField D × TauCeti.PDE.SobolevH1Vec D.dom ×
          TauCeti.PDE.SobolevH1Vec D.dom ↦ obj q.1 q.2.1 q.2.2)
        Dobj (φ,
          regEquilibrium D F (zero_le_one.trans hp.le) C_s C_r₁ epsStar₁ f u₀₁ hφ₀,
          regEquilibrium D F (zero_le_one.trans hp.le) C_s C_r₂ epsStar₂ f u₀₂ hφ₀)) :
    let hφ₀ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
        φ y ∈ Icc 0 1 := (by simpa only [zero_smul, add_zero] using hφ_nhd.self_of_nhds);
    HasDerivAt (fun t ↦ obj (φ + t • dφ) (u₁ t) (u₂ t))
      (adjointSensitivityDeriv D F (zero_le_one.trans hp.le) C_s C_r₁ C_r₂ epsStar₁ epsStar₂
        f u₀₁ u₀₂ hφ₀ Dobj dφ) 0 := by
  let s : Set ℝ := {t : ℝ |
    ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), (φ + t • dφ) y ∈ Icc 0 1}
  have hs_nhd : s ∈ 𝓝 (0 : ℝ) := hφ_nhd
  exact (hasDerivWithinAt_adjointSensitivity D F hp C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f u₀₁ u₀₂
    (mem_of_mem_nhds hs_nhd) (fun _ ht ↦ ht) hu₁ hu₂ obj Dobj hobj).hasDerivAt hs_nhd

/-- Strict interior bounds `0 < a ≤ φ ≤ b < 1` and `|dφ| ≤ M` a.e. keep `φ + t dφ ∈ [0, 1]`
a.e. for all `t` in an open neighborhood of `0`. -/
theorem eventually_mem_Icc_of_interior {a b M : ℝ} (ha : 0 < a) (hb : b < 1)
    {φ dφ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc a b)
    (hdφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), |dφ y| ≤ M) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
        (φ + t • dφ) y ∈ Icc 0 1 := by
  let m : ℝ := min a (1 - b)
  have hm : 0 < m := lt_min ha (by linarith)
  let δ : ℝ := m / (|M| + 1)
  have hδ : 0 < δ := div_pos hm (by positivity)
  filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [mem_ball, Real.dist_eq, sub_zero] at ht
  filter_upwards [Lp.coeFn_add φ (t • dφ), Lp.coeFn_smul t dφ, hφ, hdφ]
    with y hadd hsmul hyφ hydφ
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  have hbd : |t * dφ y| ≤ m := by
    rw [abs_mul]
    calc |t| * |dφ y| ≤ |t| * (|M| + 1) :=
          mul_le_mul_of_nonneg_left (hydφ.trans ((le_abs_self M).trans (by linarith)))
            (abs_nonneg t)
      _ ≤ δ * (|M| + 1) := mul_le_mul_of_nonneg_right ht.le (by positivity)
      _ = m := div_mul_cancel₀ m (by positivity)
  have h1 : -m ≤ t * dφ y := (abs_le.mp hbd).1
  have h2 : t * dφ y ≤ m := (abs_le.mp hbd).2
  exact ⟨by linarith [hyφ.1, min_le_left a (1 - b)],
    by linarith [hyφ.2, min_le_right a (1 - b)]⟩

/-- `HasDerivAt` specialization of adjoint sensitivity for strictly interior densities
`0 < a ≤ φ ≤ b < 1` a.e. and essentially bounded perturbations `|dφ| ≤ M` a.e. -/
theorem hasDerivAt_adjointSensitivity_of_interior (F : FilterKernel d) {p : ℝ} (hp : 1 < p)
    (C_s C_r₁ C_r₂ : HookeModulus d) (epsStar₁ epsStar₂ : L2TensorField D.dom)
    (f : D.TractionSpace) (u₀₁ u₀₂ : TauCeti.PDE.SobolevH1Vec D.dom)
    {a b M : ℝ} (ha : 0 < a) (hb : b < 1) {φ dφ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc a b)
    (hdφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), |dφ y| ≤ M)
    {u₁ u₂ : ℝ → TauCeti.PDE.SobolevH1Vec D.dom}
    (hu₁ : ∀ (t : ℝ) (ht : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
        (φ + t • dφ) y ∈ Icc 0 1),
      u₁ t = regEquilibrium D F (zero_le_one.trans hp.le) C_s C_r₁ epsStar₁ f u₀₁ ht)
    (hu₂ : ∀ (t : ℝ) (ht : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
        (φ + t • dφ) y ∈ Icc 0 1),
      u₂ t = regEquilibrium D F (zero_le_one.trans hp.le) C_s C_r₂ epsStar₂ f u₀₂ ht)
    (obj : DensityField D → TauCeti.PDE.SobolevH1Vec D.dom →
      TauCeti.PDE.SobolevH1Vec D.dom → ℝ)
    (Dobj : StrongDual ℝ
      (DensityField D × TauCeti.PDE.SobolevH1Vec D.dom × TauCeti.PDE.SobolevH1Vec D.dom))
    (hobj :
      let hφ₀ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
          φ y ∈ Icc 0 1 := (hφ.mono fun _ hy ↦ ⟨ha.le.trans hy.1, hy.2.trans hb.le⟩);
      HasFDerivAt (fun q : DensityField D × TauCeti.PDE.SobolevH1Vec D.dom ×
          TauCeti.PDE.SobolevH1Vec D.dom ↦ obj q.1 q.2.1 q.2.2)
        Dobj (φ,
          regEquilibrium D F (zero_le_one.trans hp.le) C_s C_r₁ epsStar₁ f u₀₁ hφ₀,
          regEquilibrium D F (zero_le_one.trans hp.le) C_s C_r₂ epsStar₂ f u₀₂ hφ₀)) :
    let hφ₀ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
        φ y ∈ Icc 0 1 := (hφ.mono fun _ hy ↦ ⟨ha.le.trans hy.1, hy.2.trans hb.le⟩);
    HasDerivAt (fun t ↦ obj (φ + t • dφ) (u₁ t) (u₂ t))
      (adjointSensitivityDeriv D F (zero_le_one.trans hp.le) C_s C_r₁ C_r₂ epsStar₁ epsStar₂
        f u₀₁ u₀₂ hφ₀ Dobj dφ) 0 :=
  hasDerivAt_adjointSensitivity D F hp C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f u₀₁ u₀₂
    (eventually_mem_Icc_of_interior D ha hb hφ hdφ) hu₁ hu₂ obj Dobj hobj

/-- Positivity of `F * φ` on `closure Ω` persists on an open neighborhood of `t = 0` along
`φ + t dφ` by spatial continuity of `filterConv` and compactness of `closure Ω`. -/
theorem eventually_pos_filterConv_of_pos_closure (F : FilterKernel d) (φ dφ : DensityField D)
    (hpos : ∀ x ∈ closure (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 < filterConv D F φ x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ closure (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      0 < filterConv D F (φ + t • dφ) x := by
  let Kset : Set (EuclideanSpace ℝ (Fin d)) := closure (D.dom : Set (EuclideanSpace ℝ (Fin d)))
  have hK : IsCompact Kset := isCompact_of_isClosed_isBounded isClosed_closure
    ((isBoundedLipschitzDomain_iff.mp D.hLip).1.closure)
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := hK.exists_isMinOn
    (D.hconn.nonempty.mono subset_closure) (continuous_filterConv D F φ).continuousOn
  obtain ⟨M₁, _, hM₁⟩ := closure_bound_of_continuous D (continuous_filterConv D F dφ)
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ xmin hxmin_mem)
  let m : ℝ := filterConv D F φ xmin
  have hm_pos : 0 < m := hpos xmin hxmin_mem
  let δ : ℝ := m / (M₁ + 1)
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [ball_mem_nhds (0 : ℝ) hδ_pos] with t ht x hx
  rw [mem_ball, Real.dist_eq, sub_zero] at ht
  rw [filterConv_add, filterConv_smul]
  have hbd : |t * filterConv D F dφ x| < m := by
    rw [abs_mul]
    calc |t| * |filterConv D F dφ x| ≤ |t| * (M₁ + 1) :=
          mul_le_mul_of_nonneg_left ((hM₁ x hx).trans (by linarith)) (abs_nonneg t)
      _ < δ * (M₁ + 1) := mul_lt_mul_of_pos_right ht (by positivity)
      _ = m := div_mul_cancel₀ m (by positivity)
  have hneg : -m < t * filterConv D F dφ x := (abs_lt.mp hbd).1
  have hm_le : m ≤ filterConv D F φ x := hxmin hx
  linarith only [hneg, hm_le]

/-- Compliance directional sensitivity corollary when `u₀ = 0` and `ε* = 0`:
`(d/dt)|_{t=0} 𝒞(φ + t dφ) = -Q_{f,φ}(φ, u, u, 0)dφ`. -/
theorem hasDerivWithinAt_regCompliance (F : FilterKernel d) {p : ℝ} (hp : 1 < p)
    (C_s C_r : HookeModulus d) (f : D.TractionSpace) {φ dφ : DensityField D} {s : Set ℝ}
    (hs0 : 0 ∈ s)
    (hφs : ∀ t ∈ s, ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      (φ + t • dφ) y ∈ Icc 0 1)
    {c : ℝ → ℝ}
    (hc : ∀ (t : ℝ) (ht : t ∈ s),
      c t = regCompliance D F (zero_le_one.trans hp.le) C_s C_r 0 f 0 (hφs t ht)) :
    let hφ₀ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
        φ y ∈ Icc 0 1 := (by simpa only [zero_smul, add_zero] using hφs 0 hs0);
    let u := regEquilibrium D F (zero_le_one.trans hp.le) C_s C_r 0 f 0 hφ₀;
    HasDerivWithinAt c (-regWeakFormDerivPhi D F p C_s C_r 0 φ u u dφ) s 0 := by
  intro hφ₀ u
  classical
  have hp₀ : 0 ≤ p := zero_le_one.trans hp.le
  let u₁ : ℝ → TauCeti.PDE.SobolevH1Vec D.dom :=
    fun t ↦ if ht : t ∈ s then regEquilibrium D F hp₀ C_s C_r 0 f 0 (hφs t ht) else 0
  let obj : DensityField D → TauCeti.PDE.SobolevH1Vec D.dom →
      TauCeti.PDE.SobolevH1Vec D.dom → ℝ := fun _ w₁ _ ↦ D.tractionFunctional f w₁
  let Dobj : StrongDual ℝ
      (DensityField D × TauCeti.PDE.SobolevH1Vec D.dom × TauCeti.PDE.SobolevH1Vec D.dom) :=
    (D.tractionFunctional f).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hobj : HasFDerivAt (fun q : DensityField D × TauCeti.PDE.SobolevH1Vec D.dom ×
        TauCeti.PDE.SobolevH1Vec D.dom ↦ obj q.1 q.2.1 q.2.2) Dobj (φ, u, u) := Dobj.hasFDerivAt
  have hu_eq : ∀ (t : ℝ) (ht : t ∈ s),
      u₁ t = regEquilibrium D F hp₀ C_s C_r 0 f 0 (hφs t ht) := fun t ht ↦ by
    dsimp only [u₁]; split_ifs; rfl
  have hsens := hasDerivWithinAt_adjointSensitivity D F hp C_s C_r C_r 0 0 f 0 0 hs0 hφs
    hu_eq hu_eq obj Dobj hobj
  dsimp only at hsens
  rw [adjointSensitivityDeriv_def] at hsens
  have hDF1 : Dobj.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)) =
      D.tractionFunctional f := by ext w; rfl
  have hDF2 : Dobj.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _)) =
      0 := by
    ext w
    change D.tractionFunctional f 0 = 0
    exact map_zero _
  have hlam1 : (adjointState D F hp₀ C_s C_r hφ₀
      (Dobj.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _))) :
      TauCeti.PDE.SobolevH1Vec D.dom) = -u := by
    rw [hDF1]
    simpa only [one_smul] using coe_adjointState_compliance_eq D F hp₀ C_s C_r f hφ₀ 1
  have hlam2 : (adjointState D F hp₀ C_s C_r hφ₀
      (Dobj.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _))) :
      TauCeti.PDE.SobolevH1Vec D.dom) = 0 := by
    rw [hDF2]
    simpa only [zero_smul, neg_zero] using coe_adjointState_compliance_eq D F hp₀ C_s C_r f hφ₀ 0
  have hq1 : regWeakFormDerivPhi D F p C_s C_r 0 φ u (-u) dφ =
      -regWeakFormDerivPhi D F p C_s C_r 0 φ u u dφ := by
    rw [← regWeakFormDerivPhiDual_apply D F hp.le C_s C_r 0 φ u (-u) dφ,
      ← regWeakFormDerivPhiDual_apply D F hp.le C_s C_r 0 φ u u dφ, map_neg]
  have hq2 : regWeakFormDerivPhi D F p C_s C_r 0 φ u 0 dφ = 0 := by
    rw [← regWeakFormDerivPhiDual_apply D F hp.le C_s C_r 0 φ u 0 dφ, map_zero]
  have hD0 : Dobj (dφ, 0, 0) = 0 := by
    change D.tractionFunctional f 0 = 0
    exact map_zero _
  dsimp only [u] at hq1 hq2 hlam1
  rw [hlam1, hlam2, hq1, hq2, hD0, zero_add, add_zero] at hsens
  refine hsens.congr (fun t ht ↦ ?_) ?_
  · rw [hc t ht, regCompliance_def]; dsimp only [obj]; rw [hu_eq t ht]
  · rw [hc 0 hs0, regCompliance_def]; dsimp only [obj]; rw [hu_eq 0 hs0]

end AdjointSensitivity

end Papers.arxiv_2107_08895
