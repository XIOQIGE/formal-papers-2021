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

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2107_08895.Defs
public import Papers.arxiv_2107_08895.Filter

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Elastic Energy, Lax--Milgram Well-Posedness, Compliance, and Ellipticity

Unified weighted two-phase elastic energy, Euler--Lagrange weak form, Lax--Milgram existence and
uniqueness, uniform stability bounds, and compliance functionals covering unregularized binary
designs `Φ = (χ_s, χ_r)` (Section 3.2), SIMP-regularized filtered designs `φ` (Section 3.3), and
Section 6 void-material weights `(φ, ρ)`. Includes the corrected `U₀` coercivity estimate for
Remark `ellipticity_remark` (`responsive.tex:254-259`).

## Main declarations

* `Papers.«arxiv-2107.08895».weightedElasticEnergy`,
  `Papers.«arxiv-2107.08895».weightedWeakForm`,
  `Papers.«arxiv-2107.08895».weightedElasticBilin`,
  `Papers.«arxiv-2107.08895».weightedElasticEnergy_add`.
* `Papers.«arxiv-2107.08895».isMinOn_weightedElasticEnergy_iff_weakForm`,
  `Papers.«arxiv-2107.08895».existsUnique_weightedEquilibrium`,
  `Papers.«arxiv-2107.08895».weightedEquilibrium`,
  `Papers.«arxiv-2107.08895».norm_weightedEquilibrium_le`,
  `Papers.«arxiv-2107.08895».weightedCompliance`,
  `Papers.«arxiv-2107.08895».weightedCompliance_bounds_of_zero`.
* `Papers.«arxiv-2107.08895».simpStructWeight`, `Papers.«arxiv-2107.08895».simpRespWeight`,
  `Papers.«arxiv-2107.08895».regEnergy`, `Papers.«arxiv-2107.08895».regWeakForm`,
  `Papers.«arxiv-2107.08895».regEquilibrium`, `Papers.«arxiv-2107.08895».regCompliance`,
  `Papers.«arxiv-2107.08895».regEllipticity_testSpace`.
* `Papers.«arxiv-2107.08895».unregEnergy`, `Papers.«arxiv-2107.08895».unregWeakForm`,
  `Papers.«arxiv-2107.08895».unregEquilibrium`, `Papers.«arxiv-2107.08895».unregCompliance`.

## Source correspondence

* `responsive.tex`, Sections 3.2--3.3 (`eq:ElastEnergy`,
  `eq:defCompliance`, `eq:u_min`, `eq:responsiveEquilibrium`, `eq:defCompliance_phi`, `eq:u_min_f`,
  `eq:weak_eq`, Remark `ellipticity_remark`).
* Remark `ellipticity_remark` (`responsive.tex:254-259`) is stated on the affine trial space `U`
  rather than the clamped space `U₀`; `regEllipticity_testSpace` states the valid estimate on `U₀`
  (and `Errata.lean` disproves the statement on `U` when `u₀ ≠ 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08895

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Unified Two-Phase Weighted Elastic Energy, Weak Form, and Coercivity -/

section WeightedElasticity

variable {d : ℕ} (D : ElasticDomain d) (C_s C_r : HookeModulus d)

private lemma pos_bilin_cauchy_schwarz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, 0 ≤ B x x)
    (u v : E) : (B u v) ^ 2 ≤ B u u * B v v := by
  have hexp : ∀ t : ℝ, B (u + t • v) (u + t • v) =
      B u u + 2 * t * B u v + t ^ 2 * B v v := fun t ↦ by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm v u]
    ring
  by_cases hb0 : B v v = 0
  · have hbuv : B u v = 0 := by
      by_contra hne
      let t := -(B u u + 1) / (2 * B u v)
      have h0 := hpos (u + t • v)
      rw [hexp t, hb0, mul_zero, add_zero] at h0
      have h2ne : 2 * B u v ≠ 0 := mul_ne_zero two_ne_zero hne
      have : B u u + 2 * t * B u v = -1 := by dsimp [t]; field_simp [h2ne]; ring
      linarith only [h0, this]
    rw [hbuv, hb0, mul_zero, zero_pow two_ne_zero]
  · have hbpos : 0 < B v v := lt_of_le_of_ne (hpos v) (Ne.symm hb0)
    let t := -B u v / B v v
    have h0 := hpos (u + t • v)
    rw [hexp t] at h0
    have hid : B v v * (B u u + 2 * t * B u v + t ^ 2 * B v v) =
        B u u * B v v - (B u v) ^ 2 := by
      dsimp [t]; field_simp [hbpos.ne']; ring
    have hmul := mul_nonneg hbpos.le h0
    linarith only [hmul, hid]

private lemma weightedHookePairing_zero_left (C : Elasticity.FourthOrderTensor (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (B : L2TensorField D.dom) :
    weightedHookePairing C w 0 B = 0 := by
  rw [weightedHookePairing_def]
  refine integral_eq_zero_of_ae ?_
  have h0 : ∀ i j : Fin d, ((0 : L2TensorField D.dom) i j : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))] 0 := fun i j ↦
    Lp.coeFn_zero ℝ 2 (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))))
  filter_upwards [ae_all_iff.mpr fun p : Fin d × Fin d ↦ h0 p.1 p.2] with x hx
  have hat : (0 : L2TensorField D.dom).atPoint x = 0 := by
    ext i j
    simpa only [L2TensorField.atPoint_apply, Matrix.zero_apply, Pi.zero_apply] using hx (i, j)
  rw [hat, Elasticity.applyMatrix_zero_right, inner_zero_left, mul_zero, Pi.zero_apply]

/-- Unified two-phase weighted elastic energy `ℰ(ws, wr, u)` covering binary designs
`(χ_s, χ_r)`, filtered SIMP `(1 - (F*φ)^p, (F*φ)^p)`, and void weights
`((F*ρ)^p (1 - (F*φ)^p), (F*ρ)^p (F*φ)^p)`. -/
def weightedElasticEnergy (ws wr : EuclideanSpace ℝ (Fin d) → ℝ)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u : TauCeti.PDE.SobolevH1Vec D.dom) : ℝ :=
  (1 / 2 : ℝ) *
      (weightedHookePairing C_s.tensor ws
          (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL u) +
        weightedHookePairing C_r.tensor wr
          (TauCeti.PDE.sobolevSymmStrainL u - epsStar)
          (TauCeti.PDE.sobolevSymmStrainL u - epsStar)) -
    D.tractionFunctional f u

theorem weightedElasticEnergy_def (ws wr : EuclideanSpace ℝ (Fin d) → ℝ)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u : TauCeti.PDE.SobolevH1Vec D.dom) :
    weightedElasticEnergy D C_s C_r ws wr epsStar f u =
      (1 / 2 : ℝ) *
          (weightedHookePairing C_s.tensor ws
              (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL u) +
            weightedHookePairing C_r.tensor wr
              (TauCeti.PDE.sobolevSymmStrainL u - epsStar)
              (TauCeti.PDE.sobolevSymmStrainL u - epsStar)) -
        D.tractionFunctional f u := by rfl

/-- Unified Euler--Lagrange weak form `Q(ws, wr; u, v)` (`eq:weak_eq`, `eq:responsiveEquilibrium`).
-/
def weightedWeakForm (ws wr : EuclideanSpace ℝ (Fin d) → ℝ)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) : ℝ :=
  weightedHookePairing C_s.tensor ws
      (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v) +
    weightedHookePairing C_r.tensor wr
      (TauCeti.PDE.sobolevSymmStrainL u - epsStar) (TauCeti.PDE.sobolevSymmStrainL v) -
    D.tractionFunctional f v

theorem weightedWeakForm_def (ws wr : EuclideanSpace ℝ (Fin d) → ℝ)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) :
    weightedWeakForm D C_s C_r ws wr epsStar f u v =
      weightedHookePairing C_s.tensor ws
          (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v) +
        weightedHookePairing C_r.tensor wr
          (TauCeti.PDE.sobolevSymmStrainL u - epsStar) (TauCeti.PDE.sobolevSymmStrainL v) -
        D.tractionFunctional f v := by rfl

/-- Bundled continuous bilinear form `a(u, v) = ∫_Ω [ws ℂ_s ε(u)·ε(v) + wr ℂ_r ε(u)·ε(v)] dx` on
`SobolevH1Vec D.dom`. -/
def weightedElasticBilin {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K) :
    TauCeti.PDE.SobolevH1Vec D.dom →L[ℝ] TauCeti.PDE.SobolevH1Vec D.dom →L[ℝ] ℝ :=
  (weightedHookeBilin C_s hws_meas hK hws_bdd).bilinearComp
      TauCeti.PDE.sobolevSymmStrainL TauCeti.PDE.sobolevSymmStrainL +
    (weightedHookeBilin C_r hwr_meas hK hwr_bdd).bilinearComp
      TauCeti.PDE.sobolevSymmStrainL TauCeti.PDE.sobolevSymmStrainL

@[simp]
theorem weightedElasticBilin_apply {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) :
    weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd u v =
      weightedHookePairing C_s.tensor ws
          (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v) +
        weightedHookePairing C_r.tensor wr
          (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v) := by
  dsimp only [weightedElasticBilin]
  simp only [add_apply, ContinuousLinearMap.bilinearComp_apply, weightedHookeBilin_apply]

/-- Symmetry of `weightedElasticBilin`. -/
theorem weightedElasticBilin_symm {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) :
    weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd u v =
      weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd v u := by
  simp only [weightedElasticBilin_apply]
  rw [weightedHookePairing_comm (Elasticity.isHookeTensor_iff.mp C_s.isHooke).2,
    weightedHookePairing_comm (Elasticity.isHookeTensor_iff.mp C_r.isHooke).2]

/-- Operator-norm bound `‖weightedElasticBilin‖ ≤ K * (M_s + M_r) * ‖ε‖²`. -/
theorem norm_weightedElasticBilin_apply_le {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) :
    |weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd u v| ≤
      K * (C_s.upperBound + C_r.upperBound) *
        ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ ^ 2 * ‖u‖ * ‖v‖ := by
  rw [weightedElasticBilin_apply]
  have hs := abs_weightedHookePairing_le C_s hws_meas hK hws_bdd
    (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v)
  have hr := abs_weightedHookePairing_le C_r hwr_meas hK hwr_bdd
    (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v)
  have hsu : ‖TauCeti.PDE.sobolevSymmStrainL u‖ ≤
      ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ * ‖u‖ :=
    TauCeti.PDE.sobolevSymmStrainL.le_opNorm u
  have hsv : ‖TauCeti.PDE.sobolevSymmStrainL v‖ ≤
      ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ * ‖v‖ :=
    TauCeti.PDE.sobolevSymmStrainL.le_opNorm v
  have hMs : 0 ≤ C_s.upperBound := C_s.lower_pos.le.trans C_s.lower_le_upper
  have hMr : 0 ≤ C_r.upperBound := C_r.lower_pos.le.trans C_r.lower_le_upper
  calc |weightedHookePairing C_s.tensor ws
          (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v) +
          weightedHookePairing C_r.tensor wr
          (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v)|
      ≤ |weightedHookePairing C_s.tensor ws
            (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v)| +
          |weightedHookePairing C_r.tensor wr
            (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v)| := abs_add_le _ _
    _ ≤ K * C_s.upperBound * ‖TauCeti.PDE.sobolevSymmStrainL u‖ *
            ‖TauCeti.PDE.sobolevSymmStrainL v‖ +
          K * C_r.upperBound * ‖TauCeti.PDE.sobolevSymmStrainL u‖ *
            ‖TauCeti.PDE.sobolevSymmStrainL v‖ := add_le_add hs hr
    _ = K * (C_s.upperBound + C_r.upperBound) *
          (‖TauCeti.PDE.sobolevSymmStrainL u‖ * ‖TauCeti.PDE.sobolevSymmStrainL v‖) := by ring
    _ ≤ K * (C_s.upperBound + C_r.upperBound) *
          ((‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ * ‖u‖) *
            (‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ * ‖v‖)) := by gcongr
    _ = K * (C_s.upperBound + C_r.upperBound) *
          ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ ^ 2 * ‖u‖ * ‖v‖ := by ring

/-- Bundled continuous linear prestress functional `v ↦ ∫_Ω wr ℂ_r ε* · ε(v) dx`. -/
def weightedPrestressRhs {wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (epsStar : L2TensorField D.dom) :
    StrongDual ℝ (TauCeti.PDE.SobolevH1Vec D.dom) :=
  (weightedHookeBilin C_r hwr_meas hK hwr_bdd epsStar).comp TauCeti.PDE.sobolevSymmStrainL

@[simp]
theorem weightedPrestressRhs_apply {wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (epsStar : L2TensorField D.dom) (v : TauCeti.PDE.SobolevH1Vec D.dom) :
    weightedPrestressRhs D C_r hwr_meas hK hwr_bdd epsStar v =
      weightedHookePairing C_r.tensor wr epsStar (TauCeti.PDE.sobolevSymmStrainL v) := by
  dsimp only [weightedPrestressRhs]
  rw [ContinuousLinearMap.comp_apply, weightedHookeBilin_apply]

/-- Weak form decomposes as `a(u, v) - prestress(v) - traction(v)`. -/
theorem weightedWeakForm_eq_bilin_sub {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) :
    weightedWeakForm D C_s C_r ws wr epsStar f u v =
      weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd u v -
        weightedPrestressRhs D C_r hwr_meas hK hwr_bdd epsStar v -
        D.tractionFunctional f v := by
  have hsub : weightedHookePairing C_r.tensor wr
        (TauCeti.PDE.sobolevSymmStrainL u - epsStar) (TauCeti.PDE.sobolevSymmStrainL v) =
      weightedHookePairing C_r.tensor wr
          (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v) -
        weightedHookePairing C_r.tensor wr epsStar (TauCeti.PDE.sobolevSymmStrainL v) := by
    rw [← weightedHookeBilin_apply C_r hwr_meas hK hwr_bdd,
      map_sub (weightedHookeBilin C_r hwr_meas hK hwr_bdd) (TauCeti.PDE.sobolevSymmStrainL u)
        epsStar,
      sub_apply, weightedHookeBilin_apply, weightedHookeBilin_apply]
  have h1 := weightedElasticBilin_apply D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd u v
  have h2 := weightedPrestressRhs_apply D C_r hwr_meas hK hwr_bdd epsStar v
  have h3 := weightedWeakForm_def D C_s C_r ws wr epsStar f u v
  linarith only [h1, h2, h3, hsub]

private lemma weightedHookePairing_add_self (C : HookeModulus d)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hw_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |w x| ≤ K)
    (A B : L2TensorField D.dom) :
    weightedHookePairing C.tensor w (A + B) (A + B) =
      weightedHookePairing C.tensor w A A +
        2 * weightedHookePairing C.tensor w A B +
        weightedHookePairing C.tensor w B B := by
  let L := weightedHookeBilin C hw_meas hK hw_bdd
  have hL : ∀ X Y, weightedHookePairing C.tensor w X Y = L X Y := fun X Y ↦
    (weightedHookeBilin_apply C hw_meas hK hw_bdd X Y).symm
  rw [hL, hL, hL, hL]
  have h1 : L (A + B) (A + B) = L A A + L A B + L B A + L B B := by
    rw [map_add L A B, add_apply, map_add, map_add]
    ring
  have h2 : L B A = L A B := weightedHookeBilin_symm C hw_meas hK hw_bdd B A
  rw [h1, h2]
  ring

/-- Exact quadratic Taylor expansion `ℰ(u + v) - ℰ(u) = Q(u, v) + (1/2) a(v, v)`. -/
theorem weightedElasticEnergy_add {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) :
    weightedElasticEnergy D C_s C_r ws wr epsStar f (u + v) -
        weightedElasticEnergy D C_s C_r ws wr epsStar f u =
      weightedWeakForm D C_s C_r ws wr epsStar f u v +
        (1 / 2 : ℝ) *
          weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd v v := by
  have hstr : TauCeti.PDE.sobolevSymmStrainL (u + v) =
      TauCeti.PDE.sobolevSymmStrainL u + TauCeti.PDE.sobolevSymmStrainL v :=
    map_add TauCeti.PDE.sobolevSymmStrainL u v
  have hstr_sub : TauCeti.PDE.sobolevSymmStrainL (u + v) - epsStar =
      (TauCeti.PDE.sobolevSymmStrainL u - epsStar) + TauCeti.PDE.sobolevSymmStrainL v := by
    rw [hstr]; abel
  have hs0 := weightedHookePairing_add_self D C_s hws_meas hK hws_bdd
    (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v)
  have hs : weightedHookePairing C_s.tensor ws (TauCeti.PDE.sobolevSymmStrainL (u + v))
        (TauCeti.PDE.sobolevSymmStrainL (u + v)) =
      weightedHookePairing C_s.tensor ws
          (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL u) +
        2 * weightedHookePairing C_s.tensor ws
          (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL v) +
        weightedHookePairing C_s.tensor ws
          (TauCeti.PDE.sobolevSymmStrainL v) (TauCeti.PDE.sobolevSymmStrainL v) :=
    (congrArg (fun x ↦ weightedHookePairing C_s.tensor ws x x) hstr).trans hs0
  have hr0 := weightedHookePairing_add_self D C_r hwr_meas hK hwr_bdd
    (TauCeti.PDE.sobolevSymmStrainL u - epsStar) (TauCeti.PDE.sobolevSymmStrainL v)
  have hr : weightedHookePairing C_r.tensor wr (TauCeti.PDE.sobolevSymmStrainL (u + v) - epsStar)
        (TauCeti.PDE.sobolevSymmStrainL (u + v) - epsStar) =
      weightedHookePairing C_r.tensor wr
          (TauCeti.PDE.sobolevSymmStrainL u - epsStar)
          (TauCeti.PDE.sobolevSymmStrainL u - epsStar) +
        2 * weightedHookePairing C_r.tensor wr
          (TauCeti.PDE.sobolevSymmStrainL u - epsStar) (TauCeti.PDE.sobolevSymmStrainL v) +
        weightedHookePairing C_r.tensor wr
          (TauCeti.PDE.sobolevSymmStrainL v) (TauCeti.PDE.sobolevSymmStrainL v) :=
    (congrArg (fun x ↦ weightedHookePairing C_r.tensor wr x x) hstr_sub).trans hr0
  have he1 := weightedElasticEnergy_def D C_s C_r ws wr epsStar f (u + v)
  have he2 := weightedElasticEnergy_def D C_s C_r ws wr epsStar f u
  have hw := weightedWeakForm_def D C_s C_r ws wr epsStar f u v
  have hb := weightedElasticBilin_apply D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd v v
  have hf : D.tractionFunctional f (u + v) =
      D.tractionFunctional f u + D.tractionFunctional f v := map_add (D.tractionFunctional f) u v
  linarith only [he1, he2, hs, hr, hw, hb, hf]

/-- Two-phase pointwise lower ellipticity bound on symmetric `L²` strain fields. -/
theorem weightedHookePairing_twoPhase_self_ge {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ}
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    {A : L2TensorField D.dom} (hA : IsSymmStrain A) :
    c₀ * min C_s.lowerBound C_r.lowerBound * ‖A‖ ^ 2 ≤
      weightedHookePairing C_s.tensor ws A A + weightedHookePairing C_r.tensor wr A A := by
  have hints := integrable_weightedHookeIntegrand C_s.tensor hws_meas hws_bdd A A
  have hintr := integrable_weightedHookeIntegrand C_r.tensor hwr_meas hwr_bdd A A
  have hnormA : Integrable (fun x ↦ ‖A.atPoint x‖ ^ 2)
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))) := by
    have heq : (fun x ↦ ‖A.atPoint x‖ ^ 2) = fun x ↦ ∑ i : Fin d, ∑ j : Fin d, (A i j x) ^ 2 := by
      ext x; rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [sq]
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      ((Lp.memLp (A i j)).norm.integrable_sq).congr
        (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  rw [norm_sq_L2TensorField_eq_integral A, weightedHookePairing_def, weightedHookePairing_def,
    ← integral_const_mul, ← integral_add hints hintr]
  refine integral_mono_ae (hnormA.const_mul _) (hints.add hintr) ?_
  filter_upwards [hws_nn, hwr_nn, hsum_ge] with x hxs hxr hxsum
  have hsym := L2TensorField.atPoint_isSymm hA x
  have hcs := C_s.coercive (A.atPoint x) hsym
  have hcr := C_r.coercive (A.atPoint x) hsym
  let m0 := min C_s.lowerBound C_r.lowerBound
  have hm0_nn : 0 ≤ m0 := le_min C_s.lower_pos.le C_r.lower_pos.le
  have h1 : m0 * ‖A.atPoint x‖ ^ 2 ≤
      ⟪Elasticity.applyMatrix C_s.tensor (A.atPoint x), A.atPoint x⟫_ℝ :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hcs
  have h2 : m0 * ‖A.atPoint x‖ ^ 2 ≤
      ⟪Elasticity.applyMatrix C_r.tensor (A.atPoint x), A.atPoint x⟫_ℝ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hcr
  calc c₀ * m0 * ‖A.atPoint x‖ ^ 2
      ≤ (ws x + wr x) * (m0 * ‖A.atPoint x‖ ^ 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hxsum (mul_nonneg hm0_nn (sq_nonneg _))
    _ = ws x * (m0 * ‖A.atPoint x‖ ^ 2) + wr x * (m0 * ‖A.atPoint x‖ ^ 2) := by ring
    _ ≤ ws x * ⟪Elasticity.applyMatrix C_s.tensor (A.atPoint x), A.atPoint x⟫_ℝ +
          wr x * ⟪Elasticity.applyMatrix C_r.tensor (A.atPoint x), A.atPoint x⟫_ℝ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hxs) (mul_le_mul_of_nonneg_left h2 hxr)

/-- Quantitative coercivity of `weightedElasticBilin` restricted to `D.TestSpace`. -/
theorem isCoercive_weightedElasticBilin_subspace {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x) :
    let B := weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    ∃ α : ℝ, 0 < α ∧ ∀ v : D.TestSpace, α * ‖v‖ ^ 2 ≤ B (v : TauCeti.PDE.SobolevH1Vec D.dom)
      (v : TauCeti.PDE.SobolevH1Vec D.dom) := by
  intro B
  obtain ⟨cK, hcK, hkorn⟩ := D.exists_korn_clamped
  let m0 := min C_s.lowerBound C_r.lowerBound
  have hm0 : 0 < m0 := lt_min C_s.lower_pos C_r.lower_pos
  refine ⟨c₀ * m0 * cK, by positivity, fun v ↦ ?_⟩
  have hge := weightedHookePairing_twoPhase_self_ge D C_s C_r hws_meas hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hsum_ge
    (isSymmStrain_sobolevSymmStrainL (v : TauCeti.PDE.SobolevH1Vec D.dom))
  have hk := hkorn v
  have hcm0 : 0 ≤ c₀ * m0 := by positivity
  calc c₀ * m0 * cK * ‖v‖ ^ 2
      = c₀ * m0 * (cK * ‖v‖ ^ 2) := by ring
    _ ≤ c₀ * m0 * ‖TauCeti.PDE.sobolevSymmStrainL (v : TauCeti.PDE.SobolevH1Vec D.dom)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hk hcm0
    _ ≤ B (v : TauCeti.PDE.SobolevH1Vec D.dom) (v : TauCeti.PDE.SobolevH1Vec D.dom) := by
        dsimp only [B]
        rw [weightedElasticBilin_apply]
        exact hge

/-- Nonnegativity of `weightedElasticBilin w w` when both weights are a.e. nonnegative. -/
theorem weightedElasticBilin_self_nonneg {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    (w : TauCeti.PDE.SobolevH1Vec D.dom) :
    0 ≤ weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd w w := by
  have hge := weightedHookePairing_twoPhase_self_ge D C_s C_r hws_meas hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn (c₀ := 0)
    ((hws_nn.and hwr_nn).mono fun _ ⟨h1, h2⟩ ↦ add_nonneg h1 h2)
    (isSymmStrain_sobolevSymmStrainL w)
  rw [zero_mul, zero_mul] at hge
  rw [weightedElasticBilin_apply]
  exact hge

/-- Equivalence between energy minimization on `U` (`eq:u_min`) and Euler--Lagrange weak form
on `U₀` (`eq:u_min_f`). -/
theorem isMinOn_weightedElasticEnergy_iff_weakForm {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    {u₀ u : TauCeti.PDE.SobolevH1Vec D.dom} (hu : D.InAdmissibleDisp u₀ u) :
    IsMinOn (weightedElasticEnergy D C_s C_r ws wr epsStar f) {w | D.InAdmissibleDisp u₀ w} u ↔
      ∀ v : D.TestSpace,
        weightedWeakForm D C_s C_r ws wr epsStar f u (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0 := by
  rw [isMinOn_iff]
  constructor
  · intro hmin v
    by_contra hne
    let vv := (v : TauCeti.PDE.SobolevH1Vec D.dom)
    let q := weightedWeakForm D C_s C_r ws wr epsStar f u vv
    let a := weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd vv vv
    have ha_nn : 0 ≤ a := weightedElasticBilin_self_nonneg D C_s C_r hws_meas hK hws_bdd
      hwr_meas hwr_bdd hws_nn hwr_nn vv
    let t : ℝ := -q / (a + 1)
    have ht_den : 0 < a + 1 := by linarith only [ha_nn]
    let w := u + t • vv
    have hw_adm : D.InAdmissibleDisp u₀ w := by
      rw [ElasticDomain.inAdmissibleDisp_iff] at hu ⊢
      have heq : w - u₀ = (u - u₀) + t • vv := by dsimp [w]; abel
      rw [heq]
      exact Submodule.add_mem _ hu (Submodule.smul_mem _ t v.property)
    have hdiff : weightedElasticEnergy D C_s C_r ws wr epsStar f w -
        weightedElasticEnergy D C_s C_r ws wr epsStar f u =
        t * q + (1 / 2 : ℝ) * t ^ 2 * a := by
      have hexp := weightedElasticEnergy_add D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
        epsStar f u (t • vv)
      have hlin : weightedWeakForm D C_s C_r ws wr epsStar f u (t • vv) = t * q := by
        dsimp only [q]
        rw [weightedWeakForm_eq_bilin_sub D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd,
          weightedWeakForm_eq_bilin_sub D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd]
        simp only [map_smul, smul_eq_mul]
        ring
      have hquad : weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
          (t • vv) (t • vv) = t ^ 2 * a := by
        simp only [a, map_smul, smul_apply, smul_eq_mul]
        ring
      rw [hexp, hlin, hquad]
      ring
    have hneg : t * q + (1 / 2 : ℝ) * t ^ 2 * a < 0 := by
      have hid : t * q + (1 / 2 : ℝ) * t ^ 2 * a = -q ^ 2 * (1 + a / 2) / (a + 1) ^ 2 := by
        dsimp [t]; field_simp [ht_den.ne']; ring
      rw [hid]
      have hq_pos : 0 < q ^ 2 := sq_pos_of_ne_zero hne
      have ha2 : 0 < 1 + a / 2 := by linarith only [ha_nn]
      have hden2 : 0 < (a + 1) ^ 2 := sq_pos_of_pos ht_den
      exact div_neg_of_neg_of_pos (by nlinarith) hden2
    linarith only [hmin w hw_adm, hdiff, hneg]
  · intro hweak w hw
    have hdiff_mem : w - u ∈ D.testSubmodule := D.sub_mem_testSubmodule hw hu
    let v : D.TestSpace := ⟨w - u, hdiff_mem⟩
    have hw_eq : w = u + (v : TauCeti.PDE.SobolevH1Vec D.dom) := by dsimp [v]; abel
    have hexp := weightedElasticEnergy_add D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      epsStar f u (v : TauCeti.PDE.SobolevH1Vec D.dom)
    rw [← hw_eq, hweak v, zero_add] at hexp
    have hnn := weightedElasticBilin_self_nonneg D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn (v : TauCeti.PDE.SobolevH1Vec D.dom)
    linarith only [hexp, hnn]

private lemma existsUnique_affine_bilin
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) [CompleteSpace V]
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hcoerc : ∃ α : ℝ, 0 < α ∧ ∀ v : V, α * ‖v‖ ^ 2 ≤ B (v : E) (v : E))
    (ℓ : StrongDual ℝ E) (u₀ : E) :
    ∃! u : E, u - u₀ ∈ V ∧ ∀ v : V, B u (v : E) - ℓ (v : E) = 0 := by
  let B_sub : V →L[ℝ] V →L[ℝ] ℝ := B.bilinearComp V.subtypeL V.subtypeL
  obtain ⟨α, hα, hco⟩ := hcoerc
  have hB_coerc : IsCoercive B_sub := ⟨α, hα, fun v ↦ by
    dsimp only [B_sub]
    rw [ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL,
      Submodule.subtype_apply, mul_assoc, ← sq]
    exact hco v⟩
  let ℓ_tot : StrongDual ℝ E := ℓ - B u₀
  let ℓ_sub : StrongDual ℝ V := ℓ_tot.comp V.subtypeL
  obtain ⟨w, hw_eq, hw_uniq⟩ := hB_coerc.existsUnique_forall_eq ℓ_sub
  refine ⟨(w : E) + u₀, ⟨?_, ?_⟩, ?_⟩
  · rw [add_sub_cancel_right]
    exact w.property
  · intro v
    have hadd := DFunLike.congr_fun (map_add B (w : E) u₀) (v : E)
    rw [add_apply] at hadd
    have hwe := hw_eq v
    simp only [B_sub, ℓ_sub, ℓ_tot, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
      sub_apply] at hwe
    linarith only [hadd, hwe]
  · intro u' ⟨hu'_mem, hu'_eq⟩
    let w' : V := ⟨u' - u₀, hu'_mem⟩
    have hw'_eq : ∀ v : V, B_sub w' v = ℓ_sub v := fun v ↦ by
      have hv := hu'_eq v
      have hsub_u : B u' (v : E) - B u₀ (v : E) = B (w' : E) (v : E) := by
        have hmap := map_sub B u' u₀
        have hcongr := DFunLike.congr_fun hmap (v : E)
        rw [sub_apply] at hcongr
        exact hcongr.symm
      simp only [B_sub, ℓ_sub, ℓ_tot, ContinuousLinearMap.bilinearComp_apply,
        ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
        sub_apply]
      linarith only [hv, hsub_u]
    have hww' : w' = w := hw_uniq w' hw'_eq
    calc u' = (w' : E) + u₀ := by dsimp [w']; abel
      _ = (w : E) + u₀ := by rw [hww']

/-- Lax--Milgram existence and uniqueness of the equilibrium displacement in `U = u₀ + U₀`. -/
theorem existsUnique_weightedEquilibrium {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) :
    ∃! u : TauCeti.PDE.SobolevH1Vec D.dom,
      D.InAdmissibleDisp u₀ u ∧
        ∀ v : D.TestSpace,
          weightedWeakForm D C_s C_r ws wr epsStar f u
            (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0 := by
  let B := weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
  let ℓ : StrongDual ℝ (TauCeti.PDE.SobolevH1Vec D.dom) :=
    D.tractionFunctional f + weightedPrestressRhs D C_r hwr_meas hK hwr_bdd epsStar
  have hwf : ∀ (u : TauCeti.PDE.SobolevH1Vec D.dom) (v : D.TestSpace),
      weightedWeakForm D C_s C_r ws wr epsStar f u (v : TauCeti.PDE.SobolevH1Vec D.dom) =
        B u (v : TauCeti.PDE.SobolevH1Vec D.dom) - ℓ (v : TauCeti.PDE.SobolevH1Vec D.dom) := by
    intro u v
    have h1 := weightedWeakForm_eq_bilin_sub D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      epsStar f u (v : TauCeti.PDE.SobolevH1Vec D.dom)
    have h2 : ℓ (v : TauCeti.PDE.SobolevH1Vec D.dom) =
        D.tractionFunctional f (v : TauCeti.PDE.SobolevH1Vec D.dom) +
          weightedPrestressRhs D C_r hwr_meas hK hwr_bdd epsStar
            (v : TauCeti.PDE.SobolevH1Vec D.dom) := add_apply _ _ _
    linarith only [h1, h2]
  obtain ⟨u, ⟨hu1, hu2⟩, huniq⟩ := existsUnique_affine_bilin D.testSubmodule B
    (isCoercive_weightedElasticBilin_subspace D C_s C_r
      hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀ hsum_ge) ℓ u₀
  refine ⟨u, ⟨(D.inAdmissibleDisp_iff u₀ u).mpr hu1, fun v ↦ (hwf u v).trans (hu2 v)⟩,
    fun u' ⟨hu'1, hu'2⟩ ↦ ?_⟩
  exact huniq u' ⟨(D.inAdmissibleDisp_iff u₀ u').mp hu'1, fun v ↦ (hwf u' v).symm.trans (hu'2 v)⟩

/-- Unique equilibrium displacement field `u ∈ u₀ + U₀` solving the weighted weak form. -/
def weightedEquilibrium {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) : TauCeti.PDE.SobolevH1Vec D.dom :=
  (existsUnique_weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge epsStar f u₀).choose

/-- Specification of `weightedEquilibrium`: admissibility in `U` and weak-form vanishing on `U₀`.
-/
theorem weightedEquilibrium_spec {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) :
    let u := weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn hc₀ hsum_ge epsStar f u₀
    D.InAdmissibleDisp u₀ u ∧
      ∀ v : D.TestSpace,
        weightedWeakForm D C_s C_r ws wr epsStar f u
          (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0 :=
  (existsUnique_weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge epsStar f u₀).choose_spec.1

/-- Uniqueness of `weightedEquilibrium` among admissible solutions to the weak form. -/
theorem weightedEquilibrium_unique {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) {u' : TauCeti.PDE.SobolevH1Vec D.dom}
    (hu'_adm : D.InAdmissibleDisp u₀ u')
    (hu'_weak : ∀ v : D.TestSpace,
      weightedWeakForm D C_s C_r ws wr epsStar f u'
        (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0) :
    u' = weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn hc₀ hsum_ge epsStar f u₀ :=
  (existsUnique_weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge epsStar f u₀).choose_spec.2 u' ⟨hu'_adm, hu'_weak⟩

/-- `weightedEquilibrium` uniquely minimizes `weightedElasticEnergy` over `U`. -/
theorem isMinOn_weightedEquilibrium {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) :
    let u := weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn hc₀ hsum_ge epsStar f u₀
    IsMinOn (weightedElasticEnergy D C_s C_r ws wr epsStar f) {w | D.InAdmissibleDisp u₀ w} u := by
  have hspec := weightedEquilibrium_spec D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge epsStar f u₀
  exact (isMinOn_weightedElasticEnergy_iff_weakForm D C_s C_r hws_meas hK hws_bdd hwr_meas
    hwr_bdd hws_nn hwr_nn epsStar f hspec.1).mpr hspec.2

private lemma norm_weighted_sol_le_of_korn {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    {cK : ℝ} (hcK : 0 < cK)
    (hkorn : ∀ v : D.TestSpace,
      cK * ‖v‖ ^ 2 ≤ ‖TauCeti.PDE.sobolevSymmStrainL (v : TauCeti.PDE.SobolevH1Vec D.dom)‖ ^ 2)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ u : TauCeti.PDE.SobolevH1Vec D.dom) (hu_adm : D.InAdmissibleDisp u₀ u)
    (hu_weak : ∀ v : D.TestSpace,
      weightedWeakForm D C_s C_r ws wr epsStar f u (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0) :
    let α := c₀ * min C_s.lowerBound C_r.lowerBound * cK
    ‖u‖ ≤ ‖u₀‖ + α⁻¹ * (‖D.tractionFunctional f‖ +
      K * C_r.upperBound * ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ * ‖epsStar‖ +
      K * (C_s.upperBound + C_r.upperBound) *
        ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ ^ 2 * ‖u₀‖) := by
  dsimp only
  have hwadm : u - u₀ ∈ D.testSubmodule := (ElasticDomain.inAdmissibleDisp_iff D u₀ u).mp hu_adm
  let w : D.TestSpace := ⟨u - u₀, hwadm⟩
  let m0 := min C_s.lowerBound C_r.lowerBound
  have hm0 : 0 < m0 := lt_min C_s.lower_pos C_r.lower_pos
  let α := c₀ * m0 * cK
  have hα : 0 < α := by positivity
  have hcoerc_w : α * ‖w‖ ^ 2 ≤
      weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
        (w : TauCeti.PDE.SobolevH1Vec D.dom) (w : TauCeti.PDE.SobolevH1Vec D.dom) := by
    have hge := weightedHookePairing_twoPhase_self_ge D C_s C_r hws_meas hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn hsum_ge
      (isSymmStrain_sobolevSymmStrainL (w : TauCeti.PDE.SobolevH1Vec D.dom))
    calc α * ‖w‖ ^ 2
        = c₀ * m0 * (cK * ‖w‖ ^ 2) := by ring
      _ ≤ c₀ * m0 * ‖TauCeti.PDE.sobolevSymmStrainL
            (w : TauCeti.PDE.SobolevH1Vec D.dom)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hkorn w) (by positivity)
      _ ≤ weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
            (w : TauCeti.PDE.SobolevH1Vec D.dom) (w : TauCeti.PDE.SobolevH1Vec D.dom) := by
          rw [weightedElasticBilin_apply]
          exact hge
  have hweak_w := hu_weak w
  rw [weightedWeakForm_eq_bilin_sub D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd] at hweak_w
  have hu_eq : u = (w : TauCeti.PDE.SobolevH1Vec D.dom) + u₀ := by dsimp [w]; abel
  have hBww : weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
        (w : TauCeti.PDE.SobolevH1Vec D.dom) (w : TauCeti.PDE.SobolevH1Vec D.dom) =
      D.tractionFunctional f (w : TauCeti.PDE.SobolevH1Vec D.dom) +
        weightedPrestressRhs D C_r hwr_meas hK hwr_bdd epsStar
          (w : TauCeti.PDE.SobolevH1Vec D.dom) -
        weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd u₀
          (w : TauCeti.PDE.SobolevH1Vec D.dom) := by
    have hadd : weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd u
          (w : TauCeti.PDE.SobolevH1Vec D.dom) =
        weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
          (w : TauCeti.PDE.SobolevH1Vec D.dom) (w : TauCeti.PDE.SobolevH1Vec D.dom) +
          weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd u₀
            (w : TauCeti.PDE.SobolevH1Vec D.dom) := by
      conv_lhs =>
        rw [hu_eq,
          map_add (weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd),
          add_apply]
    linarith only [hweak_w, hadd]
  have hw_bound : ‖w‖ ≤ α⁻¹ * (‖D.tractionFunctional f‖ +
      K * C_r.upperBound * ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ * ‖epsStar‖ +
      K * (C_s.upperBound + C_r.upperBound) *
        ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ ^ 2 * ‖u₀‖) := by
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0]
      have hMr : 0 ≤ C_r.upperBound := C_r.lower_pos.le.trans C_r.lower_le_upper
      have hMs : 0 ≤ C_s.upperBound := C_s.lower_pos.le.trans C_s.lower_le_upper
      positivity
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      have hf_bd : |D.tractionFunctional f (w : TauCeti.PDE.SobolevH1Vec D.dom)| ≤
          ‖D.tractionFunctional f‖ * ‖w‖ := by
        simpa only [Real.norm_eq_abs, Submodule.norm_coe] using
          (D.tractionFunctional f).le_opNorm (w : TauCeti.PDE.SobolevH1Vec D.dom)
      have hp_bd : |weightedPrestressRhs D C_r hwr_meas hK hwr_bdd epsStar
          (w : TauCeti.PDE.SobolevH1Vec D.dom)| ≤
          K * C_r.upperBound * ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ *
            ‖epsStar‖ * ‖w‖ := by
        rw [weightedPrestressRhs_apply]
        have h1 := abs_weightedHookePairing_le C_r hwr_meas hK hwr_bdd epsStar
          (TauCeti.PDE.sobolevSymmStrainL (w : TauCeti.PDE.SobolevH1Vec D.dom))
        have h2 : ‖TauCeti.PDE.sobolevSymmStrainL (w : TauCeti.PDE.SobolevH1Vec D.dom)‖ ≤
            ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ * ‖w‖ := by
          simpa only [Submodule.norm_coe] using TauCeti.PDE.sobolevSymmStrainL.le_opNorm
            (w : TauCeti.PDE.SobolevH1Vec D.dom)
        have hMr : 0 ≤ C_r.upperBound := C_r.lower_pos.le.trans C_r.lower_le_upper
        calc |weightedHookePairing C_r.tensor wr epsStar
              (TauCeti.PDE.sobolevSymmStrainL (w : TauCeti.PDE.SobolevH1Vec D.dom))|
            ≤ K * C_r.upperBound * ‖epsStar‖ *
                ‖TauCeti.PDE.sobolevSymmStrainL (w : TauCeti.PDE.SobolevH1Vec D.dom)‖ := h1
          _ ≤ K * C_r.upperBound * ‖epsStar‖ *
                (‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ * ‖w‖) := by gcongr
          _ = K * C_r.upperBound * ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ *
                ‖epsStar‖ * ‖w‖ := by ring
      have hu0_bd : |weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
            u₀ (w : TauCeti.PDE.SobolevH1Vec D.dom)| ≤
          K * (C_s.upperBound + C_r.upperBound) *
            ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ ^ 2 * ‖u₀‖ * ‖w‖ := by
        simpa only [Submodule.norm_coe] using
          norm_weightedElasticBilin_apply_le D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
            u₀ (w : TauCeti.PDE.SobolevH1Vec D.dom)
      have hB_le : weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
            (w : TauCeti.PDE.SobolevH1Vec D.dom) (w : TauCeti.PDE.SobolevH1Vec D.dom) ≤
          (‖D.tractionFunctional f‖ +
            K * C_r.upperBound * ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ * ‖epsStar‖ +
            K * (C_s.upperBound + C_r.upperBound) *
              ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ ^ 2 * ‖u₀‖) * ‖w‖ := by
        rw [hBww]
        have h1 := le_abs_self (D.tractionFunctional f (w : TauCeti.PDE.SobolevH1Vec D.dom))
        have h2 := le_abs_self (weightedPrestressRhs D C_r hwr_meas hK hwr_bdd epsStar
          (w : TauCeti.PDE.SobolevH1Vec D.dom))
        have h3 := neg_le_abs (weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
          u₀ (w : TauCeti.PDE.SobolevH1Vec D.dom))
        linarith only [h1, h2, h3, hf_bd, hp_bd, hu0_bd]
      have hmul : α * ‖w‖ * ‖w‖ ≤
          (‖D.tractionFunctional f‖ +
            K * C_r.upperBound * ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ * ‖epsStar‖ +
            K * (C_s.upperBound + C_r.upperBound) *
              ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ ^ 2 * ‖u₀‖) * ‖w‖ := by
        calc α * ‖w‖ * ‖w‖ = α * ‖w‖ ^ 2 := by ring
          _ ≤ weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
                (w : TauCeti.PDE.SobolevH1Vec D.dom) (w : TauCeti.PDE.SobolevH1Vec D.dom) :=
              hcoerc_w
          _ ≤ _ := hB_le
      exact (le_inv_mul_iff₀ hα).mpr (le_of_mul_le_mul_right hmul hw_pos)
  calc ‖u‖ = ‖(w : TauCeti.PDE.SobolevH1Vec D.dom) + u₀‖ := by rw [hu_eq]
    _ ≤ ‖(w : TauCeti.PDE.SobolevH1Vec D.dom)‖ + ‖u₀‖ := norm_add_le _ _
    _ = ‖w‖ + ‖u₀‖ := by rw [Submodule.norm_coe]
    _ ≤ ‖u₀‖ + _ := by linarith only [hw_bound]

/-- Quantitative `H¹(Ω)` norm bound for `weightedEquilibrium` in terms of a fixed Korn constant
`cK`. -/
theorem norm_weightedEquilibrium_le_of_korn {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    {cK : ℝ} (hcK : 0 < cK)
    (hkorn : ∀ v : D.TestSpace,
      cK * ‖v‖ ^ 2 ≤ ‖TauCeti.PDE.sobolevSymmStrainL (v : TauCeti.PDE.SobolevH1Vec D.dom)‖ ^ 2)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) :
    let α := c₀ * min C_s.lowerBound C_r.lowerBound * cK
    let u := weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn hc₀ hsum_ge epsStar f u₀
    ‖u‖ ≤ ‖u₀‖ + α⁻¹ * (‖D.tractionFunctional f‖ +
      K * C_r.upperBound * ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ * ‖epsStar‖ +
      K * (C_s.upperBound + C_r.upperBound) *
        ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ ^ 2 * ‖u₀‖) :=
  have hs := weightedEquilibrium_spec D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge epsStar f u₀
  norm_weighted_sol_le_of_korn D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn hc₀
    hsum_ge hcK hkorn epsStar f u₀ _ hs.1 hs.2

/-- Quantitative `H¹(Ω)` norm bound showing explicit `O(c₀⁻¹)` scaling of the equilibrium
displacement (`O(ρ_min^{-p})` in Section 6). -/
theorem norm_weightedEquilibrium_le {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) :
    ∃ cK > 0,
      let α := c₀ * min C_s.lowerBound C_r.lowerBound * cK
      let u := weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
        hws_nn hwr_nn hc₀ hsum_ge epsStar f u₀
      ‖u‖ ≤ ‖u₀‖ + α⁻¹ * (‖D.tractionFunctional f‖ +
        K * C_r.upperBound * ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ * ‖epsStar‖ +
        K * (C_s.upperBound + C_r.upperBound) *
          ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ ^ 2 * ‖u₀‖) :=
  have ⟨cK, hcK, hkorn⟩ := D.exists_korn_clamped
  ⟨cK, hcK, norm_weightedEquilibrium_le_of_korn D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge hcK hkorn epsStar f u₀⟩

/-- Structural compliance `𝒞(ws, wr) = ∫_{∂_f Ω} f · u ds` (`eq:defCompliance`). -/
def weightedCompliance {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) : ℝ :=
  D.tractionFunctional f (weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge epsStar f u₀)

theorem weightedCompliance_def {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) :
    weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
        hws_nn hwr_nn hc₀ hsum_ge epsStar f u₀ =
      D.tractionFunctional f (weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
        hws_nn hwr_nn hc₀ hsum_ge epsStar f u₀) := by rfl

private lemma compliance_bounds_of_abstract_bilin
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ x y, B x y = B y x)
    (hnonneg : ∀ x, 0 ≤ B x x)
    {α M : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : V, α * ‖v‖ ^ 2 ≤ B (v : E) (v : E))
    (hB_norm : ∀ x y : E, |B x y| ≤ M * ‖x‖ * ‖y‖)
    (ℓ : StrongDual ℝ E) (u : E) (hu_mem : u ∈ V)
    (hu_eq : ∀ v : V, B u (v : E) - ℓ (v : E) = 0) :
    ℓ u = B u u ∧ 0 ≤ ℓ u ∧
      (∀ v : V, ‖ℓ (v : E)‖ ^ 2 ≤ M * ‖v‖ ^ 2 * ℓ u ∧ ℓ u ≤ α⁻¹ * ‖ℓ‖ ^ 2) := by
  let uV : V := ⟨u, hu_mem⟩
  have hc_eq : ℓ u = B u u := by
    have h0 := hu_eq uV
    dsimp only [uV, Submodule.coe_mk] at h0
    linarith only [h0]
  have hc_nn : 0 ≤ ℓ u := by
    rw [hc_eq]
    exact (mul_nonneg hα.le (sq_nonneg _)).trans (hcoerc uV)
  refine ⟨hc_eq, hc_nn, fun v ↦ ⟨?_, ?_⟩⟩
  · have hfv : ℓ (v : E) = B u (v : E) := by
      have h0 := hu_eq v
      linarith only [h0]
    have hcs := pos_bilin_cauchy_schwarz B hsymm hnonneg u (v : E)
    have hBvv_le : B (v : E) (v : E) ≤ M * ‖v‖ ^ 2 := by
      have h1 : B (v : E) (v : E) ≤ |B (v : E) (v : E)| := le_abs_self _
      have hvv := hB_norm (v : E) (v : E)
      calc B (v : E) (v : E) ≤ M * ‖(v : E)‖ * ‖(v : E)‖ := h1.trans hvv
        _ = M * ‖v‖ ^ 2 := by rw [Submodule.norm_coe, mul_assoc, ← sq]
    rw [hfv, Real.norm_eq_abs, sq_abs]
    calc (B u (v : E)) ^ 2 ≤ B u u * B (v : E) (v : E) := hcs
      _ = ℓ u * B (v : E) (v : E) := by rw [← hc_eq]
      _ ≤ ℓ u * (M * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hBvv_le hc_nn
      _ = M * ‖v‖ ^ 2 * ℓ u := by ring
  · have hcoerc_u : α * ‖u‖ ^ 2 ≤ ℓ u := by
      have huV : ‖uV‖ = ‖u‖ := Submodule.norm_coe uV
      rw [hc_eq, ← huV]
      exact hcoerc uV
    have hu_norm : ‖u‖ ≤ α⁻¹ * ‖ℓ‖ := by
      by_cases hu0 : ‖u‖ = 0
      · rw [hu0]; positivity
      · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
        have hcfu : ℓ u ≤ ‖ℓ‖ * ‖u‖ :=
          (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using ℓ.le_opNorm u)
        have h1 : α * ‖u‖ * ‖u‖ ≤ ‖ℓ‖ * ‖u‖ := by
          calc α * ‖u‖ * ‖u‖ = α * ‖u‖ ^ 2 := by ring
            _ ≤ ℓ u := hcoerc_u
            _ ≤ ‖ℓ‖ * ‖u‖ := hcfu
        exact (le_inv_mul_iff₀ hα).mpr (le_of_mul_le_mul_right h1 hu_pos)
    have hcfu : ℓ u ≤ ‖ℓ‖ * ‖u‖ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using ℓ.le_opNorm u)
    calc ℓ u ≤ ‖ℓ‖ * ‖u‖ := hcfu
      _ ≤ ‖ℓ‖ * (α⁻¹ * ‖ℓ‖) := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
      _ = α⁻¹ * ‖ℓ‖ ^ 2 := by ring

private lemma compliance_bounds_of_zero_sol_of_korn {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    {cK : ℝ} (hcK : 0 < cK)
    (hkorn : ∀ v : D.TestSpace,
      cK * ‖v‖ ^ 2 ≤ ‖TauCeti.PDE.sobolevSymmStrainL (v : TauCeti.PDE.SobolevH1Vec D.dom)‖ ^ 2)
    (f : D.TractionSpace) (u : TauCeti.PDE.SobolevH1Vec D.dom) (hu_adm : D.InAdmissibleDisp 0 u)
    (hu_weak : ∀ v : D.TestSpace,
      weightedWeakForm D C_s C_r ws wr 0 f u (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0) :
    let α := c₀ * min C_s.lowerBound C_r.lowerBound * cK
    let M := K * (C_s.upperBound + C_r.upperBound) *
      ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ ^ 2
    D.tractionFunctional f u =
      weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd u u ∧
      0 ≤ D.tractionFunctional f u ∧
      (∀ v : D.TestSpace,
        ‖D.tractionFunctional f (v : TauCeti.PDE.SobolevH1Vec D.dom)‖ ^ 2 ≤
          M * ‖v‖ ^ 2 * D.tractionFunctional f u ∧
        D.tractionFunctional f u ≤ α⁻¹ * ‖D.tractionFunctional f‖ ^ 2) := by
  let B := weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
  have hu_mem : u ∈ D.testSubmodule := by
    have h := (ElasticDomain.inAdmissibleDisp_iff D 0 u).mp hu_adm
    rwa [sub_zero] at h
  let m0 := min C_s.lowerBound C_r.lowerBound
  have hm0 : 0 < m0 := lt_min C_s.lower_pos C_r.lower_pos
  let α := c₀ * m0 * cK
  have hα : 0 < α := by positivity
  let M := K * (C_s.upperBound + C_r.upperBound) *
    ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ ^ 2
  have hcoerc : ∀ v : D.TestSpace,
      α * ‖v‖ ^ 2 ≤ B (v : TauCeti.PDE.SobolevH1Vec D.dom)
        (v : TauCeti.PDE.SobolevH1Vec D.dom) := fun v ↦ by
    have hge := weightedHookePairing_twoPhase_self_ge D C_s C_r hws_meas hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn hsum_ge
      (isSymmStrain_sobolevSymmStrainL (v : TauCeti.PDE.SobolevH1Vec D.dom))
    have hk := hkorn v
    calc α * ‖v‖ ^ 2 = c₀ * m0 * (cK * ‖v‖ ^ 2) := by dsimp [α]; ring
      _ ≤ c₀ * m0 * ‖TauCeti.PDE.sobolevSymmStrainL
            (v : TauCeti.PDE.SobolevH1Vec D.dom)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ B (v : TauCeti.PDE.SobolevH1Vec D.dom) (v : TauCeti.PDE.SobolevH1Vec D.dom) := by
          dsimp only [B]; rw [weightedElasticBilin_apply]; exact hge
  have hu_eq : ∀ v : D.TestSpace,
      B u (v : TauCeti.PDE.SobolevH1Vec D.dom) -
        D.tractionFunctional f (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0 := fun v ↦ by
    have hweak := hu_weak v
    have h1 := weightedWeakForm_eq_bilin_sub D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      0 f u (v : TauCeti.PDE.SobolevH1Vec D.dom)
    have hpr : weightedPrestressRhs D C_r hwr_meas hK hwr_bdd 0
        (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0 := by
      rw [weightedPrestressRhs_apply]
      exact weightedHookePairing_zero_left D C_r.tensor wr _
    linarith only [hweak, h1, hpr]
  exact compliance_bounds_of_abstract_bilin D.testSubmodule B
    (weightedElasticBilin_symm D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd)
    (weightedElasticBilin_self_nonneg D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd hws_nn hwr_nn)
    hα hcoerc
    (norm_weightedElasticBilin_apply_le D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd)
    (D.tractionFunctional f) u hu_mem hu_eq

/-- Uniform compliance bounds in terms of a fixed Korn constant `cK`. -/
theorem weightedCompliance_bounds_of_zero_of_korn {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    {cK : ℝ} (hcK : 0 < cK)
    (hkorn : ∀ v : D.TestSpace,
      cK * ‖v‖ ^ 2 ≤ ‖TauCeti.PDE.sobolevSymmStrainL (v : TauCeti.PDE.SobolevH1Vec D.dom)‖ ^ 2)
    (f : D.TractionSpace) :
    let α := c₀ * min C_s.lowerBound C_r.lowerBound * cK
    let M := K * (C_s.upperBound + C_r.upperBound) *
      ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ ^ 2
    let u := weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn hc₀ hsum_ge 0 f 0
    let c := weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn hc₀ hsum_ge 0 f 0
    c = weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd u u ∧
      0 ≤ c ∧
      (∀ v : D.TestSpace,
        ‖D.tractionFunctional f (v : TauCeti.PDE.SobolevH1Vec D.dom)‖ ^ 2 ≤ M * ‖v‖ ^ 2 * c ∧
        c ≤ α⁻¹ * ‖D.tractionFunctional f‖ ^ 2) :=
  have hs := weightedEquilibrium_spec D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge 0 f 0
  compliance_bounds_of_zero_sol_of_korn D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge hcK hkorn f _ hs.1 hs.2

/-- When `u₀ = 0` and `ε* = 0`, `𝒞 = a(u, u) ≥ 0` and admits uniform positive lower/upper
bounds whenever `f|_{U₀} ≠ 0`. -/
theorem weightedCompliance_bounds_of_zero {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (f : D.TractionSpace) :
    let u := weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn hc₀ hsum_ge 0 f 0
    let c := weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn hc₀ hsum_ge 0 f 0
    c = weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd u u ∧
      0 ≤ c ∧
      (∀ v : D.TestSpace, (∃ cK > 0,
        let α := c₀ * min C_s.lowerBound C_r.lowerBound * cK
        let M := K * (C_s.upperBound + C_r.upperBound) *
          ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ ^ 2
        ‖D.tractionFunctional f (v : TauCeti.PDE.SobolevH1Vec D.dom)‖ ^ 2 ≤ M * ‖v‖ ^ 2 * c ∧
        c ≤ α⁻¹ * ‖D.tractionFunctional f‖ ^ 2)) :=
  have ⟨cK, hcK, hkorn⟩ := D.exists_korn_clamped
  have hb := weightedCompliance_bounds_of_zero_of_korn D C_s C_r hws_meas hK hws_bdd hwr_meas
    hwr_bdd hws_nn hwr_nn hc₀ hsum_ge hcK hkorn f
  ⟨hb.1, hb.2.1, fun v ↦ ⟨cK, hcK, hb.2.2 v⟩⟩

end WeightedElasticity

/-! ### 2. Regularized SIMP & Unregularized Binary Equilibria (`Sections 3.2--3.3`) -/

section SimpAndBinary

variable {d : ℕ} (D : ElasticDomain d)

/-- SIMP structural weight `1 - (F * φ)(x) ^ p`. -/
def simpStructWeight (F : FilterKernel d) (p : ℝ) (φ : DensityField D)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 - (filterConv D F φ x) ^ p

theorem simpStructWeight_def (F : FilterKernel d) (p : ℝ) (φ : DensityField D)
    (x : EuclideanSpace ℝ (Fin d)) :
    simpStructWeight D F p φ x = 1 - (filterConv D F φ x) ^ p := by rfl

/-- SIMP responsive weight `(F * φ)(x) ^ p`. -/
def simpRespWeight (F : FilterKernel d) (p : ℝ) (φ : DensityField D)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (filterConv D F φ x) ^ p

theorem simpRespWeight_def (F : FilterKernel d) (p : ℝ) (φ : DensityField D)
    (x : EuclideanSpace ℝ (Fin d)) :
    simpRespWeight D F p φ x = (filterConv D F φ x) ^ p := by rfl

theorem continuous_simpRespWeight (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (φ : DensityField D) : Continuous (simpRespWeight D F p φ) :=
  (continuous_filterConv D F φ).rpow_const fun _ ↦ Or.inr hp

theorem continuous_simpStructWeight (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (φ : DensityField D) : Continuous (simpStructWeight D F p φ) :=
  continuous_const.sub (continuous_simpRespWeight D F hp φ)

theorem simpWeight_bounds (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1) :
    (∀ x, |simpStructWeight D F p φ x| ≤ 1) ∧
      (∀ x, |simpRespWeight D F p φ x| ≤ 1) ∧
      (∀ x, 0 ≤ simpStructWeight D F p φ x) ∧
      (∀ x, 0 ≤ simpRespWeight D F p φ x) ∧
      (∀ x, simpStructWeight D F p φ x + simpRespWeight D F p φ x = 1) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h := one_sub_filterConv_rpow_mem_Icc D F hp hφ x
    dsimp only [simpStructWeight]
    exact abs_le.mpr ⟨by linarith only [h.1], h.2⟩
  · have h := filterConv_rpow_mem_Icc D F hp hφ x
    dsimp only [simpRespWeight]
    exact abs_le.mpr ⟨by linarith only [h.1], h.2⟩
  · exact (one_sub_filterConv_rpow_mem_Icc D F hp hφ x).1
  · exact (filterConv_rpow_mem_Icc D F hp hφ x).1
  · simp [simpStructWeight, simpRespWeight]

/-- Regularized SIMP elastic energy `ℰ_f(φ, u, S)` (`responsive.tex:207-208`). -/
def regEnergy (F : FilterKernel d) (p : ℝ) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (φ : DensityField D)
    (u : TauCeti.PDE.SobolevH1Vec D.dom) : ℝ :=
  weightedElasticEnergy D C_s C_r (simpStructWeight D F p φ) (simpRespWeight D F p φ) epsStar f u

theorem regEnergy_def (F : FilterKernel d) (p : ℝ) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (φ : DensityField D)
    (u : TauCeti.PDE.SobolevH1Vec D.dom) :
    regEnergy D F p C_s C_r epsStar f φ u =
      weightedElasticEnergy D C_s C_r (simpStructWeight D F p φ) (simpRespWeight D F p φ)
        epsStar f u := by rfl

/-- Regularized SIMP weak form `Q_f(φ, u, v, S)` (`eq:weak_eq`, `responsive.tex:238-239`). -/
def regWeakForm (F : FilterKernel d) (p : ℝ) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (φ : DensityField D)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) : ℝ :=
  weightedWeakForm D C_s C_r (simpStructWeight D F p φ) (simpRespWeight D F p φ) epsStar f u v

theorem regWeakForm_def (F : FilterKernel d) (p : ℝ) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (φ : DensityField D)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) :
    regWeakForm D F p C_s C_r epsStar f φ u v =
      weightedWeakForm D C_s C_r (simpStructWeight D F p φ) (simpRespWeight D F p φ)
        epsStar f u v := by rfl

/-- Unique equilibrium displacement for the filtered SIMP model (`eq:u_min_f`). -/
def regEquilibrium (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1) :
    TauCeti.PDE.SobolevH1Vec D.dom :=
  have hb := simpWeight_bounds D F hp hφ
  weightedEquilibrium D C_s C_r
    (continuous_simpStructWeight D F hp φ).aestronglyMeasurable zero_le_one
    (Eventually.of_forall hb.1)
    (continuous_simpRespWeight D F hp φ).aestronglyMeasurable (Eventually.of_forall hb.2.1)
    (Eventually.of_forall hb.2.2.1) (Eventually.of_forall hb.2.2.2.1)
    zero_lt_one (Eventually.of_forall fun x ↦ (hb.2.2.2.2 x).ge) epsStar f u₀

/-- `regEquilibrium` is characterized as `weightedEquilibrium` with `simpStructWeight` and
`simpRespWeight`. -/
theorem regEquilibrium_def (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1) :
    regEquilibrium D F hp C_s C_r epsStar f u₀ hφ =
      have hb := simpWeight_bounds D F hp hφ
      weightedEquilibrium D C_s C_r
        (continuous_simpStructWeight D F hp φ).aestronglyMeasurable zero_le_one
        (Eventually.of_forall hb.1)
        (continuous_simpRespWeight D F hp φ).aestronglyMeasurable (Eventually.of_forall hb.2.1)
        (Eventually.of_forall hb.2.2.1) (Eventually.of_forall hb.2.2.2.1)
        zero_lt_one (Eventually.of_forall fun x ↦ (hb.2.2.2.2 x).ge) epsStar f u₀ := by rfl

/-- Filtered SIMP compliance `𝒞(φ, S) = ∫_{∂_f Ω} f · u ds` (`eq:defCompliance_phi`). -/
def regCompliance (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1) : ℝ :=
  D.tractionFunctional f (regEquilibrium D F hp C_s C_r epsStar f u₀ hφ)

theorem regCompliance_def (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1) :
    regCompliance D F hp C_s C_r epsStar f u₀ hφ =
      D.tractionFunctional f (regEquilibrium D F hp C_s C_r epsStar f u₀ hφ) := by rfl

theorem regEquilibrium_spec (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1) :
    let u := regEquilibrium D F hp C_s C_r epsStar f u₀ hφ
    D.InAdmissibleDisp u₀ u ∧
      ∀ v : D.TestSpace,
        regWeakForm D F p C_s C_r epsStar f φ u (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0 :=
  have hb := simpWeight_bounds D F hp hφ
  weightedEquilibrium_spec D C_s C_r
    (continuous_simpStructWeight D F hp φ).aestronglyMeasurable zero_le_one
    (Eventually.of_forall hb.1)
    (continuous_simpRespWeight D F hp φ).aestronglyMeasurable (Eventually.of_forall hb.2.1)
    (Eventually.of_forall hb.2.2.1) (Eventually.of_forall hb.2.2.2.1)
    zero_lt_one (Eventually.of_forall fun x ↦ (hb.2.2.2.2 x).ge) epsStar f u₀

theorem regEquilibrium_unique (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    {u' : TauCeti.PDE.SobolevH1Vec D.dom} (hu'_adm : D.InAdmissibleDisp u₀ u')
    (hu'_weak : ∀ v : D.TestSpace,
      regWeakForm D F p C_s C_r epsStar f φ u' (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0) :
    u' = regEquilibrium D F hp C_s C_r epsStar f u₀ hφ :=
  have hb := simpWeight_bounds D F hp hφ
  weightedEquilibrium_unique D C_s C_r
    (continuous_simpStructWeight D F hp φ).aestronglyMeasurable zero_le_one
    (Eventually.of_forall hb.1)
    (continuous_simpRespWeight D F hp φ).aestronglyMeasurable (Eventually.of_forall hb.2.1)
    (Eventually.of_forall hb.2.2.1) (Eventually.of_forall hb.2.2.2.1)
    zero_lt_one (Eventually.of_forall fun x ↦ (hb.2.2.2.2 x).ge) epsStar f u₀ hu'_adm hu'_weak

theorem isMinOn_regEquilibrium (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1) :
    IsMinOn (regEnergy D F p C_s C_r epsStar f φ) {w | D.InAdmissibleDisp u₀ w}
      (regEquilibrium D F hp C_s C_r epsStar f u₀ hφ) :=
  have hb := simpWeight_bounds D F hp hφ
  isMinOn_weightedEquilibrium D C_s C_r
    (continuous_simpStructWeight D F hp φ).aestronglyMeasurable zero_le_one
    (Eventually.of_forall hb.1)
    (continuous_simpRespWeight D F hp φ).aestronglyMeasurable (Eventually.of_forall hb.2.1)
    (Eventually.of_forall hb.2.2.1) (Eventually.of_forall hb.2.2.2.1)
    zero_lt_one (Eventually.of_forall fun x ↦ (hb.2.2.2.2 x).ge) epsStar f u₀

/-- Uniform ellipticity on the clamped test space `U₀` (the repaired form of Remark
`ellipticity_remark`, `responsive.tex:254-259`, which was misstated over the affine space `U`).
-/
theorem regEllipticity_testSpace (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r : HookeModulus d) :
    ∃ m > 0, ∀ (φ : DensityField D)
      (_ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
      (u : D.TestSpace),
      m * ‖u‖ ^ 2 ≤
        (1 / 2 : ℝ) *
          (weightedHookePairing C_s.tensor (simpStructWeight D F p φ)
              (TauCeti.PDE.sobolevSymmStrainL (u : TauCeti.PDE.SobolevH1Vec D.dom))
              (TauCeti.PDE.sobolevSymmStrainL (u : TauCeti.PDE.SobolevH1Vec D.dom)) +
            weightedHookePairing C_r.tensor (simpRespWeight D F p φ)
              (TauCeti.PDE.sobolevSymmStrainL (u : TauCeti.PDE.SobolevH1Vec D.dom))
              (TauCeti.PDE.sobolevSymmStrainL (u : TauCeti.PDE.SobolevH1Vec D.dom))) := by
  obtain ⟨cK, hcK, hkorn⟩ := D.exists_korn_clamped
  let m0 := min C_s.lowerBound C_r.lowerBound
  have hm0 : 0 < m0 := lt_min C_s.lower_pos C_r.lower_pos
  refine ⟨(1 / 2 : ℝ) * m0 * cK, by positivity, fun φ hφ u ↦ ?_⟩
  have hb := simpWeight_bounds D F hp hφ
  have hge := weightedHookePairing_twoPhase_self_ge D C_s C_r
    (continuous_simpStructWeight D F hp φ).aestronglyMeasurable (Eventually.of_forall hb.1)
    (continuous_simpRespWeight D F hp φ).aestronglyMeasurable (Eventually.of_forall hb.2.1)
    (Eventually.of_forall hb.2.2.1) (Eventually.of_forall hb.2.2.2.1)
    (Eventually.of_forall fun x ↦ (hb.2.2.2.2 x).ge)
    (isSymmStrain_sobolevSymmStrainL (u : TauCeti.PDE.SobolevH1Vec D.dom))
  rw [one_mul] at hge
  have hk := hkorn u
  calc (1 / 2 : ℝ) * m0 * cK * ‖u‖ ^ 2
      = (1 / 2 : ℝ) * (m0 * (cK * ‖u‖ ^ 2)) := by ring
    _ ≤ (1 / 2 : ℝ) * (m0 * ‖TauCeti.PDE.sobolevSymmStrainL
          (u : TauCeti.PDE.SobolevH1Vec D.dom)‖ ^ 2) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left hge (by positivity)

/-- Unregularized binary elastic energy `ℰ(Φ, u, S)` (`eq:ElastEnergy`, `responsive.tex:164`). -/
def unregEnergy (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom)
    (f : D.TractionSpace) (Φ : DensityField D × DensityField D)
    (u : TauCeti.PDE.SobolevH1Vec D.dom) : ℝ :=
  weightedElasticEnergy D C_s C_r Φ.1 Φ.2 epsStar f u

theorem unregEnergy_def (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom)
    (f : D.TractionSpace) (Φ : DensityField D × DensityField D)
    (u : TauCeti.PDE.SobolevH1Vec D.dom) :
    unregEnergy D C_s C_r epsStar f Φ u =
      weightedElasticEnergy D C_s C_r Φ.1 Φ.2 epsStar f u := by rfl

/-- Unregularized binary weak form (`eq:responsiveEquilibrium`). -/
def unregWeakForm (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom)
    (f : D.TractionSpace) (Φ : DensityField D × DensityField D)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) : ℝ :=
  weightedWeakForm D C_s C_r Φ.1 Φ.2 epsStar f u v

theorem unregWeakForm_def (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom)
    (f : D.TractionSpace) (Φ : DensityField D × DensityField D)
    (u v : TauCeti.PDE.SobolevH1Vec D.dom) :
    unregWeakForm D C_s C_r epsStar f Φ u v =
      weightedWeakForm D C_s C_r Φ.1 Φ.2 epsStar f u v := by rfl

/-- Pointwise almost-everywhere weight bounds for a binary design pair `Φ = (χ_s, χ_r)`. -/
theorem binary_weight_hypotheses {Φ : DensityField D × DensityField D}
    (hΦ : ∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      (Φ.1 x = 0 ∨ Φ.1 x = 1) ∧ (Φ.2 x = 0 ∨ Φ.2 x = 1) ∧ Φ.1 x + Φ.2 x = 1) :
    (∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |Φ.1 x| ≤ 1) ∧
    (∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |Φ.2 x| ≤ 1) ∧
    (∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ Φ.1 x) ∧
    (∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ Φ.2 x) ∧
    (∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 1 ≤ Φ.1 x + Φ.2 x) :=
  ⟨hΦ.mono fun _ h ↦ by rcases h.1 with h0 | h0 <;> norm_num [h0],
   hΦ.mono fun _ h ↦ by rcases h.2.1 with h0 | h0 <;> norm_num [h0],
   hΦ.mono fun _ h ↦ by rcases h.1 with h0 | h0 <;> norm_num [h0],
   hΦ.mono fun _ h ↦ by rcases h.2.1 with h0 | h0 <;> norm_num [h0],
   hΦ.mono fun _ h ↦ h.2.2.ge⟩

/-- Unique equilibrium displacement for an unregularized binary design `Φ = (χ_s, χ_r)`. -/
def unregEquilibrium (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom)
    (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {Φ : DensityField D × DensityField D}
    (hΦ : ∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      (Φ.1 x = 0 ∨ Φ.1 x = 1) ∧ (Φ.2 x = 0 ∨ Φ.2 x = 1) ∧ Φ.1 x + Φ.2 x = 1) :
    TauCeti.PDE.SobolevH1Vec D.dom :=
  have hb := binary_weight_hypotheses D hΦ
  weightedEquilibrium D C_s C_r (Lp.aestronglyMeasurable Φ.1) zero_le_one hb.1
    (Lp.aestronglyMeasurable Φ.2) hb.2.1 hb.2.2.1 hb.2.2.2.1 zero_lt_one hb.2.2.2.2
    epsStar f u₀

/-- `unregEquilibrium` is `weightedEquilibrium` with binary weights `Φ.1` and `Φ.2`. -/
theorem unregEquilibrium_def (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom)
    (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {Φ : DensityField D × DensityField D}
    (hΦ : ∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      (Φ.1 x = 0 ∨ Φ.1 x = 1) ∧ (Φ.2 x = 0 ∨ Φ.2 x = 1) ∧ Φ.1 x + Φ.2 x = 1) :
    unregEquilibrium D C_s C_r epsStar f u₀ hΦ =
      have hb := binary_weight_hypotheses D hΦ
      weightedEquilibrium D C_s C_r (Lp.aestronglyMeasurable Φ.1) zero_le_one hb.1
        (Lp.aestronglyMeasurable Φ.2) hb.2.1 hb.2.2.1 hb.2.2.2.1 zero_lt_one hb.2.2.2.2
        epsStar f u₀ := by rfl

/-- Unregularized compliance `𝒞(Φ, S) = ∫_{∂_f Ω} f · u ds` (`eq:defCompliance`). -/
def unregCompliance (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom)
    (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {Φ : DensityField D × DensityField D}
    (hΦ : ∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      (Φ.1 x = 0 ∨ Φ.1 x = 1) ∧ (Φ.2 x = 0 ∨ Φ.2 x = 1) ∧ Φ.1 x + Φ.2 x = 1) : ℝ :=
  D.tractionFunctional f (unregEquilibrium D C_s C_r epsStar f u₀ hΦ)

theorem unregCompliance_def (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom)
    (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {Φ : DensityField D × DensityField D}
    (hΦ : ∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      (Φ.1 x = 0 ∨ Φ.1 x = 1) ∧ (Φ.2 x = 0 ∨ Φ.2 x = 1) ∧ Φ.1 x + Φ.2 x = 1) :
    unregCompliance D C_s C_r epsStar f u₀ hΦ =
      D.tractionFunctional f (unregEquilibrium D C_s C_r epsStar f u₀ hΦ) := by rfl

theorem unregEquilibrium_spec (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom)
    (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {Φ : DensityField D × DensityField D}
    (hΦ : ∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      (Φ.1 x = 0 ∨ Φ.1 x = 1) ∧ (Φ.2 x = 0 ∨ Φ.2 x = 1) ∧ Φ.1 x + Φ.2 x = 1) :
    let u := unregEquilibrium D C_s C_r epsStar f u₀ hΦ
    D.InAdmissibleDisp u₀ u ∧
      ∀ v : D.TestSpace,
        unregWeakForm D C_s C_r epsStar f Φ u (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0 :=
  have hb := binary_weight_hypotheses D hΦ
  weightedEquilibrium_spec D C_s C_r (Lp.aestronglyMeasurable Φ.1) zero_le_one hb.1
    (Lp.aestronglyMeasurable Φ.2) hb.2.1 hb.2.2.1 hb.2.2.2.1 zero_lt_one hb.2.2.2.2
    epsStar f u₀

theorem unregEquilibrium_unique (C_s C_r : HookeModulus d) (epsStar : L2TensorField D.dom)
    (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {Φ : DensityField D × DensityField D}
    (hΦ : ∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      (Φ.1 x = 0 ∨ Φ.1 x = 1) ∧ (Φ.2 x = 0 ∨ Φ.2 x = 1) ∧ Φ.1 x + Φ.2 x = 1)
    {u' : TauCeti.PDE.SobolevH1Vec D.dom} (hu'_adm : D.InAdmissibleDisp u₀ u')
    (hu'_weak : ∀ v : D.TestSpace,
      unregWeakForm D C_s C_r epsStar f Φ u' (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0) :
    u' = unregEquilibrium D C_s C_r epsStar f u₀ hΦ :=
  have hb := binary_weight_hypotheses D hΦ
  weightedEquilibrium_unique D C_s C_r (Lp.aestronglyMeasurable Φ.1) zero_le_one hb.1
    (Lp.aestronglyMeasurable Φ.2) hb.2.1 hb.2.2.1 hb.2.2.2.1 zero_lt_one hb.2.2.2.2
    epsStar f u₀ hu'_adm hu'_weak

end SimpAndBinary

end Papers.arxiv_2107_08895
