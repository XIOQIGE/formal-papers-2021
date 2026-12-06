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

public import Papers.arxiv_2107_08895.Equilibrium

import PaperLib.Analysis.Variational.DirectMethod
import PaperLib.Analysis.Variational.WeakStarCompactness
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Existence of Optimal Regularized Designs (Section 3.4)

Formalizes Section 3.4 of Akerson--Bourdin--Bhattacharya (`responsive.tex:262-481`) under
standard Lean axioms:

1. Convexity, norm continuity, and norm lower semicontinuity of `weightedElasticEnergy` and
   `regEnergy`, together with norm closedness, convexity, and weak sequential closedness of the
   affine displacement space `{w | D.InAdmissibleDisp u₀ w}`.
2. Uniform energy difference estimate `abs_weightedElasticEnergy_sub_le` and weak continuity of
   equilibrium displacements under uniform weight convergence
   (`tendsto_toWeakSpace_weightedEquilibrium_of_tendstoUniformlyOn` and `lem:00`:
   `tendsto_toWeakSpace_regEquilibrium_of_tendstoUniformlyOn`).
3. Weak continuity of compliance (`lem:01`: `weightedCompliance_sub_eq_weakForm`,
   `regCompliance_sub_eq_weakForm`, `tendsto_weightedCompliance_of_tendsto_toWeakSpace`,
   `tendsto_regCompliance_of_tendsto_toWeakSpace`).
4. Existence of a minimizing filtered SIMP design in `admissibleDesignSet D Vr` (`thm:ext`:
   `exists_isMinOn_regObjective_of_continuousOn` and `exists_isMinOn_regObjective`) without
   requiring an external `BddBelow` assumption.

## Main declarations

* `Papers.«arxiv-2107.08895».isClosed_inAdmissibleDisp`,
  `Papers.«arxiv-2107.08895».convex_inAdmissibleDisp`,
  `Papers.«arxiv-2107.08895».isWeakSeqClosed_inAdmissibleDisp`.
* `Papers.«arxiv-2107.08895».convexOn_weightedElasticEnergy`,
  `Papers.«arxiv-2107.08895».continuous_weightedElasticEnergy`,
  `Papers.«arxiv-2107.08895».lowerSemicontinuousOn_weightedElasticEnergy`.
* `Papers.«arxiv-2107.08895».abs_weightedElasticEnergy_sub_le`,
  `Papers.«arxiv-2107.08895».tendsto_toWeakSpace_weightedEquilibrium_of_tendstoUniformlyOn`,
  `Papers.«arxiv-2107.08895».tendsto_toWeakSpace_regEquilibrium_of_tendstoUniformlyOn`.
* `Papers.«arxiv-2107.08895».weightedCompliance_sub_eq_weakForm`,
  `Papers.«arxiv-2107.08895».regCompliance_sub_eq_weakForm`,
  `Papers.«arxiv-2107.08895».tendsto_weightedCompliance_of_tendsto_toWeakSpace`,
  `Papers.«arxiv-2107.08895».tendsto_regCompliance_of_tendsto_toWeakSpace`.
* `Papers.«arxiv-2107.08895».regObjective`,
  `Papers.«arxiv-2107.08895».exists_isMinOn_regObjective_of_continuousOn`,
  `Papers.«arxiv-2107.08895».exists_isMinOn_regObjective`.

## Source correspondence

* `responsive.tex`, Section 3.4 (`lem:00`, `lem:01`, `thm:ext`,
  `eq:O_inf`, lines 262--481).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08895

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### 1. Displacement Space Closure and Elastic Energy Convexity & Continuity -/

section EnergyConvexityAndContinuity

variable {d : ℕ} (D : ElasticDomain d) (C_s C_r : HookeModulus d)

/-- The affine admissible displacement space `{w | D.InAdmissibleDisp u₀ w}` is norm-closed in
`H¹(Ω; ℝ^d)`. -/
theorem isClosed_inAdmissibleDisp (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) :
    IsClosed {w | D.InAdmissibleDisp u₀ w} := by
  have heq : {w | D.InAdmissibleDisp u₀ w} =
      (fun w : TauCeti.PDE.SobolevH1Vec D.dom ↦ w - u₀) ⁻¹'
        (D.testSubmodule : Set (TauCeti.PDE.SobolevH1Vec D.dom)) := by
    ext w
    simp [ElasticDomain.inAdmissibleDisp_iff]
  rw [heq]
  exact (TauCeti.PDE.isClosed_mixedDirichletSubmodule D.hd D.hLip D.dirichletBdry).preimage
    (continuous_id.sub continuous_const)

/-- The affine admissible displacement space `{w | D.InAdmissibleDisp u₀ w}` is convex. -/
theorem convex_inAdmissibleDisp (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) :
    Convex ℝ {w | D.InAdmissibleDisp u₀ w} := by
  intro u hu v hv a b _ _ hab
  change D.InAdmissibleDisp u₀ u at hu
  change D.InAdmissibleDisp u₀ v at hv
  change D.InAdmissibleDisp u₀ (a • u + b • v)
  rw [ElasticDomain.inAdmissibleDisp_iff] at hu hv ⊢
  have heq : a • u + b • v - u₀ = a • (u - u₀) + b • (v - u₀) := by
    calc a • u + b • v - u₀ = a • u + b • v - (a + b) • u₀ := by rw [hab, one_smul]
      _ = a • (u - u₀) + b • (v - u₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [heq]
  exact D.testSubmodule.add_mem (D.testSubmodule.smul_mem a hu)
    (D.testSubmodule.smul_mem b hv)

/-- The affine admissible displacement space `{w | D.InAdmissibleDisp u₀ w}` is sequentially
weakly closed in `H¹(Ω; ℝ^d)`. -/
theorem isWeakSeqClosed_inAdmissibleDisp (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) :
    TauCeti.IsWeakSeqClosed {w | D.InAdmissibleDisp u₀ w} :=
  (isClosed_inAdmissibleDisp D u₀).isWeakSeqClosed_of_convex (convex_inAdmissibleDisp D u₀)

private lemma weightedWeakForm_smul_right {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (r : ℝ)
    (w z : TauCeti.PDE.SobolevH1Vec D.dom) :
    weightedWeakForm D C_s C_r ws wr epsStar f w (r • z) =
      r * weightedWeakForm D C_s C_r ws wr epsStar f w z := by
  rw [weightedWeakForm_eq_bilin_sub D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd,
    weightedWeakForm_eq_bilin_sub D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd]
  simp only [map_smul, smul_eq_mul]
  ring

private lemma real_convex_energy_step {eu ev ew qu qv bdu bdv W B a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hB : 0 ≤ B)
    (hexp_u : eu - ew = qu + (1 / 2 : ℝ) * bdu)
    (hexp_v : ev - ew = qv + (1 / 2 : ℝ) * bdv)
    (hwu : qu = b * W) (hwv : qv = -a * W)
    (hBu : bdu = b ^ 2 * B) (hBv : bdv = a ^ 2 * B) :
    ew ≤ a * eu + b * ev := by
  have h1 : eu - ew = b * W + (1 / 2 : ℝ) * (b ^ 2 * B) := by linarith only [hexp_u, hwu, hBu]
  have h2 : ev - ew = -a * W + (1 / 2 : ℝ) * (a ^ 2 * B) := by linarith only [hexp_v, hwv, hBv]
  have hcomb : a * eu + b * ev - ew = (1 / 2 : ℝ) * a * b * (a + b) * B := by
    calc a * eu + b * ev - ew = a * eu + b * ev - (a + b) * ew := by rw [hab, one_mul]
      _ = a * (eu - ew) + b * (ev - ew) := by ring
      _ = (1 / 2 : ℝ) * a * b * (a + b) * B := by rw [h1, h2]; ring
  have hrhs_nn : 0 ≤ (1 / 2 : ℝ) * a * b * (a + b) * B := by rw [hab, mul_one]; positivity
  linarith only [hcomb, hrhs_nn]

/-- Global convexity of the weighted elastic energy functional on `H¹(Ω; ℝ^d)`. -/
theorem convexOn_univ_weightedElasticEnergy {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) :
    ConvexOn ℝ univ (weightedElasticEnergy D C_s C_r ws wr epsStar f) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  let w : TauCeti.PDE.SobolevH1Vec D.dom := a • u + b • v
  let dVec : TauCeti.PDE.SobolevH1Vec D.dom := u - v
  have hu_eq : w + b • dVec = u := by
    dsimp only [w, dVec]
    calc a • u + b • v + b • (u - v)
        = (a • u + b • u) + (b • v - b • v) := by rw [smul_sub]; abel
      _ = (a + b) • u + 0 := by rw [← add_smul, sub_self]
      _ = u := by rw [hab, one_smul, add_zero]
  have hv_eq : w + (-a) • dVec = v := by
    dsimp only [w, dVec]
    calc a • u + b • v + (-a) • (u - v)
        = (a • u - a • u) + (a • v + b • v) := by rw [neg_smul, smul_sub]; abel
      _ = 0 + (a + b) • v := by rw [sub_self, ← add_smul]
      _ = v := by rw [zero_add, hab, one_smul]
  have hexp_u := weightedElasticEnergy_add D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    epsStar f w (b • dVec)
  have hexp_v := weightedElasticEnergy_add D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    epsStar f w ((-a) • dVec)
  rw [hu_eq] at hexp_u
  rw [hv_eq] at hexp_v
  have hwu : weightedWeakForm D C_s C_r ws wr epsStar f w (b • dVec) =
      b * weightedWeakForm D C_s C_r ws wr epsStar f w dVec :=
    weightedWeakForm_smul_right D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd epsStar f b w dVec
  have hwv : weightedWeakForm D C_s C_r ws wr epsStar f w ((-a) • dVec) =
      -a * weightedWeakForm D C_s C_r ws wr epsStar f w dVec :=
    weightedWeakForm_smul_right D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      epsStar f (-a) w dVec
  have hB_nn : 0 ≤ weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd dVec dVec :=
    weightedElasticBilin_self_nonneg D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn dVec
  have hBu : weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      (b • dVec) (b • dVec) =
      b ^ 2 * weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd dVec dVec := by
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  have hBv : weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      ((-a) • dVec) ((-a) • dVec) =
      a ^ 2 * weightedElasticBilin D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd dVec dVec := by
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  simpa only [smul_eq_mul] using
    real_convex_energy_step ha hb hab hB_nn hexp_u hexp_v hwu hwv hBu hBv

/-- Convexity of `weightedElasticEnergy` on the affine admissible displacement space
`{w | D.InAdmissibleDisp u₀ w}`. -/
theorem convexOn_weightedElasticEnergy {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) :
    ConvexOn ℝ {w | D.InAdmissibleDisp u₀ w}
      (weightedElasticEnergy D C_s C_r ws wr epsStar f) :=
  (convexOn_univ_weightedElasticEnergy D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn epsStar f).subset (subset_univ _) (convex_inAdmissibleDisp D u₀)

/-- Norm continuity of `weightedElasticEnergy` on `H¹(Ω; ℝ^d)`. -/
theorem continuous_weightedElasticEnergy {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) :
    Continuous (weightedElasticEnergy D C_s C_r ws wr epsStar f) := by
  let Bs := weightedHookeBilin C_s hws_meas hK hws_bdd
  let Br := weightedHookeBilin C_r hwr_meas hK hwr_bdd
  have heq : weightedElasticEnergy D C_s C_r ws wr epsStar f = fun u ↦
      (1 / 2 : ℝ) *
          (Bs (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL u) +
            Br (TauCeti.PDE.sobolevSymmStrainL u - epsStar)
              (TauCeti.PDE.sobolevSymmStrainL u - epsStar)) -
        D.tractionFunctional f u := by
    ext u
    rw [weightedElasticEnergy_def]
    simp only [Bs, Br, weightedHookeBilin_apply]
  rw [heq]
  have hstr : Continuous (TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom)) :=
    TauCeti.PDE.sobolevSymmStrainL.continuous
  have h1 : Continuous fun u : TauCeti.PDE.SobolevH1Vec D.dom ↦
      Bs (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL u) :=
    Bs.isBoundedBilinearMap.continuous.comp (hstr.prodMk hstr)
  have hstr_sub : Continuous fun u : TauCeti.PDE.SobolevH1Vec D.dom ↦
      TauCeti.PDE.sobolevSymmStrainL u - epsStar := hstr.sub continuous_const
  have h2 : Continuous fun u : TauCeti.PDE.SobolevH1Vec D.dom ↦
      Br (TauCeti.PDE.sobolevSymmStrainL u - epsStar)
        (TauCeti.PDE.sobolevSymmStrainL u - epsStar) :=
    Br.isBoundedBilinearMap.continuous.comp (hstr_sub.prodMk hstr_sub)
  exact (continuous_const.mul (h1.add h2)).sub (D.tractionFunctional f).continuous

/-- Norm lower semicontinuity of `weightedElasticEnergy` on `{w | D.InAdmissibleDisp u₀ w}`. -/
theorem lowerSemicontinuousOn_weightedElasticEnergy {ws wr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) :
    LowerSemicontinuousOn (weightedElasticEnergy D C_s C_r ws wr epsStar f)
      {w | D.InAdmissibleDisp u₀ w} :=
  (continuous_weightedElasticEnergy D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    epsStar f).lowerSemicontinuous.lowerSemicontinuousOn _

end EnergyConvexityAndContinuity

/-! ### 2. Weight-Perturbation Estimate and Weak Continuity of Equilibria (`lem:00`) -/

section EquilibriumContinuity

variable {d : ℕ} (D : ElasticDomain d) (C_s C_r : HookeModulus d)

private lemma weightedHookePairing_sub_weights (C : HookeModulus d)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw₁_meas : AEStronglyMeasurable w₁ (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K₁ : ℝ}
    (hw₁_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |w₁ x| ≤ K₁)
    (hw₂_meas : AEStronglyMeasurable w₂ (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K₂ : ℝ}
    (hw₂_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |w₂ x| ≤ K₂)
    (A B : L2TensorField D.dom) :
    weightedHookePairing C.tensor w₁ A B - weightedHookePairing C.tensor w₂ A B =
      weightedHookePairing C.tensor (fun x ↦ w₁ x - w₂ x) A B := by
  simp only [weightedHookePairing_def]
  rw [← integral_sub
    (integrable_weightedHookeIntegrand C.tensor hw₁_meas hw₁_bdd A B)
    (integrable_weightedHookeIntegrand C.tensor hw₂_meas hw₂_bdd A B)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  ring

/-- Uniform difference bound for `weightedElasticEnergy` under perturbations of the phase weights
`ws`, `wr` on `Ω`. -/
theorem abs_weightedElasticEnergy_sub_le
    {ws₁ wr₁ ws₂ wr₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws₁_meas : AEStronglyMeasurable ws₁
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {Ks₁ : ℝ}
    (hws₁_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws₁ x| ≤ Ks₁)
    (hwr₁_meas : AEStronglyMeasurable wr₁
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {Kr₁ : ℝ}
    (hwr₁_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr₁ x| ≤ Kr₁)
    (hws₂_meas : AEStronglyMeasurable ws₂
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {Ks₂ : ℝ}
    (hws₂_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws₂ x| ≤ Ks₂)
    (hwr₂_meas : AEStronglyMeasurable wr₂
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {Kr₂ : ℝ}
    (hwr₂_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr₂ x| ≤ Kr₂)
    {δs δr : ℝ} (hδs : 0 ≤ δs) (hδr : 0 ≤ δr)
    (hdiff_s : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws₁ x - ws₂ x| ≤ δs)
    (hdiff_r : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr₁ x - wr₂ x| ≤ δr)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u : TauCeti.PDE.SobolevH1Vec D.dom) :
    |weightedElasticEnergy D C_s C_r ws₁ wr₁ epsStar f u -
        weightedElasticEnergy D C_s C_r ws₂ wr₂ epsStar f u| ≤
      (1 / 2 : ℝ) *
        (δs * C_s.upperBound * ‖TauCeti.PDE.sobolevSymmStrainL u‖ ^ 2 +
          δr * C_r.upperBound * ‖TauCeti.PDE.sobolevSymmStrainL u - epsStar‖ ^ 2) := by
  have hs_sub := weightedHookePairing_sub_weights D C_s hws₁_meas hws₁_bdd hws₂_meas hws₂_bdd
    (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL u)
  have hr_sub := weightedHookePairing_sub_weights D C_r hwr₁_meas hwr₁_bdd hwr₂_meas hwr₂_bdd
    (TauCeti.PDE.sobolevSymmStrainL u - epsStar) (TauCeti.PDE.sobolevSymmStrainL u - epsStar)
  have hid : weightedElasticEnergy D C_s C_r ws₁ wr₁ epsStar f u -
      weightedElasticEnergy D C_s C_r ws₂ wr₂ epsStar f u =
      (1 / 2 : ℝ) *
        (weightedHookePairing C_s.tensor (fun x ↦ ws₁ x - ws₂ x)
            (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL u) +
          weightedHookePairing C_r.tensor (fun x ↦ wr₁ x - wr₂ x)
            (TauCeti.PDE.sobolevSymmStrainL u - epsStar)
            (TauCeti.PDE.sobolevSymmStrainL u - epsStar)) := by
    have h1 := weightedElasticEnergy_def D C_s C_r ws₁ wr₁ epsStar f u
    have h2 := weightedElasticEnergy_def D C_s C_r ws₂ wr₂ epsStar f u
    linarith only [h1, h2, hs_sub, hr_sub]
  have hs := abs_weightedHookePairing_le C_s (hws₁_meas.sub hws₂_meas) hδs hdiff_s
    (TauCeti.PDE.sobolevSymmStrainL u) (TauCeti.PDE.sobolevSymmStrainL u)
  have hr := abs_weightedHookePairing_le C_r (hwr₁_meas.sub hwr₂_meas) hδr hdiff_r
    (TauCeti.PDE.sobolevSymmStrainL u - epsStar) (TauCeti.PDE.sobolevSymmStrainL u - epsStar)
  rw [mul_assoc (δs * C_s.upperBound), ← sq] at hs
  rw [mul_assoc (δr * C_r.upperBound), ← sq] at hr
  rw [hid, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hs hr)) (by positivity)

private lemma tendsto_toWeakSpace_of_energy_approx
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : Set H} (hS_closed : IsClosed S) (hS_wk : TauCeti.IsWeakSeqClosed S)
    {E : ℕ → H → ℝ} {EBar : H → ℝ}
    (hEBar_conv : ConvexOn ℝ S EBar) (hEBar_lsc : LowerSemicontinuousOn EBar S)
    {u : ℕ → H} {uBar : H}
    (hu_adm : ∀ k, u k ∈ S) (huBar_adm : uBar ∈ S)
    (hu_min : ∀ k, IsMinOn (E k) S (u k)) (huBar_min : IsMinOn EBar S uBar)
    (hu_uniq : ∀ uInf ∈ S, IsMinOn EBar S uInf → uInf = uBar)
    {R : ℝ} (hu_bdd : ∀ k, ‖u k‖ ≤ R)
    (hE_lim_u : Tendsto (fun k ↦ E k (u k) - EBar (u k)) atTop (𝓝 0))
    (hE_lim_uBar : Tendsto (fun k ↦ E k uBar - EBar uBar) atTop (𝓝 0)) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H uBar)) := by
  have hEn_lim : Tendsto (fun k ↦ EBar (u k)) atTop (𝓝 (EBar uBar)) := by
    rw [Metric.tendsto_atTop] at hE_lim_u hE_lim_uBar ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hE_lim_u (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hE_lim_uBar (ε / 3) (by positivity)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have h1 : E k uBar - EBar uBar ≤ ε / 3 := by
      have hm := hN₂ k (le_trans (le_max_right _ _) hk)
      rw [Real.dist_eq, sub_zero] at hm
      exact (le_abs_self _).trans hm.le
    have h2 : EBar (u k) - E k (u k) ≤ ε / 3 := by
      have hm := hN₁ k (le_trans (le_max_left _ _) hk)
      rw [Real.dist_eq, sub_zero, abs_sub_comm] at hm
      exact (le_abs_self _).trans hm.le
    have hmink : E k (u k) ≤ E k uBar := isMinOn_iff.mp (hu_min k) uBar huBar_adm
    have hleBar : EBar uBar ≤ EBar (u k) := isMinOn_iff.mp huBar_min (u k) (hu_adm k)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hleBar)]
    linarith only [hmink, h1, h2, hε]
  refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
  obtain ⟨uInf, -, σ, hσ, hweak⟩ := TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded
    (u := fun j ↦ u (ν j)) (fun j ↦ hu_bdd (ν j))
  have huInf_adm : uInf ∈ S :=
    (TauCeti.isWeakSeqClosed_iff.mp hS_wk) (fun j ↦ hu_adm (ν (σ j))) hweak
  have hEn_sub : Tendsto (fun j ↦ EBar (u (ν (σ j)))) atTop (𝓝 (EBar uBar)) :=
    hEn_lim.comp (hν.comp hσ.tendsto_atTop)
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun j ↦ EBar (u (ν (σ j)))) :=
    IsCoboundedUnder.of_frequently_le (a := EBar uBar + 1)
      ((hEn_sub.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ hj ↦
        (mem_Iio.mp hj).le).frequently
  have hlsc_le : EBar uInf ≤ liminf (fun j ↦ EBar (u (ν (σ j)))) atTop :=
    hEBar_conv.le_liminf_of_tendsto_toWeakSpace hS_closed hEBar_lsc huInf_adm
      (fun j ↦ hu_adm (ν (σ j))) hweak hcobdd
  have hle_uBar : EBar uInf ≤ EBar uBar := by
    rwa [hEn_sub.liminf_eq] at hlsc_le
  have hmin_uInf : IsMinOn EBar S uInf :=
    isMinOn_iff.mpr fun z hz ↦ hle_uBar.trans (isMinOn_iff.mp huBar_min z hz)
  have huInf_eq : uInf = uBar := hu_uniq uInf huInf_adm hmin_uInf
  rw [huInf_eq] at hweak
  exact ⟨σ, hweak⟩

/-- **Weak continuity of weighted elastic equilibria (`lem:00` generalized):** if uniformly
bounded, uniformly coercive weights `(ws_k, wr_k)` converge uniformly on `Ω` to `(wsBar, wrBar)`,
then the corresponding equilibria `u_k` converge weakly in `H¹(Ω; ℝ^d)` to `uBar`. -/
theorem tendsto_toWeakSpace_weightedEquilibrium_of_tendstoUniformlyOn
    {ws wr : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {wsBar wrBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : ∀ k, AEStronglyMeasurable (ws k)
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_meas : ∀ k, AEStronglyMeasurable (wr k)
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwsBar_meas : AEStronglyMeasurable wsBar
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwrBar_meas : AEStronglyMeasurable wrBar
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ k, ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws k x| ≤ K)
    (hwr_bdd : ∀ k, ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr k x| ≤ K)
    (hwsBar_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wsBar x| ≤ K)
    (hwrBar_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wrBar x| ≤ K)
    (hws_nn : ∀ k, ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws k x)
    (hwr_nn : ∀ k, ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr k x)
    (hwsBar_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wsBar x)
    (hwrBar_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wrBar x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ k, ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      c₀ ≤ ws k x + wr k x)
    (hsumBar_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      c₀ ≤ wsBar x + wrBar x)
    (hws_unif : TendstoUniformlyOn ws wsBar atTop (D.dom : Set (EuclideanSpace ℝ (Fin d))))
    (hwr_unif : TendstoUniformlyOn wr wrBar atTop (D.dom : Set (EuclideanSpace ℝ (Fin d))))
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) :
    Tendsto
      (fun k ↦ toWeakSpace ℝ (TauCeti.PDE.SobolevH1Vec D.dom)
        (weightedEquilibrium D C_s C_r (hws_meas k) hK (hws_bdd k) (hwr_meas k) (hwr_bdd k)
          (hws_nn k) (hwr_nn k) hc₀ (hsum_ge k) epsStar f u₀))
      atTop
      (𝓝 (toWeakSpace ℝ (TauCeti.PDE.SobolevH1Vec D.dom)
        (weightedEquilibrium D C_s C_r hwsBar_meas hK hwsBar_bdd hwrBar_meas hwrBar_bdd
          hwsBar_nn hwrBar_nn hc₀ hsumBar_ge epsStar f u₀))) := by
  obtain ⟨cK, hcK, hkorn⟩ := D.exists_korn_clamped
  let α : ℝ := c₀ * min C_s.lowerBound C_r.lowerBound * cK
  let R : ℝ := ‖u₀‖ + α⁻¹ * (‖D.tractionFunctional f‖ +
    K * C_r.upperBound * ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ * ‖epsStar‖ +
    K * (C_s.upperBound + C_r.upperBound) *
      ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ ^ 2 * ‖u₀‖)
  have hu_bdd : ∀ k,
      ‖weightedEquilibrium D C_s C_r (hws_meas k) hK (hws_bdd k) (hwr_meas k) (hwr_bdd k)
        (hws_nn k) (hwr_nn k) hc₀ (hsum_ge k) epsStar f u₀‖ ≤ R := fun k ↦
    norm_weightedEquilibrium_le_of_korn D C_s C_r (hws_meas k) hK (hws_bdd k)
      (hwr_meas k) (hwr_bdd k) (hws_nn k) (hwr_nn k) hc₀ (hsum_ge k) hcK hkorn epsStar f u₀
  let uBar := weightedEquilibrium D C_s C_r hwsBar_meas hK hwsBar_bdd hwrBar_meas hwrBar_bdd
    hwsBar_nn hwrBar_nn hc₀ hsumBar_ge epsStar f u₀
  let R_tot : ℝ := max R ‖uBar‖
  let M_eps : ℝ := ‖(TauCeti.PDE.sobolevSymmStrainL (Ω := D.dom))‖ * R_tot + ‖epsStar‖
  let C_en : ℝ := (1 / 2 : ℝ) * (C_s.upperBound + C_r.upperBound) * M_eps ^ 2 + 1
  have hMs : 0 ≤ C_s.upperBound := C_s.lower_pos.le.trans C_s.lower_le_upper
  have hMr : 0 ≤ C_r.upperBound := C_r.lower_pos.le.trans C_r.lower_le_upper
  have hC_en_pos : 0 < C_en := by positivity
  have hdiff_bound : ∀ (k : ℕ) (v : TauCeti.PDE.SobolevH1Vec D.dom) {δ : ℝ}, 0 ≤ δ →
      ‖v‖ ≤ R_tot →
      (∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws k x - wsBar x| ≤ δ) →
      (∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr k x - wrBar x| ≤ δ) →
      |weightedElasticEnergy D C_s C_r (ws k) (wr k) epsStar f v -
          weightedElasticEnergy D C_s C_r wsBar wrBar epsStar f v| ≤
        δ * C_en := fun k v {δ} hδ hv hds hdr ↦ by
    have h1 := abs_weightedElasticEnergy_sub_le D C_s C_r (hws_meas k) (hws_bdd k) (hwr_meas k)
      (hwr_bdd k) hwsBar_meas hwsBar_bdd hwrBar_meas hwrBar_bdd hδ hδ
      ((ae_restrict_mem D.dom.isOpen.measurableSet).mono hds)
      ((ae_restrict_mem D.dom.isOpen.measurableSet).mono hdr) epsStar f v
    have hs1 : ‖TauCeti.PDE.sobolevSymmStrainL v‖ ≤ M_eps :=
      ((TauCeti.PDE.sobolevSymmStrainL.le_opNorm v).trans
        (mul_le_mul_of_nonneg_left hv (norm_nonneg _))).trans
        (le_add_of_nonneg_right (norm_nonneg epsStar))
    have hs2 : ‖TauCeti.PDE.sobolevSymmStrainL v - epsStar‖ ≤ M_eps :=
      (norm_sub_le _ _).trans (add_le_add
        ((TauCeti.PDE.sobolevSymmStrainL.le_opNorm v).trans
          (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) le_rfl)
    calc |weightedElasticEnergy D C_s C_r (ws k) (wr k) epsStar f v -
          weightedElasticEnergy D C_s C_r wsBar wrBar epsStar f v|
        ≤ (1 / 2 : ℝ) *
            (δ * C_s.upperBound * ‖TauCeti.PDE.sobolevSymmStrainL v‖ ^ 2 +
              δ * C_r.upperBound * ‖TauCeti.PDE.sobolevSymmStrainL v - epsStar‖ ^ 2) := h1
      _ ≤ (1 / 2 : ℝ) *
            (δ * C_s.upperBound * M_eps ^ 2 + δ * C_r.upperBound * M_eps ^ 2) := by gcongr
      _ = δ * ((1 / 2 : ℝ) * (C_s.upperBound + C_r.upperBound) * M_eps ^ 2) := by ring
      _ ≤ δ * C_en := mul_le_mul_of_nonneg_left (by dsimp only [C_en]; linarith) hδ
  have hdiff_lim : ∀ (v : ℕ → TauCeti.PDE.SobolevH1Vec D.dom), (∀ k, ‖v k‖ ≤ R_tot) →
      Tendsto (fun k ↦ weightedElasticEnergy D C_s C_r (ws k) (wr k) epsStar f (v k) -
        weightedElasticEnergy D C_s C_r wsBar wrBar epsStar f (v k)) atTop (𝓝 0) := by
    intro v hv
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / (2 * C_en)
    have hδ : 0 < δ := by positivity
    rw [Metric.tendstoUniformlyOn_iff] at hws_unif hwr_unif
    obtain ⟨Ns, hNs⟩ := eventually_atTop.mp (hws_unif δ hδ)
    obtain ⟨Nr, hNr⟩ := eventually_atTop.mp (hwr_unif δ hδ)
    refine ⟨max Ns Nr, fun k hk ↦ ?_⟩
    have hds : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws k x - wsBar x| ≤ δ :=
      fun x hx ↦ by
        rw [abs_sub_comm, ← Real.dist_eq]
        exact (hNs k (le_trans (le_max_left _ _) hk) x hx).le
    have hdr : ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr k x - wrBar x| ≤ δ :=
      fun x hx ↦ by
        rw [abs_sub_comm, ← Real.dist_eq]
        exact (hNr k (le_trans (le_max_right _ _) hk) x hx).le
    have hb := hdiff_bound k (v k) hδ.le (hv k) hds hdr
    rw [Real.dist_eq, sub_zero]
    have hlt : δ * C_en < ε := by
      have : δ * C_en = ε / 2 := by dsimp only [δ]; field_simp [hC_en_pos.ne']
      linarith
    exact hb.trans_lt hlt
  refine tendsto_toWeakSpace_of_energy_approx (isClosed_inAdmissibleDisp D u₀)
    (isWeakSeqClosed_inAdmissibleDisp D u₀)
    (convexOn_weightedElasticEnergy D C_s C_r hwsBar_meas hK hwsBar_bdd hwrBar_meas hwrBar_bdd
      hwsBar_nn hwrBar_nn epsStar f u₀)
    (lowerSemicontinuousOn_weightedElasticEnergy D C_s C_r hwsBar_meas hK hwsBar_bdd
      hwrBar_meas hwrBar_bdd epsStar f u₀)
    (fun k ↦ (weightedEquilibrium_spec D C_s C_r (hws_meas k) hK (hws_bdd k) (hwr_meas k)
      (hwr_bdd k) (hws_nn k) (hwr_nn k) hc₀ (hsum_ge k) epsStar f u₀).1)
    (weightedEquilibrium_spec D C_s C_r hwsBar_meas hK hwsBar_bdd hwrBar_meas hwrBar_bdd
      hwsBar_nn hwrBar_nn hc₀ hsumBar_ge epsStar f u₀).1
    (fun k ↦ isMinOn_weightedEquilibrium D C_s C_r (hws_meas k) hK (hws_bdd k) (hwr_meas k)
      (hwr_bdd k) (hws_nn k) (hwr_nn k) hc₀ (hsum_ge k) epsStar f u₀)
    (isMinOn_weightedEquilibrium D C_s C_r hwsBar_meas hK hwsBar_bdd hwrBar_meas hwrBar_bdd
      hwsBar_nn hwrBar_nn hc₀ hsumBar_ge epsStar f u₀)
    (fun uInf huInf_adm hmin_uInf ↦ weightedEquilibrium_unique D C_s C_r hwsBar_meas hK
      hwsBar_bdd hwrBar_meas hwrBar_bdd hwsBar_nn hwrBar_nn hc₀ hsumBar_ge epsStar f u₀ huInf_adm
      ((isMinOn_weightedElasticEnergy_iff_weakForm D C_s C_r hwsBar_meas hK hwsBar_bdd
        hwrBar_meas hwrBar_bdd hwsBar_nn hwrBar_nn epsStar f huInf_adm).mp hmin_uInf))
    hu_bdd
    (hdiff_lim _ fun k ↦ (hu_bdd k).trans (le_max_left _ _))
    (hdiff_lim (fun _ ↦ uBar) fun _ ↦ le_max_right _ _)

/-- **Lemma `lem:00` (`responsive.tex:279-389`):** uniform convergence `(F * φ_k)^p → (F * φBar)^p`
on `Ω` implies weak convergence `u_k ⇀ uBar` in `H¹(Ω; ℝ^d)` of the regularized equilibria. -/
theorem tendsto_toWeakSpace_regEquilibrium_of_tendstoUniformlyOn
    (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {φ : ℕ → DensityField D} {φBar : DensityField D}
    (hφk : ∀ k, ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ k y ∈ Icc 0 1)
    (hφBar : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φBar y ∈ Icc 0 1)
    (hunif : TendstoUniformlyOn (fun k x ↦ (filterConv D F (φ k) x) ^ p)
      (fun x ↦ (filterConv D F φBar x) ^ p) atTop (D.dom : Set (EuclideanSpace ℝ (Fin d)))) :
    Tendsto
      (fun k ↦ toWeakSpace ℝ (TauCeti.PDE.SobolevH1Vec D.dom)
        (regEquilibrium D F hp C_s C_r epsStar f u₀ (hφk k)))
      atTop
      (𝓝 (toWeakSpace ℝ (TauCeti.PDE.SobolevH1Vec D.dom)
        (regEquilibrium D F hp C_s C_r epsStar f u₀ hφBar))) := by
  simp_rw [regEquilibrium_def]
  have hbk := fun k ↦ simpWeight_bounds D F hp (hφk k)
  have hbBar := simpWeight_bounds D F hp hφBar
  have hws_unif : TendstoUniformlyOn (fun k ↦ simpStructWeight D F p (φ k))
      (simpStructWeight D F p φBar) atTop (D.dom : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine ((Metric.tendstoUniformlyOn_iff.mp hunif) ε hε).mono fun k hk x hx ↦ ?_
    have hk' := hk x hx
    rw [simpStructWeight_def, simpStructWeight_def, Real.dist_eq]
    rw [Real.dist_eq] at hk'
    have hsub : 1 - (filterConv D F φBar x) ^ p - (1 - (filterConv D F (φ k) x) ^ p) =
        (filterConv D F (φ k) x) ^ p - (filterConv D F φBar x) ^ p := by ring
    rwa [hsub, abs_sub_comm]
  have hwr_unif : TendstoUniformlyOn (fun k ↦ simpRespWeight D F p (φ k))
      (simpRespWeight D F p φBar) atTop (D.dom : Set (EuclideanSpace ℝ (Fin d))) := by
    have h1 : (fun k ↦ simpRespWeight D F p (φ k)) =
        fun k x ↦ (filterConv D F (φ k) x) ^ p := by
      funext k x; exact simpRespWeight_def D F p (φ k) x
    have h2 : simpRespWeight D F p φBar = fun x ↦ (filterConv D F φBar x) ^ p := by
      funext x; exact simpRespWeight_def D F p φBar x
    rw [h1, h2]
    exact hunif
  exact tendsto_toWeakSpace_weightedEquilibrium_of_tendstoUniformlyOn D C_s C_r
    (fun k ↦ (continuous_simpStructWeight D F hp (φ k)).aestronglyMeasurable)
    (fun k ↦ (continuous_simpRespWeight D F hp (φ k)).aestronglyMeasurable)
    (continuous_simpStructWeight D F hp φBar).aestronglyMeasurable
    (continuous_simpRespWeight D F hp φBar).aestronglyMeasurable
    zero_le_one
    (fun k ↦ Eventually.of_forall (hbk k).1)
    (fun k ↦ Eventually.of_forall (hbk k).2.1)
    (Eventually.of_forall hbBar.1)
    (Eventually.of_forall hbBar.2.1)
    (fun k ↦ Eventually.of_forall (hbk k).2.2.1)
    (fun k ↦ Eventually.of_forall (hbk k).2.2.2.1)
    (Eventually.of_forall hbBar.2.2.1)
    (Eventually.of_forall hbBar.2.2.2.1)
    zero_lt_one
    (fun k ↦ Eventually.of_forall fun x ↦ ((hbk k).2.2.2.2 x).ge)
    (Eventually.of_forall fun x ↦ (hbBar.2.2.2.2 x).ge)
    hws_unif hwr_unif epsStar f u₀

/-- Subsequence formulation matching the statement phrasing of Lemma `lem:00`
(`responsive.tex:279-290`). -/
theorem exists_subseq_tendsto_toWeakSpace_regEquilibrium_of_tendstoUniformlyOn
    (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {φ : ℕ → DensityField D} {φBar : DensityField D}
    (hφk : ∀ k, ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ k y ∈ Icc 0 1)
    (hφBar : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φBar y ∈ Icc 0 1)
    (hunif : TendstoUniformlyOn (fun k x ↦ (filterConv D F (φ k) x) ^ p)
      (fun x ↦ (filterConv D F φBar x) ^ p) atTop (D.dom : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto
        (fun k ↦ toWeakSpace ℝ (TauCeti.PDE.SobolevH1Vec D.dom)
          (regEquilibrium D F hp C_s C_r epsStar f u₀ (hφk (σ k))))
        atTop
        (𝓝 (toWeakSpace ℝ (TauCeti.PDE.SobolevH1Vec D.dom)
          (regEquilibrium D F hp C_s C_r epsStar f u₀ hφBar))) :=
  ⟨id, strictMono_id,
    tendsto_toWeakSpace_regEquilibrium_of_tendstoUniformlyOn D F hp C_s C_r epsStar f u₀
      hφk hφBar hunif⟩

/-- Weak `L²(Ω)` convergence of `[0, 1]`-valued densities `φ_k ⇀ φBar` implies weak `H¹(Ω; ℝ^d)`
convergence of the corresponding regularized equilibria `u_k ⇀ uBar`. -/
theorem tendsto_toWeakSpace_regEquilibrium_of_tendsto_toWeakSpace
    (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r : HookeModulus d)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {φ : ℕ → DensityField D} {φBar : DensityField D}
    (hφk : ∀ k, ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ k y ∈ Icc 0 1)
    (hφBar : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φBar y ∈ Icc 0 1)
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (DensityField D) (φ k)) atTop
      (𝓝 (toWeakSpace ℝ (DensityField D) φBar))) :
    Tendsto
      (fun k ↦ toWeakSpace ℝ (TauCeti.PDE.SobolevH1Vec D.dom)
        (regEquilibrium D F hp C_s C_r epsStar f u₀ (hφk k)))
      atTop
      (𝓝 (toWeakSpace ℝ (TauCeti.PDE.SobolevH1Vec D.dom)
        (regEquilibrium D F hp C_s C_r epsStar f u₀ hφBar))) :=
  tendsto_toWeakSpace_regEquilibrium_of_tendstoUniformlyOn D F hp C_s C_r epsStar f u₀ hφk hφBar
    (tendstoUniformlyOn_filterConv_rpow_of_tendsto_toWeakSpace D F hp hφk hφBar hweak)

end EquilibriumContinuity

/-! ### 3. Weak Continuity of Compliance (`lem:01`) -/

section ComplianceContinuity

variable {d : ℕ} (D : ElasticDomain d) (C_s C_r : HookeModulus d)

private lemma weightedCompliance_sub_eq_of_weakForm
    {wsBar wrBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    {u₀ u uBar : TauCeti.PDE.SobolevH1Vec D.dom}
    (hu_adm : D.InAdmissibleDisp u₀ u) (huBar_adm : D.InAdmissibleDisp u₀ uBar)
    (huBar_weak : ∀ v : D.TestSpace,
      weightedWeakForm D C_s C_r wsBar wrBar epsStar f uBar
        (v : TauCeti.PDE.SobolevH1Vec D.dom) = 0) :
    D.tractionFunctional f uBar - D.tractionFunctional f u =
      weightedHookePairing C_s.tensor wsBar (TauCeti.PDE.sobolevSymmStrainL uBar)
          (TauCeti.PDE.sobolevSymmStrainL uBar - TauCeti.PDE.sobolevSymmStrainL u) +
        weightedHookePairing C_r.tensor wrBar (TauCeti.PDE.sobolevSymmStrainL uBar - epsStar)
          (TauCeti.PDE.sobolevSymmStrainL uBar - TauCeti.PDE.sobolevSymmStrainL u) := by
  let v : D.TestSpace := ⟨uBar - u, D.sub_mem_testSubmodule huBar_adm hu_adm⟩
  have hweak := huBar_weak v
  have hww := weightedWeakForm_def D C_s C_r wsBar wrBar epsStar f uBar
    (v : TauCeti.PDE.SobolevH1Vec D.dom)
  have hstr : TauCeti.PDE.sobolevSymmStrainL (v : TauCeti.PDE.SobolevH1Vec D.dom) =
      TauCeti.PDE.sobolevSymmStrainL uBar - TauCeti.PDE.sobolevSymmStrainL u :=
    map_sub TauCeti.PDE.sobolevSymmStrainL uBar u
  have htrac : D.tractionFunctional f (v : TauCeti.PDE.SobolevH1Vec D.dom) =
      D.tractionFunctional f uBar - D.tractionFunctional f u :=
    map_sub (D.tractionFunctional f) uBar u
  rw [hstr, htrac] at hww
  linarith only [hweak, hww]

/-- Exact algebraic compliance difference identity derived from
`Q(wsBar, wrBar; uBar, uBar - u) = 0` (`lem:01`, `responsive.tex:405-414`). -/
theorem weightedCompliance_sub_eq_weakForm
    {ws wr wsBar wrBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : AEStronglyMeasurable ws (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws x| ≤ K)
    (hwr_meas : AEStronglyMeasurable wr (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr x| ≤ K)
    (hws_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws x)
    (hwr_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), c₀ ≤ ws x + wr x)
    (hwsBar_meas : AEStronglyMeasurable wsBar
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {KBar : ℝ} (hKBar : 0 ≤ KBar)
    (hwsBar_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wsBar x| ≤ KBar)
    (hwrBar_meas : AEStronglyMeasurable wrBar
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwrBar_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wrBar x| ≤ KBar)
    (hwsBar_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wsBar x)
    (hwrBar_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wrBar x)
    {c₀Bar : ℝ} (hc₀Bar : 0 < c₀Bar)
    (hsumBar_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      c₀Bar ≤ wsBar x + wrBar x)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom) :
    let uBar := weightedEquilibrium D C_s C_r hwsBar_meas hKBar hwsBar_bdd hwrBar_meas hwrBar_bdd
      hwsBar_nn hwrBar_nn hc₀Bar hsumBar_ge epsStar f u₀
    let u := weightedEquilibrium D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
      hws_nn hwr_nn hc₀ hsum_ge epsStar f u₀
    weightedCompliance D C_s C_r hwsBar_meas hKBar hwsBar_bdd hwrBar_meas hwrBar_bdd
        hwsBar_nn hwrBar_nn hc₀Bar hsumBar_ge epsStar f u₀ -
      weightedCompliance D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
        hws_nn hwr_nn hc₀ hsum_ge epsStar f u₀ =
      weightedHookePairing C_s.tensor wsBar (TauCeti.PDE.sobolevSymmStrainL uBar)
          (TauCeti.PDE.sobolevSymmStrainL uBar - TauCeti.PDE.sobolevSymmStrainL u) +
        weightedHookePairing C_r.tensor wrBar (TauCeti.PDE.sobolevSymmStrainL uBar - epsStar)
          (TauCeti.PDE.sobolevSymmStrainL uBar - TauCeti.PDE.sobolevSymmStrainL u) := by
  dsimp only
  have hu_spec := weightedEquilibrium_spec D C_s C_r hws_meas hK hws_bdd hwr_meas hwr_bdd
    hws_nn hwr_nn hc₀ hsum_ge epsStar f u₀
  have huBar_spec := weightedEquilibrium_spec D C_s C_r hwsBar_meas hKBar hwsBar_bdd
    hwrBar_meas hwrBar_bdd hwsBar_nn hwrBar_nn hc₀Bar hsumBar_ge epsStar f u₀
  rw [weightedCompliance_def, weightedCompliance_def]
  exact weightedCompliance_sub_eq_of_weakForm D C_s C_r epsStar f hu_spec.1 huBar_spec.1
    huBar_spec.2

/-- Exact algebraic compliance difference identity for SIMP regularized designs (`lem:01`,
`responsive.tex:411-413`). -/
theorem regCompliance_sub_eq_weakForm
    (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {φ φBar : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (hφBar : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φBar y ∈ Icc 0 1) :
    let uBar := regEquilibrium D F hp C_s C_r epsStar f u₀ hφBar
    let u := regEquilibrium D F hp C_s C_r epsStar f u₀ hφ
    regCompliance D F hp C_s C_r epsStar f u₀ hφBar -
      regCompliance D F hp C_s C_r epsStar f u₀ hφ =
      weightedHookePairing C_s.tensor (simpStructWeight D F p φBar)
          (TauCeti.PDE.sobolevSymmStrainL uBar)
          (TauCeti.PDE.sobolevSymmStrainL uBar - TauCeti.PDE.sobolevSymmStrainL u) +
        weightedHookePairing C_r.tensor (simpRespWeight D F p φBar)
          (TauCeti.PDE.sobolevSymmStrainL uBar - epsStar)
          (TauCeti.PDE.sobolevSymmStrainL uBar - TauCeti.PDE.sobolevSymmStrainL u) := by
  dsimp only
  have hu_spec := regEquilibrium_spec D F hp C_s C_r epsStar f u₀ hφ
  have huBar_spec := regEquilibrium_spec D F hp C_s C_r epsStar f u₀ hφBar
  rw [regCompliance_def, regCompliance_def]
  exact weightedCompliance_sub_eq_of_weakForm D C_s C_r epsStar f hu_spec.1 huBar_spec.1
    fun v ↦ by rw [← regWeakForm_def]; exact huBar_spec.2 v

/-- Weak convergence `u_k ⇀ uBar` in `H¹(Ω; ℝ^d)` implies weak convergence of symmetric strains
`ε(u_k) ⇀ ε(uBar)` in `L²(Ω; ℝ^{d×d})`. -/
theorem tendsto_toWeakSpace_sobolevSymmStrainL
    {u : ℕ → TauCeti.PDE.SobolevH1Vec D.dom} {uBar : TauCeti.PDE.SobolevH1Vec D.dom}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.PDE.SobolevH1Vec D.dom) (u k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.PDE.SobolevH1Vec D.dom) uBar))) :
    Tendsto (fun k ↦ toWeakSpace ℝ (L2TensorField D.dom) (TauCeti.PDE.sobolevSymmStrainL (u k)))
      atTop (𝓝 (toWeakSpace ℝ (L2TensorField D.dom) (TauCeti.PDE.sobolevSymmStrainL uBar))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro ℓ
  exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak
    (ℓ.comp TauCeti.PDE.sobolevSymmStrainL)

private lemma tendsto_of_dual_sub_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ℓs ℓr : StrongDual ℝ H) {A : ℕ → H} {ABar : H} {c : ℕ → ℝ} {cBar : ℝ}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ H (A k)) atTop (𝓝 (toWeakSpace ℝ H ABar)))
    (hsub : ∀ k, cBar - c k = ℓs (ABar - A k) + ℓr (ABar - A k)) :
    Tendsto c atTop (𝓝 cBar) := by
  have hs_lim : Tendsto (fun k ↦ ℓs (A k)) atTop (𝓝 (ℓs ABar)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak ℓs
  have hr_lim : Tendsto (fun k ↦ ℓr (A k)) atTop (𝓝 (ℓr ABar)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak ℓr
  have h1 : Tendsto (fun k ↦ ℓs ABar - ℓs (A k)) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := ℓs ABar)).sub hs_lim
  have h2 : Tendsto (fun k ↦ ℓr ABar - ℓr (A k)) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := ℓr ABar)).sub hr_lim
  have hdiff_lim : Tendsto (fun k ↦ cBar - c k) atTop (𝓝 0) := by
    have heq : (fun k ↦ cBar - c k) = fun k ↦ (ℓs ABar - ℓs (A k)) + (ℓr ABar - ℓr (A k)) := by
      ext k
      rw [hsub k, ℓs.map_sub, ℓr.map_sub]
    rw [heq]
    simpa only [add_zero] using h1.add h2
  simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := cBar)).sub hdiff_lim

private lemma tendsto_of_sub_eq_hooke
    {wsBar wrBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hwsBar_meas : AEStronglyMeasurable wsBar
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {KBar : ℝ} (hKBar : 0 ≤ KBar)
    (hwsBar_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      |wsBar x| ≤ KBar)
    (hwrBar_meas : AEStronglyMeasurable wrBar
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwrBar_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      |wrBar x| ≤ KBar)
    (epsStar : L2TensorField D.dom)
    {u : ℕ → TauCeti.PDE.SobolevH1Vec D.dom} {uBar : TauCeti.PDE.SobolevH1Vec D.dom}
    {c : ℕ → ℝ} {cBar : ℝ}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.PDE.SobolevH1Vec D.dom) (u k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.PDE.SobolevH1Vec D.dom) uBar)))
    (hsub : ∀ k, cBar - c k =
      weightedHookePairing C_s.tensor wsBar (TauCeti.PDE.sobolevSymmStrainL uBar)
          (TauCeti.PDE.sobolevSymmStrainL uBar - TauCeti.PDE.sobolevSymmStrainL (u k)) +
        weightedHookePairing C_r.tensor wrBar (TauCeti.PDE.sobolevSymmStrainL uBar - epsStar)
          (TauCeti.PDE.sobolevSymmStrainL uBar - TauCeti.PDE.sobolevSymmStrainL (u k))) :
    Tendsto c atTop (𝓝 cBar) :=
  tendsto_of_dual_sub_eq
    (weightedHookeBilin C_s hwsBar_meas hKBar hwsBar_bdd (TauCeti.PDE.sobolevSymmStrainL uBar))
    (weightedHookeBilin C_r hwrBar_meas hKBar hwrBar_bdd
      (TauCeti.PDE.sobolevSymmStrainL uBar - epsStar))
    (tendsto_toWeakSpace_sobolevSymmStrainL D hweak)
    fun k ↦ (hsub k).trans <| congrArg₂ (· + ·)
      (weightedHookeBilin_apply C_s hwsBar_meas hKBar hwsBar_bdd
        (TauCeti.PDE.sobolevSymmStrainL uBar)
        (TauCeti.PDE.sobolevSymmStrainL uBar - TauCeti.PDE.sobolevSymmStrainL (u k))).symm
      (weightedHookeBilin_apply C_r hwrBar_meas hKBar hwrBar_bdd
        (TauCeti.PDE.sobolevSymmStrainL uBar - epsStar)
        (TauCeti.PDE.sobolevSymmStrainL uBar - TauCeti.PDE.sobolevSymmStrainL (u k))).symm

/-- Weak convergence of weighted equilibria `u_k ⇀ uBar` implies compliance convergence
`𝒞(ws_k, wr_k) → 𝒞(wsBar, wrBar)` (`lem:01`). -/
theorem tendsto_weightedCompliance_of_tendsto_toWeakSpace
    {ws wr : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {wsBar wrBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hws_meas : ∀ k, AEStronglyMeasurable (ws k)
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hws_bdd : ∀ k, ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |ws k x| ≤ K)
    (hwr_meas : ∀ k, AEStronglyMeasurable (wr k)
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwr_bdd : ∀ k, ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wr k x| ≤ K)
    (hws_nn : ∀ k, ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ws k x)
    (hwr_nn : ∀ k, ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wr k x)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsum_ge : ∀ k, ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      c₀ ≤ ws k x + wr k x)
    (hwsBar_meas : AEStronglyMeasurable wsBar
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    {KBar : ℝ} (hKBar : 0 ≤ KBar)
    (hwsBar_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wsBar x| ≤ KBar)
    (hwrBar_meas : AEStronglyMeasurable wrBar
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))
    (hwrBar_bdd : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), |wrBar x| ≤ KBar)
    (hwsBar_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wsBar x)
    (hwrBar_nn : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ wrBar x)
    {c₀Bar : ℝ} (hc₀Bar : 0 < c₀Bar)
    (hsumBar_ge : ∀ᵐ x ∂volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      c₀Bar ≤ wsBar x + wrBar x)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace)
    (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    (hweak : Tendsto
      (fun k ↦ toWeakSpace ℝ (TauCeti.PDE.SobolevH1Vec D.dom)
        (weightedEquilibrium D C_s C_r (hws_meas k) hK (hws_bdd k) (hwr_meas k) (hwr_bdd k)
          (hws_nn k) (hwr_nn k) hc₀ (hsum_ge k) epsStar f u₀))
      atTop
      (𝓝 (toWeakSpace ℝ (TauCeti.PDE.SobolevH1Vec D.dom)
        (weightedEquilibrium D C_s C_r hwsBar_meas hKBar hwsBar_bdd hwrBar_meas hwrBar_bdd
          hwsBar_nn hwrBar_nn hc₀Bar hsumBar_ge epsStar f u₀)))) :
    Tendsto
      (fun k ↦ weightedCompliance D C_s C_r (hws_meas k) hK (hws_bdd k) (hwr_meas k) (hwr_bdd k)
        (hws_nn k) (hwr_nn k) hc₀ (hsum_ge k) epsStar f u₀)
      atTop
      (𝓝 (weightedCompliance D C_s C_r hwsBar_meas hKBar hwsBar_bdd hwrBar_meas hwrBar_bdd
        hwsBar_nn hwrBar_nn hc₀Bar hsumBar_ge epsStar f u₀)) :=
  tendsto_of_sub_eq_hooke D C_s C_r hwsBar_meas hKBar hwsBar_bdd hwrBar_meas hwrBar_bdd
    epsStar hweak fun k ↦
      weightedCompliance_sub_eq_weakForm D C_s C_r (hws_meas k) hK (hws_bdd k) (hwr_meas k)
        (hwr_bdd k) (hws_nn k) (hwr_nn k) hc₀ (hsum_ge k) hwsBar_meas hKBar hwsBar_bdd
        hwrBar_meas hwrBar_bdd hwsBar_nn hwrBar_nn hc₀Bar hsumBar_ge epsStar f u₀

/-- **Lemma `lem:01` (`responsive.tex:391-419`):** weak convergence of SIMP equilibria
`u_k ⇀ uBar` in `H¹(Ω; ℝ^d)` implies convergence of the compliance `𝒞(φ_k, S) → 𝒞(φBar, S)`. -/
theorem tendsto_regCompliance_of_tendsto_toWeakSpace
    (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {φ : ℕ → DensityField D} {φBar : DensityField D}
    (hφk : ∀ k, ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ k y ∈ Icc 0 1)
    (hφBar : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φBar y ∈ Icc 0 1)
    (hweak : Tendsto
      (fun k ↦ toWeakSpace ℝ (TauCeti.PDE.SobolevH1Vec D.dom)
        (regEquilibrium D F hp C_s C_r epsStar f u₀ (hφk k)))
      atTop
      (𝓝 (toWeakSpace ℝ (TauCeti.PDE.SobolevH1Vec D.dom)
        (regEquilibrium D F hp C_s C_r epsStar f u₀ hφBar)))) :
    Tendsto (fun k ↦ regCompliance D F hp C_s C_r epsStar f u₀ (hφk k)) atTop
      (𝓝 (regCompliance D F hp C_s C_r epsStar f u₀ hφBar)) := by
  have hbBar := simpWeight_bounds D F hp hφBar
  exact tendsto_of_sub_eq_hooke D C_s C_r
    (continuous_simpStructWeight D F hp φBar).aestronglyMeasurable zero_le_one
    (Eventually.of_forall hbBar.1)
    (continuous_simpRespWeight D F hp φBar).aestronglyMeasurable (Eventually.of_forall hbBar.2.1)
    epsStar hweak fun k ↦
      regCompliance_sub_eq_weakForm D C_s C_r F hp epsStar f u₀ (hφk k) hφBar

/-- End-to-end weak continuity of regularized compliance: weak `L²(Ω)` convergence `φ_k ⇀ φBar`
of `[0, 1]`-valued densities implies `𝒞(φ_k, S) → 𝒞(φBar, S)`. -/
theorem tendsto_regCompliance_of_tendsto_toWeakSpace_design
    (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (epsStar : L2TensorField D.dom) (f : D.TractionSpace) (u₀ : TauCeti.PDE.SobolevH1Vec D.dom)
    {φ : ℕ → DensityField D} {φBar : DensityField D}
    (hφk : ∀ k, ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ k y ∈ Icc 0 1)
    (hφBar : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φBar y ∈ Icc 0 1)
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (DensityField D) (φ k)) atTop
      (𝓝 (toWeakSpace ℝ (DensityField D) φBar))) :
    Tendsto (fun k ↦ regCompliance D F hp C_s C_r epsStar f u₀ (hφk k)) atTop
      (𝓝 (regCompliance D F hp C_s C_r epsStar f u₀ hφBar)) :=
  tendsto_regCompliance_of_tendsto_toWeakSpace D C_s C_r F hp epsStar f u₀ hφk hφBar
    (tendsto_toWeakSpace_regEquilibrium_of_tendsto_toWeakSpace D F hp C_s C_r epsStar f u₀
      hφk hφBar hweak)

end ComplianceContinuity

/-! ### 4. Existence of Optimal Designs (`thm:ext`) -/

section ExistenceTheorem

variable {d : ℕ} (D : ElasticDomain d)

/-- Regularized two-stimulus compliance objective `𝒪(φ) = Obar(𝒞(φ, S₁), 𝒞(φ, S₂))` on
`[0, 1]`-valued densities (defaulting to `0` outside), matching `eq:optimization_problem_filter`
with stimulus-dependent responsive Hooke moduli `C_r₁` and `C_r₂`. -/
def regObjective (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r₁ C_r₂ : HookeModulus d)
    (epsStar₁ epsStar₂ : L2TensorField D.dom) (f₁ f₂ : D.TractionSpace)
    (u₀₁ u₀₂ : TauCeti.PDE.SobolevH1Vec D.dom) (Obar : ℝ × ℝ → ℝ)
    (φ : DensityField D) : ℝ :=
  @dite ℝ (∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (Classical.propDecidable _)
    (fun hφ ↦ Obar (regCompliance D F hp C_s C_r₁ epsStar₁ f₁ u₀₁ hφ,
      regCompliance D F hp C_s C_r₂ epsStar₂ f₂ u₀₂ hφ))
    (fun _ ↦ 0)

theorem regObjective_def (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r₁ C_r₂ : HookeModulus d)
    (epsStar₁ epsStar₂ : L2TensorField D.dom) (f₁ f₂ : D.TractionSpace)
    (u₀₁ u₀₂ : TauCeti.PDE.SobolevH1Vec D.dom) (Obar : ℝ × ℝ → ℝ)
    (φ : DensityField D) :
    regObjective D F hp C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f₁ f₂ u₀₁ u₀₂ Obar φ =
      @dite ℝ (∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
        (Classical.propDecidable _)
        (fun hφ ↦ Obar (regCompliance D F hp C_s C_r₁ epsStar₁ f₁ u₀₁ hφ,
          regCompliance D F hp C_s C_r₂ epsStar₂ f₂ u₀₂ hφ))
        (fun _ ↦ 0) := by rfl

theorem regObjective_eq (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p)
    (C_s C_r₁ C_r₂ : HookeModulus d)
    (epsStar₁ epsStar₂ : L2TensorField D.dom) (f₁ f₂ : D.TractionSpace)
    (u₀₁ u₀₂ : TauCeti.PDE.SobolevH1Vec D.dom) (Obar : ℝ × ℝ → ℝ) {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1) :
    regObjective D F hp C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f₁ f₂ u₀₁ u₀₂ Obar φ =
      Obar (regCompliance D F hp C_s C_r₁ epsStar₁ f₁ u₀₁ hφ,
        regCompliance D F hp C_s C_r₂ epsStar₂ f₂ u₀₂ hφ) := by
  rw [regObjective_def D F, dite_eq_left]

/-- Direct method of calculus of variations: any weakly sequentially continuous functional attains
its infimum on a nonempty bounded weakly sequentially closed subset of a Hilbert space. -/
theorem exists_isMinOn_of_weakSeqContinuous {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : Set H} (hS_ne : S.Nonempty) (hS_closed : TauCeti.IsWeakSeqClosed S)
    {R : ℝ} (hS_bdd : ∀ x ∈ S, ‖x‖ ≤ R) {g : H → ℝ}
    (hg_cont : ∀ (x : ℕ → H) (xBar : H), (∀ k, x k ∈ S) → xBar ∈ S →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar)) →
      Tendsto (fun k ↦ g (x k)) atTop (𝓝 (g xBar))) :
    BddBelow (g '' S) ∧ ∃ xBar ∈ S, IsMinOn g S xBar ∧ g xBar = sInf (g '' S) := by
  have hbdd : BddBelow (g '' S) := by
    by_contra hnb
    rw [bddBelow_def] at hnb
    push Not at hnb
    have hex : ∀ n : ℕ, ∃ x ∈ S, g x < -(n : ℝ) := fun n ↦ by
      obtain ⟨y, ⟨x, hxS, rfl⟩, hy⟩ := hnb (-(n : ℝ))
      exact ⟨x, hxS, hy⟩
    choose x hxS hxg using hex
    obtain ⟨xBar, -, σ, hσ, hweak⟩ :=
      TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded (u := x) fun n ↦ hS_bdd _ (hxS n)
    have hxBarS : xBar ∈ S :=
      (TauCeti.isWeakSeqClosed_iff.mp hS_closed) (fun k ↦ hxS (σ k)) hweak
    have hlim := hg_cont (fun k ↦ x (σ k)) xBar (fun k ↦ hxS (σ k)) hxBarS hweak
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds (sub_one_lt (g xBar))))
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge (1 - g xBar)
    let k := max N₁ N₂
    have hk1 : g xBar - 1 < g (x (σ k)) := mem_Ioi.mp (hN₁ k (le_max_left _ _))
    have hk2 : 1 - g xBar ≤ k := hN₂.trans (Nat.cast_le.mpr (le_max_right _ _))
    have hkσ : (k : ℝ) ≤ σ k := by exact_mod_cast hσ.id_le k
    have hlt := hxg (σ k)
    linarith
  refine ⟨hbdd, ?_⟩
  have himg_ne : (g '' S).Nonempty := hS_ne.image g
  let m : ℝ := sInf (g '' S)
  have hex : ∀ n : ℕ, ∃ x ∈ S, g x < m + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨y, ⟨x, hxS, rfl⟩, hy⟩ :=
      exists_lt_of_csInf_lt himg_ne (lt_add_of_pos_right m hpos)
    exact ⟨x, hxS, hy⟩
  choose x hxS hgx using hex
  obtain ⟨xBar, -, σ, hσ, hweak⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded (u := x) fun n ↦ hS_bdd _ (hxS n)
  have hxBarS : xBar ∈ S :=
    (TauCeti.isWeakSeqClosed_iff.mp hS_closed) (fun k ↦ hxS (σ k)) hweak
  have hlim_g := hg_cont (fun k ↦ x (σ k)) xBar (fun k ↦ hxS (σ k)) hxBarS hweak
  have hlim_up : Tendsto (fun k ↦ m + 1 / ((σ k : ℝ) + 1)) atTop (𝓝 m) := by
    have h0 : Tendsto (fun k ↦ 1 / ((σ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have hlim_m : Tendsto (fun k ↦ g (x (σ k))) atTop (𝓝 m) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_up
      (fun k ↦ csInf_le hbdd (mem_image_of_mem g (hxS (σ k))))
      (fun k ↦ (hgx (σ k)).le)
  have hgxBar : g xBar = m := tendsto_nhds_unique hlim_g hlim_m
  refine ⟨xBar, hxBarS, isMinOn_iff.mpr fun y hy ↦ ?_, hgxBar⟩
  rw [hgxBar]
  exact csInf_le hbdd (mem_image_of_mem g hy)

/-- **Theorem `thm:ext` (`responsive.tex:266-275, 432-480`, `ContinuousOn` form):** if `0 ≤ Vr`,
`0 ≤ p`, and `Obar` is continuous on a set `K ⊆ ℝ × ℝ` containing the image of
`admissibleDesignSet D Vr` under `(𝒞(·, S₁), 𝒞(·, S₂))`, then `𝒪` attains its infimum over
`admissibleDesignSet D Vr` at some `φBar ∈ admissibleDesignSet D Vr`. -/
theorem exists_isMinOn_regObjective_of_continuousOn
    (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r₁ C_r₂ : HookeModulus d)
    (epsStar₁ epsStar₂ : L2TensorField D.dom) (f₁ f₂ : D.TractionSpace)
    (u₀₁ u₀₂ : TauCeti.PDE.SobolevH1Vec D.dom)
    {Vr : ℝ} (hVr : 0 ≤ Vr) {Obar : ℝ × ℝ → ℝ} {K : Set (ℝ × ℝ)}
    (hK : ∀ (φ : DensityField D) (hφ : φ ∈ admissibleDesignSet D Vr),
      (regCompliance D F hp C_s C_r₁ epsStar₁ f₁ u₀₁
          ((mem_admissibleDesignSet_iff D).mp hφ).1,
        regCompliance D F hp C_s C_r₂ epsStar₂ f₂ u₀₂
          ((mem_admissibleDesignSet_iff D).mp hφ).1) ∈ K)
    (hObar : ContinuousOn Obar K) :
    ∃ φBar : DensityField D, ∃ hφBar : φBar ∈ admissibleDesignSet D Vr,
      IsMinOn (regObjective D F hp C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f₁ f₂ u₀₁ u₀₂ Obar)
        (admissibleDesignSet D Vr) φBar ∧
      Obar (regCompliance D F hp C_s C_r₁ epsStar₁ f₁ u₀₁
            ((mem_admissibleDesignSet_iff D).mp hφBar).1,
          regCompliance D F hp C_s C_r₂ epsStar₂ f₂ u₀₂
            ((mem_admissibleDesignSet_iff D).mp hφBar).1) =
        sInf ((regObjective D F hp C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f₁ f₂ u₀₁ u₀₂ Obar) ''
          admissibleDesignSet D Vr) := by
  let obj := regObjective D F hp C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f₁ f₂ u₀₁ u₀₂ Obar
  have hcont : ∀ (φ : ℕ → DensityField D) (φBar : DensityField D),
      (∀ k, φ k ∈ admissibleDesignSet D Vr) → φBar ∈ admissibleDesignSet D Vr →
      Tendsto (fun k ↦ toWeakSpace ℝ (DensityField D) (φ k)) atTop
        (𝓝 (toWeakSpace ℝ (DensityField D) φBar)) →
      Tendsto (fun k ↦ obj (φ k)) atTop (𝓝 (obj φBar)) := by
    intro φ φBar hφk hφBar hweak
    have hc₁ := tendsto_regCompliance_of_tendsto_toWeakSpace_design D C_s C_r₁ F hp epsStar₁ f₁
      u₀₁ (fun k ↦ ((mem_admissibleDesignSet_iff D).mp (hφk k)).1)
      ((mem_admissibleDesignSet_iff D).mp hφBar).1 hweak
    have hc₂ := tendsto_regCompliance_of_tendsto_toWeakSpace_design D C_s C_r₂ F hp epsStar₂ f₂
      u₀₂ (fun k ↦ ((mem_admissibleDesignSet_iff D).mp (hφk k)).1)
      ((mem_admissibleDesignSet_iff D).mp hφBar).1 hweak
    have hpair := hc₁.prodMk_nhds hc₂
    have hwithin : Tendsto
        (fun k ↦ (regCompliance D F hp C_s C_r₁ epsStar₁ f₁ u₀₁
            ((mem_admissibleDesignSet_iff D).mp (hφk k)).1,
          regCompliance D F hp C_s C_r₂ epsStar₂ f₂ u₀₂
            ((mem_admissibleDesignSet_iff D).mp (hφk k)).1))
        atTop
        (𝓝[K] (regCompliance D F hp C_s C_r₁ epsStar₁ f₁ u₀₁
            ((mem_admissibleDesignSet_iff D).mp hφBar).1,
          regCompliance D F hp C_s C_r₂ epsStar₂ f₂ u₀₂
            ((mem_admissibleDesignSet_iff D).mp hφBar).1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair
        (Eventually.of_forall fun k ↦ hK (φ k) (hφk k))
    have hO := (hObar _ (hK φBar hφBar)).tendsto.comp hwithin
    refine hO.congr' (Eventually.of_forall fun k ↦ ?_) |>.trans_eq (congrArg 𝓝 ?_)
    · exact (regObjective_eq D F hp C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f₁ f₂ u₀₁ u₀₂ Obar
        ((mem_admissibleDesignSet_iff D).mp (hφk k)).1).symm
    · exact (regObjective_eq D F hp C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f₁ f₂ u₀₁ u₀₂ Obar
        ((mem_admissibleDesignSet_iff D).mp hφBar).1).symm
  obtain ⟨-, φBar, hφBar, hmin, hsInf⟩ := exists_isMinOn_of_weakSeqContinuous
    (nonempty_admissibleDesignSet D hVr) (isWeakSeqClosed_admissibleDesignSet D Vr)
    (fun _ hφ ↦ norm_le_of_mem_admissibleDesignSet D hφ) hcont
  refine ⟨φBar, hφBar, hmin, ?_⟩
  rw [← regObjective_eq D F hp C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f₁ f₂ u₀₁ u₀₂ Obar
    ((mem_admissibleDesignSet_iff D).mp hφBar).1]
  exact hsInf

/-- **Theorem `thm:ext` (`responsive.tex:266-275, 432-480`, global `Continuous` form):**
for `0 ≤ Vr`, `0 ≤ p`, and any continuous objective `Obar : ℝ × ℝ → ℝ`, `𝒪` attains its
infimum on `admissibleDesignSet D Vr`. -/
theorem exists_isMinOn_regObjective
    (F : FilterKernel d) {p : ℝ} (hp : 0 ≤ p) (C_s C_r₁ C_r₂ : HookeModulus d)
    (epsStar₁ epsStar₂ : L2TensorField D.dom) (f₁ f₂ : D.TractionSpace)
    (u₀₁ u₀₂ : TauCeti.PDE.SobolevH1Vec D.dom)
    {Vr : ℝ} (hVr : 0 ≤ Vr) {Obar : ℝ × ℝ → ℝ} (hObar : Continuous Obar) :
    ∃ φBar : DensityField D, ∃ hφBar : φBar ∈ admissibleDesignSet D Vr,
      IsMinOn (regObjective D F hp C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f₁ f₂ u₀₁ u₀₂ Obar)
        (admissibleDesignSet D Vr) φBar ∧
      Obar (regCompliance D F hp C_s C_r₁ epsStar₁ f₁ u₀₁
            ((mem_admissibleDesignSet_iff D).mp hφBar).1,
          regCompliance D F hp C_s C_r₂ epsStar₂ f₂ u₀₂
            ((mem_admissibleDesignSet_iff D).mp hφBar).1) =
        sInf ((regObjective D F hp C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f₁ f₂ u₀₁ u₀₂ Obar) ''
          admissibleDesignSet D Vr) :=
  exists_isMinOn_regObjective_of_continuousOn D F hp C_s C_r₁ C_r₂ epsStar₁ epsStar₂ f₁ f₂
    u₀₁ u₀₂ hVr (K := univ) (fun _ _ ↦ mem_univ _) hObar.continuousOn

end ExistenceTheorem

end Papers.arxiv_2107_08895
