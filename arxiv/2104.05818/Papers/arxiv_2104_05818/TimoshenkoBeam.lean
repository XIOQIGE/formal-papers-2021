module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sansit Patnaik, Sai Sidhardh, Fabio
   Semperlotti, "Displacement-Driven Approach to Nonlocal Elasticity", arXiv:2104.05818,
   https://arxiv.org/abs/2104.05818, DOI: https://doi.org/10.1016/j.euromechsol.2021.104434.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05818.BoundaryLimits

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Application to Nonlocal Timoshenko Beams

Displacement-driven nonlocal Timoshenko beam kinematics, 3D-to-midplane nonlocal strain reductions,
uniaxial-shear 3D constitutive tensor and 3D-to-beam total strain-energy bridge on
`[0, L_b] × [-b_b/2, b_b/2] × [-h_b/2, h_b/2]`, cross-sectional strain-energy and external-work
integration, Erratum 1B (`1 / 2` strain-energy prefactor), cantilever and simply-supported
subspaces, unconditional nonnegativity and convexity without kernel symmetry, Gateaux weak
variational equilibrium `δ(Π - V) = 0`, Euler–Bernoulli thin-beam recovery, and exponential
interaction-strength `g(l₀)` extremum and asymptotic analysis.

## Source correspondence

- `arXiv:2104.05818v1`, `Main.tex`, `\label{sec: application}`:
  - `\label{sec: beams}`, Eqs. (38)–(41) (`Main.tex:438–482`) and `Beam.pdf`:
    `timoshenkoDisplacement`, `nonlocalStrain_timoshenko_00`,
    `two_mul_nonlocalStrain_timoshenko_02`, `nonlocalStrain_timoshenko_off_components`,
    `timoshenkoBeamBox`, `uniaxialBeamElasticity`,
    `nonlocalTotalEnergy_timoshenkoDisplacement_eq`,
    `timoshenko3DStrainEnergy_eq_timoshenkoBeamEnergy`,
    `printedTimoshenko3DStrainEnergy_eq_two_mul`, `timoshenko3DExternalWork_eq`,
    `cantileverBeamSubspace`, `simplySupportedBeamSubspace`, `nonlocalTimoshenkoEnergy_nonneg`,
    `convexOn_nonlocalTimoshenkoEnergy`, `hasDerivAt_nonlocalTimoshenkoPotential`,
    `timoshenkoBeamEnergy_eulerBernoulli_recovery`.
  - Eq. (42) (`Main.tex:505–510`): `expInteractionStrength`, `hasDerivAt_expInteractionStrength`,
    `strictMonoOn_expInteractionStrength`, `strictAntiOn_expInteractionStrength`,
    `expInteractionStrength_le_self`, `expInteractionStrength_eq_self_iff`,
    `tendsto_expInteractionStrength_nhdsGT_zero`, `tendsto_expInteractionStrength_atTop`.

## Formalization Notes

- **Erratum 1B** (`Main.tex:474`, Eq. (40)): the printed Timoshenko strain-energy formula omits
  the leading factor `1 / 2` present in Eqs. (3) and (8) (`Main.tex:147, 187`), whereas the
  external work formula Eq. (41) omits `1 / 2` (exact for linear work);
  `printedTimoshenko3DStrainEnergy_eq_two_mul` proves the printed expression equals `2 * Π`.
-/

public section

namespace Papers.arxiv_2104_05818

open Elasticity Filter MeasureTheory
open scoped Topology Matrix.Norms.Frobenius InnerProductSpace

private lemma intervalIntegrable_coordDeriv_smul_beam {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {a b : ℝ} {j : Fin d}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (r : ℝ)
    (h : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s)) volume a b) :
    IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (r • φ) (updateCoord x j s)) volume a b := by
  have hfn : (fun s ↦ K x (updateCoord x j s) * coordDeriv j (r • φ) (updateCoord x j s)) =
      fun s ↦ r * (K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s)) :=
    funext fun s ↦ by rw [coordDeriv_smul]; ring
  rw [hfn]; exact h.const_mul r

private lemma real_sq_convex_defect_beam {a b : ℝ} (hab : a + b = 1) (x₁ x₂ : ℝ) :
    a * x₁ ^ 2 + b * x₂ ^ 2 - (a * x₁ + b * x₂) ^ 2 = a * b * (x₁ - x₂) ^ 2 := by
  have hb : b = 1 - a := by linarith
  subst hb; ring

private lemma integral_symm_const_beam (h c : ℝ) : (∫ _z in (-h / 2)..(h / 2), c) = h * c := by
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma integral_symm_id_beam (h : ℝ) : (∫ z in (-h / 2)..(h / 2), z) = 0 := by
  rw [integral_id]; ring

private lemma integral_symm_sq_beam (h : ℝ) : (∫ z in (-h / 2)..(h / 2), z ^ 2) = h ^ 3 / 12 := by
  have h2 : (2 : ℕ) + 1 = 3 := rfl
  rw [integral_pow]; norm_num [h2]; ring

private lemma nonlocalPartDeriv_inplane_sub_const_mul_beam
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (lMinusj lPlusj cMinusj cPlusj : EuclideanSpace ℝ (Fin 3) → ℝ)
    {j : Fin 3} (hj2 : j ≠ 2) {f g : ℝ → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ s, DifferentiableAt ℝ (fun t ↦ f (updateCoord x j t 0) (updateCoord x j t 1)) s)
    (hg : ∀ s, DifferentiableAt ℝ (fun t ↦ g (updateCoord x j t 0) (updateCoord x j t 1)) s)
    (hIntfM : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ f (y 0) (y 1)) (updateCoord x j s))
      volume (x j - lMinusj x) (x j))
    (hIntfP : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ f (y 0) (y 1)) (updateCoord x j s))
      volume (x j) (x j + lPlusj x))
    (hIntgM : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ g (y 0) (y 1)) (updateCoord x j s))
      volume (x j - lMinusj x) (x j))
    (hIntgP : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ g (y 0) (y 1)) (updateCoord x j s))
      volume (x j) (x j + lPlusj x)) :
    nonlocalPartDeriv K lMinusj lPlusj cMinusj cPlusj j
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ f (y 0) (y 1) - y 2 * g (y 0) (y 1)) x =
      nonlocalPartDeriv K lMinusj lPlusj cMinusj cPlusj j (fun y ↦ f (y 0) (y 1)) x -
        x 2 * nonlocalPartDeriv K lMinusj lPlusj cMinusj cPlusj j (fun y ↦ g (y 0) (y 1)) x := by
  have h2j : (2 : Fin 3) ≠ j := hj2.symm
  have hcongr : nonlocalPartDeriv K lMinusj lPlusj cMinusj cPlusj j
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ f (y 0) (y 1) - y 2 * g (y 0) (y 1)) x =
      nonlocalPartDeriv K lMinusj lPlusj cMinusj cPlusj j
        ((fun y ↦ f (y 0) (y 1)) - x 2 • (fun y ↦ g (y 0) (y 1))) x := by
    rw [nonlocalPartDeriv_def, nonlocalPartDeriv_def]
    have hcd : ∀ s : ℝ, coordDeriv j (fun y ↦ f (y 0) (y 1) - y 2 * g (y 0) (y 1))
          (updateCoord x j s) =
        coordDeriv j ((fun y ↦ f (y 0) (y 1)) - x 2 • (fun y ↦ g (y 0) (y 1)))
          (updateCoord x j s) := fun s ↦ by
      simp [coordDeriv_def, h2j]
    simp_rw [hcd]
  rw [hcongr, nonlocalPartDeriv_sub K lMinusj lPlusj cMinusj cPlusj j hf
    (fun s ↦ (hg s).const_mul (x 2)) hIntfM
    (intervalIntegrable_coordDeriv_smul_beam (x 2) hIntgM) hIntfP
    (intervalIntegrable_coordDeriv_smul_beam (x 2) hIntgP), nonlocalPartDeriv_smul]

private noncomputable def euclid3MeasEquiv : (ℝ × ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  ((MeasurableEquiv.refl ℝ).prodCongr
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ).symm)).trans
    (((MeasurableEquiv.refl ℝ).prodCongr
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm).trans
      (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm).trans
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))))

private lemma euclid3MeasEquiv_apply (x y z : ℝ) :
    euclid3MeasEquiv (x, y, z) = WithLp.toLp 2 ![x, y, z] := by
  ext i; fin_cases i <;> rfl

private lemma measurePreserving_euclid3MeasEquiv :
    MeasurePreserving euclid3MeasEquiv (volume.prod (volume.prod volume)) volume := by
  unfold euclid3MeasEquiv
  exact (((MeasurePreserving.id volume).prod
    ((MeasurePreserving.id volume).prod (volume_preserving_funUnique (Fin 1) ℝ).symm)).trans
    (((MeasurePreserving.id volume).prod
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm).trans
      (((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm).trans
        (PiLp.volume_preserving_toLp (Fin 3)))))

private lemma setIntegral_box3_eq_iterated {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : IntegrableOn g
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ∈ Set.Icc a₀ b₀ ∧ p 1 ∈ Set.Icc a₁ b₁ ∧
        p 2 ∈ Set.Icc a₂ b₂} volume) :
    (∫ p in {p : EuclideanSpace ℝ (Fin 3) |
        p 0 ∈ Set.Icc a₀ b₀ ∧ p 1 ∈ Set.Icc a₁ b₁ ∧ p 2 ∈ Set.Icc a₂ b₂}, g p) =
      ∫ x in a₀..b₀, ∫ y in a₁..b₁, ∫ z in a₂..b₂, g (WithLp.toLp 2 ![x, y, z]) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | p 0 ∈ Set.Icc a₀ b₀ ∧ p 1 ∈ Set.Icc a₁ b₁ ∧ p 2 ∈ Set.Icc a₂ b₂}
  let B : Set (ℝ × ℝ × ℝ) := Set.Icc a₀ b₀ ×ˢ (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)
  have hpre : euclid3MeasEquiv ⁻¹' Ω = B := by
    ext ⟨x, y, z⟩
    simp [Ω, B, euclid3MeasEquiv_apply]
    tauto
  have hmp := measurePreserving_euclid3MeasEquiv
  have hgProd : IntegrableOn (g ∘ euclid3MeasEquiv) B (volume.prod (volume.prod volume)) := by
    rw [← hpre]; exact (hmp.integrableOn_comp_preimage euclid3MeasEquiv.measurableEmbedding).mpr hg
  have hgProd' : Integrable (g ∘ euclid3MeasEquiv)
      ((volume.restrict (Set.Icc a₀ b₀)).prod
        ((volume.prod volume).restrict (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂))) := by
    change Integrable (g ∘ euclid3MeasEquiv)
      ((volume.prod (volume.prod volume)).restrict B) at hgProd
    rwa [Measure.prod_restrict]
  rw [← hmp.setIntegral_preimage_emb euclid3MeasEquiv.measurableEmbedding g Ω, hpre]
  change (∫ z in Set.Icc a₀ b₀ ×ˢ (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂),
      (g ∘ euclid3MeasEquiv) z ∂(volume.prod (volume.prod volume))) =
    ∫ x in a₀..b₀, ∫ y in a₁..b₁, ∫ z in a₂..b₂, g (WithLp.toLp 2 ![x, y, z])
  rw [MeasureTheory.setIntegral_prod _ hgProd,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h0]
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioc a₀ b₀)),
      IntegrableOn (fun yz : ℝ × ℝ ↦ (g ∘ euclid3MeasEquiv) (x, yz))
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) (volume.prod volume) :=
    ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hgProd'.prod_right_ae
  refine intervalIntegral.integral_congr_ae ?_
  rw [← Set.uIoc_of_le h0] at hae
  rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc] at hae
  filter_upwards [hae] with x hInt hx
  change (∫ yz in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂,
      (fun yz : ℝ × ℝ ↦ (g ∘ euclid3MeasEquiv) (x, yz)) yz ∂(volume.prod volume)) = _
  rw [MeasureTheory.setIntegral_prod _ (hInt hx),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  simp [euclid3MeasEquiv_apply]

/-! ### Section 7.1: Nonlocal Timoshenko Beam Kinematics and Strain Reduction -/

section TimoshenkoBeamKinematics

/-- 3D Timoshenko beam displacement field `u(x,y,z) = (u₀(x) - z θₓ(x), 0, w₀(x))`. -/
noncomputable def timoshenkoDisplacement (u₀ w₀ θₓ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u₀ (x 0) - x 2 * θₓ (x 0), 0, w₀ (x 0)]

theorem timoshenkoDisplacement_def (u₀ w₀ θₓ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    timoshenkoDisplacement u₀ w₀ θₓ x =
      WithLp.toLp 2 ![u₀ (x 0) - x 2 * θₓ (x 0), 0, w₀ (x 0)] := by rfl

@[simp, grind =] theorem timoshenkoDisplacement_apply_zero (u₀ w₀ θₓ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    timoshenkoDisplacement u₀ w₀ θₓ x 0 = u₀ (x 0) - x 2 * θₓ (x 0) := by
  simp [timoshenkoDisplacement_def]

@[simp, grind =] theorem timoshenkoDisplacement_apply_one (u₀ w₀ θₓ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    timoshenkoDisplacement u₀ w₀ θₓ x 1 = 0 := by
  simp [timoshenkoDisplacement_def]

@[simp, grind =] theorem timoshenkoDisplacement_apply_two (u₀ w₀ θₓ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    timoshenkoDisplacement u₀ w₀ θₓ x 2 = w₀ (x 0) := by
  simp [timoshenkoDisplacement_def]

@[simp, grind =] theorem timoshenkoDisplacement_zero (x : EuclideanSpace ℝ (Fin 3)) :
    timoshenkoDisplacement 0 0 0 x = 0 := by
  ext i; fin_cases i <;> simp

theorem timoshenkoDisplacement_add (u₁ w₁ θ₁ u₂ w₂ θ₂ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    timoshenkoDisplacement (u₁ + u₂) (w₁ + w₂) (θ₁ + θ₂) x =
      timoshenkoDisplacement u₁ w₁ θ₁ x + timoshenkoDisplacement u₂ w₂ θ₂ x := by
  ext i; fin_cases i <;> simp [sub_eq_add_neg]; ring

theorem timoshenkoDisplacement_smul (c : ℝ) (u₀ w₀ θₓ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    timoshenkoDisplacement (c • u₀) (c • w₀) (c • θₓ) x =
      c • timoshenkoDisplacement u₀ w₀ θₓ x := by
  ext i; fin_cases i <;> simp; ring

private lemma coordDeriv_two_timoshenko_zero (u₀ θₓ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    coordDeriv 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ u₀ (y 0) - y 2 * θₓ (y 0)) x =
      -θₓ (x 0) := by
  have hd : HasDerivAt (fun s : ℝ ↦ u₀ (x 0) - s * θₓ (x 0)) (-θₓ (x 0)) (x 2) := by
    simpa using ((hasDerivAt_id' (x 2)).mul_const (θₓ (x 0))).const_sub (u₀ (x 0))
  have hfn : (fun s : ℝ ↦ u₀ (updateCoord x 2 s 0) -
      updateCoord x 2 s 2 * θₓ (updateCoord x 2 s 0)) =
      fun s : ℝ ↦ u₀ (x 0) - s * θₓ (x 0) := funext fun s ↦ by simp
  rw [coordDeriv_def, hfn]; exact hd.deriv

/-- Axial nonlocal strain component `ε_{xx}(x,y,z) = \overline{D}_x u₀(x) - z \overline{D}_x θₓ(x)`
for a Timoshenko beam displacement field. -/
theorem nonlocalStrain_timoshenko_00
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    {u₀ w₀ θₓ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hu₀ : ∀ s, DifferentiableAt ℝ u₀ s) (hθₓ : ∀ s, DifferentiableAt ℝ θₓ s)
    (hIntuM : IntervalIntegrable
      (fun s ↦ K x (updateCoord x 0 s) * coordDeriv 0 (fun y ↦ u₀ (y 0)) (updateCoord x 0 s))
      volume (x 0 - lMinus 0 x) (x 0))
    (hIntuP : IntervalIntegrable
      (fun s ↦ K x (updateCoord x 0 s) * coordDeriv 0 (fun y ↦ u₀ (y 0)) (updateCoord x 0 s))
      volume (x 0) (x 0 + lPlus 0 x))
    (hIntθM : IntervalIntegrable
      (fun s ↦ K x (updateCoord x 0 s) * coordDeriv 0 (fun y ↦ θₓ (y 0)) (updateCoord x 0 s))
      volume (x 0 - lMinus 0 x) (x 0))
    (hIntθP : IntervalIntegrable
      (fun s ↦ K x (updateCoord x 0 s) * coordDeriv 0 (fun y ↦ θₓ (y 0)) (updateCoord x 0 s))
      volume (x 0) (x 0 + lPlus 0 x)) :
    nonlocalStrain K lMinus lPlus cMinus cPlus (timoshenkoDisplacement u₀ w₀ θₓ) x 0 0 =
      nonlocalPartDeriv K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0) 0 (fun y ↦ u₀ (y 0)) x -
        x 2 * nonlocalPartDeriv K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0) 0
          (fun y ↦ θₓ (y 0)) x := by
  rw [nonlocalStrain_apply, ← two_mul]
  have h0 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ timoshenkoDisplacement u₀ w₀ θₓ y 0) =
      fun y ↦ u₀ (y 0) - y 2 * θₓ (y 0) :=
    funext fun y ↦ timoshenkoDisplacement_apply_zero _ _ _ y
  rw [h0, nonlocalPartDeriv_inplane_sub_const_mul_beam K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0)
    (by decide) (f := fun x₀ _ ↦ u₀ x₀) (g := fun x₀ _ ↦ θₓ x₀)
    (fun s ↦ by simpa using hu₀ s) (fun s ↦ by simpa using hθₓ s)
    hIntuM hIntuP hIntθM hIntθP]
  ring

/-- Transverse engineering shear strain `γ_{xz} = 2 ε_{xz} = \overline{D}_x w₀(x) - θₓ(x)`
for a Timoshenko beam displacement field under canonical `z`-multipliers. -/
theorem two_mul_nonlocalStrain_timoshenko_02
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u₀ w₀ θₓ : ℝ → ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hcM2 : cMinus 2 = frameInvMultiplierMinus K (lMinus 2) 2)
    (hcP2 : cPlus 2 = frameInvMultiplierPlus K (lPlus 2) 2)
    (hMinus2 : (∫ s in (x 2 - lMinus 2 x)..(x 2), K x (updateCoord x 2 s)) ≠ 0)
    (hPlus2 : (∫ s in (x 2)..(x 2 + lPlus 2 x), K x (updateCoord x 2 s)) ≠ 0) :
    2 * nonlocalStrain K lMinus lPlus cMinus cPlus (timoshenkoDisplacement u₀ w₀ θₓ) x 0 2 =
      nonlocalPartDeriv K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0) 0 (fun y ↦ w₀ (y 0)) x -
        θₓ (x 0) := by
  rw [nonlocalStrain_apply]
  have hDz : nonlocalPartDeriv K (lMinus 2) (lPlus 2) (cMinus 2) (cPlus 2) 2
      (fun y ↦ timoshenkoDisplacement u₀ w₀ θₓ y 0) x = -θₓ (x 0) := by
    simp only [timoshenkoDisplacement_apply_zero, nonlocalPartDeriv_def,
      coordDeriv_two_timoshenko_zero, updateCoord_apply_ne x _ (by decide : (0 : Fin 3) ≠ 2),
      intervalIntegral.integral_mul_const, hcM2, hcP2]
    have hsum := frameInvMultiplier_sum_integral_eq_one hMinus2 hPlus2
    linear_combination -θₓ (x 0) * hsum
  have hDx : nonlocalPartDeriv K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0) 0
      (fun y ↦ timoshenkoDisplacement u₀ w₀ θₓ y 2) x =
      nonlocalPartDeriv K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0) 0 (fun y ↦ w₀ (y 0)) x := by
    simp
  rw [hDz, hDx]; ring

/-- The remaining strain components `ε_{yy}`, `ε_{zz}`, `ε_{xy}`, and `ε_{yz}` of a
Timoshenko beam displacement field vanish identically. -/
theorem nonlocalStrain_timoshenko_off_components
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u₀ w₀ θₓ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    nonlocalStrain K lMinus lPlus cMinus cPlus (timoshenkoDisplacement u₀ w₀ θₓ) x 1 1 = 0 ∧
      nonlocalStrain K lMinus lPlus cMinus cPlus (timoshenkoDisplacement u₀ w₀ θₓ) x 2 2 = 0 ∧
      nonlocalStrain K lMinus lPlus cMinus cPlus (timoshenkoDisplacement u₀ w₀ θₓ) x 0 1 = 0 ∧
      nonlocalStrain K lMinus lPlus cMinus cPlus (timoshenkoDisplacement u₀ w₀ θₓ) x 1 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [nonlocalStrain_apply]
  · simp [nonlocalStrain_apply, nonlocalPartDeriv_def, coordDeriv_def]
  · simp [nonlocalStrain_apply, nonlocalPartDeriv_def, coordDeriv_def]
  · simp [nonlocalStrain_apply, nonlocalPartDeriv_def, coordDeriv_def]

end TimoshenkoBeamKinematics

/-! ### Section 7.1: Cross-Sectional Reduction, Erratum 1B, Convexity, and Weak Equilibrium -/

section TimoshenkoBeamEnergyAndVariational

/-- Cross-sectional area `A = b_b h_b` of a rectangular beam. -/
def rectBeamArea (b_b h_b : ℝ) : ℝ := b_b * h_b

theorem rectBeamArea_def (b_b h_b : ℝ) : rectBeamArea b_b h_b = b_b * h_b := by rfl

/-- Second moment of area `I = b_b h_b^3 / 12` of a rectangular beam. -/
noncomputable def rectBeamInertia (b_b h_b : ℝ) : ℝ := b_b * h_b ^ 3 / 12

theorem rectBeamInertia_def (b_b h_b : ℝ) :
    rectBeamInertia b_b h_b = b_b * h_b ^ 3 / 12 := by rfl

/-- 1D two-sided nonlocal derivative operator `\overline{D}_x f(x)` along the beam axis. -/
noncomputable def beamNonlocalDeriv (K₁ : ℝ → ℝ → ℝ)
    (lMinus₁ lPlus₁ cMinus₁ cPlus₁ : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  cMinus₁ x * (∫ s in (x - lMinus₁ x)..x, K₁ x s * deriv f s) +
    cPlus₁ x * (∫ s in x..(x + lPlus₁ x), K₁ x s * deriv f s)

theorem beamNonlocalDeriv_def (K₁ : ℝ → ℝ → ℝ)
    (lMinus₁ lPlus₁ cMinus₁ cPlus₁ : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ f x =
      cMinus₁ x * (∫ s in (x - lMinus₁ x)..x, K₁ x s * deriv f s) +
        cPlus₁ x * (∫ s in x..(x + lPlus₁ x), K₁ x s * deriv f s) := by rfl

@[simp, grind =] theorem beamNonlocalDeriv_zero (K₁ : ℝ → ℝ → ℝ)
    (lMinus₁ lPlus₁ cMinus₁ cPlus₁ : ℝ → ℝ) (x : ℝ) :
    beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ 0 x = 0 := by
  simp [beamNonlocalDeriv_def]

theorem beamNonlocalDeriv_smul (K₁ : ℝ → ℝ → ℝ)
    (lMinus₁ lPlus₁ cMinus₁ cPlus₁ : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ (c • f) x =
      c * beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ f x := by
  have hfn : (fun s ↦ K₁ x s * deriv (c • f) s) = fun s ↦ c * (K₁ x s * deriv f s) :=
    funext fun s ↦ by
      change K₁ x s * deriv (fun t ↦ c * f t) s = _
      rw [deriv_const_mul_field c]; ring
  rw [beamNonlocalDeriv_def, beamNonlocalDeriv_def, hfn,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring

theorem beamNonlocalDeriv_add (K₁ : ℝ → ℝ → ℝ)
    (lMinus₁ lPlus₁ cMinus₁ cPlus₁ : ℝ → ℝ) {f g : ℝ → ℝ} {x : ℝ}
    (hf : ∀ s, DifferentiableAt ℝ f s) (hg : ∀ s, DifferentiableAt ℝ g s)
    (hIntfM : IntervalIntegrable (fun s ↦ K₁ x s * deriv f s) volume (x - lMinus₁ x) x)
    (hIntgM : IntervalIntegrable (fun s ↦ K₁ x s * deriv g s) volume (x - lMinus₁ x) x)
    (hIntfP : IntervalIntegrable (fun s ↦ K₁ x s * deriv f s) volume x (x + lPlus₁ x))
    (hIntgP : IntervalIntegrable (fun s ↦ K₁ x s * deriv g s) volume x (x + lPlus₁ x)) :
    beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ (f + g) x =
      beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ f x +
        beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ g x := by
  have hfn : (fun s ↦ K₁ x s * deriv (f + g) s) =
      fun s ↦ K₁ x s * deriv f s + K₁ x s * deriv g s :=
    funext fun s ↦ by rw [deriv_add (hf s) (hg s), mul_add]
  rw [beamNonlocalDeriv_def, beamNonlocalDeriv_def, beamNonlocalDeriv_def, hfn,
    intervalIntegral.integral_add hIntfM hIntgM,
    intervalIntegral.integral_add hIntfP hIntgP]; ring

/-- Identification of the 3D `x`-axis `nonlocalPartDeriv` of `y ↦ f (y 0)` with
`beamNonlocalDeriv` along the coordinate line `s ↦ updateCoord x 0 s`. -/
theorem nonlocalPartDeriv_coord0_eq_beamNonlocalDeriv
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (lMinus0 lPlus0 cMinus0 cPlus0 : EuclideanSpace ℝ (Fin 3) → ℝ)
    (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    nonlocalPartDeriv K lMinus0 lPlus0 cMinus0 cPlus0 0 (fun y ↦ f (y 0)) x =
      beamNonlocalDeriv (fun x₀ s ↦ K (updateCoord x 0 x₀) (updateCoord x 0 s))
        (fun x₀ ↦ lMinus0 (updateCoord x 0 x₀)) (fun x₀ ↦ lPlus0 (updateCoord x 0 x₀))
        (fun x₀ ↦ cMinus0 (updateCoord x 0 x₀)) (fun x₀ ↦ cPlus0 (updateCoord x 0 x₀))
        f (x 0) := by
  simp [nonlocalPartDeriv_def, beamNonlocalDeriv_def, coordDeriv_def]

/-- 3D Timoshenko beam stored-energy density with repaired `1 / 2` prefactor. -/
noncomputable def timoshenko3DEnergyDensity (E G κ_s : ℝ)
    (Dₓu₀ Dₓw₀ Dₓθₓ θₓ : ℝ → ℝ) (x z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (E * (Dₓu₀ x - z * Dₓθₓ x) ^ 2 + κ_s * G * (Dₓw₀ x - θₓ x) ^ 2)

/-- Through-thickness volume-integrated Timoshenko beam strain energy `Π_{\text{beam}}`
(Eq. (40) with repaired `1 / 2` prefactor). -/
noncomputable def timoshenko3DStrainEnergy (E G κ_s L_b b_b h_b : ℝ)
    (Dₓu₀ Dₓw₀ Dₓθₓ θₓ : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L_b, ∫ _y in (-b_b / 2)..(b_b / 2), ∫ z in (-h_b / 2)..(h_b / 2),
    timoshenko3DEnergyDensity E G κ_s Dₓu₀ Dₓw₀ Dₓθₓ θₓ x z

/-- Printed Eq. (40) (`Main.tex:474`) omitting the leading `1 / 2` factor (Erratum 1B). -/
noncomputable def printedTimoshenko3DStrainEnergy (E G κ_s L_b b_b h_b : ℝ)
    (Dₓu₀ Dₓw₀ Dₓθₓ θₓ : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L_b, ∫ _y in (-b_b / 2)..(b_b / 2), ∫ z in (-h_b / 2)..(h_b / 2),
    (E * (Dₓu₀ x - z * Dₓθₓ x) ^ 2 + κ_s * G * (Dₓw₀ x - θₓ x) ^ 2)

/-- Erratum 1B (Timoshenko beam): printed Eq. (40) equals `2 * Π_{\text{beam}}`. -/
theorem printedTimoshenko3DStrainEnergy_eq_two_mul (E G κ_s L_b b_b h_b : ℝ)
    (Dₓu₀ Dₓw₀ Dₓθₓ θₓ : ℝ → ℝ) :
    printedTimoshenko3DStrainEnergy E G κ_s L_b b_b h_b Dₓu₀ Dₓw₀ Dₓθₓ θₓ =
      2 * timoshenko3DStrainEnergy E G κ_s L_b b_b h_b Dₓu₀ Dₓw₀ Dₓθₓ θₓ := by
  have h1 : ∀ x : ℝ, (∫ z in (-h_b / 2)..(h_b / 2),
        (E * (Dₓu₀ x - z * Dₓθₓ x) ^ 2 + κ_s * G * (Dₓw₀ x - θₓ x) ^ 2)) =
      2 * ∫ z in (-h_b / 2)..(h_b / 2),
        timoshenko3DEnergyDensity E G κ_s Dₓu₀ Dₓw₀ Dₓθₓ θₓ x z := fun x ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    dsimp [timoshenko3DEnergyDensity]; ring
  rw [printedTimoshenko3DStrainEnergy, timoshenko3DStrainEnergy]
  simp_rw [h1, intervalIntegral.integral_const_mul]

/-- Reduced 1D Timoshenko beam strain energy after cross-sectional integration. -/
noncomputable def timoshenkoBeamEnergy (E G κ_s L_b b_b h_b : ℝ)
    (Dₓu₀ Dₓw₀ Dₓθₓ θₓ : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L_b,
    (E * rectBeamArea b_b h_b * (Dₓu₀ x) ^ 2 +
      E * rectBeamInertia b_b h_b * (Dₓθₓ x) ^ 2 +
      κ_s * G * rectBeamArea b_b h_b * (Dₓw₀ x - θₓ x) ^ 2)

theorem timoshenkoBeamEnergy_def (E G κ_s L_b b_b h_b : ℝ)
    (Dₓu₀ Dₓw₀ Dₓθₓ θₓ : ℝ → ℝ) :
    timoshenkoBeamEnergy E G κ_s L_b b_b h_b Dₓu₀ Dₓw₀ Dₓθₓ θₓ =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L_b,
        (E * rectBeamArea b_b h_b * (Dₓu₀ x) ^ 2 +
          E * rectBeamInertia b_b h_b * (Dₓθₓ x) ^ 2 +
          κ_s * G * rectBeamArea b_b h_b * (Dₓw₀ x - θₓ x) ^ 2) := by rfl

/-- Exact cross-sectional reduction of the 3D Timoshenko beam strain energy to the 1D
axial, bending, and transverse-shear energy with `A = b_b h_b` and `I = b_b h_b^3 / 12`. -/
theorem timoshenko3DStrainEnergy_eq_timoshenkoBeamEnergy (E G κ_s L_b b_b h_b : ℝ)
    (Dₓu₀ Dₓw₀ Dₓθₓ θₓ : ℝ → ℝ) :
    timoshenko3DStrainEnergy E G κ_s L_b b_b h_b Dₓu₀ Dₓw₀ Dₓθₓ θₓ =
      timoshenkoBeamEnergy E G κ_s L_b b_b h_b Dₓu₀ Dₓw₀ Dₓθₓ θₓ := by
  have hzInt : ∀ x : ℝ, (∫ z in (-h_b / 2)..(h_b / 2),
        timoshenko3DEnergyDensity E G κ_s Dₓu₀ Dₓw₀ Dₓθₓ θₓ x z) =
      (1 / 2 : ℝ) * (E * h_b * (Dₓu₀ x) ^ 2 + E * (h_b ^ 3 / 12) * (Dₓθₓ x) ^ 2 +
        κ_s * G * h_b * (Dₓw₀ x - θₓ x) ^ 2) := fun x ↦ by
    set c0 : ℝ := E * (Dₓu₀ x) ^ 2 + κ_s * G * (Dₓw₀ x - θₓ x) ^ 2
    set c1 : ℝ := -2 * E * Dₓu₀ x * Dₓθₓ x
    set c2 : ℝ := E * (Dₓθₓ x) ^ 2
    have hfun : (fun z : ℝ ↦ timoshenko3DEnergyDensity E G κ_s Dₓu₀ Dₓw₀ Dₓθₓ θₓ x z) =
        fun z : ℝ ↦ (1 / 2 : ℝ) * ((c0 + c1 * z) + c2 * z ^ 2) := funext fun z ↦ by
      dsimp [timoshenko3DEnergyDensity, c0, c1, c2]; ring
    have hi0 : IntervalIntegrable (fun _ : ℝ ↦ c0) volume (-h_b / 2) (h_b / 2) :=
      intervalIntegrable_const
    have hi1 : IntervalIntegrable (fun z : ℝ ↦ c1 * z) volume (-h_b / 2) (h_b / 2) :=
      (continuous_id.intervalIntegrable _ _).const_mul c1
    have hi2 : IntervalIntegrable (fun z : ℝ ↦ c2 * z ^ 2) volume (-h_b / 2) (h_b / 2) :=
      ((continuous_id.pow 2).intervalIntegrable _ _).const_mul c2
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hi0.add hi1) hi2,
      intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_symm_const_beam, integral_symm_id_beam, integral_symm_sq_beam]
    dsimp [c0, c1, c2]; ring
  rw [timoshenko3DStrainEnergy, timoshenkoBeamEnergy]
  simp_rw [hzInt, integral_symm_const_beam, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  dsimp [rectBeamArea, rectBeamInertia]; ring

/-- Closed 3D rectangular beam domain `[0, L_b] × [-b_b / 2, b_b / 2] × [-h_b / 2, h_b / 2]`. -/
def timoshenkoBeamBox (L_b b_b h_b : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Set.Icc (0 : ℝ) L_b ∧ p 1 ∈ Set.Icc (-b_b / 2) (b_b / 2) ∧
    p 2 ∈ Set.Icc (-h_b / 2) (h_b / 2)}

theorem timoshenkoBeamBox_def (L_b b_b h_b : ℝ) :
    timoshenkoBeamBox L_b b_b h_b =
      {p | p 0 ∈ Set.Icc (0 : ℝ) L_b ∧ p 1 ∈ Set.Icc (-b_b / 2) (b_b / 2) ∧
        p 2 ∈ Set.Icc (-h_b / 2) (h_b / 2)} := by rfl

@[simp, grind =] theorem mem_timoshenkoBeamBox_iff {L_b b_b h_b : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ timoshenkoBeamBox L_b b_b h_b ↔
      p 0 ∈ Set.Icc (0 : ℝ) L_b ∧ p 1 ∈ Set.Icc (-b_b / 2) (b_b / 2) ∧
        p 2 ∈ Set.Icc (-h_b / 2) (h_b / 2) := Iff.rfl

/-- Uniaxial-bending and transverse-shear fourth-order Hooke stiffness tensor for a Timoshenko
beam (`C_{0000} = E`, `C_{0202} = C_{0220} = C_{2002} = C_{2020} = κ_s G`). -/
def uniaxialBeamElasticity (E G κ_s : ℝ) : FourthOrderTensor (Fin 3) :=
  fun i j k l ↦
    if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 then E
    else if (i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0) ∧ (k = 0 ∧ l = 2 ∨ k = 2 ∧ l = 0) then κ_s * G
    else 0

theorem uniaxialBeamElasticity_def (E G κ_s : ℝ) :
    uniaxialBeamElasticity E G κ_s = fun i j k l ↦
      if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 then E
      else if (i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0) ∧ (k = 0 ∧ l = 2 ∨ k = 2 ∧ l = 0) then κ_s * G
      else 0 := by rfl

theorem isHookeTensor_uniaxialBeamElasticity (E G κ_s : ℝ) :
    IsHookeTensor (uniaxialBeamElasticity E G κ_s) := by
  rw [isHookeTensor_iff]
  refine ⟨hasMinorSymm_iff.mpr fun i j k l ↦ ⟨?_, ?_⟩, hasMajorSymm_iff.mpr fun i j k l ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [uniaxialBeamElasticity_def]

theorem hookeStoredEnergy_uniaxialBeamElasticity (E G κ_s : ℝ)
    {ε : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm) :
    hookeStoredEnergy (uniaxialBeamElasticity E G κ_s) ε =
      (1 / 2 : ℝ) * (E * (ε 0 0) ^ 2 + κ_s * G * (2 * ε 0 2) ^ 2) := by
  rw [hookeStoredEnergy_def, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_three, applyMatrix_apply, uniaxialBeamElasticity_def]
  norm_num
  have h20 : ε 2 0 = ε 0 2 := (hε.apply 2 0).symm
  rw [h20]; ring

theorem isSymmPosSemidefTensor_uniaxialBeamElasticity {E G κ_s : ℝ}
    (hE : 0 ≤ E) (hG : 0 ≤ G) (hκ : 0 ≤ κ_s) :
    IsSymmPosSemidefTensor (uniaxialBeamElasticity E G κ_s) := by
  rw [isSymmPosSemidefTensor_iff]
  intro ε hε
  have h := hookeStoredEnergy_uniaxialBeamElasticity E G κ_s hε
  rw [hookeStoredEnergy_def] at h
  have hnn : 0 ≤ (1 / 2 : ℝ) * (E * (ε 0 0) ^ 2 + κ_s * G * (2 * ε 0 2) ^ 2) := by positivity
  linarith

/-- Pointwise 3D-to-beam stored-energy bridge: at any point `p : EuclideanSpace ℝ (Fin 3)` whose
axial kernel/horizons/multipliers match `(K₁, lMinus₁, lPlus₁, cMinus₁, cPlus₁)` and whose
`z`-multipliers are canonical with nonzero `z`-integrals, `nonlocalEnergyDensity` of
`timoshenkoDisplacement` under `uniaxialBeamElasticity` equals `timoshenko3DEnergyDensity`. -/
theorem nonlocalEnergyDensity_timoshenkoDisplacement_eq
    (E G κ_s : ℝ)
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (K₁ : ℝ → ℝ → ℝ) (lMinus₁ lPlus₁ cMinus₁ cPlus₁ : ℝ → ℝ)
    {u₀ w₀ θₓ : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hu₀ : ∀ s, DifferentiableAt ℝ u₀ s)
    (hθₓ : ∀ s, DifferentiableAt ℝ θₓ s)
    (hK0 : ∀ s, K p (updateCoord p 0 s) = K₁ (p 0) s)
    (hlM0 : lMinus 0 p = lMinus₁ (p 0))
    (hlP0 : lPlus 0 p = lPlus₁ (p 0))
    (hcM0 : cMinus 0 p = cMinus₁ (p 0))
    (hcP0 : cPlus 0 p = cPlus₁ (p 0))
    (hIntuM : IntervalIntegrable (fun s ↦ K₁ (p 0) s * deriv u₀ s) volume
      (p 0 - lMinus₁ (p 0)) (p 0))
    (hIntuP : IntervalIntegrable (fun s ↦ K₁ (p 0) s * deriv u₀ s) volume
      (p 0) (p 0 + lPlus₁ (p 0)))
    (hIntθM : IntervalIntegrable (fun s ↦ K₁ (p 0) s * deriv θₓ s) volume
      (p 0 - lMinus₁ (p 0)) (p 0))
    (hIntθP : IntervalIntegrable (fun s ↦ K₁ (p 0) s * deriv θₓ s) volume
      (p 0) (p 0 + lPlus₁ (p 0)))
    (hcM2 : cMinus 2 = frameInvMultiplierMinus K (lMinus 2) 2)
    (hcP2 : cPlus 2 = frameInvMultiplierPlus K (lPlus 2) 2)
    (hMinus2 : (∫ s in (p 2 - lMinus 2 p)..(p 2), K p (updateCoord p 2 s)) ≠ 0)
    (hPlus2 : (∫ s in (p 2)..(p 2 + lPlus 2 p), K p (updateCoord p 2 s)) ≠ 0) :
    nonlocalEnergyDensity (uniaxialBeamElasticity E G κ_s) K lMinus lPlus cMinus cPlus
        (timoshenkoDisplacement u₀ w₀ θₓ) p =
      timoshenko3DEnergyDensity E G κ_s
        (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ u₀)
        (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ w₀)
        (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ θₓ)
        θₓ (p 0) (p 2) := by
  have hD_eq : ∀ f : ℝ → ℝ,
      nonlocalPartDeriv K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0) 0 (fun y ↦ f (y 0)) p =
        beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ f (p 0) := fun f ↦ by
    rw [nonlocalPartDeriv_def, beamNonlocalDeriv_def, hlM0, hlP0, hcM0, hcP0]
    have hcd : ∀ s : ℝ, K p (updateCoord p 0 s) * coordDeriv 0 (fun y ↦ f (y 0))
          (updateCoord p 0 s) = K₁ (p 0) s * deriv f s := fun s ↦ by
      rw [hK0 s]; simp [coordDeriv_def]
    simp_rw [hcd]
  have hInt3uM : IntervalIntegrable
      (fun s ↦ K p (updateCoord p 0 s) * coordDeriv 0 (fun y ↦ u₀ (y 0)) (updateCoord p 0 s))
      volume (p 0 - lMinus 0 p) (p 0) := by
    rw [hlM0]
    exact hIntuM.congr fun s _ ↦ by rw [hK0 s]; simp [coordDeriv_def]
  have hInt3uP : IntervalIntegrable
      (fun s ↦ K p (updateCoord p 0 s) * coordDeriv 0 (fun y ↦ u₀ (y 0)) (updateCoord p 0 s))
      volume (p 0) (p 0 + lPlus 0 p) := by
    rw [hlP0]
    exact hIntuP.congr fun s _ ↦ by rw [hK0 s]; simp [coordDeriv_def]
  have hInt3θM : IntervalIntegrable
      (fun s ↦ K p (updateCoord p 0 s) * coordDeriv 0 (fun y ↦ θₓ (y 0)) (updateCoord p 0 s))
      volume (p 0 - lMinus 0 p) (p 0) := by
    rw [hlM0]
    exact hIntθM.congr fun s _ ↦ by rw [hK0 s]; simp [coordDeriv_def]
  have hInt3θP : IntervalIntegrable
      (fun s ↦ K p (updateCoord p 0 s) * coordDeriv 0 (fun y ↦ θₓ (y 0)) (updateCoord p 0 s))
      volume (p 0) (p 0 + lPlus 0 p) := by
    rw [hlP0]
    exact hIntθP.congr fun s _ ↦ by rw [hK0 s]; simp [coordDeriv_def]
  have h00 := nonlocalStrain_timoshenko_00 K lMinus lPlus cMinus cPlus
    (u₀ := u₀) (w₀ := w₀) (θₓ := θₓ) hu₀ hθₓ hInt3uM hInt3uP hInt3θM hInt3θP
  have h02 := two_mul_nonlocalStrain_timoshenko_02 K lMinus lPlus cMinus cPlus u₀ w₀ θₓ
    hcM2 hcP2 hMinus2 hPlus2
  rw [hD_eq u₀, hD_eq θₓ] at h00
  rw [hD_eq w₀] at h02
  rw [nonlocalEnergyDensity_def,
    hookeStoredEnergy_uniaxialBeamElasticity E G κ_s
      (isSymm_nonlocalStrain K lMinus lPlus cMinus cPlus (timoshenkoDisplacement u₀ w₀ θₓ) p),
    h00, h02, timoshenko3DEnergyDensity]

/-- Full 3D-to-beam total strain-energy bridge: over the 3D rectangular beam box
`[0, L_b] × [-b_b / 2, b_b / 2] × [-h_b / 2, h_b / 2]`, `nonlocalTotalEnergy` of
`timoshenkoDisplacement` under `uniaxialBeamElasticity` equals `timoshenkoBeamEnergy`. -/
theorem nonlocalTotalEnergy_timoshenkoDisplacement_eq
    {E G κ_s L_b b_b h_b : ℝ} (hL : 0 ≤ L_b) (hb : 0 ≤ b_b) (hh : 0 ≤ h_b)
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (K₁ : ℝ → ℝ → ℝ) (lMinus₁ lPlus₁ cMinus₁ cPlus₁ : ℝ → ℝ)
    {u₀ w₀ θₓ : ℝ → ℝ}
    (hu₀ : ∀ s, DifferentiableAt ℝ u₀ s)
    (hθₓ : ∀ s, DifferentiableAt ℝ θₓ s)
    (hK0 : ∀ p ∈ timoshenkoBeamBox L_b b_b h_b, ∀ s, K p (updateCoord p 0 s) = K₁ (p 0) s)
    (hlM0 : ∀ p ∈ timoshenkoBeamBox L_b b_b h_b, lMinus 0 p = lMinus₁ (p 0))
    (hlP0 : ∀ p ∈ timoshenkoBeamBox L_b b_b h_b, lPlus 0 p = lPlus₁ (p 0))
    (hcM0 : ∀ p ∈ timoshenkoBeamBox L_b b_b h_b, cMinus 0 p = cMinus₁ (p 0))
    (hcP0 : ∀ p ∈ timoshenkoBeamBox L_b b_b h_b, cPlus 0 p = cPlus₁ (p 0))
    (hIntuM : ∀ x ∈ Set.Icc (0 : ℝ) L_b,
      IntervalIntegrable (fun s ↦ K₁ x s * deriv u₀ s) volume (x - lMinus₁ x) x)
    (hIntuP : ∀ x ∈ Set.Icc (0 : ℝ) L_b,
      IntervalIntegrable (fun s ↦ K₁ x s * deriv u₀ s) volume x (x + lPlus₁ x))
    (hIntθM : ∀ x ∈ Set.Icc (0 : ℝ) L_b,
      IntervalIntegrable (fun s ↦ K₁ x s * deriv θₓ s) volume (x - lMinus₁ x) x)
    (hIntθP : ∀ x ∈ Set.Icc (0 : ℝ) L_b,
      IntervalIntegrable (fun s ↦ K₁ x s * deriv θₓ s) volume x (x + lPlus₁ x))
    (hcM2 : cMinus 2 = frameInvMultiplierMinus K (lMinus 2) 2)
    (hcP2 : cPlus 2 = frameInvMultiplierPlus K (lPlus 2) 2)
    (hMinus2 : ∀ p ∈ timoshenkoBeamBox L_b b_b h_b,
      (∫ s in (p 2 - lMinus 2 p)..(p 2), K p (updateCoord p 2 s)) ≠ 0)
    (hPlus2 : ∀ p ∈ timoshenkoBeamBox L_b b_b h_b,
      (∫ s in (p 2)..(p 2 + lPlus 2 p), K p (updateCoord p 2 s)) ≠ 0)
    (hEnergyInt : IntegrableOn
      (fun p ↦ nonlocalEnergyDensity (uniaxialBeamElasticity E G κ_s) K lMinus lPlus cMinus cPlus
        (timoshenkoDisplacement u₀ w₀ θₓ) p)
      (timoshenkoBeamBox L_b b_b h_b) volume) :
    nonlocalTotalEnergy (uniaxialBeamElasticity E G κ_s) K lMinus lPlus cMinus cPlus
        (timoshenkoBeamBox L_b b_b h_b) (timoshenkoDisplacement u₀ w₀ θₓ) =
      timoshenkoBeamEnergy E G κ_s L_b b_b h_b
        (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ u₀)
        (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ w₀)
        (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ θₓ)
        θₓ := by
  rw [nonlocalTotalEnergy_def, timoshenkoBeamBox_def,
    setIntegral_box3_eq_iterated hL (by linarith) (by linarith) hEnergyInt,
    ← timoshenko3DStrainEnergy_eq_timoshenkoBeamEnergy, timoshenko3DStrainEnergy]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le hL] at hx
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le (by linarith : -b_b / 2 ≤ b_b / 2)] at hy
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [Set.uIcc_of_le (by linarith : -h_b / 2 ≤ h_b / 2)] at hz
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y, z]
  have hpMem : p ∈ timoshenkoBeamBox L_b b_b h_b := ⟨hx, hy, hz⟩
  have hp0 : p 0 = x := rfl
  have hp2 : p 2 = z := rfl
  simpa only [hp0, hp2] using nonlocalEnergyDensity_timoshenkoDisplacement_eq E G κ_s
    K lMinus lPlus cMinus cPlus K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ hu₀ hθₓ
    (hK0 p hpMem) (hlM0 p hpMem) (hlP0 p hpMem) (hcM0 p hpMem) (hcP0 p hpMem)
    (hp0 ▸ hIntuM x hx) (hp0 ▸ hIntuP x hx) (hp0 ▸ hIntθM x hx) (hp0 ▸ hIntθP x hx)
    hcM2 hcP2 (hMinus2 p hpMem) (hPlus2 p hpMem)

/-- External work `V_{\text{beam}}` on a Timoshenko beam (Eq. (41), `Main.tex:479`). -/
noncomputable def timoshenko3DExternalWork (L_b b_b h_b : ℝ)
    (Fₓ F_z M_θₓ u₀ w₀ θₓ : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L_b, ∫ _y in (-b_b / 2)..(b_b / 2), ∫ _z in (-h_b / 2)..(h_b / 2),
    (Fₓ x * u₀ x + F_z x * w₀ x + M_θₓ x * θₓ x)

/-- Through-thickness reduction of the Timoshenko beam external work `V_{\text{beam}}`. -/
theorem timoshenko3DExternalWork_eq (L_b b_b h_b : ℝ) (Fₓ F_z M_θₓ u₀ w₀ θₓ : ℝ → ℝ) :
    timoshenko3DExternalWork L_b b_b h_b Fₓ F_z M_θₓ u₀ w₀ θₓ =
      rectBeamArea b_b h_b *
        ∫ x in (0 : ℝ)..L_b, (Fₓ x * u₀ x + F_z x * w₀ x + M_θₓ x * θₓ x) := by
  rw [timoshenko3DExternalWork]
  simp_rw [integral_symm_const_beam, intervalIntegral.integral_const_mul]
  dsimp [rectBeamArea]; ring

/-- Euler–Bernoulli beam strain-energy recovery when the transverse shear strain vanishes
(`θₓ = \overline{D}_x w₀`). -/
theorem timoshenkoBeamEnergy_eulerBernoulli_recovery (E G κ_s L_b b_b h_b : ℝ)
    (Dₓu₀ Dₓw₀ Dₓθₓ : ℝ → ℝ) :
    timoshenkoBeamEnergy E G κ_s L_b b_b h_b Dₓu₀ Dₓw₀ Dₓθₓ Dₓw₀ =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L_b,
        (E * rectBeamArea b_b h_b * (Dₓu₀ x) ^ 2 +
          E * rectBeamInertia b_b h_b * (Dₓθₓ x) ^ 2) := by
  dsimp [timoshenkoBeamEnergy]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]

/-- Cantilever beam admissible subspace `u₀(0) = w₀(0) = θₓ(0) = 0`. -/
def cantileverBeamSubspace : Submodule ℝ ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) where
  carrier := {q | q.1 0 = 0 ∧ q.2.1 0 = 0 ∧ q.2.2 0 = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
  smul_mem' c {a} ha := ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩

@[simp, grind =] theorem mem_cantileverBeamSubspace_iff
    {q : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)} :
    q ∈ cantileverBeamSubspace ↔ q.1 0 = 0 ∧ q.2.1 0 = 0 ∧ q.2.2 0 = 0 := Iff.rfl

/-- Simply-supported beam admissible subspace `u₀(0) = w₀(0) = w₀(L_b) = 0`. -/
def simplySupportedBeamSubspace (L_b : ℝ) :
    Submodule ℝ ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) where
  carrier := {q | q.1 0 = 0 ∧ q.2.1 0 = 0 ∧ q.2.1 L_b = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
  smul_mem' c {a} ha := ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩

@[simp, grind =] theorem mem_simplySupportedBeamSubspace_iff {L_b : ℝ}
    {q : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)} :
    q ∈ simplySupportedBeamSubspace L_b ↔ q.1 0 = 0 ∧ q.2.1 0 = 0 ∧ q.2.1 L_b = 0 := Iff.rfl

/-- Nonlocal Timoshenko beam strain energy functional on `(u₀, w₀, θₓ)`. -/
noncomputable def nonlocalTimoshenkoEnergy (E G κ_s L_b b_b h_b : ℝ)
    (K₁ : ℝ → ℝ → ℝ) (lMinus₁ lPlus₁ cMinus₁ cPlus₁ : ℝ → ℝ)
    (q : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) : ℝ :=
  timoshenkoBeamEnergy E G κ_s L_b b_b h_b
    (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.1)
    (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.2.1)
    (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.2.2)
    q.2.2

/-- Unconditional nonnegativity of `nonlocalTimoshenkoEnergy` for `E, G, κ_s, L_b, b_b, h_b ≥ 0`,
without requiring kernel symmetry. -/
theorem nonlocalTimoshenkoEnergy_nonneg {E G κ_s L_b b_b h_b : ℝ}
    (hE : 0 ≤ E) (hG : 0 ≤ G) (hκ : 0 ≤ κ_s)
    (hL : 0 ≤ L_b) (hb : 0 ≤ b_b) (hh : 0 ≤ h_b)
    (K₁ : ℝ → ℝ → ℝ) (lMinus₁ lPlus₁ cMinus₁ cPlus₁ : ℝ → ℝ)
    (q : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) :
    0 ≤ nonlocalTimoshenkoEnergy E G κ_s L_b b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q := by
  rw [nonlocalTimoshenkoEnergy, timoshenkoBeamEnergy]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL fun x _ ↦ ?_)
  have hA : 0 ≤ rectBeamArea b_b h_b := mul_nonneg hb hh
  have hI : 0 ≤ rectBeamInertia b_b h_b := by dsimp [rectBeamInertia]; positivity
  positivity

/-- Pointwise axial-bending-shear integrand `2 * U_{\text{beam}}(x)` of the nonlocal Timoshenko
beam strain energy. -/
noncomputable def timoshenkoIntegrand (E G κ_s b_b h_b : ℝ)
    (K₁ : ℝ → ℝ → ℝ) (lMinus₁ lPlus₁ cMinus₁ cPlus₁ : ℝ → ℝ)
    (q : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) (x : ℝ) : ℝ :=
  E * rectBeamArea b_b h_b *
      (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.1 x) ^ 2 +
    E * rectBeamInertia b_b h_b *
      (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.2.2 x) ^ 2 +
    κ_s * G * rectBeamArea b_b h_b *
      (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.2.1 x - q.2.2 x) ^ 2

theorem timoshenkoIntegrand_def (E G κ_s b_b h_b : ℝ)
    (K₁ : ℝ → ℝ → ℝ) (lMinus₁ lPlus₁ cMinus₁ cPlus₁ : ℝ → ℝ)
    (q : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) (x : ℝ) :
    timoshenkoIntegrand E G κ_s b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q x =
      E * rectBeamArea b_b h_b *
          (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.1 x) ^ 2 +
        E * rectBeamInertia b_b h_b *
          (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.2.2 x) ^ 2 +
        κ_s * G * rectBeamArea b_b h_b *
          (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.2.1 x - q.2.2 x) ^ 2 := by rfl

private lemma intervalIntegrable_beam_smul {K₁ : ℝ → ℝ → ℝ} {a b : ℝ}
    {f : ℝ → ℝ} (c x : ℝ)
    (hi : IntervalIntegrable (fun s ↦ K₁ x s * deriv f s) volume a b) :
    IntervalIntegrable (fun s ↦ K₁ x s * deriv (c • f) s) volume a b := by
  have hfn : (fun s ↦ K₁ x s * deriv (c • f) s) = fun s ↦ c * (K₁ x s * deriv f s) :=
    funext fun s ↦ by
      change K₁ x s * deriv (fun t ↦ c * f t) s = _
      rw [deriv_const_mul_field c]; ring
  rw [hfn]; exact hi.const_mul c

/-- Convexity of `nonlocalTimoshenkoEnergy` on any convex set `S` of differentiable beam states
with interval-integrable nonlocal derivatives and integrable energy density on `0..L_b`,
without requiring kernel symmetry. -/
theorem convexOn_nonlocalTimoshenkoEnergy {E G κ_s L_b b_b h_b : ℝ}
    (hE : 0 ≤ E) (hG : 0 ≤ G) (hκ : 0 ≤ κ_s)
    (hL : 0 ≤ L_b) (hb_w : 0 ≤ b_b) (hh : 0 ≤ h_b)
    (K₁ : ℝ → ℝ → ℝ) (lMinus₁ lPlus₁ cMinus₁ cPlus₁ : ℝ → ℝ)
    {S : Set ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ))} (hS : Convex ℝ S)
    (hDiff : ∀ q ∈ S, ∀ s : ℝ,
      DifferentiableAt ℝ q.1 s ∧ DifferentiableAt ℝ q.2.1 s ∧ DifferentiableAt ℝ q.2.2 s)
    (hIntM : ∀ q ∈ S, ∀ x ∈ Set.Icc (0 : ℝ) L_b,
      IntervalIntegrable (fun s ↦ K₁ x s * deriv q.1 s) volume (x - lMinus₁ x) x ∧
      IntervalIntegrable (fun s ↦ K₁ x s * deriv q.2.1 s) volume (x - lMinus₁ x) x ∧
      IntervalIntegrable (fun s ↦ K₁ x s * deriv q.2.2 s) volume (x - lMinus₁ x) x)
    (hIntP : ∀ q ∈ S, ∀ x ∈ Set.Icc (0 : ℝ) L_b,
      IntervalIntegrable (fun s ↦ K₁ x s * deriv q.1 s) volume x (x + lPlus₁ x) ∧
      IntervalIntegrable (fun s ↦ K₁ x s * deriv q.2.1 s) volume x (x + lPlus₁ x) ∧
      IntervalIntegrable (fun s ↦ K₁ x s * deriv q.2.2 s) volume x (x + lPlus₁ x))
    (hEnergyInt : ∀ q ∈ S,
      IntervalIntegrable (timoshenkoIntegrand E G κ_s b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q)
        volume 0 L_b) :
    ConvexOn ℝ S
      (nonlocalTimoshenkoEnergy E G κ_s L_b b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁) := by
  refine ⟨hS, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩
  have hA : 0 ≤ rectBeamArea b_b h_b := mul_nonneg hb_w hh
  have hI : 0 ≤ rectBeamInertia b_b h_b := by dsimp [rectBeamInertia]; positivity
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) L_b,
      timoshenkoIntegrand E G κ_s b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ (a • q₁ + b • q₂) x ≤
        a * timoshenkoIntegrand E G κ_s b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q₁ x +
          b * timoshenkoIntegrand E G κ_s b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q₂ x := by
    intro x hx
    have h1 := hIntM q₁ hq₁ x hx; have h2 := hIntM q₂ hq₂ x hx
    have h3 := hIntP q₁ hq₁ x hx; have h4 := hIntP q₂ hq₂ x hx
    have hu : beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ (a • q₁.1 + b • q₂.1) x =
        a * beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q₁.1 x +
          b * beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q₂.1 x := by
      rw [beamNonlocalDeriv_add K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁
        (f := a • q₁.1) (g := b • q₂.1)
        (fun s ↦ (hDiff q₁ hq₁ s).1.const_smul a) (fun s ↦ (hDiff q₂ hq₂ s).1.const_smul b)
        (intervalIntegrable_beam_smul a x h1.1) (intervalIntegrable_beam_smul b x h2.1)
        (intervalIntegrable_beam_smul a x h3.1) (intervalIntegrable_beam_smul b x h4.1),
        beamNonlocalDeriv_smul, beamNonlocalDeriv_smul]
    have hw : beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ (a • q₁.2.1 + b • q₂.2.1) x =
        a * beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q₁.2.1 x +
          b * beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q₂.2.1 x := by
      rw [beamNonlocalDeriv_add K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁
        (f := a • q₁.2.1) (g := b • q₂.2.1)
        (fun s ↦ (hDiff q₁ hq₁ s).2.1.const_smul a) (fun s ↦ (hDiff q₂ hq₂ s).2.1.const_smul b)
        (intervalIntegrable_beam_smul a x h1.2.1) (intervalIntegrable_beam_smul b x h2.2.1)
        (intervalIntegrable_beam_smul a x h3.2.1) (intervalIntegrable_beam_smul b x h4.2.1),
        beamNonlocalDeriv_smul, beamNonlocalDeriv_smul]
    have hθ : beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ (a • q₁.2.2 + b • q₂.2.2) x =
        a * beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q₁.2.2 x +
          b * beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q₂.2.2 x := by
      rw [beamNonlocalDeriv_add K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁
        (f := a • q₁.2.2) (g := b • q₂.2.2)
        (fun s ↦ (hDiff q₁ hq₁ s).2.2.const_smul a) (fun s ↦ (hDiff q₂ hq₂ s).2.2.const_smul b)
        (intervalIntegrable_beam_smul a x h1.2.2) (intervalIntegrable_beam_smul b x h2.2.2)
        (intervalIntegrable_beam_smul a x h3.2.2) (intervalIntegrable_beam_smul b x h4.2.2),
        beamNonlocalDeriv_smul, beamNonlocalDeriv_smul]
    set u₁ := beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q₁.1 x
    set u₂ := beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q₂.1 x
    set t₁ := beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q₁.2.2 x
    set t₂ := beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q₂.2.2 x
    set s₁ := beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q₁.2.1 x - q₁.2.2 x
    set s₂ := beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q₂.2.1 x - q₂.2.2 x
    have hs : beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ (a • q₁.2.1 + b • q₂.2.1) x -
        (a * q₁.2.2 x + b * q₂.2.2 x) = a * s₁ + b * s₂ := by
      rw [hw]; dsimp [s₁, s₂]; ring
    dsimp [timoshenkoIntegrand]
    rw [hu, hθ, hs]
    have d1 := real_sq_convex_defect_beam hab u₁ u₂
    have d2 := real_sq_convex_defect_beam hab t₁ t₂
    have d3 := real_sq_convex_defect_beam hab s₁ s₂
    have hnn : 0 ≤ a * b *
        (E * rectBeamArea b_b h_b * (u₁ - u₂) ^ 2 +
          E * rectBeamInertia b_b h_b * (t₁ - t₂) ^ 2 +
          κ_s * G * rectBeamArea b_b h_b * (s₁ - s₂) ^ 2) := by positivity
    nlinarith [mul_nonneg hE hA, mul_nonneg hE hI, mul_nonneg (mul_nonneg hκ hG) hA]
  have hm := intervalIntegral.integral_mono_on hL (hEnergyInt _ (hS hq₁ hq₂ ha hb hab))
    (((hEnergyInt q₁ hq₁).const_mul a).add ((hEnergyInt q₂ hq₂).const_mul b)) hpt
  rw [intervalIntegral.integral_add ((hEnergyInt q₁ hq₁).const_mul a)
    ((hEnergyInt q₂ hq₂).const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
  simp only [nonlocalTimoshenkoEnergy, timoshenkoBeamEnergy, smul_eq_mul]
  change (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L_b,
      timoshenkoIntegrand E G κ_s b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ (a • q₁ + b • q₂) x ≤
    a * ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L_b,
      timoshenkoIntegrand E G κ_s b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q₁ x) +
    b * ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L_b,
      timoshenkoIntegrand E G κ_s b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q₂ x)
  linarith

/-- Total potential energy `Π_{\text{beam}} - V_{\text{beam}}` of the nonlocal Timoshenko beam. -/
noncomputable def nonlocalTimoshenkoPotential (E G κ_s L_b b_b h_b : ℝ)
    (K₁ : ℝ → ℝ → ℝ) (lMinus₁ lPlus₁ cMinus₁ cPlus₁ : ℝ → ℝ)
    (Fₓ F_z M_θₓ : ℝ → ℝ) (q : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) : ℝ :=
  nonlocalTimoshenkoEnergy E G κ_s L_b b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q -
    timoshenko3DExternalWork L_b b_b h_b Fₓ F_z M_θₓ q.1 q.2.1 q.2.2

/-- Weak first variation `δ(Π_{\text{beam}} - V_{\text{beam}})(q; δq)` of the nonlocal
Timoshenko beam potential energy. -/
noncomputable def timoshenkoFirstVariation (E G κ_s L_b b_b h_b : ℝ)
    (K₁ : ℝ → ℝ → ℝ) (lMinus₁ lPlus₁ cMinus₁ cPlus₁ : ℝ → ℝ)
    (Fₓ F_z M_θₓ : ℝ → ℝ) (q δq : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) : ℝ :=
  (∫ x in (0 : ℝ)..L_b,
      (E * rectBeamArea b_b h_b *
          beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.1 x *
          beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ δq.1 x +
        E * rectBeamInertia b_b h_b *
          beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.2.2 x *
          beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ δq.2.2 x +
        κ_s * G * rectBeamArea b_b h_b *
          (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.2.1 x - q.2.2 x) *
          (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ δq.2.1 x - δq.2.2 x))) -
    rectBeamArea b_b h_b *
      ∫ x in (0 : ℝ)..L_b, (Fₓ x * δq.1 x + F_z x * δq.2.1 x + M_θₓ x * δq.2.2 x)

/-- Gateaux directional derivative of `nonlocalTimoshenkoPotential` at `q` along `δq`, yielding
the weak variational governing equation `timoshenkoFirstVariation ... q δq = 0`. -/
theorem hasDerivAt_nonlocalTimoshenkoPotential {E G κ_s L_b b_b h_b : ℝ}
    (K₁ : ℝ → ℝ → ℝ) (lMinus₁ lPlus₁ cMinus₁ cPlus₁ : ℝ → ℝ)
    (Fₓ F_z M_θₓ : ℝ → ℝ) (q δq : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ))
    (hDiffq : ∀ s : ℝ,
      DifferentiableAt ℝ q.1 s ∧ DifferentiableAt ℝ q.2.1 s ∧ DifferentiableAt ℝ q.2.2 s)
    (hDiffδ : ∀ s : ℝ,
      DifferentiableAt ℝ δq.1 s ∧ DifferentiableAt ℝ δq.2.1 s ∧ DifferentiableAt ℝ δq.2.2 s)
    (hIntqM : ∀ x ∈ Set.uIcc (0 : ℝ) L_b,
      IntervalIntegrable (fun s ↦ K₁ x s * deriv q.1 s) volume (x - lMinus₁ x) x ∧
      IntervalIntegrable (fun s ↦ K₁ x s * deriv q.2.1 s) volume (x - lMinus₁ x) x ∧
      IntervalIntegrable (fun s ↦ K₁ x s * deriv q.2.2 s) volume (x - lMinus₁ x) x)
    (hIntqP : ∀ x ∈ Set.uIcc (0 : ℝ) L_b,
      IntervalIntegrable (fun s ↦ K₁ x s * deriv q.1 s) volume x (x + lPlus₁ x) ∧
      IntervalIntegrable (fun s ↦ K₁ x s * deriv q.2.1 s) volume x (x + lPlus₁ x) ∧
      IntervalIntegrable (fun s ↦ K₁ x s * deriv q.2.2 s) volume x (x + lPlus₁ x))
    (hIntδM : ∀ x ∈ Set.uIcc (0 : ℝ) L_b,
      IntervalIntegrable (fun s ↦ K₁ x s * deriv δq.1 s) volume (x - lMinus₁ x) x ∧
      IntervalIntegrable (fun s ↦ K₁ x s * deriv δq.2.1 s) volume (x - lMinus₁ x) x ∧
      IntervalIntegrable (fun s ↦ K₁ x s * deriv δq.2.2 s) volume (x - lMinus₁ x) x)
    (hIntδP : ∀ x ∈ Set.uIcc (0 : ℝ) L_b,
      IntervalIntegrable (fun s ↦ K₁ x s * deriv δq.1 s) volume x (x + lPlus₁ x) ∧
      IntervalIntegrable (fun s ↦ K₁ x s * deriv δq.2.1 s) volume x (x + lPlus₁ x) ∧
      IntervalIntegrable (fun s ↦ K₁ x s * deriv δq.2.2 s) volume x (x + lPlus₁ x))
    (hIntEq : IntervalIntegrable
      (timoshenkoIntegrand E G κ_s b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q) volume 0 L_b)
    (hIntEδ : IntervalIntegrable
      (timoshenkoIntegrand E G κ_s b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ δq) volume 0 L_b)
    (hIntCross : IntervalIntegrable (fun x ↦
      E * rectBeamArea b_b h_b *
        beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.1 x *
        beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ δq.1 x +
      E * rectBeamInertia b_b h_b *
        beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.2.2 x *
        beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ δq.2.2 x +
      κ_s * G * rectBeamArea b_b h_b *
        (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.2.1 x - q.2.2 x) *
        (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ δq.2.1 x - δq.2.2 x)) volume 0 L_b)
    (hIntWorkq : IntervalIntegrable
      (fun x ↦ Fₓ x * q.1 x + F_z x * q.2.1 x + M_θₓ x * q.2.2 x) volume 0 L_b)
    (hIntWorkδ : IntervalIntegrable
      (fun x ↦ Fₓ x * δq.1 x + F_z x * δq.2.1 x + M_θₓ x * δq.2.2 x) volume 0 L_b) :
    HasDerivAt
      (fun ε : ℝ ↦ nonlocalTimoshenkoPotential E G κ_s L_b b_b h_b
        K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ Fₓ F_z M_θₓ (q + ε • δq))
      (timoshenkoFirstVariation E G κ_s L_b b_b h_b
        K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ Fₓ F_z M_θₓ q δq) 0 := by
  set E₀ := nonlocalTimoshenkoEnergy E G κ_s L_b b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q
  set E₂ := nonlocalTimoshenkoEnergy E G κ_s L_b b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ δq
  set B₁ := ∫ x in (0 : ℝ)..L_b,
    (E * rectBeamArea b_b h_b *
        beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.1 x *
        beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ δq.1 x +
      E * rectBeamInertia b_b h_b *
        beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.2.2 x *
        beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ δq.2.2 x +
      κ_s * G * rectBeamArea b_b h_b *
        (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.2.1 x - q.2.2 x) *
        (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ δq.2.1 x - δq.2.2 x))
  set W₀ := timoshenko3DExternalWork L_b b_b h_b Fₓ F_z M_θₓ q.1 q.2.1 q.2.2
  set W₁ := rectBeamArea b_b h_b *
    ∫ x in (0 : ℝ)..L_b, (Fₓ x * δq.1 x + F_z x * δq.2.1 x + M_θₓ x * δq.2.2 x)
  have hpoly : (fun ε : ℝ ↦ nonlocalTimoshenkoPotential E G κ_s L_b b_b h_b
        K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ Fₓ F_z M_θₓ (q + ε • δq)) =
      fun ε : ℝ ↦ (E₀ - W₀) + (B₁ - W₁) * ε + E₂ * ε ^ 2 := funext fun ε ↦ by
    have hEexp : nonlocalTimoshenkoEnergy E G κ_s L_b b_b h_b
        K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ (q + ε • δq) = E₀ + B₁ * ε + E₂ * ε ^ 2 := by
      have hcongr : (∫ x in (0 : ℝ)..L_b,
          timoshenkoIntegrand E G κ_s b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ (q + ε • δq) x) =
          (∫ x in (0 : ℝ)..L_b,
            timoshenkoIntegrand E G κ_s b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q x) +
          (2 * ε) * B₁ +
          ε ^ 2 * ∫ x in (0 : ℝ)..L_b,
            timoshenkoIntegrand E G κ_s b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ δq x := by
        have h1 := intervalIntegral.integral_add hIntEq (hIntCross.const_mul (2 * ε))
        have h2 := intervalIntegral.integral_add
          (hIntEq.add (hIntCross.const_mul (2 * ε))) (hIntEδ.const_mul (ε ^ 2))
        rw [intervalIntegral.integral_const_mul] at h1 h2
        have hpt : ∀ x ∈ Set.uIcc (0 : ℝ) L_b,
            timoshenkoIntegrand E G κ_s b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ (q + ε • δq) x =
              timoshenkoIntegrand E G κ_s b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q x +
                2 * ε *
                  (E * rectBeamArea b_b h_b *
                      beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.1 x *
                      beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ δq.1 x +
                    E * rectBeamInertia b_b h_b *
                      beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.2.2 x *
                      beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ δq.2.2 x +
                    κ_s * G * rectBeamArea b_b h_b *
                      (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.2.1 x - q.2.2 x) *
                      (beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ δq.2.1 x - δq.2.2 x)) +
                ε ^ 2 *
                  timoshenkoIntegrand E G κ_s b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ δq x := by
          intro x hx
          have hu : beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ (q.1 + ε • δq.1) x =
              beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.1 x +
                ε * beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ δq.1 x := by
            rw [beamNonlocalDeriv_add K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁
              (f := q.1) (g := ε • δq.1)
              (fun s ↦ (hDiffq s).1) (fun s ↦ DifferentiableAt.const_smul (hDiffδ s).1 ε)
              (hIntqM x hx).1 (intervalIntegrable_beam_smul ε x (hIntδM x hx).1)
              (hIntqP x hx).1 (intervalIntegrable_beam_smul ε x (hIntδP x hx).1),
              beamNonlocalDeriv_smul]
          have hw : beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ (q.2.1 + ε • δq.2.1) x =
              beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.2.1 x +
                ε * beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ δq.2.1 x := by
            rw [beamNonlocalDeriv_add K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁
              (f := q.2.1) (g := ε • δq.2.1)
              (fun s ↦ (hDiffq s).2.1) (fun s ↦ DifferentiableAt.const_smul (hDiffδ s).2.1 ε)
              (hIntqM x hx).2.1 (intervalIntegrable_beam_smul ε x (hIntδM x hx).2.1)
              (hIntqP x hx).2.1 (intervalIntegrable_beam_smul ε x (hIntδP x hx).2.1),
              beamNonlocalDeriv_smul]
          have hθ : beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ (q.2.2 + ε • δq.2.2) x =
              beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ q.2.2 x +
                ε * beamNonlocalDeriv K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ δq.2.2 x := by
            rw [beamNonlocalDeriv_add K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁
              (f := q.2.2) (g := ε • δq.2.2)
              (fun s ↦ (hDiffq s).2.2) (fun s ↦ DifferentiableAt.const_smul (hDiffδ s).2.2 ε)
              (hIntqM x hx).2.2 (intervalIntegrable_beam_smul ε x (hIntδM x hx).2.2)
              (hIntqP x hx).2.2 (intervalIntegrable_beam_smul ε x (hIntδP x hx).2.2),
              beamNonlocalDeriv_smul]
          dsimp [timoshenkoIntegrand]
          rw [hu, hw, hθ]; ring
        rw [intervalIntegral.integral_congr hpt, h2, h1]
      change (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L_b,
        timoshenkoIntegrand E G κ_s b_b h_b K₁ lMinus₁ lPlus₁ cMinus₁ cPlus₁ (q + ε • δq) x = _
      rw [hcongr]
      dsimp [E₀, E₂, nonlocalTimoshenkoEnergy, timoshenkoBeamEnergy, timoshenkoIntegrand]
      ring
    have hWexp : timoshenko3DExternalWork L_b b_b h_b Fₓ F_z M_θₓ
        (q.1 + ε • δq.1) (q.2.1 + ε • δq.2.1) (q.2.2 + ε • δq.2.2) = W₀ + W₁ * ε := by
      dsimp [W₀, W₁]
      rw [timoshenko3DExternalWork_eq, timoshenko3DExternalWork_eq]
      have hfn : (fun x ↦ Fₓ x * (q.1 + ε • δq.1) x + F_z x * (q.2.1 + ε • δq.2.1) x +
            M_θₓ x * (q.2.2 + ε • δq.2.2) x) =
          fun x ↦ (Fₓ x * q.1 x + F_z x * q.2.1 x + M_θₓ x * q.2.2 x) +
            ε * (Fₓ x * δq.1 x + F_z x * δq.2.1 x + M_θₓ x * δq.2.2 x) := funext fun x ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hfn, intervalIntegral.integral_add hIntWorkq (hIntWorkδ.const_mul ε),
        intervalIntegral.integral_const_mul]; ring
    dsimp [nonlocalTimoshenkoPotential]
    rw [hEexp, hWexp]; ring
  rw [hpoly]
  have hd : HasDerivAt (fun ε : ℝ ↦ (E₀ - W₀) + (B₁ - W₁) * ε + E₂ * ε ^ 2)
      ((B₁ - W₁) * 1 + E₂ * (2 * 0 ^ (2 - 1))) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul (B₁ - W₁)).const_add (E₀ - W₀)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul E₂)
  simpa [timoshenkoFirstVariation, B₁, W₁] using hd

end TimoshenkoBeamEnergyAndVariational

/-! ### Section 7.1: Interaction-Strength Function `g(l₀)` Analysis (Eq. 42) -/

section InteractionStrengthAnalysis

/-- Nonlocal exponential interaction-strength function `g(l₀) = l₀⁻¹ exp(-d₀ / l₀)`
between two material points separated by distance `d₀` (Eq. (42), `Main.tex:507`). -/
noncomputable def expInteractionStrength (d₀ l₀ : ℝ) : ℝ :=
  l₀⁻¹ * Real.exp (-d₀ / l₀)

theorem expInteractionStrength_def (d₀ l₀ : ℝ) :
    expInteractionStrength d₀ l₀ = l₀⁻¹ * Real.exp (-d₀ / l₀) := by rfl

@[simp, grind =] theorem expInteractionStrength_apply (d₀ l₀ : ℝ) :
    expInteractionStrength d₀ l₀ = l₀⁻¹ * Real.exp (-d₀ / l₀) := by rfl

/-- `g(l₀) > 0` for every `l₀ > 0`. -/
theorem expInteractionStrength_pos (d₀ : ℝ) {l₀ : ℝ} (hl₀ : 0 < l₀) :
    0 < expInteractionStrength d₀ l₀ :=
  mul_pos (inv_pos.mpr hl₀) (Real.exp_pos _)

/-- Exact derivative `g'(l₀) = l₀⁻³ (d₀ - l₀) exp(-d₀ / l₀)` for `l₀ ≠ 0`. -/
theorem hasDerivAt_expInteractionStrength (d₀ : ℝ) {l₀ : ℝ} (hl₀ : l₀ ≠ 0) :
    HasDerivAt (expInteractionStrength d₀)
      (l₀ ^ (-3 : ℤ) * (d₀ - l₀) * Real.exp (-d₀ / l₀)) l₀ := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(l₀ ^ 2)⁻¹) l₀ := hasDerivAt_inv hl₀
  have hd2 : HasDerivAt (fun t : ℝ ↦ -d₀ / t) (d₀ / l₀ ^ 2) l₀ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hl₀).const_mul (-d₀)
  have hd3 : HasDerivAt (fun t : ℝ ↦ Real.exp (-d₀ / t))
      (Real.exp (-d₀ / l₀) * (d₀ / l₀ ^ 2)) l₀ :=
    (Real.hasDerivAt_exp (-d₀ / l₀)).comp l₀ hd2
  refine (hd1.mul hd3).congr_deriv ?_
  rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast]
  field_simp [hl₀]; ring

/-- `g(l₀)` is strictly increasing on `(0, d₀)` when `d₀ > 0`. -/
theorem strictMonoOn_expInteractionStrength {d₀ : ℝ} (_hd₀ : 0 < d₀) :
    StrictMonoOn (expInteractionStrength d₀) (Set.Ioo 0 d₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 d₀) ?_ ?_
  · exact ContinuousOn.mul (continuousOn_inv₀.mono fun x hx ↦ hx.1.ne')
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun x hx ↦ hx.1.ne'))
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_expInteractionStrength d₀ hx.1.ne').deriv]
    exact mul_pos (mul_pos (zpow_pos hx.1 (-3)) (sub_pos.mpr hx.2)) (Real.exp_pos _)

/-- `g(l₀)` is strictly decreasing on `(d₀, ∞)` when `d₀ > 0`. -/
theorem strictAntiOn_expInteractionStrength {d₀ : ℝ} (hd₀ : 0 < d₀) :
    StrictAntiOn (expInteractionStrength d₀) (Set.Ioi d₀) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi d₀) ?_ ?_
  · exact ContinuousOn.mul (continuousOn_inv₀.mono fun x hx ↦ (hd₀.trans hx).ne')
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun x hx ↦ (hd₀.trans hx).ne'))
  · intro x hx
    rw [interior_Ioi] at hx
    have hx0 : 0 < x := hd₀.trans hx
    rw [(hasDerivAt_expInteractionStrength d₀ hx0.ne').deriv]
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (zpow_pos hx0 (-3)) (sub_neg.mpr hx)) (Real.exp_pos _)

/-- Evaluation of `g` at its peak `l₀ = d₀`: `g(d₀) = (e * d₀)⁻¹`. -/
theorem expInteractionStrength_self {d₀ : ℝ} (hd₀ : d₀ ≠ 0) :
    expInteractionStrength d₀ d₀ = (Real.exp 1 * d₀)⁻¹ := by
  rw [expInteractionStrength_def, neg_div, div_self hd₀, Real.exp_neg, ← mul_inv, mul_comm]

/-- Global upper bound `g(l₀) ≤ g(d₀)` for all `l₀ > 0` when `d₀ > 0`. -/
theorem expInteractionStrength_le_self {d₀ l₀ : ℝ} (hd₀ : 0 < d₀) (hl₀ : 0 < l₀) :
    expInteractionStrength d₀ l₀ ≤ expInteractionStrength d₀ d₀ := by
  rcases lt_trichotomy l₀ d₀ with hlt | rfl | hgt
  · have hmono := monotoneOn_of_deriv_nonneg (f := expInteractionStrength d₀) (convex_Icc l₀ d₀)
      (ContinuousOn.mul (continuousOn_inv₀.mono fun x hx ↦ (hl₀.trans_le hx.1).ne')
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.div continuousOn_id fun x hx ↦ (hl₀.trans_le hx.1).ne')))
      (fun x hx ↦ (hasDerivAt_expInteractionStrength d₀
        (hl₀.trans_le (interior_subset hx).1).ne').differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hasDerivAt_expInteractionStrength d₀ (hl₀.trans hx.1).ne').deriv]
        exact mul_nonneg (mul_nonneg (zpow_nonneg (hl₀.trans hx.1).le (-3))
          (sub_nonneg.mpr hx.2.le)) (Real.exp_pos _).le)
    exact hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
  · exact le_rfl
  · have hanti := antitoneOn_of_deriv_nonpos (f := expInteractionStrength d₀) (convex_Icc d₀ l₀)
      (ContinuousOn.mul (continuousOn_inv₀.mono fun x hx ↦ (hd₀.trans_le hx.1).ne')
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.div continuousOn_id fun x hx ↦ (hd₀.trans_le hx.1).ne')))
      (fun x hx ↦ (hasDerivAt_expInteractionStrength d₀
        (hd₀.trans_le (interior_subset hx).1).ne').differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hasDerivAt_expInteractionStrength d₀ (hd₀.trans hx.1).ne').deriv]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (zpow_nonneg (hd₀.trans hx.1).le (-3))
            (sub_nonpos.mpr hx.1.le)) (Real.exp_pos _).le)
    exact hanti ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le

/-- Unique global maximum characterization: for `d₀ > 0` and `l₀ > 0`,
`g(l₀) = g(d₀)` if and only if `l₀ = d₀`. -/
theorem expInteractionStrength_eq_self_iff {d₀ l₀ : ℝ} (hd₀ : 0 < d₀) (hl₀ : 0 < l₀) :
    expInteractionStrength d₀ l₀ = expInteractionStrength d₀ d₀ ↔ l₀ = d₀ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  rcases lt_trichotomy l₀ d₀ with hlt | rfl | hgt
  · exfalso
    set m := (l₀ + d₀) / 2
    have hm0 : 0 < m := by dsimp [m]; linarith
    have h1 : expInteractionStrength d₀ l₀ < expInteractionStrength d₀ m :=
      strictMonoOn_expInteractionStrength hd₀ ⟨hl₀, hlt⟩
        ⟨hm0, by dsimp [m]; linarith⟩ (by dsimp [m]; linarith)
    have h2 := expInteractionStrength_le_self hd₀ hm0
    linarith
  · rfl
  · exfalso
    set m := (d₀ + l₀) / 2
    have hm0 : 0 < m := by dsimp [m]; linarith
    have h1 : expInteractionStrength d₀ l₀ < expInteractionStrength d₀ m :=
      strictAntiOn_expInteractionStrength hd₀ (by dsimp [m]; linarith : d₀ < m)
        hgt (by dsimp [m]; linarith)
    have h2 := expInteractionStrength_le_self hd₀ hm0
    linarith

/-- Small-scale limit `lim_{l₀ → 0⁺} g(l₀) = 0` for `d₀ > 0`. -/
theorem tendsto_expInteractionStrength_nhdsGT_zero {d₀ : ℝ} (hd₀ : 0 < d₀) :
    Tendsto (expInteractionStrength d₀) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun l₀ : ℝ ↦ (2 / d₀ ^ 2) * l₀) :=
    continuous_const.mul continuous_id
  have hupper : Tendsto (fun l₀ : ℝ ↦ (2 / d₀ ^ 2) * l₀) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun l₀ : ℝ ↦ (2 / d₀ ^ 2) * l₀) (𝓝 0) (𝓝 ((2 / d₀ ^ 2) * 0)) :=
      hcont.tendsto 0
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with l₀ hl₀
    exact (expInteractionStrength_pos d₀ hl₀).le
  · filter_upwards [self_mem_nhdsWithin] with l₀ hl₀
    have ht : 0 < d₀ / l₀ := div_pos hd₀ hl₀
    have hquad : (d₀ / l₀) ^ 2 / 2 ≤ Real.exp (d₀ / l₀) := by
      have h1 := Real.sum_le_exp_of_nonneg ht.le 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
        pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat] at h1
      linarith
    have hexp_le : Real.exp (-d₀ / l₀) ≤ 2 * l₀ ^ 2 / d₀ ^ 2 := by
      rw [neg_div, Real.exp_neg]
      have hposq : 0 < (d₀ / l₀) ^ 2 / 2 := by positivity
      exact (inv_anti₀ hposq hquad).trans_eq (by field_simp [hd₀.ne', hl₀.ne'])
    calc expInteractionStrength d₀ l₀ = l₀⁻¹ * Real.exp (-d₀ / l₀) := rfl
      _ ≤ l₀⁻¹ * (2 * l₀ ^ 2 / d₀ ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr hl₀.le)
      _ = (2 / d₀ ^ 2) * l₀ := by field_simp [hd₀.ne', hl₀.ne']

/-- Large-scale limit `lim_{l₀ → ∞} g(l₀) = 0` for `d₀ ≥ 0`. -/
theorem tendsto_expInteractionStrength_atTop (d₀ : ℝ) (hd₀ : 0 ≤ d₀) :
    Tendsto (expInteractionStrength d₀) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with l₀ hl₀
    exact (expInteractionStrength_pos d₀ hl₀).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with l₀ hl₀
    have hexp : Real.exp (-d₀ / l₀) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd₀) hl₀.le)
    calc expInteractionStrength d₀ l₀ = l₀⁻¹ * Real.exp (-d₀ / l₀) := rfl
      _ ≤ l₀⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hl₀.le)
      _ = l₀⁻¹ := mul_one _

end InteractionStrengthAnalysis

end Papers.arxiv_2104_05818
