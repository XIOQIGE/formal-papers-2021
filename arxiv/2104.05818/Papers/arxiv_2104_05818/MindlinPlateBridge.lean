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

public import Papers.arxiv_2104_05818.MindlinPlate

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Nonlocal Mindlin Plate: 3D-to-Plate Constitutive Bridge and Boundary Subspaces

Plane-stress 3D constitutive tensor `planeStressPlateElasticity`, 2D midplane nonlocal derivative
operators `plateNonlocalDerivX` and `plateNonlocalDerivY`, pointwise and total 3D-to-plate
strain-energy bridge on `[0, L_p] × [0, B_p] × [-h_p / 2, h_p / 2]`, and clamped/simply-supported
plate boundary subspaces with Erratum 6B.

## Source correspondence

- `arXiv:2104.05818v1`, `Main.tex`, `\label{sec: application}`:
  - `\label{sec: plates}`, Eqs. (45)–(47b) (`Main.tex:570–615`) and `Plate.pdf`:
    `mindlinPlateBox`, `planeStressPlateElasticity`, `isHookeTensor_planeStressPlateElasticity`,
    `hookeStoredEnergy_planeStressPlateElasticity`, `plateNonlocalDerivX`, `plateNonlocalDerivY`,
    `nonlocalEnergyDensity_mindlinDisplacement_eq`, `nonlocalTotalEnergy_mindlinDisplacement_eq`,
    `clampedPlateSubspace`, `printedClampedPlateSubspace`,
    `exists_clampedPlate_not_mem_printedClampedPlate`, `simplySupportedPlateSubspace`.

## Formalization Notes

- **Erratum 6B** (`Main.tex:596`, Eq. (47a)): the clamped-plate boundary condition along `\hat{y}`
  prints `\hat{y} = \{0, L_p\}` rather than `\hat{y} = \{0, B_p\}` (`Plate.pdf` and Eq. (47b));
  `exists_clampedPlate_not_mem_printedClampedPlate` exhibits a smooth clamped displacement on
  `[0, L_p] × [0, B_p]` (`L_p ≠ B_p`) violating the printed condition.
-/

public section

namespace Papers.arxiv_2104_05818

open Elasticity Filter MeasureTheory
open scoped Topology Matrix.Norms.Frobenius InnerProductSpace

private noncomputable def euclid3PlateEquiv : (ℝ × ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  ((MeasurableEquiv.refl ℝ).prodCongr
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ).symm)).trans
    (((MeasurableEquiv.refl ℝ).prodCongr
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm).trans
      (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm).trans
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))))

private lemma euclid3PlateEquiv_apply (x y z : ℝ) :
    euclid3PlateEquiv (x, y, z) = WithLp.toLp 2 ![x, y, z] := by
  ext i; fin_cases i <;> rfl

private lemma measurePreserving_euclid3PlateEquiv :
    MeasurePreserving euclid3PlateEquiv (volume.prod (volume.prod volume)) volume := by
  unfold euclid3PlateEquiv
  exact (((MeasurePreserving.id volume).prod
    ((MeasurePreserving.id volume).prod (volume_preserving_funUnique (Fin 1) ℝ).symm)).trans
    (((MeasurePreserving.id volume).prod
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm).trans
      (((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm).trans
        (PiLp.volume_preserving_toLp (Fin 3)))))

private lemma setIntegral_plateBox_eq_iterated {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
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
  have hpre : euclid3PlateEquiv ⁻¹' Ω = B := by
    ext ⟨x, y, z⟩
    simp [Ω, B, euclid3PlateEquiv_apply]
    tauto
  have hmp := measurePreserving_euclid3PlateEquiv
  have hgProd : IntegrableOn (g ∘ euclid3PlateEquiv) B (volume.prod (volume.prod volume)) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage euclid3PlateEquiv.measurableEmbedding).mpr hg
  have hgProd' : Integrable (g ∘ euclid3PlateEquiv)
      ((volume.restrict (Set.Icc a₀ b₀)).prod
        ((volume.prod volume).restrict (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂))) := by
    change Integrable (g ∘ euclid3PlateEquiv)
      ((volume.prod (volume.prod volume)).restrict B) at hgProd
    rwa [Measure.prod_restrict]
  rw [← hmp.setIntegral_preimage_emb euclid3PlateEquiv.measurableEmbedding g Ω, hpre]
  change (∫ z in Set.Icc a₀ b₀ ×ˢ (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂),
      (g ∘ euclid3PlateEquiv) z ∂(volume.prod (volume.prod volume))) =
    ∫ x in a₀..b₀, ∫ y in a₁..b₁, ∫ z in a₂..b₂, g (WithLp.toLp 2 ![x, y, z])
  rw [MeasureTheory.setIntegral_prod _ hgProd,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h0]
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioc a₀ b₀)),
      IntegrableOn (fun yz : ℝ × ℝ ↦ (g ∘ euclid3PlateEquiv) (x, yz))
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) (volume.prod volume) :=
    ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hgProd'.prod_right_ae
  refine intervalIntegral.integral_congr_ae ?_
  rw [← Set.uIoc_of_le h0] at hae
  rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc] at hae
  filter_upwards [hae] with x hInt hx
  change (∫ yz in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂,
      (fun yz : ℝ × ℝ ↦ (g ∘ euclid3PlateEquiv) (x, yz)) yz ∂(volume.prod volume)) = _
  rw [MeasureTheory.setIntegral_prod _ (hInt hx),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  simp [euclid3PlateEquiv_apply]

/-! ### 3D-to-Plate Constitutive Bridge and Midplane Nonlocal Derivatives -/

section MindlinPlateBridge

/-- Closed 3D rectangular plate domain `[0, L_p] × [0, B_p] × [-h_p / 2, h_p / 2]`. -/
def mindlinPlateBox (L_p B_p h_p : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Set.Icc (0 : ℝ) L_p ∧ p 1 ∈ Set.Icc (0 : ℝ) B_p ∧
    p 2 ∈ Set.Icc (-h_p / 2) (h_p / 2)}

theorem mindlinPlateBox_def (L_p B_p h_p : ℝ) :
    mindlinPlateBox L_p B_p h_p =
      {p | p 0 ∈ Set.Icc (0 : ℝ) L_p ∧ p 1 ∈ Set.Icc (0 : ℝ) B_p ∧
        p 2 ∈ Set.Icc (-h_p / 2) (h_p / 2)} := by rfl

@[simp, grind =] theorem mem_mindlinPlateBox_iff {L_p B_p h_p : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ mindlinPlateBox L_p B_p h_p ↔
      p 0 ∈ Set.Icc (0 : ℝ) L_p ∧ p 1 ∈ Set.Icc (0 : ℝ) B_p ∧
        p 2 ∈ Set.Icc (-h_p / 2) (h_p / 2) := Iff.rfl

/-- Plane-stress and transverse-shear fourth-order Hooke stiffness tensor for a Mindlin plate. -/
noncomputable def planeStressPlateElasticity (E ν G κ_s : ℝ) : FourthOrderTensor (Fin 3) :=
  fun i j k l ↦
    if (i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0) ∨ (i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1) then
      E / (1 - ν ^ 2)
    else if (i = 0 ∧ j = 0 ∧ k = 1 ∧ l = 1) ∨ (i = 1 ∧ j = 1 ∧ k = 0 ∧ l = 0) then
      ν * E / (1 - ν ^ 2)
    else if (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) ∧ (k = 0 ∧ l = 1 ∨ k = 1 ∧ l = 0) then
      G
    else if ((i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0) ∧ (k = 0 ∧ l = 2 ∨ k = 2 ∧ l = 0)) ∨
        ((i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) ∧ (k = 1 ∧ l = 2 ∨ k = 2 ∧ l = 1)) then
      κ_s * G
    else 0

theorem planeStressPlateElasticity_def (E ν G κ_s : ℝ) :
    planeStressPlateElasticity E ν G κ_s = fun i j k l ↦
      if (i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0) ∨ (i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1) then
        E / (1 - ν ^ 2)
      else if (i = 0 ∧ j = 0 ∧ k = 1 ∧ l = 1) ∨ (i = 1 ∧ j = 1 ∧ k = 0 ∧ l = 0) then
        ν * E / (1 - ν ^ 2)
      else if (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) ∧ (k = 0 ∧ l = 1 ∨ k = 1 ∧ l = 0) then
        G
      else if ((i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0) ∧ (k = 0 ∧ l = 2 ∨ k = 2 ∧ l = 0)) ∨
          ((i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) ∧ (k = 1 ∧ l = 2 ∨ k = 2 ∧ l = 1)) then
        κ_s * G
      else 0 := by rfl

theorem isHookeTensor_planeStressPlateElasticity (E ν G κ_s : ℝ) :
    IsHookeTensor (planeStressPlateElasticity E ν G κ_s) := by
  rw [isHookeTensor_iff]
  refine ⟨hasMinorSymm_iff.mpr fun i j k l ↦ ⟨?_, ?_⟩, hasMajorSymm_iff.mpr fun i j k l ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [planeStressPlateElasticity_def]

theorem hookeStoredEnergy_planeStressPlateElasticity (E ν G κ_s : ℝ)
    {ε : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm) :
    hookeStoredEnergy (planeStressPlateElasticity E ν G κ_s) ε =
      (1 / 2 : ℝ) *
        (E / (1 - ν ^ 2) * ((ε 0 0) ^ 2 + 2 * ν * (ε 0 0) * (ε 1 1) + (ε 1 1) ^ 2) +
          G * (2 * ε 0 1) ^ 2 + κ_s * G * ((2 * ε 0 2) ^ 2 + (2 * ε 1 2) ^ 2)) := by
  rw [hookeStoredEnergy_def, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_three, applyMatrix_apply, planeStressPlateElasticity_def]
  norm_num
  rw [← hε.apply 1 0, ← hε.apply 2 0, ← hε.apply 2 1]; ring

/-- 2D midplane `x`-direction nonlocal derivative operator `\overline{D}_x f(x, y)`. -/
noncomputable def plateNonlocalDerivX (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  cMinusX x y * (∫ s in (x - lMinusX x y)..x, K₂ (x, y) (s, y) * deriv (fun t ↦ f t y) s) +
    cPlusX x y * (∫ s in x..(x + lPlusX x y), K₂ (x, y) (s, y) * deriv (fun t ↦ f t y) s)

theorem plateNonlocalDerivX_def (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX f x y =
      cMinusX x y * (∫ s in (x - lMinusX x y)..x, K₂ (x, y) (s, y) * deriv (fun t ↦ f t y) s) +
        cPlusX x y *
          (∫ s in x..(x + lPlusX x y), K₂ (x, y) (s, y) * deriv (fun t ↦ f t y) s) := by rfl

@[simp, grind =] theorem plateNonlocalDerivX_zero (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX : ℝ → ℝ → ℝ) (x y : ℝ) :
    plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX 0 x y = 0 := by
  simp [plateNonlocalDerivX_def]

theorem plateNonlocalDerivX_smul (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX : ℝ → ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX (c • f) x y =
      c * plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX f x y := by
  have hfn : (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ (c • f) t y) s) =
      fun s ↦ c * (K₂ (x, y) (s, y) * deriv (fun t ↦ f t y) s) :=
    funext fun s ↦ by
      change K₂ (x, y) (s, y) * deriv (fun t ↦ c * f t y) s = _
      rw [deriv_const_mul_field c]; ring
  rw [plateNonlocalDerivX_def, plateNonlocalDerivX_def, hfn,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring

theorem plateNonlocalDerivX_add (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX : ℝ → ℝ → ℝ) {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : ∀ s, DifferentiableAt ℝ (fun t ↦ f t y) s)
    (hg : ∀ s, DifferentiableAt ℝ (fun t ↦ g t y) s)
    (hIntfM : IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ f t y) s)
      volume (x - lMinusX x y) x)
    (hIntgM : IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ g t y) s)
      volume (x - lMinusX x y) x)
    (hIntfP : IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ f t y) s)
      volume x (x + lPlusX x y))
    (hIntgP : IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ g t y) s)
      volume x (x + lPlusX x y)) :
    plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX (f + g) x y =
      plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX f x y +
        plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX g x y := by
  have hfn : (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ (f + g) t y) s) =
      fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ f t y) s +
        K₂ (x, y) (s, y) * deriv (fun t ↦ g t y) s :=
    funext fun s ↦ by
      have hd : deriv (fun t ↦ f t y + g t y) s =
          deriv (fun t ↦ f t y) s + deriv (fun t ↦ g t y) s := deriv_add (hf s) (hg s)
      change K₂ (x, y) (s, y) * deriv (fun t ↦ f t y + g t y) s = _
      rw [hd, mul_add]
  rw [plateNonlocalDerivX_def, plateNonlocalDerivX_def, plateNonlocalDerivX_def, hfn,
    intervalIntegral.integral_add hIntfM hIntgM,
    intervalIntegral.integral_add hIntfP hIntgP]; ring

/-- 2D midplane `y`-direction nonlocal derivative operator `\overline{D}_y f(x, y)`. -/
noncomputable def plateNonlocalDerivY (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  cMinusY x y * (∫ s in (y - lMinusY x y)..y, K₂ (x, y) (x, s) * deriv (fun t ↦ f x t) s) +
    cPlusY x y * (∫ s in y..(y + lPlusY x y), K₂ (x, y) (x, s) * deriv (fun t ↦ f x t) s)

theorem plateNonlocalDerivY_def (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY f x y =
      cMinusY x y * (∫ s in (y - lMinusY x y)..y, K₂ (x, y) (x, s) * deriv (fun t ↦ f x t) s) +
        cPlusY x y *
          (∫ s in y..(y + lPlusY x y), K₂ (x, y) (x, s) * deriv (fun t ↦ f x t) s) := by rfl

@[simp, grind =] theorem plateNonlocalDerivY_zero (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ) (x y : ℝ) :
    plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY 0 x y = 0 := by
  simp [plateNonlocalDerivY_def]

theorem plateNonlocalDerivY_smul (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY (c • f) x y =
      c * plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY f x y := by
  have hfn : (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ (c • f) x t) s) =
      fun s ↦ c * (K₂ (x, y) (x, s) * deriv (fun t ↦ f x t) s) :=
    funext fun s ↦ by
      change K₂ (x, y) (x, s) * deriv (fun t ↦ c * f x t) s = _
      rw [deriv_const_mul_field c]; ring
  rw [plateNonlocalDerivY_def, plateNonlocalDerivY_def, hfn,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring

theorem plateNonlocalDerivY_add (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ) {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : ∀ s, DifferentiableAt ℝ (fun t ↦ f x t) s)
    (hg : ∀ s, DifferentiableAt ℝ (fun t ↦ g x t) s)
    (hIntfM : IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ f x t) s)
      volume (y - lMinusY x y) y)
    (hIntgM : IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ g x t) s)
      volume (y - lMinusY x y) y)
    (hIntfP : IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ f x t) s)
      volume y (y + lPlusY x y))
    (hIntgP : IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ g x t) s)
      volume y (y + lPlusY x y)) :
    plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY (f + g) x y =
      plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY f x y +
        plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY g x y := by
  have hfn : (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ (f + g) x t) s) =
      fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ f x t) s +
        K₂ (x, y) (x, s) * deriv (fun t ↦ g x t) s :=
    funext fun s ↦ by
      have hd : deriv (fun t ↦ f x t + g x t) s =
          deriv (fun t ↦ f x t) s + deriv (fun t ↦ g x t) s := deriv_add (hf s) (hg s)
      change K₂ (x, y) (x, s) * deriv (fun t ↦ f x t + g x t) s = _
      rw [hd, mul_add]
  rw [plateNonlocalDerivY_def, plateNonlocalDerivY_def, plateNonlocalDerivY_def, hfn,
    intervalIntegral.integral_add hIntfM hIntgM,
    intervalIntegral.integral_add hIntfP hIntgP]; ring

/-- Pointwise 3D-to-plate stored-energy bridge: at any point `p : EuclideanSpace ℝ (Fin 3)` whose
in-plane kernels/horizons/multipliers match `(K₂, lMinusX, lPlusX, ...)` and whose `z`-multipliers
are canonical with nonzero `z`-integrals, `nonlocalEnergyDensity` of `mindlinDisplacement` under
`planeStressPlateElasticity` equals `mindlin3DEnergyDensity`. -/
theorem nonlocalEnergyDensity_mindlinDisplacement_eq
    (E ν G κ_s : ℝ)
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    {u₀ v₀ w₀ θₓ θᵧ : ℝ → ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hu₀X : ∀ s, DifferentiableAt ℝ (fun t ↦ u₀ t (p 1)) s)
    (hu₀Y : ∀ s, DifferentiableAt ℝ (fun t ↦ u₀ (p 0) t) s)
    (hv₀X : ∀ s, DifferentiableAt ℝ (fun t ↦ v₀ t (p 1)) s)
    (hv₀Y : ∀ s, DifferentiableAt ℝ (fun t ↦ v₀ (p 0) t) s)
    (hθₓX : ∀ s, DifferentiableAt ℝ (fun t ↦ θₓ t (p 1)) s)
    (hθₓY : ∀ s, DifferentiableAt ℝ (fun t ↦ θₓ (p 0) t) s)
    (hθᵧX : ∀ s, DifferentiableAt ℝ (fun t ↦ θᵧ t (p 1)) s)
    (hθᵧY : ∀ s, DifferentiableAt ℝ (fun t ↦ θᵧ (p 0) t) s)
    (hK0 : ∀ s, K p (updateCoord p 0 s) = K₂ (p 0, p 1) (s, p 1))
    (hlM0 : lMinus 0 p = lMinusX (p 0) (p 1))
    (hlP0 : lPlus 0 p = lPlusX (p 0) (p 1))
    (hcM0 : cMinus 0 p = cMinusX (p 0) (p 1))
    (hcP0 : cPlus 0 p = cPlusX (p 0) (p 1))
    (hK1 : ∀ s, K p (updateCoord p 1 s) = K₂ (p 0, p 1) (p 0, s))
    (hlM1 : lMinus 1 p = lMinusY (p 0) (p 1))
    (hlP1 : lPlus 1 p = lPlusY (p 0) (p 1))
    (hcM1 : cMinus 1 p = cMinusY (p 0) (p 1))
    (hcP1 : cPlus 1 p = cPlusY (p 0) (p 1))
    (hIntuXM : IntervalIntegrable (fun s ↦ K₂ (p 0, p 1) (s, p 1) * deriv (fun t ↦ u₀ t (p 1)) s)
      volume (p 0 - lMinusX (p 0) (p 1)) (p 0))
    (hIntuXP : IntervalIntegrable (fun s ↦ K₂ (p 0, p 1) (s, p 1) * deriv (fun t ↦ u₀ t (p 1)) s)
      volume (p 0) (p 0 + lPlusX (p 0) (p 1)))
    (hIntuYM : IntervalIntegrable (fun s ↦ K₂ (p 0, p 1) (p 0, s) * deriv (fun t ↦ u₀ (p 0) t) s)
      volume (p 1 - lMinusY (p 0) (p 1)) (p 1))
    (hIntuYP : IntervalIntegrable (fun s ↦ K₂ (p 0, p 1) (p 0, s) * deriv (fun t ↦ u₀ (p 0) t) s)
      volume (p 1) (p 1 + lPlusY (p 0) (p 1)))
    (hIntvXM : IntervalIntegrable (fun s ↦ K₂ (p 0, p 1) (s, p 1) * deriv (fun t ↦ v₀ t (p 1)) s)
      volume (p 0 - lMinusX (p 0) (p 1)) (p 0))
    (hIntvXP : IntervalIntegrable (fun s ↦ K₂ (p 0, p 1) (s, p 1) * deriv (fun t ↦ v₀ t (p 1)) s)
      volume (p 0) (p 0 + lPlusX (p 0) (p 1)))
    (hIntvYM : IntervalIntegrable (fun s ↦ K₂ (p 0, p 1) (p 0, s) * deriv (fun t ↦ v₀ (p 0) t) s)
      volume (p 1 - lMinusY (p 0) (p 1)) (p 1))
    (hIntvYP : IntervalIntegrable (fun s ↦ K₂ (p 0, p 1) (p 0, s) * deriv (fun t ↦ v₀ (p 0) t) s)
      volume (p 1) (p 1 + lPlusY (p 0) (p 1)))
    (hIntθxXM : IntervalIntegrable (fun s ↦ K₂ (p 0, p 1) (s, p 1) * deriv (fun t ↦ θₓ t (p 1)) s)
      volume (p 0 - lMinusX (p 0) (p 1)) (p 0))
    (hIntθxXP : IntervalIntegrable (fun s ↦ K₂ (p 0, p 1) (s, p 1) * deriv (fun t ↦ θₓ t (p 1)) s)
      volume (p 0) (p 0 + lPlusX (p 0) (p 1)))
    (hIntθxYM : IntervalIntegrable (fun s ↦ K₂ (p 0, p 1) (p 0, s) * deriv (fun t ↦ θₓ (p 0) t) s)
      volume (p 1 - lMinusY (p 0) (p 1)) (p 1))
    (hIntθxYP : IntervalIntegrable (fun s ↦ K₂ (p 0, p 1) (p 0, s) * deriv (fun t ↦ θₓ (p 0) t) s)
      volume (p 1) (p 1 + lPlusY (p 0) (p 1)))
    (hIntθyXM : IntervalIntegrable (fun s ↦ K₂ (p 0, p 1) (s, p 1) * deriv (fun t ↦ θᵧ t (p 1)) s)
      volume (p 0 - lMinusX (p 0) (p 1)) (p 0))
    (hIntθyXP : IntervalIntegrable (fun s ↦ K₂ (p 0, p 1) (s, p 1) * deriv (fun t ↦ θᵧ t (p 1)) s)
      volume (p 0) (p 0 + lPlusX (p 0) (p 1)))
    (hIntθyYM : IntervalIntegrable (fun s ↦ K₂ (p 0, p 1) (p 0, s) * deriv (fun t ↦ θᵧ (p 0) t) s)
      volume (p 1 - lMinusY (p 0) (p 1)) (p 1))
    (hIntθyYP : IntervalIntegrable (fun s ↦ K₂ (p 0, p 1) (p 0, s) * deriv (fun t ↦ θᵧ (p 0) t) s)
      volume (p 1) (p 1 + lPlusY (p 0) (p 1)))
    (hcM2 : cMinus 2 = frameInvMultiplierMinus K (lMinus 2) 2)
    (hcP2 : cPlus 2 = frameInvMultiplierPlus K (lPlus 2) 2)
    (hMinus2 : (∫ s in (p 2 - lMinus 2 p)..(p 2), K p (updateCoord p 2 s)) ≠ 0)
    (hPlus2 : (∫ s in (p 2)..(p 2 + lPlus 2 p), K p (updateCoord p 2 s)) ≠ 0) :
    nonlocalEnergyDensity (planeStressPlateElasticity E ν G κ_s) K lMinus lPlus cMinus cPlus
        (mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ) p =
      mindlin3DEnergyDensity E ν G κ_s
        (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX u₀)
        (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY u₀)
        (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX v₀)
        (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY v₀)
        (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX w₀)
        (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY w₀)
        (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX θₓ)
        (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY θₓ)
        (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX θᵧ)
        (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY θᵧ)
        θₓ θᵧ (p 0) (p 1) (p 2) := by
  have hDX_eq : ∀ f : ℝ → ℝ → ℝ,
      nonlocalPartDeriv K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0) 0
          (fun y ↦ f (y 0) (y 1)) p =
        plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX f (p 0) (p 1) := fun f ↦ by
    rw [nonlocalPartDeriv_def, plateNonlocalDerivX_def, hlM0, hlP0, hcM0, hcP0]
    have hcd : ∀ s : ℝ, K p (updateCoord p 0 s) * coordDeriv 0 (fun y ↦ f (y 0) (y 1))
          (updateCoord p 0 s) = K₂ (p 0, p 1) (s, p 1) * deriv (fun t ↦ f t (p 1)) s := fun s ↦ by
      rw [hK0 s]; simp [coordDeriv_def]
    simp_rw [hcd]
  have hDY_eq : ∀ f : ℝ → ℝ → ℝ,
      nonlocalPartDeriv K (lMinus 1) (lPlus 1) (cMinus 1) (cPlus 1) 1
          (fun y ↦ f (y 0) (y 1)) p =
        plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY f (p 0) (p 1) := fun f ↦ by
    rw [nonlocalPartDeriv_def, plateNonlocalDerivY_def, hlM1, hlP1, hcM1, hcP1]
    have hcd : ∀ s : ℝ, K p (updateCoord p 1 s) * coordDeriv 1 (fun y ↦ f (y 0) (y 1))
          (updateCoord p 1 s) = K₂ (p 0, p 1) (p 0, s) * deriv (fun t ↦ f (p 0) t) s := fun s ↦ by
      rw [hK1 s]; simp [coordDeriv_def]
    simp_rw [hcd]
  have hInt3XM : ∀ {f : ℝ → ℝ → ℝ},
      IntervalIntegrable (fun s ↦ K₂ (p 0, p 1) (s, p 1) * deriv (fun t ↦ f t (p 1)) s)
        volume (p 0 - lMinusX (p 0) (p 1)) (p 0) →
      IntervalIntegrable
        (fun s ↦
          K p (updateCoord p 0 s) * coordDeriv 0 (fun y ↦ f (y 0) (y 1)) (updateCoord p 0 s))
        volume (p 0 - lMinus 0 p) (p 0) := fun hi ↦ by
    rw [hlM0]; exact hi.congr fun s _ ↦ by rw [hK0 s]; simp [coordDeriv_def]
  have hInt3XP : ∀ {f : ℝ → ℝ → ℝ},
      IntervalIntegrable (fun s ↦ K₂ (p 0, p 1) (s, p 1) * deriv (fun t ↦ f t (p 1)) s)
        volume (p 0) (p 0 + lPlusX (p 0) (p 1)) →
      IntervalIntegrable
        (fun s ↦
          K p (updateCoord p 0 s) * coordDeriv 0 (fun y ↦ f (y 0) (y 1)) (updateCoord p 0 s))
        volume (p 0) (p 0 + lPlus 0 p) := fun hi ↦ by
    rw [hlP0]; exact hi.congr fun s _ ↦ by rw [hK0 s]; simp [coordDeriv_def]
  have hInt3YM : ∀ {f : ℝ → ℝ → ℝ},
      IntervalIntegrable (fun s ↦ K₂ (p 0, p 1) (p 0, s) * deriv (fun t ↦ f (p 0) t) s)
        volume (p 1 - lMinusY (p 0) (p 1)) (p 1) →
      IntervalIntegrable
        (fun s ↦
          K p (updateCoord p 1 s) * coordDeriv 1 (fun y ↦ f (y 0) (y 1)) (updateCoord p 1 s))
        volume (p 1 - lMinus 1 p) (p 1) := fun hi ↦ by
    rw [hlM1]; exact hi.congr fun s _ ↦ by rw [hK1 s]; simp [coordDeriv_def]
  have hInt3YP : ∀ {f : ℝ → ℝ → ℝ},
      IntervalIntegrable (fun s ↦ K₂ (p 0, p 1) (p 0, s) * deriv (fun t ↦ f (p 0) t) s)
        volume (p 1) (p 1 + lPlusY (p 0) (p 1)) →
      IntervalIntegrable
        (fun s ↦
          K p (updateCoord p 1 s) * coordDeriv 1 (fun y ↦ f (y 0) (y 1)) (updateCoord p 1 s))
        volume (p 1) (p 1 + lPlus 1 p) := fun hi ↦ by
    rw [hlP1]; exact hi.congr fun s _ ↦ by rw [hK1 s]; simp [coordDeriv_def]
  have h00 := nonlocalStrain_mindlin_00 K lMinus lPlus cMinus cPlus
    (u₀ := u₀) (v₀ := v₀) (w₀ := w₀) (θₓ := θₓ) (θᵧ := θᵧ) (x := p)
    hu₀X hθₓX (hInt3XM hIntuXM) (hInt3XP hIntuXP) (hInt3XM hIntθxXM) (hInt3XP hIntθxXP)
  have h11 := nonlocalStrain_mindlin_11 K lMinus lPlus cMinus cPlus
    (u₀ := u₀) (v₀ := v₀) (w₀ := w₀) (θₓ := θₓ) (θᵧ := θᵧ) (x := p)
    hv₀Y hθᵧY (hInt3YM hIntvYM) (hInt3YP hIntvYP) (hInt3YM hIntθyYM) (hInt3YP hIntθyYP)
  have h01 := two_mul_nonlocalStrain_mindlin_01 K lMinus lPlus cMinus cPlus
    (u₀ := u₀) (v₀ := v₀) (w₀ := w₀) (θₓ := θₓ) (θᵧ := θᵧ) (x := p)
    hu₀Y hθₓY hv₀X hθᵧX
    (hInt3YM hIntuYM) (hInt3YP hIntuYP) (hInt3YM hIntθxYM) (hInt3YP hIntθxYP)
    (hInt3XM hIntvXM) (hInt3XP hIntvXP) (hInt3XM hIntθyXM) (hInt3XP hIntθyXP)
  obtain ⟨h02, h12, _⟩ := two_mul_nonlocalStrain_mindlin_transverse K lMinus lPlus cMinus cPlus
    u₀ v₀ w₀ θₓ θᵧ hcM2 hcP2 hMinus2 hPlus2
  rw [hDX_eq u₀, hDX_eq θₓ] at h00
  rw [hDY_eq v₀, hDY_eq θᵧ] at h11
  rw [hDY_eq u₀, hDX_eq v₀, hDY_eq θₓ, hDX_eq θᵧ] at h01
  rw [hDX_eq w₀] at h02
  rw [hDY_eq w₀] at h12
  rw [nonlocalEnergyDensity_def,
    hookeStoredEnergy_planeStressPlateElasticity E ν G κ_s
      (isSymm_nonlocalStrain K lMinus lPlus cMinus cPlus (mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ) p),
    h00, h11, h01, h02, h12, mindlin3DEnergyDensity_def]

/-- Full 3D-to-plate total strain-energy bridge: over `[0, L_p] × [0, B_p] × [-h_p / 2, h_p / 2]`,
`nonlocalTotalEnergy` of `mindlinDisplacement` under `planeStressPlateElasticity` equals
`mindlinPlateEnergy`. -/
theorem nonlocalTotalEnergy_mindlinDisplacement_eq
    {E ν G κ_s L_p B_p h_p : ℝ}
    (hν1 : 1 - ν ≠ 0) (hν2 : 1 + ν ≠ 0) (hG : G = E / (2 * (1 + ν)))
    (hL : 0 ≤ L_p) (hB : 0 ≤ B_p) (hh : 0 ≤ h_p)
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    {u₀ v₀ w₀ θₓ θᵧ : ℝ → ℝ → ℝ}
    (hu₀X : ∀ y s, DifferentiableAt ℝ (fun t ↦ u₀ t y) s)
    (hu₀Y : ∀ x s, DifferentiableAt ℝ (fun t ↦ u₀ x t) s)
    (hv₀X : ∀ y s, DifferentiableAt ℝ (fun t ↦ v₀ t y) s)
    (hv₀Y : ∀ x s, DifferentiableAt ℝ (fun t ↦ v₀ x t) s)
    (hθₓX : ∀ y s, DifferentiableAt ℝ (fun t ↦ θₓ t y) s)
    (hθₓY : ∀ x s, DifferentiableAt ℝ (fun t ↦ θₓ x t) s)
    (hθᵧX : ∀ y s, DifferentiableAt ℝ (fun t ↦ θᵧ t y) s)
    (hθᵧY : ∀ x s, DifferentiableAt ℝ (fun t ↦ θᵧ x t) s)
    (hK0 : ∀ p ∈ mindlinPlateBox L_p B_p h_p,
      ∀ s, K p (updateCoord p 0 s) = K₂ (p 0, p 1) (s, p 1))
    (hlM0 : ∀ p ∈ mindlinPlateBox L_p B_p h_p, lMinus 0 p = lMinusX (p 0) (p 1))
    (hlP0 : ∀ p ∈ mindlinPlateBox L_p B_p h_p, lPlus 0 p = lPlusX (p 0) (p 1))
    (hcM0 : ∀ p ∈ mindlinPlateBox L_p B_p h_p, cMinus 0 p = cMinusX (p 0) (p 1))
    (hcP0 : ∀ p ∈ mindlinPlateBox L_p B_p h_p, cPlus 0 p = cPlusX (p 0) (p 1))
    (hK1 : ∀ p ∈ mindlinPlateBox L_p B_p h_p,
      ∀ s, K p (updateCoord p 1 s) = K₂ (p 0, p 1) (p 0, s))
    (hlM1 : ∀ p ∈ mindlinPlateBox L_p B_p h_p, lMinus 1 p = lMinusY (p 0) (p 1))
    (hlP1 : ∀ p ∈ mindlinPlateBox L_p B_p h_p, lPlus 1 p = lPlusY (p 0) (p 1))
    (hcM1 : ∀ p ∈ mindlinPlateBox L_p B_p h_p, cMinus 1 p = cMinusY (p 0) (p 1))
    (hcP1 : ∀ p ∈ mindlinPlateBox L_p B_p h_p, cPlus 1 p = cPlusY (p 0) (p 1))
    (hIntXM : ∀ x ∈ Set.Icc (0 : ℝ) L_p, ∀ y ∈ Set.Icc (0 : ℝ) B_p,
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ u₀ t y) s)
        volume (x - lMinusX x y) x ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ v₀ t y) s)
        volume (x - lMinusX x y) x ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ θₓ t y) s)
        volume (x - lMinusX x y) x ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ θᵧ t y) s)
        volume (x - lMinusX x y) x)
    (hIntXP : ∀ x ∈ Set.Icc (0 : ℝ) L_p, ∀ y ∈ Set.Icc (0 : ℝ) B_p,
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ u₀ t y) s)
        volume x (x + lPlusX x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ v₀ t y) s)
        volume x (x + lPlusX x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ θₓ t y) s)
        volume x (x + lPlusX x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ θᵧ t y) s)
        volume x (x + lPlusX x y))
    (hIntYM : ∀ x ∈ Set.Icc (0 : ℝ) L_p, ∀ y ∈ Set.Icc (0 : ℝ) B_p,
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ u₀ x t) s)
        volume (y - lMinusY x y) y ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ v₀ x t) s)
        volume (y - lMinusY x y) y ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ θₓ x t) s)
        volume (y - lMinusY x y) y ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ θᵧ x t) s)
        volume (y - lMinusY x y) y)
    (hIntYP : ∀ x ∈ Set.Icc (0 : ℝ) L_p, ∀ y ∈ Set.Icc (0 : ℝ) B_p,
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ u₀ x t) s)
        volume y (y + lPlusY x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ v₀ x t) s)
        volume y (y + lPlusY x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ θₓ x t) s)
        volume y (y + lPlusY x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ θᵧ x t) s)
        volume y (y + lPlusY x y))
    (hcM2 : cMinus 2 = frameInvMultiplierMinus K (lMinus 2) 2)
    (hcP2 : cPlus 2 = frameInvMultiplierPlus K (lPlus 2) 2)
    (hMinus2 : ∀ p ∈ mindlinPlateBox L_p B_p h_p,
      (∫ s in (p 2 - lMinus 2 p)..(p 2), K p (updateCoord p 2 s)) ≠ 0)
    (hPlus2 : ∀ p ∈ mindlinPlateBox L_p B_p h_p,
      (∫ s in (p 2)..(p 2 + lPlus 2 p), K p (updateCoord p 2 s)) ≠ 0)
    (hEnergyInt : IntegrableOn
      (fun p ↦ nonlocalEnergyDensity (planeStressPlateElasticity E ν G κ_s)
        K lMinus lPlus cMinus cPlus (mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ) p)
      (mindlinPlateBox L_p B_p h_p) volume)
    (hIntM : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      plateExtensionalRigidity E ν h_p *
        ((plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX u₀ x y) ^ 2 +
          2 * ν * (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX u₀ x y) *
            (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY v₀ x y) +
          (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY v₀ x y) ^ 2 +
          (1 - ν) / 2 * (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY u₀ x y +
            plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX v₀ x y) ^ 2)) volume 0 L_p)
    (hIntB : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      plateFlexuralRigidity E ν h_p *
        ((plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX θₓ x y) ^ 2 +
          2 * ν * (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX θₓ x y) *
            (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY θᵧ x y) +
          (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY θᵧ x y) ^ 2 +
          (1 - ν) / 2 * (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY θₓ x y +
            plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX θᵧ x y) ^ 2)) volume 0 L_p)
    (hIntS : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      plateShearRigidity G κ_s h_p *
        ((plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX w₀ x y - θₓ x y) ^ 2 +
          (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY w₀ x y - θᵧ x y) ^ 2))
      volume 0 L_p)
    (hIntMy : ∀ x, IntervalIntegrable (fun y ↦
      plateExtensionalRigidity E ν h_p *
        ((plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX u₀ x y) ^ 2 +
          2 * ν * (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX u₀ x y) *
            (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY v₀ x y) +
          (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY v₀ x y) ^ 2 +
          (1 - ν) / 2 * (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY u₀ x y +
            plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX v₀ x y) ^ 2)) volume 0 B_p)
    (hIntBy : ∀ x, IntervalIntegrable (fun y ↦
      plateFlexuralRigidity E ν h_p *
        ((plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX θₓ x y) ^ 2 +
          2 * ν * (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX θₓ x y) *
            (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY θᵧ x y) +
          (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY θᵧ x y) ^ 2 +
          (1 - ν) / 2 * (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY θₓ x y +
            plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX θᵧ x y) ^ 2)) volume 0 B_p)
    (hIntSy : ∀ x, IntervalIntegrable (fun y ↦
      plateShearRigidity G κ_s h_p *
        ((plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX w₀ x y - θₓ x y) ^ 2 +
          (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY w₀ x y - θᵧ x y) ^ 2))
      volume 0 B_p) :
    nonlocalTotalEnergy (planeStressPlateElasticity E ν G κ_s) K lMinus lPlus cMinus cPlus
        (mindlinPlateBox L_p B_p h_p) (mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ) =
      mindlinPlateEnergy E ν G κ_s L_p B_p h_p
        (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX u₀)
        (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY u₀)
        (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX v₀)
        (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY v₀)
        (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX w₀)
        (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY w₀)
        (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX θₓ)
        (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY θₓ)
        (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX θᵧ)
        (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY θᵧ)
        θₓ θᵧ := by
  rw [nonlocalTotalEnergy_def, mindlinPlateBox_def,
    setIntegral_plateBox_eq_iterated hL hB (by linarith) hEnergyInt,
    ← mindlin3DStrainEnergy_eq_mindlinPlateEnergy hν1 hν2 hG _ _ _ _ _ _ _ _ _ _ _ _
      hIntM hIntB hIntS hIntMy hIntBy hIntSy,
    mindlin3DStrainEnergy_def]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le hL] at hx
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le hB] at hy
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [Set.uIcc_of_le (by linarith : -h_p / 2 ≤ h_p / 2)] at hz
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y, z]
  have hpMem : p ∈ mindlinPlateBox L_p B_p h_p := ⟨hx, hy, hz⟩
  have hp0 : p 0 = x := rfl
  have hp1 : p 1 = y := rfl
  have hp2 : p 2 = z := rfl
  have hxm := hIntXM x hx y hy
  have hxp := hIntXP x hx y hy
  have hym := hIntYM x hx y hy
  have hyp := hIntYP x hx y hy
  simpa only [hp0, hp1, hp2] using nonlocalEnergyDensity_mindlinDisplacement_eq E ν G κ_s
    K lMinus lPlus cMinus cPlus K₂ lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY
    (hp1 ▸ hu₀X y) (hp0 ▸ hu₀Y x) (hp1 ▸ hv₀X y) (hp0 ▸ hv₀Y x)
    (hp1 ▸ hθₓX y) (hp0 ▸ hθₓY x) (hp1 ▸ hθᵧX y) (hp0 ▸ hθᵧY x)
    (hK0 p hpMem) (hlM0 p hpMem) (hlP0 p hpMem) (hcM0 p hpMem) (hcP0 p hpMem)
    (hK1 p hpMem) (hlM1 p hpMem) (hlP1 p hpMem) (hcM1 p hpMem) (hcP1 p hpMem)
    (hp0 ▸ hp1 ▸ hxm.1) (hp0 ▸ hp1 ▸ hxp.1) (hp0 ▸ hp1 ▸ hym.1) (hp0 ▸ hp1 ▸ hyp.1)
    (hp0 ▸ hp1 ▸ hxm.2.1) (hp0 ▸ hp1 ▸ hxp.2.1) (hp0 ▸ hp1 ▸ hym.2.1) (hp0 ▸ hp1 ▸ hyp.2.1)
    (hp0 ▸ hp1 ▸ hxm.2.2.1) (hp0 ▸ hp1 ▸ hxp.2.2.1)
    (hp0 ▸ hp1 ▸ hym.2.2.1) (hp0 ▸ hp1 ▸ hyp.2.2.1)
    (hp0 ▸ hp1 ▸ hxm.2.2.2) (hp0 ▸ hp1 ▸ hxp.2.2.2)
    (hp0 ▸ hp1 ▸ hym.2.2.2) (hp0 ▸ hp1 ▸ hyp.2.2.2)
    hcM2 hcP2 (hMinus2 p hpMem) (hPlus2 p hpMem)

end MindlinPlateBridge

/-! ### Clamped and Simply-Supported Mindlin Plate Boundary Subspaces (Erratum 6B) -/

section MindlinPlateBoundarySubspaces

/-- Repaired clamped plate (`CCCC`, Eq. (47a)) admissible subspace on `[0, L_p] × [0, B_p]`:
`u₀ = v₀ = w₀ = θₓ = θᵧ = 0` on `x ∈ {0, L_p}` and on `y ∈ {0, B_p}`. -/
def clampedPlateSubspace (L_p B_p : ℝ) :
    Submodule ℝ ((ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)) where
  carrier := {q |
    (∀ y, (q.1 0 y = 0 ∧ q.2.1 0 y = 0 ∧ q.2.2.1 0 y = 0 ∧
        q.2.2.2.1 0 y = 0 ∧ q.2.2.2.2 0 y = 0) ∧
      (q.1 L_p y = 0 ∧ q.2.1 L_p y = 0 ∧ q.2.2.1 L_p y = 0 ∧
        q.2.2.2.1 L_p y = 0 ∧ q.2.2.2.2 L_p y = 0)) ∧
    (∀ x, (q.1 x 0 = 0 ∧ q.2.1 x 0 = 0 ∧ q.2.2.1 x 0 = 0 ∧
        q.2.2.2.1 x 0 = 0 ∧ q.2.2.2.2 x 0 = 0) ∧
      (q.1 x B_p = 0 ∧ q.2.1 x B_p = 0 ∧ q.2.2.1 x B_p = 0 ∧
        q.2.2.2.1 x B_p = 0 ∧ q.2.2.2.2 x B_p = 0))}
  zero_mem' := by simp
  add_mem' {a b} ha hb := ⟨fun y ↦
    ⟨⟨by simp [ha.1 y |>.1.1, hb.1 y |>.1.1],
      by simp [ha.1 y |>.1.2.1, hb.1 y |>.1.2.1],
      by simp [ha.1 y |>.1.2.2.1, hb.1 y |>.1.2.2.1],
      by simp [ha.1 y |>.1.2.2.2.1, hb.1 y |>.1.2.2.2.1],
      by simp [ha.1 y |>.1.2.2.2.2, hb.1 y |>.1.2.2.2.2]⟩,
     ⟨by simp [ha.1 y |>.2.1, hb.1 y |>.2.1],
      by simp [ha.1 y |>.2.2.1, hb.1 y |>.2.2.1],
      by simp [ha.1 y |>.2.2.2.1, hb.1 y |>.2.2.2.1],
      by simp [ha.1 y |>.2.2.2.2.1, hb.1 y |>.2.2.2.2.1],
      by simp [ha.1 y |>.2.2.2.2.2, hb.1 y |>.2.2.2.2.2]⟩⟩,
    fun x ↦
    ⟨⟨by simp [ha.2 x |>.1.1, hb.2 x |>.1.1],
      by simp [ha.2 x |>.1.2.1, hb.2 x |>.1.2.1],
      by simp [ha.2 x |>.1.2.2.1, hb.2 x |>.1.2.2.1],
      by simp [ha.2 x |>.1.2.2.2.1, hb.2 x |>.1.2.2.2.1],
      by simp [ha.2 x |>.1.2.2.2.2, hb.2 x |>.1.2.2.2.2]⟩,
     ⟨by simp [ha.2 x |>.2.1, hb.2 x |>.2.1],
      by simp [ha.2 x |>.2.2.1, hb.2 x |>.2.2.1],
      by simp [ha.2 x |>.2.2.2.1, hb.2 x |>.2.2.2.1],
      by simp [ha.2 x |>.2.2.2.2.1, hb.2 x |>.2.2.2.2.1],
      by simp [ha.2 x |>.2.2.2.2.2, hb.2 x |>.2.2.2.2.2]⟩⟩⟩
  smul_mem' c {a} ha := ⟨fun y ↦
    ⟨⟨by simp [ha.1 y |>.1.1], by simp [ha.1 y |>.1.2.1],
      by simp [ha.1 y |>.1.2.2.1], by simp [ha.1 y |>.1.2.2.2.1],
      by simp [ha.1 y |>.1.2.2.2.2]⟩,
     ⟨by simp [ha.1 y |>.2.1], by simp [ha.1 y |>.2.2.1],
      by simp [ha.1 y |>.2.2.2.1], by simp [ha.1 y |>.2.2.2.2.1],
      by simp [ha.1 y |>.2.2.2.2.2]⟩⟩,
    fun x ↦
    ⟨⟨by simp [ha.2 x |>.1.1], by simp [ha.2 x |>.1.2.1],
      by simp [ha.2 x |>.1.2.2.1], by simp [ha.2 x |>.1.2.2.2.1],
      by simp [ha.2 x |>.1.2.2.2.2]⟩,
     ⟨by simp [ha.2 x |>.2.1], by simp [ha.2 x |>.2.2.1],
      by simp [ha.2 x |>.2.2.2.1], by simp [ha.2 x |>.2.2.2.2.1],
      by simp [ha.2 x |>.2.2.2.2.2]⟩⟩⟩

@[simp, grind =] theorem mem_clampedPlateSubspace_iff {L_p B_p : ℝ}
    {q : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)} :
    q ∈ clampedPlateSubspace L_p B_p ↔
      (∀ y, (q.1 0 y = 0 ∧ q.2.1 0 y = 0 ∧ q.2.2.1 0 y = 0 ∧
          q.2.2.2.1 0 y = 0 ∧ q.2.2.2.2 0 y = 0) ∧
        (q.1 L_p y = 0 ∧ q.2.1 L_p y = 0 ∧ q.2.2.1 L_p y = 0 ∧
          q.2.2.2.1 L_p y = 0 ∧ q.2.2.2.2 L_p y = 0)) ∧
      (∀ x, (q.1 x 0 = 0 ∧ q.2.1 x 0 = 0 ∧ q.2.2.1 x 0 = 0 ∧
          q.2.2.2.1 x 0 = 0 ∧ q.2.2.2.2 x 0 = 0) ∧
        (q.1 x B_p = 0 ∧ q.2.1 x B_p = 0 ∧ q.2.2.1 x B_p = 0 ∧
          q.2.2.2.1 x B_p = 0 ∧ q.2.2.2.2 x B_p = 0)) := Iff.rfl

/-- Printed Eq. (47a) (`Main.tex:596`), which writes `\hat{y} = \{0, L_p\}` instead of
`\hat{y} = \{0, B_p\}` (Erratum 6B). -/
def printedClampedPlateSubspace (L_p : ℝ) :
    Submodule ℝ ((ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)) :=
  clampedPlateSubspace L_p L_p

theorem printedClampedPlateSubspace_def (L_p : ℝ) :
    printedClampedPlateSubspace L_p = clampedPlateSubspace L_p L_p := by rfl

/-- Erratum 6B: for any `0 < L_p` and `L_p ≠ B_p`, there exists a smooth polynomial clamped-plate
displacement in `clampedPlateSubspace L_p B_p` that violates the printed boundary condition at
`y = L_p`. -/
theorem exists_clampedPlate_not_mem_printedClampedPlate {L_p B_p : ℝ}
    (hL : 0 < L_p) (hne : L_p ≠ B_p) :
    ∃ q : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ),
      q ∈ clampedPlateSubspace L_p B_p ∧ q ∉ printedClampedPlateSubspace L_p := by
  let u₀ : ℝ → ℝ → ℝ := fun x y ↦ x * (L_p - x) * y * (B_p - y)
  refine ⟨(u₀, 0, 0, 0, 0), ?_, fun hmem ↦ ?_⟩
  · refine ⟨fun y ↦ ⟨⟨by simp [u₀], by simp, by simp, by simp, by simp⟩,
        ⟨by simp [u₀], by simp, by simp, by simp, by simp⟩⟩,
      fun x ↦ ⟨⟨by simp [u₀], by simp, by simp, by simp, by simp⟩,
        ⟨by simp [u₀], by simp, by simp, by simp, by simp⟩⟩⟩
  · have hval := (hmem.2 (L_p / 2)).2.1
    dsimp [u₀] at hval
    have h1 : L_p / 2 ≠ 0 := by linarith
    have h2 : L_p - L_p / 2 ≠ 0 := by linarith
    have h3 : B_p - L_p ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) hL.ne') h3 hval

/-- Simply-supported plate (`SSSS`, Eq. (47b), `Main.tex:602`) admissible subspace on
`[0, L_p] × [0, B_p]`: `v₀ = w₀ = θᵧ = 0` on `x ∈ {0, L_p}` and `u₀ = w₀ = θₓ = 0` on
`y ∈ {0, B_p}`. -/
def simplySupportedPlateSubspace (L_p B_p : ℝ) :
    Submodule ℝ ((ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)) where
  carrier := {q |
    (∀ y, (q.2.1 0 y = 0 ∧ q.2.2.1 0 y = 0 ∧ q.2.2.2.2 0 y = 0) ∧
      (q.2.1 L_p y = 0 ∧ q.2.2.1 L_p y = 0 ∧ q.2.2.2.2 L_p y = 0)) ∧
    (∀ x, (q.1 x 0 = 0 ∧ q.2.2.1 x 0 = 0 ∧ q.2.2.2.1 x 0 = 0) ∧
      (q.1 x B_p = 0 ∧ q.2.2.1 x B_p = 0 ∧ q.2.2.2.1 x B_p = 0))}
  zero_mem' := by simp
  add_mem' {a b} ha hb := ⟨fun y ↦
    ⟨⟨by simp [ha.1 y |>.1.1, hb.1 y |>.1.1],
      by simp [ha.1 y |>.1.2.1, hb.1 y |>.1.2.1],
      by simp [ha.1 y |>.1.2.2, hb.1 y |>.1.2.2]⟩,
     ⟨by simp [ha.1 y |>.2.1, hb.1 y |>.2.1],
      by simp [ha.1 y |>.2.2.1, hb.1 y |>.2.2.1],
      by simp [ha.1 y |>.2.2.2, hb.1 y |>.2.2.2]⟩⟩,
    fun x ↦
    ⟨⟨by simp [ha.2 x |>.1.1, hb.2 x |>.1.1],
      by simp [ha.2 x |>.1.2.1, hb.2 x |>.1.2.1],
      by simp [ha.2 x |>.1.2.2, hb.2 x |>.1.2.2]⟩,
     ⟨by simp [ha.2 x |>.2.1, hb.2 x |>.2.1],
      by simp [ha.2 x |>.2.2.1, hb.2 x |>.2.2.1],
      by simp [ha.2 x |>.2.2.2, hb.2 x |>.2.2.2]⟩⟩⟩
  smul_mem' c {a} ha := ⟨fun y ↦
    ⟨⟨by simp [ha.1 y |>.1.1], by simp [ha.1 y |>.1.2.1], by simp [ha.1 y |>.1.2.2]⟩,
     ⟨by simp [ha.1 y |>.2.1], by simp [ha.1 y |>.2.2.1], by simp [ha.1 y |>.2.2.2]⟩⟩,
    fun x ↦
    ⟨⟨by simp [ha.2 x |>.1.1], by simp [ha.2 x |>.1.2.1], by simp [ha.2 x |>.1.2.2]⟩,
     ⟨by simp [ha.2 x |>.2.1], by simp [ha.2 x |>.2.2.1], by simp [ha.2 x |>.2.2.2]⟩⟩⟩

@[simp, grind =] theorem mem_simplySupportedPlateSubspace_iff {L_p B_p : ℝ}
    {q : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)} :
    q ∈ simplySupportedPlateSubspace L_p B_p ↔
      (∀ y, (q.2.1 0 y = 0 ∧ q.2.2.1 0 y = 0 ∧ q.2.2.2.2 0 y = 0) ∧
        (q.2.1 L_p y = 0 ∧ q.2.2.1 L_p y = 0 ∧ q.2.2.2.2 L_p y = 0)) ∧
      (∀ x, (q.1 x 0 = 0 ∧ q.2.2.1 x 0 = 0 ∧ q.2.2.2.1 x 0 = 0) ∧
        (q.1 x B_p = 0 ∧ q.2.2.1 x B_p = 0 ∧ q.2.2.2.1 x B_p = 0)) := Iff.rfl

end MindlinPlateBoundarySubspaces

end Papers.arxiv_2104_05818
