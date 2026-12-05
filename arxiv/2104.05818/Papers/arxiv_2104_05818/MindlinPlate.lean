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

public import Papers.arxiv_2104_05818.TimoshenkoBeam

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Application to Nonlocal Mindlin Plates: Kinematics and Through-Thickness Reduction

Displacement-driven nonlocal Mindlin plate kinematics, 3D-to-midplane nonlocal strain reductions,
Erratum 6A (in-plane shear strain `(x, y)` symmetry), through-thickness membrane/bending/shear
strain-energy and external-work integration, Erratum 1B (`1 / 2` strain-energy prefactor), and
Kirchhoff thin-plate recovery.

## Source correspondence

- `arXiv:2104.05818v1`, `Main.tex`, `\label{sec: application}`:
  - `\label{sec: plates}`, Eqs. (43)–(47) (`Main.tex:528–584`) and `Plate.pdf`:
    `mindlinDisplacement`, `nonlocalStrain_mindlin_00`, `nonlocalStrain_mindlin_11`,
    `two_mul_nonlocalStrain_mindlin_01`, `two_mul_nonlocalStrain_mindlin_transverse`,
    `printedMindlinGammaXY`, `exists_polynomial_mindlin_printed_gamma_xy_ne`,
    `plateExtensionalRigidity`, `plateFlexuralRigidity`, `plateShearRigidity`,
    `mindlin3DEnergyDensity`, `mindlin3DStrainEnergy`, `printedMindlin3DStrainEnergy`,
    `printedMindlin3DStrainEnergy_eq_two_mul`, `mindlinMembraneEnergy`, `mindlinBendingEnergy`,
    `mindlinShearEnergy`, `mindlinPlateEnergy`, `mindlin3DStrainEnergy_eq_mindlinPlateEnergy`,
    `mindlin3DExternalWork`, `mindlin3DExternalWork_eq`,
    `mindlinPlateEnergy_kirchhoff_recovery`.

## Formalization Notes

- **Erratum 1B** (`Main.tex:577`, Eq. (45)): the printed Mindlin strain-energy formula omits
  the leading factor `1 / 2` present in Eqs. (3) and (8) (`Main.tex:147, 187`), whereas the
  external work formula Eq. (46) omits `1 / 2` (exact for linear work);
  `printedMindlin3DStrainEnergy_eq_two_mul` proves the printed expression equals `2 * Π`.
- **Erratum 6A** (`Main.tex:563`, Eq. (44c)): the bending shear contribution is printed as
  `z (\overline{D}_y \theta_x + \overline{D}_y \theta_y)` rather than
  `z (\overline{D}_y \theta_x + \overline{D}_x \theta_y)`;
  `exists_polynomial_mindlin_printed_gamma_xy_ne` proves the printed expression disagrees with
  `2 * ε_{xy}` and breaks `(x, y)` shear symmetry on smooth polynomial rotations.
-/

public section

namespace Papers.arxiv_2104_05818

open Elasticity Filter MeasureTheory
open scoped Topology Matrix.Norms.Frobenius InnerProductSpace

private lemma intervalIntegrable_coordDeriv_smul_plate {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {a b : ℝ} {j : Fin d}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (r : ℝ)
    (h : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s)) volume a b) :
    IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (r • φ) (updateCoord x j s))
      volume a b := by
  have hfn : (fun s ↦ K x (updateCoord x j s) * coordDeriv j (r • φ) (updateCoord x j s)) =
      fun s ↦ r * (K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s)) :=
    funext fun s ↦ by rw [coordDeriv_smul]; ring
  rw [hfn]; exact h.const_mul r

private lemma integral_symm_const_plate (h c : ℝ) : (∫ _z in (-h / 2)..(h / 2), c) = h * c := by
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma integral_symm_id_plate (h : ℝ) : (∫ z in (-h / 2)..(h / 2), z) = 0 := by
  rw [integral_id]; ring

private lemma integral_symm_sq_plate (h : ℝ) :
    (∫ z in (-h / 2)..(h / 2), z ^ 2) = h ^ 3 / 12 := by
  have h2 : (2 : ℕ) + 1 = 3 := rfl
  rw [integral_pow]; norm_num [h2]; ring

private lemma nonlocalPartDeriv_inplane_sub_const_mul_plate
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (lMinusj lPlusj cMinusj cPlusj : EuclideanSpace ℝ (Fin 3) → ℝ)
    {j : Fin 3} (hj2 : j ≠ 2) {f g : ℝ → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ s, DifferentiableAt ℝ (fun t ↦ f (updateCoord x j t 0) (updateCoord x j t 1)) s)
    (hg : ∀ s, DifferentiableAt ℝ (fun t ↦ g (updateCoord x j t 0) (updateCoord x j t 1)) s)
    (hIntfM : IntervalIntegrable
      (fun s ↦
        K x (updateCoord x j s) * coordDeriv j (fun y ↦ f (y 0) (y 1)) (updateCoord x j s))
      volume (x j - lMinusj x) (x j))
    (hIntfP : IntervalIntegrable
      (fun s ↦
        K x (updateCoord x j s) * coordDeriv j (fun y ↦ f (y 0) (y 1)) (updateCoord x j s))
      volume (x j) (x j + lPlusj x))
    (hIntgM : IntervalIntegrable
      (fun s ↦
        K x (updateCoord x j s) * coordDeriv j (fun y ↦ g (y 0) (y 1)) (updateCoord x j s))
      volume (x j - lMinusj x) (x j))
    (hIntgP : IntervalIntegrable
      (fun s ↦
        K x (updateCoord x j s) * coordDeriv j (fun y ↦ g (y 0) (y 1)) (updateCoord x j s))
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
    (intervalIntegrable_coordDeriv_smul_plate (x 2) hIntgM) hIntfP
    (intervalIntegrable_coordDeriv_smul_plate (x 2) hIntgP), nonlocalPartDeriv_smul]

private lemma coordDeriv_two_mindlin_zero (u₀ θₓ : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    coordDeriv 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ u₀ (y 0) (y 1) - y 2 * θₓ (y 0) (y 1)) x =
      -θₓ (x 0) (x 1) := by
  have hd : HasDerivAt (fun s : ℝ ↦ u₀ (x 0) (x 1) - s * θₓ (x 0) (x 1))
      (-θₓ (x 0) (x 1)) (x 2) := by
    simpa using ((hasDerivAt_id' (x 2)).mul_const (θₓ (x 0) (x 1))).const_sub (u₀ (x 0) (x 1))
  have hfn : (fun s : ℝ ↦ u₀ (updateCoord x 2 s 0) (updateCoord x 2 s 1) -
      updateCoord x 2 s 2 * θₓ (updateCoord x 2 s 0) (updateCoord x 2 s 1)) =
      fun s : ℝ ↦ u₀ (x 0) (x 1) - s * θₓ (x 0) (x 1) := funext fun s ↦ by simp
  rw [coordDeriv_def, hfn]; exact hd.deriv

/-! ### Section 7.2: Nonlocal Mindlin Plate Kinematics, Strains, and Erratum 6A -/

section MindlinPlateKinematics

/-- 3D Mindlin plate displacement field
`u(x,y,z) = (u₀(x,y) - z θₓ(x,y), v₀(x,y) - z θᵧ(x,y), w₀(x,y))` (Eq. (43), `Main.tex:532`). -/
noncomputable def mindlinDisplacement (u₀ v₀ w₀ θₓ θᵧ : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u₀ (x 0) (x 1) - x 2 * θₓ (x 0) (x 1),
    v₀ (x 0) (x 1) - x 2 * θᵧ (x 0) (x 1), w₀ (x 0) (x 1)]

theorem mindlinDisplacement_def (u₀ v₀ w₀ θₓ θᵧ : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ x =
      WithLp.toLp 2 ![u₀ (x 0) (x 1) - x 2 * θₓ (x 0) (x 1),
        v₀ (x 0) (x 1) - x 2 * θᵧ (x 0) (x 1), w₀ (x 0) (x 1)] := by rfl

@[simp, grind =] theorem mindlinDisplacement_apply_zero (u₀ v₀ w₀ θₓ θᵧ : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ x 0 = u₀ (x 0) (x 1) - x 2 * θₓ (x 0) (x 1) := by
  simp [mindlinDisplacement_def]

@[simp, grind =] theorem mindlinDisplacement_apply_one (u₀ v₀ w₀ θₓ θᵧ : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ x 1 = v₀ (x 0) (x 1) - x 2 * θᵧ (x 0) (x 1) := by
  simp [mindlinDisplacement_def]

@[simp, grind =] theorem mindlinDisplacement_apply_two (u₀ v₀ w₀ θₓ θᵧ : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ x 2 = w₀ (x 0) (x 1) := by
  simp [mindlinDisplacement_def]

@[simp, grind =] theorem mindlinDisplacement_zero (x : EuclideanSpace ℝ (Fin 3)) :
    mindlinDisplacement 0 0 0 0 0 x = 0 := by
  ext i; fin_cases i <;> simp

/-- In-plane normal nonlocal strain `ε_{xx} = \overline{D}_x u₀ - z \overline{D}_x θₓ`
for a Mindlin plate (Eq. (44a)). -/
theorem nonlocalStrain_mindlin_00
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    {u₀ v₀ w₀ θₓ θᵧ : ℝ → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hu₀ : ∀ s, DifferentiableAt ℝ (fun t ↦ u₀ t (x 1)) s)
    (hθₓ : ∀ s, DifferentiableAt ℝ (fun t ↦ θₓ t (x 1)) s)
    (hIntuM : IntervalIntegrable
      (fun s ↦
        K x (updateCoord x 0 s) * coordDeriv 0 (fun y ↦ u₀ (y 0) (y 1)) (updateCoord x 0 s))
      volume (x 0 - lMinus 0 x) (x 0))
    (hIntuP : IntervalIntegrable
      (fun s ↦
        K x (updateCoord x 0 s) * coordDeriv 0 (fun y ↦ u₀ (y 0) (y 1)) (updateCoord x 0 s))
      volume (x 0) (x 0 + lPlus 0 x))
    (hIntθM : IntervalIntegrable
      (fun s ↦
        K x (updateCoord x 0 s) * coordDeriv 0 (fun y ↦ θₓ (y 0) (y 1)) (updateCoord x 0 s))
      volume (x 0 - lMinus 0 x) (x 0))
    (hIntθP : IntervalIntegrable
      (fun s ↦
        K x (updateCoord x 0 s) * coordDeriv 0 (fun y ↦ θₓ (y 0) (y 1)) (updateCoord x 0 s))
      volume (x 0) (x 0 + lPlus 0 x)) :
    nonlocalStrain K lMinus lPlus cMinus cPlus (mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ) x 0 0 =
      nonlocalPartDeriv K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0) 0
          (fun y ↦ u₀ (y 0) (y 1)) x -
        x 2 * nonlocalPartDeriv K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0) 0
          (fun y ↦ θₓ (y 0) (y 1)) x := by
  rw [nonlocalStrain_apply, ← two_mul]
  have h0 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ y 0) =
      fun y ↦ u₀ (y 0) (y 1) - y 2 * θₓ (y 0) (y 1) :=
    funext fun y ↦ mindlinDisplacement_apply_zero _ _ _ _ _ y
  rw [h0, nonlocalPartDeriv_inplane_sub_const_mul_plate K (lMinus 0) (lPlus 0)
    (cMinus 0) (cPlus 0) (by decide) (fun s ↦ by simpa using hu₀ s)
    (fun s ↦ by simpa using hθₓ s) hIntuM hIntuP hIntθM hIntθP]
  ring

/-- In-plane normal nonlocal strain `ε_{yy} = \overline{D}_y v₀ - z \overline{D}_y θᵧ`
for a Mindlin plate (Eq. (44b)). -/
theorem nonlocalStrain_mindlin_11
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    {u₀ v₀ w₀ θₓ θᵧ : ℝ → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hv₀ : ∀ s, DifferentiableAt ℝ (fun t ↦ v₀ (x 0) t) s)
    (hθᵧ : ∀ s, DifferentiableAt ℝ (fun t ↦ θᵧ (x 0) t) s)
    (hIntvM : IntervalIntegrable
      (fun s ↦
        K x (updateCoord x 1 s) * coordDeriv 1 (fun y ↦ v₀ (y 0) (y 1)) (updateCoord x 1 s))
      volume (x 1 - lMinus 1 x) (x 1))
    (hIntvP : IntervalIntegrable
      (fun s ↦
        K x (updateCoord x 1 s) * coordDeriv 1 (fun y ↦ v₀ (y 0) (y 1)) (updateCoord x 1 s))
      volume (x 1) (x 1 + lPlus 1 x))
    (hIntθM : IntervalIntegrable
      (fun s ↦
        K x (updateCoord x 1 s) * coordDeriv 1 (fun y ↦ θᵧ (y 0) (y 1)) (updateCoord x 1 s))
      volume (x 1 - lMinus 1 x) (x 1))
    (hIntθP : IntervalIntegrable
      (fun s ↦
        K x (updateCoord x 1 s) * coordDeriv 1 (fun y ↦ θᵧ (y 0) (y 1)) (updateCoord x 1 s))
      volume (x 1) (x 1 + lPlus 1 x)) :
    nonlocalStrain K lMinus lPlus cMinus cPlus (mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ) x 1 1 =
      nonlocalPartDeriv K (lMinus 1) (lPlus 1) (cMinus 1) (cPlus 1) 1
          (fun y ↦ v₀ (y 0) (y 1)) x -
        x 2 * nonlocalPartDeriv K (lMinus 1) (lPlus 1) (cMinus 1) (cPlus 1) 1
          (fun y ↦ θᵧ (y 0) (y 1)) x := by
  rw [nonlocalStrain_apply, ← two_mul]
  have h1 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ y 1) =
      fun y ↦ v₀ (y 0) (y 1) - y 2 * θᵧ (y 0) (y 1) :=
    funext fun y ↦ mindlinDisplacement_apply_one _ _ _ _ _ y
  rw [h1, nonlocalPartDeriv_inplane_sub_const_mul_plate K (lMinus 1) (lPlus 1)
    (cMinus 1) (cPlus 1) (by decide) (fun s ↦ by simpa using hv₀ s)
    (fun s ↦ by simpa using hθᵧ s) hIntvM hIntvP hIntθM hIntθP]
  ring

/-- Repaired in-plane engineering shear strain `γ_{xy} = 2 ε_{xy}` for a Mindlin plate
(Eq. (44c): `\overline{D}_y u₀ + \overline{D}_x v₀ - z (\overline{D}_y θₓ + \overline{D}_x θᵧ)`). -/
theorem two_mul_nonlocalStrain_mindlin_01
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    {u₀ v₀ w₀ θₓ θᵧ : ℝ → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hu₀ : ∀ s, DifferentiableAt ℝ (fun t ↦ u₀ (x 0) t) s)
    (hθₓ : ∀ s, DifferentiableAt ℝ (fun t ↦ θₓ (x 0) t) s)
    (hv₀ : ∀ s, DifferentiableAt ℝ (fun t ↦ v₀ t (x 1)) s)
    (hθᵧ : ∀ s, DifferentiableAt ℝ (fun t ↦ θᵧ t (x 1)) s)
    (hIntuM : IntervalIntegrable
      (fun s ↦
        K x (updateCoord x 1 s) * coordDeriv 1 (fun y ↦ u₀ (y 0) (y 1)) (updateCoord x 1 s))
      volume (x 1 - lMinus 1 x) (x 1))
    (hIntuP : IntervalIntegrable
      (fun s ↦
        K x (updateCoord x 1 s) * coordDeriv 1 (fun y ↦ u₀ (y 0) (y 1)) (updateCoord x 1 s))
      volume (x 1) (x 1 + lPlus 1 x))
    (hIntθxM : IntervalIntegrable
      (fun s ↦
        K x (updateCoord x 1 s) * coordDeriv 1 (fun y ↦ θₓ (y 0) (y 1)) (updateCoord x 1 s))
      volume (x 1 - lMinus 1 x) (x 1))
    (hIntθxP : IntervalIntegrable
      (fun s ↦
        K x (updateCoord x 1 s) * coordDeriv 1 (fun y ↦ θₓ (y 0) (y 1)) (updateCoord x 1 s))
      volume (x 1) (x 1 + lPlus 1 x))
    (hIntvM : IntervalIntegrable
      (fun s ↦
        K x (updateCoord x 0 s) * coordDeriv 0 (fun y ↦ v₀ (y 0) (y 1)) (updateCoord x 0 s))
      volume (x 0 - lMinus 0 x) (x 0))
    (hIntvP : IntervalIntegrable
      (fun s ↦
        K x (updateCoord x 0 s) * coordDeriv 0 (fun y ↦ v₀ (y 0) (y 1)) (updateCoord x 0 s))
      volume (x 0) (x 0 + lPlus 0 x))
    (hIntθyM : IntervalIntegrable
      (fun s ↦
        K x (updateCoord x 0 s) * coordDeriv 0 (fun y ↦ θᵧ (y 0) (y 1)) (updateCoord x 0 s))
      volume (x 0 - lMinus 0 x) (x 0))
    (hIntθyP : IntervalIntegrable
      (fun s ↦
        K x (updateCoord x 0 s) * coordDeriv 0 (fun y ↦ θᵧ (y 0) (y 1)) (updateCoord x 0 s))
      volume (x 0) (x 0 + lPlus 0 x)) :
    2 * nonlocalStrain K lMinus lPlus cMinus cPlus (mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ) x 0 1 =
      nonlocalPartDeriv K (lMinus 1) (lPlus 1) (cMinus 1) (cPlus 1) 1
          (fun y ↦ u₀ (y 0) (y 1)) x +
        nonlocalPartDeriv K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0) 0
          (fun y ↦ v₀ (y 0) (y 1)) x -
        x 2 *
          (nonlocalPartDeriv K (lMinus 1) (lPlus 1) (cMinus 1) (cPlus 1) 1
              (fun y ↦ θₓ (y 0) (y 1)) x +
            nonlocalPartDeriv K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0) 0
              (fun y ↦ θᵧ (y 0) (y 1)) x) := by
  rw [nonlocalStrain_apply]
  have h0 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ y 0) =
      fun y ↦ u₀ (y 0) (y 1) - y 2 * θₓ (y 0) (y 1) :=
    funext fun y ↦ mindlinDisplacement_apply_zero _ _ _ _ _ y
  have h1 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ y 1) =
      fun y ↦ v₀ (y 0) (y 1) - y 2 * θᵧ (y 0) (y 1) :=
    funext fun y ↦ mindlinDisplacement_apply_one _ _ _ _ _ y
  rw [h0, h1,
    nonlocalPartDeriv_inplane_sub_const_mul_plate K (lMinus 1) (lPlus 1) (cMinus 1) (cPlus 1)
      (by decide) (fun s ↦ by simpa using hu₀ s) (fun s ↦ by simpa using hθₓ s)
      hIntuM hIntuP hIntθxM hIntθxP,
    nonlocalPartDeriv_inplane_sub_const_mul_plate K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0)
      (by decide) (fun s ↦ by simpa using hv₀ s) (fun s ↦ by simpa using hθᵧ s)
      hIntvM hIntvP hIntθyM hIntθyP]
  ring

/-- Transverse engineering shear strains `γ_{xz} = \overline{D}_x w₀ - θₓ` (Eq. (44d)) and
`γ_{yz} = \overline{D}_y w₀ - θᵧ` (Eq. (44e)), together with `ε_{zz} = 0`, for a Mindlin plate
under canonical `z`-multipliers. -/
theorem two_mul_nonlocalStrain_mindlin_transverse
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u₀ v₀ w₀ θₓ θᵧ : ℝ → ℝ → ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hcM2 : cMinus 2 = frameInvMultiplierMinus K (lMinus 2) 2)
    (hcP2 : cPlus 2 = frameInvMultiplierPlus K (lPlus 2) 2)
    (hMinus2 : (∫ s in (x 2 - lMinus 2 x)..(x 2), K x (updateCoord x 2 s)) ≠ 0)
    (hPlus2 : (∫ s in (x 2)..(x 2 + lPlus 2 x), K x (updateCoord x 2 s)) ≠ 0) :
    2 * nonlocalStrain K lMinus lPlus cMinus cPlus (mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ) x 0 2 =
        nonlocalPartDeriv K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0) 0
          (fun y ↦ w₀ (y 0) (y 1)) x - θₓ (x 0) (x 1) ∧
      2 * nonlocalStrain K lMinus lPlus cMinus cPlus (mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ) x 1 2 =
        nonlocalPartDeriv K (lMinus 1) (lPlus 1) (cMinus 1) (cPlus 1) 1
          (fun y ↦ w₀ (y 0) (y 1)) x - θᵧ (x 0) (x 1) ∧
      nonlocalStrain K lMinus lPlus cMinus cPlus
        (mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ) x 2 2 = 0 := by
  have hsum := frameInvMultiplier_sum_integral_eq_one hMinus2 hPlus2
  refine ⟨?_, ?_, ?_⟩
  · rw [nonlocalStrain_apply]
    have hDz : nonlocalPartDeriv K (lMinus 2) (lPlus 2) (cMinus 2) (cPlus 2) 2
        (fun y ↦ mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ y 0) x = -θₓ (x 0) (x 1) := by
      simp only [mindlinDisplacement_apply_zero, nonlocalPartDeriv_def,
        coordDeriv_two_mindlin_zero, updateCoord_apply_ne x _ (by decide : (0 : Fin 3) ≠ 2),
        updateCoord_apply_ne x _ (by decide : (1 : Fin 3) ≠ 2),
        intervalIntegral.integral_mul_const, hcM2, hcP2]
      linear_combination -θₓ (x 0) (x 1) * hsum
    have hDx : nonlocalPartDeriv K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0) 0
        (fun y ↦ mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ y 2) x =
        nonlocalPartDeriv K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0) 0
          (fun y ↦ w₀ (y 0) (y 1)) x := by
      simp
    rw [hDz, hDx]; ring
  · rw [nonlocalStrain_apply]
    have hDz : nonlocalPartDeriv K (lMinus 2) (lPlus 2) (cMinus 2) (cPlus 2) 2
        (fun y ↦ mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ y 1) x = -θᵧ (x 0) (x 1) := by
      simp only [mindlinDisplacement_apply_one, nonlocalPartDeriv_def,
        coordDeriv_two_mindlin_zero, updateCoord_apply_ne x _ (by decide : (0 : Fin 3) ≠ 2),
        updateCoord_apply_ne x _ (by decide : (1 : Fin 3) ≠ 2),
        intervalIntegral.integral_mul_const, hcM2, hcP2]
      linear_combination -θᵧ (x 0) (x 1) * hsum
    have hDy : nonlocalPartDeriv K (lMinus 1) (lPlus 1) (cMinus 1) (cPlus 1) 1
        (fun y ↦ mindlinDisplacement u₀ v₀ w₀ θₓ θᵧ y 2) x =
        nonlocalPartDeriv K (lMinus 1) (lPlus 1) (cMinus 1) (cPlus 1) 1
          (fun y ↦ w₀ (y 0) (y 1)) x := by
      simp
    rw [hDz, hDy]; ring
  · simp [nonlocalStrain_apply, nonlocalPartDeriv_def, coordDeriv_def]

/-- Printed Eq. (44c) (`Main.tex:563`), which typesets `z (\overline{D}_y θₓ + \overline{D}_y θᵧ)`
instead of `z (\overline{D}_y θₓ + \overline{D}_x θᵧ)` (Erratum 6A). -/
noncomputable def printedMindlinGammaXY
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u₀ v₀ θₓ θᵧ : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  nonlocalPartDeriv K (lMinus 1) (lPlus 1) (cMinus 1) (cPlus 1) 1 (fun y ↦ u₀ (y 0) (y 1)) x +
    nonlocalPartDeriv K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0) 0 (fun y ↦ v₀ (y 0) (y 1)) x -
    x 2 *
      (nonlocalPartDeriv K (lMinus 1) (lPlus 1) (cMinus 1) (cPlus 1) 1
          (fun y ↦ θₓ (y 0) (y 1)) x +
        nonlocalPartDeriv K (lMinus 1) (lPlus 1) (cMinus 1) (cPlus 1) 1
          (fun y ↦ θᵧ (y 0) (y 1)) x)

theorem printedMindlinGammaXY_def
    (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u₀ v₀ θₓ θᵧ : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    printedMindlinGammaXY K lMinus lPlus cMinus cPlus u₀ v₀ θₓ θᵧ x =
      nonlocalPartDeriv K (lMinus 1) (lPlus 1) (cMinus 1) (cPlus 1) 1
          (fun y ↦ u₀ (y 0) (y 1)) x +
        nonlocalPartDeriv K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0) 0
          (fun y ↦ v₀ (y 0) (y 1)) x -
        x 2 *
          (nonlocalPartDeriv K (lMinus 1) (lPlus 1) (cMinus 1) (cPlus 1) 1
              (fun y ↦ θₓ (y 0) (y 1)) x +
            nonlocalPartDeriv K (lMinus 1) (lPlus 1) (cMinus 1) (cPlus 1) 1
              (fun y ↦ θᵧ (y 0) (y 1)) x) := by rfl

/-- Erratum 6A: for any exponential attenuation length `l₀ > 0` and positive horizons, the
smooth polynomial rotation field `(θₓ(x,y), θᵧ(x,y)) = (0, x)` satisfies
`\overline{D}_x θᵧ = 1 ≠ 0 = \overline{D}_y θᵧ`, so printed Eq. (44c) disagrees with
`2 * ε_{xy}` whenever `x 2 ≠ 0` and violates `(x, y)` shear-strain symmetry. -/
theorem exists_polynomial_mindlin_printed_gamma_xy_ne {l₀ : ℝ} (hl₀ : 0 < l₀)
    {lMinus lPlus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hlMinus : ∀ j : Fin 3, 0 < lMinus j x) (hlPlus : ∀ j : Fin 3, 0 < lPlus j x)
    (hz : x 2 ≠ 0) :
    let K := expNonlocalKernel (d := 3) l₀
    let cMinus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun j ↦ frameInvMultiplierMinus K (lMinus j) j
    let cPlus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun j ↦ frameInvMultiplierPlus K (lPlus j) j
    let θₓ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let θᵧ : ℝ → ℝ → ℝ := fun x₀ _ ↦ x₀
    nonlocalPartDeriv K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0) 0
        (fun y ↦ θᵧ (y 0) (y 1)) x = 1 ∧
      nonlocalPartDeriv K (lMinus 1) (lPlus 1) (cMinus 1) (cPlus 1) 1
        (fun y ↦ θᵧ (y 0) (y 1)) x = 0 ∧
      printedMindlinGammaXY K lMinus lPlus cMinus cPlus 0 0 θₓ θᵧ x ≠
        2 * nonlocalStrain K lMinus lPlus cMinus cPlus
          (mindlinDisplacement 0 0 0 θₓ θᵧ) x 0 1 := by
  intro K cMinus cPlus θₓ θᵧ
  have hIm0 : (∫ s in (x 0 - lMinus 0 x)..(x 0), K x (updateCoord x 0 s)) ≠ 0 := by
    rw [integral_expNonlocalKernel_left hl₀ (hlMinus 0).le]
    exact (mul_pos hl₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr (hlMinus 0)) hl₀)))).ne'
  have hIp0 : (∫ s in (x 0)..(x 0 + lPlus 0 x), K x (updateCoord x 0 s)) ≠ 0 := by
    rw [integral_expNonlocalKernel_right hl₀ (hlPlus 0).le]
    exact (mul_pos hl₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr (hlPlus 0)) hl₀)))).ne'
  have hDxθy : nonlocalPartDeriv K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0) 0
      (fun y ↦ θᵧ (y 0) (y 1)) x = 1 := by
    have h1 := nonlocalPartDeriv_rigidMotion_eq (0 : EuclideanSpace ℝ (Fin 3)) 1 0 0 hIm0 hIp0
    simpa [rigidMotion_apply, Fin.sum_univ_three, θᵧ, cMinus, cPlus] using h1
  have hDyθy : nonlocalPartDeriv K (lMinus 1) (lPlus 1) (cMinus 1) (cPlus 1) 1
      (fun y ↦ θᵧ (y 0) (y 1)) x = 0 := by
    simp [θᵧ, nonlocalPartDeriv_def, coordDeriv_def]
  have hK0Cont : Continuous (fun s : ℝ ↦ K x (updateCoord x 0 s)) := by
    simp only [K, expNonlocalKernel_updateCoord_right]
    exact Real.continuous_exp.comp
      (((continuous_const.sub continuous_id).abs.neg).div_const l₀)
  have hIntθy0 : ∀ a b : ℝ, IntervalIntegrable
      (fun s ↦
        K x (updateCoord x 0 s) * coordDeriv 0 (fun y ↦ θᵧ (y 0) (y 1)) (updateCoord x 0 s))
      volume a b := fun a b ↦ by
    have hcd : ∀ s : ℝ, coordDeriv 0 (fun y ↦ θᵧ (y 0) (y 1)) (updateCoord x 0 s) = 1 :=
      fun s ↦ by simp [θᵧ, coordDeriv_def]
    simp_rw [hcd, mul_one]; exact hK0Cont.intervalIntegrable a b
  have htrue := two_mul_nonlocalStrain_mindlin_01 K lMinus lPlus cMinus cPlus
    (u₀ := 0) (v₀ := 0) (w₀ := 0) (θₓ := θₓ) (θᵧ := θᵧ) (x := x)
    (fun _ ↦ differentiableAt_const 0) (fun _ ↦ differentiableAt_const 0)
    (fun _ ↦ differentiableAt_const 0) (fun _ ↦ differentiableAt_id)
    (by simp [coordDeriv_def]) (by simp [coordDeriv_def])
    (by simp [θₓ, coordDeriv_def]) (by simp [θₓ, coordDeriv_def])
    (by simp [coordDeriv_def]) (by simp [coordDeriv_def])
    (hIntθy0 _ _) (hIntθy0 _ _)
  refine ⟨hDxθy, hDyθy, fun heq ↦ hz ?_⟩
  rw [htrue] at heq
  rw [printedMindlinGammaXY_def] at heq
  simp only [θₓ, hDxθy, hDyθy] at heq
  linarith

end MindlinPlateKinematics

/-! ### Section 7.2: Through-Thickness Integration, Erratum 1B, and Kirchhoff Recovery -/

section MindlinPlateReduction

/-- Extensional (membrane) rigidity `A_p = E h_p / (1 - ν^2)` of an isotropic plate. -/
noncomputable def plateExtensionalRigidity (E ν h_p : ℝ) : ℝ := E * h_p / (1 - ν ^ 2)

theorem plateExtensionalRigidity_def (E ν h_p : ℝ) :
    plateExtensionalRigidity E ν h_p = E * h_p / (1 - ν ^ 2) := by rfl

/-- Flexural (bending) rigidity `D_p = E h_p^3 / (12 (1 - ν^2))` of an isotropic plate. -/
noncomputable def plateFlexuralRigidity (E ν h_p : ℝ) : ℝ := E * h_p ^ 3 / (12 * (1 - ν ^ 2))

theorem plateFlexuralRigidity_def (E ν h_p : ℝ) :
    plateFlexuralRigidity E ν h_p = E * h_p ^ 3 / (12 * (1 - ν ^ 2)) := by rfl

/-- Transverse shear rigidity `A_s = κ_s G h_p` of a Mindlin plate. -/
def plateShearRigidity (G κ_s h_p : ℝ) : ℝ := κ_s * G * h_p

theorem plateShearRigidity_def (G κ_s h_p : ℝ) :
    plateShearRigidity G κ_s h_p = κ_s * G * h_p := by rfl

/-- 3D Mindlin plate stored-energy density with repaired `1 / 2` prefactor (Eq. 45 integrand). -/
noncomputable def mindlin3DEnergyDensity (E ν G κ_s : ℝ)
    (Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ : ℝ → ℝ → ℝ)
    (x y z : ℝ) : ℝ :=
  let εxx := Dₓu₀ x y - z * Dₓθₓ x y
  let εyy := Dᵧv₀ x y - z * Dᵧθᵧ x y
  let γxy := Dᵧu₀ x y + Dₓv₀ x y - z * (Dᵧθₓ x y + Dₓθᵧ x y)
  let γxz := Dₓw₀ x y - θₓ x y
  let γyz := Dᵧw₀ x y - θᵧ x y
  (1 / 2 : ℝ) *
    (E / (1 - ν ^ 2) * (εxx ^ 2 + 2 * ν * εxx * εyy + εyy ^ 2) +
      G * γxy ^ 2 + κ_s * G * (γxz ^ 2 + γyz ^ 2))

theorem mindlin3DEnergyDensity_def (E ν G κ_s : ℝ)
    (Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ : ℝ → ℝ → ℝ)
    (x y z : ℝ) :
    mindlin3DEnergyDensity E ν G κ_s
        Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ x y z =
      let εxx := Dₓu₀ x y - z * Dₓθₓ x y
      let εyy := Dᵧv₀ x y - z * Dᵧθᵧ x y
      let γxy := Dᵧu₀ x y + Dₓv₀ x y - z * (Dᵧθₓ x y + Dₓθᵧ x y)
      let γxz := Dₓw₀ x y - θₓ x y
      let γyz := Dᵧw₀ x y - θᵧ x y
      (1 / 2 : ℝ) *
        (E / (1 - ν ^ 2) * (εxx ^ 2 + 2 * ν * εxx * εyy + εyy ^ 2) +
          G * γxy ^ 2 + κ_s * G * (γxz ^ 2 + γyz ^ 2)) := by rfl

/-- Through-thickness volume-integrated Mindlin plate strain energy `Π_{\text{plate}}`
(Eq. (45) with repaired `1 / 2` prefactor). -/
noncomputable def mindlin3DStrainEnergy (E ν G κ_s L_p B_p h_p : ℝ)
    (Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p, ∫ z in (-h_p / 2)..(h_p / 2),
    mindlin3DEnergyDensity E ν G κ_s
      Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ x y z

theorem mindlin3DStrainEnergy_def (E ν G κ_s L_p B_p h_p : ℝ)
    (Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ : ℝ → ℝ → ℝ) :
    mindlin3DStrainEnergy E ν G κ_s L_p B_p h_p
        Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ =
      ∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p, ∫ z in (-h_p / 2)..(h_p / 2),
        mindlin3DEnergyDensity E ν G κ_s
          Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ x y z := by rfl

/-- Printed Eq. (45) (`Main.tex:577`) omitting the leading `1 / 2` factor (Erratum 1B). -/
noncomputable def printedMindlin3DStrainEnergy (E ν G κ_s L_p B_p h_p : ℝ)
    (Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p, ∫ z in (-h_p / 2)..(h_p / 2),
    let εxx := Dₓu₀ x y - z * Dₓθₓ x y
    let εyy := Dᵧv₀ x y - z * Dᵧθᵧ x y
    let γxy := Dᵧu₀ x y + Dₓv₀ x y - z * (Dᵧθₓ x y + Dₓθᵧ x y)
    let γxz := Dₓw₀ x y - θₓ x y
    let γyz := Dᵧw₀ x y - θᵧ x y
    E / (1 - ν ^ 2) * (εxx ^ 2 + 2 * ν * εxx * εyy + εyy ^ 2) +
      G * γxy ^ 2 + κ_s * G * (γxz ^ 2 + γyz ^ 2)

theorem printedMindlin3DStrainEnergy_def (E ν G κ_s L_p B_p h_p : ℝ)
    (Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ : ℝ → ℝ → ℝ) :
    printedMindlin3DStrainEnergy E ν G κ_s L_p B_p h_p
        Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ =
      ∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p, ∫ z in (-h_p / 2)..(h_p / 2),
        let εxx := Dₓu₀ x y - z * Dₓθₓ x y
        let εyy := Dᵧv₀ x y - z * Dᵧθᵧ x y
        let γxy := Dᵧu₀ x y + Dₓv₀ x y - z * (Dᵧθₓ x y + Dₓθᵧ x y)
        let γxz := Dₓw₀ x y - θₓ x y
        let γyz := Dᵧw₀ x y - θᵧ x y
        E / (1 - ν ^ 2) * (εxx ^ 2 + 2 * ν * εxx * εyy + εyy ^ 2) +
          G * γxy ^ 2 + κ_s * G * (γxz ^ 2 + γyz ^ 2) := by rfl

/-- Erratum 1B (Mindlin plate): printed Eq. (45) equals `2 * Π_{\text{plate}}`. -/
theorem printedMindlin3DStrainEnergy_eq_two_mul (E ν G κ_s L_p B_p h_p : ℝ)
    (Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ : ℝ → ℝ → ℝ) :
    printedMindlin3DStrainEnergy E ν G κ_s L_p B_p h_p
        Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ =
      2 * mindlin3DStrainEnergy E ν G κ_s L_p B_p h_p
        Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ := by
  have h1 : ∀ x y : ℝ, (∫ z in (-h_p / 2)..(h_p / 2),
        let εxx := Dₓu₀ x y - z * Dₓθₓ x y
        let εyy := Dᵧv₀ x y - z * Dᵧθᵧ x y
        let γxy := Dᵧu₀ x y + Dₓv₀ x y - z * (Dᵧθₓ x y + Dₓθᵧ x y)
        let γxz := Dₓw₀ x y - θₓ x y
        let γyz := Dᵧw₀ x y - θᵧ x y
        E / (1 - ν ^ 2) * (εxx ^ 2 + 2 * ν * εxx * εyy + εyy ^ 2) +
          G * γxy ^ 2 + κ_s * G * (γxz ^ 2 + γyz ^ 2)) =
      2 * ∫ z in (-h_p / 2)..(h_p / 2),
        mindlin3DEnergyDensity E ν G κ_s
          Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ x y z := fun x y ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    rw [mindlin3DEnergyDensity_def]; ring
  rw [printedMindlin3DStrainEnergy_def, mindlin3DStrainEnergy_def]
  simp_rw [h1]
  simp_rw [intervalIntegral.integral_const_mul]

/-- Membrane strain energy of a Mindlin plate. -/
noncomputable def mindlinMembraneEnergy (E ν L_p B_p h_p : ℝ)
    (Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
    plateExtensionalRigidity E ν h_p *
      ((Dₓu₀ x y) ^ 2 + 2 * ν * (Dₓu₀ x y) * (Dᵧv₀ x y) + (Dᵧv₀ x y) ^ 2 +
        (1 - ν) / 2 * (Dᵧu₀ x y + Dₓv₀ x y) ^ 2)

theorem mindlinMembraneEnergy_def (E ν L_p B_p h_p : ℝ)
    (Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ : ℝ → ℝ → ℝ) :
    mindlinMembraneEnergy E ν L_p B_p h_p Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
        plateExtensionalRigidity E ν h_p *
          ((Dₓu₀ x y) ^ 2 + 2 * ν * (Dₓu₀ x y) * (Dᵧv₀ x y) + (Dᵧv₀ x y) ^ 2 +
            (1 - ν) / 2 * (Dᵧu₀ x y + Dₓv₀ x y) ^ 2) := by rfl

/-- Bending strain energy of a Mindlin plate. -/
noncomputable def mindlinBendingEnergy (E ν L_p B_p h_p : ℝ)
    (Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
    plateFlexuralRigidity E ν h_p *
      ((Dₓθₓ x y) ^ 2 + 2 * ν * (Dₓθₓ x y) * (Dᵧθᵧ x y) + (Dᵧθᵧ x y) ^ 2 +
        (1 - ν) / 2 * (Dᵧθₓ x y + Dₓθᵧ x y) ^ 2)

theorem mindlinBendingEnergy_def (E ν L_p B_p h_p : ℝ)
    (Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ : ℝ → ℝ → ℝ) :
    mindlinBendingEnergy E ν L_p B_p h_p Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
        plateFlexuralRigidity E ν h_p *
          ((Dₓθₓ x y) ^ 2 + 2 * ν * (Dₓθₓ x y) * (Dᵧθᵧ x y) + (Dᵧθᵧ x y) ^ 2 +
            (1 - ν) / 2 * (Dᵧθₓ x y + Dₓθᵧ x y) ^ 2) := by rfl

/-- Transverse shear strain energy of a Mindlin plate. -/
noncomputable def mindlinShearEnergy (G κ_s L_p B_p h_p : ℝ)
    (Dₓw₀ Dᵧw₀ θₓ θᵧ : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
    plateShearRigidity G κ_s h_p * ((Dₓw₀ x y - θₓ x y) ^ 2 + (Dᵧw₀ x y - θᵧ x y) ^ 2)

theorem mindlinShearEnergy_def (G κ_s L_p B_p h_p : ℝ)
    (Dₓw₀ Dᵧw₀ θₓ θᵧ : ℝ → ℝ → ℝ) :
    mindlinShearEnergy G κ_s L_p B_p h_p Dₓw₀ Dᵧw₀ θₓ θᵧ =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
        plateShearRigidity G κ_s h_p *
          ((Dₓw₀ x y - θₓ x y) ^ 2 + (Dᵧw₀ x y - θᵧ x y) ^ 2) := by rfl

/-- Total reduced 2D Mindlin plate strain energy
`Π_{\text{membrane}} + Π_{\text{bending}} + Π_{\text{shear}}`. -/
noncomputable def mindlinPlateEnergy (E ν G κ_s L_p B_p h_p : ℝ)
    (Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ : ℝ → ℝ → ℝ) : ℝ :=
  mindlinMembraneEnergy E ν L_p B_p h_p Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ +
    mindlinBendingEnergy E ν L_p B_p h_p Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ +
    mindlinShearEnergy G κ_s L_p B_p h_p Dₓw₀ Dᵧw₀ θₓ θᵧ

theorem mindlinPlateEnergy_def (E ν G κ_s L_p B_p h_p : ℝ)
    (Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ : ℝ → ℝ → ℝ) :
    mindlinPlateEnergy E ν G κ_s L_p B_p h_p
        Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ =
      mindlinMembraneEnergy E ν L_p B_p h_p Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ +
        mindlinBendingEnergy E ν L_p B_p h_p Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ +
        mindlinShearEnergy G κ_s L_p B_p h_p Dₓw₀ Dᵧw₀ θₓ θᵧ := by rfl

/-- Exact through-thickness integration of the 3D Mindlin plate strain energy into decoupled
membrane (`A_p`), bending (`D_p`), and transverse shear (`A_s`) energies when
`G = E / (2 (1 + ν))` and `ν ≠ ±1`. -/
theorem mindlin3DStrainEnergy_eq_mindlinPlateEnergy {E ν G κ_s L_p B_p h_p : ℝ}
    (hν1 : 1 - ν ≠ 0) (hν2 : 1 + ν ≠ 0) (hG : G = E / (2 * (1 + ν)))
    (Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ : ℝ → ℝ → ℝ)
    (hIntM : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      plateExtensionalRigidity E ν h_p *
        ((Dₓu₀ x y) ^ 2 + 2 * ν * (Dₓu₀ x y) * (Dᵧv₀ x y) + (Dᵧv₀ x y) ^ 2 +
          (1 - ν) / 2 * (Dᵧu₀ x y + Dₓv₀ x y) ^ 2)) volume 0 L_p)
    (hIntB : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      plateFlexuralRigidity E ν h_p *
        ((Dₓθₓ x y) ^ 2 + 2 * ν * (Dₓθₓ x y) * (Dᵧθᵧ x y) + (Dᵧθᵧ x y) ^ 2 +
          (1 - ν) / 2 * (Dᵧθₓ x y + Dₓθᵧ x y) ^ 2)) volume 0 L_p)
    (hIntS : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      plateShearRigidity G κ_s h_p *
        ((Dₓw₀ x y - θₓ x y) ^ 2 + (Dᵧw₀ x y - θᵧ x y) ^ 2)) volume 0 L_p)
    (hIntMy : ∀ x, IntervalIntegrable (fun y ↦
      plateExtensionalRigidity E ν h_p *
        ((Dₓu₀ x y) ^ 2 + 2 * ν * (Dₓu₀ x y) * (Dᵧv₀ x y) + (Dᵧv₀ x y) ^ 2 +
          (1 - ν) / 2 * (Dᵧu₀ x y + Dₓv₀ x y) ^ 2)) volume 0 B_p)
    (hIntBy : ∀ x, IntervalIntegrable (fun y ↦
      plateFlexuralRigidity E ν h_p *
        ((Dₓθₓ x y) ^ 2 + 2 * ν * (Dₓθₓ x y) * (Dᵧθᵧ x y) + (Dᵧθᵧ x y) ^ 2 +
          (1 - ν) / 2 * (Dᵧθₓ x y + Dₓθᵧ x y) ^ 2)) volume 0 B_p)
    (hIntSy : ∀ x, IntervalIntegrable (fun y ↦
      plateShearRigidity G κ_s h_p *
        ((Dₓw₀ x y - θₓ x y) ^ 2 + (Dᵧw₀ x y - θᵧ x y) ^ 2)) volume 0 B_p) :
    mindlin3DStrainEnergy E ν G κ_s L_p B_p h_p
        Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ =
      mindlinPlateEnergy E ν G κ_s L_p B_p h_p
        Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ := by
  have h1ν : 1 - ν ^ 2 ≠ 0 := by
    have : 1 - ν ^ 2 = (1 - ν) * (1 + ν) := by ring
    rw [this]; exact mul_ne_zero hν1 hν2
  have hzInt : ∀ x y : ℝ, (∫ z in (-h_p / 2)..(h_p / 2),
        mindlin3DEnergyDensity E ν G κ_s
          Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ x y z) =
      (1 / 2 : ℝ) *
        (plateExtensionalRigidity E ν h_p *
            ((Dₓu₀ x y) ^ 2 + 2 * ν * (Dₓu₀ x y) * (Dᵧv₀ x y) + (Dᵧv₀ x y) ^ 2 +
              (1 - ν) / 2 * (Dᵧu₀ x y + Dₓv₀ x y) ^ 2) +
          plateFlexuralRigidity E ν h_p *
            ((Dₓθₓ x y) ^ 2 + 2 * ν * (Dₓθₓ x y) * (Dᵧθᵧ x y) + (Dᵧθᵧ x y) ^ 2 +
              (1 - ν) / 2 * (Dᵧθₓ x y + Dₓθᵧ x y) ^ 2) +
          plateShearRigidity G κ_s h_p *
            ((Dₓw₀ x y - θₓ x y) ^ 2 + (Dᵧw₀ x y - θᵧ x y) ^ 2)) := fun x y ↦ by
    set a₀ := Dₓu₀ x y; set b₀ := Dᵧv₀ x y; set g₀ := Dᵧu₀ x y + Dₓv₀ x y
    set a₁ := Dₓθₓ x y; set b₁ := Dᵧθᵧ x y; set g₁ := Dᵧθₓ x y + Dₓθᵧ x y
    set sx := Dₓw₀ x y - θₓ x y; set sy := Dᵧw₀ x y - θᵧ x y
    set c0 : ℝ := E / (1 - ν ^ 2) * (a₀ ^ 2 + 2 * ν * a₀ * b₀ + b₀ ^ 2) +
      G * g₀ ^ 2 + κ_s * G * (sx ^ 2 + sy ^ 2)
    set c1 : ℝ := -2 * (E / (1 - ν ^ 2) * (a₀ * a₁ + ν * (a₀ * b₁ + a₁ * b₀) + b₀ * b₁) +
      G * g₀ * g₁)
    set c2 : ℝ := E / (1 - ν ^ 2) * (a₁ ^ 2 + 2 * ν * a₁ * b₁ + b₁ ^ 2) + G * g₁ ^ 2
    have hfun : (fun z : ℝ ↦ mindlin3DEnergyDensity E ν G κ_s
          Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ x y z) =
        fun z : ℝ ↦ (1 / 2 : ℝ) * ((c0 + c1 * z) + c2 * z ^ 2) := funext fun z ↦ by
      rw [mindlin3DEnergyDensity_def]; dsimp [c0, c1, c2, a₀, b₀, g₀, a₁, b₁, g₁, sx, sy]; ring
    have hi0 : IntervalIntegrable (fun _ : ℝ ↦ c0) volume (-h_p / 2) (h_p / 2) :=
      intervalIntegrable_const
    have hi1 : IntervalIntegrable (fun z : ℝ ↦ c1 * z) volume (-h_p / 2) (h_p / 2) :=
      (continuous_id.intervalIntegrable _ _).const_mul c1
    have hi2 : IntervalIntegrable (fun z : ℝ ↦ c2 * z ^ 2) volume (-h_p / 2) (h_p / 2) :=
      ((continuous_id.pow 2).intervalIntegrable _ _).const_mul c2
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hi0.add hi1) hi2,
      intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_symm_const_plate, integral_symm_id_plate, integral_symm_sq_plate]
    rw [plateExtensionalRigidity_def, plateFlexuralRigidity_def, plateShearRigidity_def]
    dsimp [c0, c1, c2]
    rw [hG]; field_simp [hν1, hν2, h1ν]; ring
  rw [mindlin3DStrainEnergy_def, mindlinPlateEnergy_def, mindlinMembraneEnergy_def,
    mindlinBendingEnergy_def, mindlinShearEnergy_def]
  simp_rw [hzInt]
  have hySplit : ∀ x : ℝ, (∫ y in (0 : ℝ)..B_p, (1 / 2 : ℝ) *
        (plateExtensionalRigidity E ν h_p *
            ((Dₓu₀ x y) ^ 2 + 2 * ν * (Dₓu₀ x y) * (Dᵧv₀ x y) + (Dᵧv₀ x y) ^ 2 +
              (1 - ν) / 2 * (Dᵧu₀ x y + Dₓv₀ x y) ^ 2) +
          plateFlexuralRigidity E ν h_p *
            ((Dₓθₓ x y) ^ 2 + 2 * ν * (Dₓθₓ x y) * (Dᵧθᵧ x y) + (Dᵧθᵧ x y) ^ 2 +
              (1 - ν) / 2 * (Dᵧθₓ x y + Dₓθᵧ x y) ^ 2) +
          plateShearRigidity G κ_s h_p *
            ((Dₓw₀ x y - θₓ x y) ^ 2 + (Dᵧw₀ x y - θᵧ x y) ^ 2))) =
      (1 / 2 : ℝ) * ((∫ y in (0 : ℝ)..B_p, plateExtensionalRigidity E ν h_p *
            ((Dₓu₀ x y) ^ 2 + 2 * ν * (Dₓu₀ x y) * (Dᵧv₀ x y) + (Dᵧv₀ x y) ^ 2 +
              (1 - ν) / 2 * (Dᵧu₀ x y + Dₓv₀ x y) ^ 2)) +
        (∫ y in (0 : ℝ)..B_p, plateFlexuralRigidity E ν h_p *
            ((Dₓθₓ x y) ^ 2 + 2 * ν * (Dₓθₓ x y) * (Dᵧθᵧ x y) + (Dᵧθᵧ x y) ^ 2 +
              (1 - ν) / 2 * (Dᵧθₓ x y + Dₓθᵧ x y) ^ 2)) +
        (∫ y in (0 : ℝ)..B_p, plateShearRigidity G κ_s h_p *
            ((Dₓw₀ x y - θₓ x y) ^ 2 + (Dᵧw₀ x y - θᵧ x y) ^ 2))) := fun x ↦ by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hIntMy x).add (hIntBy x)) (hIntSy x),
      intervalIntegral.integral_add (hIntMy x) (hIntBy x)]
  simp_rw [hySplit]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hIntM.add hIntB) hIntS,
    intervalIntegral.integral_add hIntM hIntB]
  ring

/-- External work `V_{\text{plate}}` on a Mindlin plate (Eq. (46), `Main.tex:582`). -/
noncomputable def mindlin3DExternalWork (L_p B_p h_p : ℝ)
    (Fₓ Fᵧ F_z M_θₓ M_θᵧ u₀ v₀ w₀ θₓ θᵧ : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p, ∫ _z in (-h_p / 2)..(h_p / 2),
    (Fₓ x y * u₀ x y + Fᵧ x y * v₀ x y + F_z x y * w₀ x y +
      M_θₓ x y * θₓ x y + M_θᵧ x y * θᵧ x y)

theorem mindlin3DExternalWork_def (L_p B_p h_p : ℝ)
    (Fₓ Fᵧ F_z M_θₓ M_θᵧ u₀ v₀ w₀ θₓ θᵧ : ℝ → ℝ → ℝ) :
    mindlin3DExternalWork L_p B_p h_p Fₓ Fᵧ F_z M_θₓ M_θᵧ u₀ v₀ w₀ θₓ θᵧ =
      ∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p, ∫ _z in (-h_p / 2)..(h_p / 2),
        (Fₓ x y * u₀ x y + Fᵧ x y * v₀ x y + F_z x y * w₀ x y +
          M_θₓ x y * θₓ x y + M_θᵧ x y * θᵧ x y) := by rfl

/-- Through-thickness reduction of the Mindlin plate external work `V_{\text{plate}}`. -/
theorem mindlin3DExternalWork_eq (L_p B_p h_p : ℝ)
    (Fₓ Fᵧ F_z M_θₓ M_θᵧ u₀ v₀ w₀ θₓ θᵧ : ℝ → ℝ → ℝ) :
    mindlin3DExternalWork L_p B_p h_p Fₓ Fᵧ F_z M_θₓ M_θᵧ u₀ v₀ w₀ θₓ θᵧ =
      h_p * ∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p,
        (Fₓ x y * u₀ x y + Fᵧ x y * v₀ x y + F_z x y * w₀ x y +
          M_θₓ x y * θₓ x y + M_θᵧ x y * θᵧ x y) := by
  rw [mindlin3DExternalWork_def]
  simp_rw [integral_symm_const_plate, intervalIntegral.integral_const_mul]

/-- Kirchhoff thin-plate strain-energy recovery when the transverse shear strains vanish
(`θₓ = \overline{D}_x w₀` and `θᵧ = \overline{D}_y w₀`). -/
theorem mindlinPlateEnergy_kirchhoff_recovery (E ν G κ_s L_p B_p h_p : ℝ)
    (Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ : ℝ → ℝ → ℝ) :
    mindlinPlateEnergy E ν G κ_s L_p B_p h_p
        Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ Dₓw₀ Dᵧw₀ =
      mindlinMembraneEnergy E ν L_p B_p h_p Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ +
        mindlinBendingEnergy E ν L_p B_p h_p Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ := by
  simp [mindlinPlateEnergy_def, mindlinShearEnergy_def]

end MindlinPlateReduction

end Papers.arxiv_2104_05818
