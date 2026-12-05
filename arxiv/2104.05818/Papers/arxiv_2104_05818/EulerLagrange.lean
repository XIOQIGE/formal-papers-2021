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

public import Papers.arxiv_2104_05818.HamiltonPrinciple

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Hamilton's Principle and Strong-Form Nonlocal Euler–Lagrange Governing Equations

Kinetic energy, external work, Hamilton's action functional (`Eqs. (27)–(28)`), its Gateaux
first variation integrated by parts in space and time (`hasDerivAt_boxHamiltonAction_eq_ibp`),
and the strong-form nonlocal elastodynamic governing equation (`Eq. (29)`). The
nonlocal natural traction boundary conditions (`Eq. (30)`) are formalized in
`Papers.arxiv_2104_05818.BoundaryConditions`.

## Main declarations

- `nonlocalKineticEnergy`, `boxExternalWork`, `timeDeriv`, `boxHamiltonAction`,
  `IsAdmissibleNonlocalDisp`.
- `nonlocalStrain_add_smul`, `nonlocalTotalEnergy_add_smul`, `boxExternalWork_add_smul`,
  `nonlocalKineticEnergy_add_smul`, `hasDerivAt_boxHamiltonAction_eq_ibp`.
- `eulerLagrange_nonlocal_elastodynamics`.

## Source correspondence

- `arXiv:2104.05818v1`, `Main.tex`, `\label{sec: GDE}`
  (`Main.tex:340–382`, Eqs. (27)–(33)) and `\label{sec: Appendix_B}` (`Main.tex:660–710`,
  Eqs. (48)–(54)):
  - `\label{eq: extended_hamiltons_principle1}`–`\label{eq: extended_hamiltons_principle2}`
    (`boxHamiltonAction`, `hasDerivAt_boxHamiltonAction_eq_ibp`).
  - `\label{eq: GDE}` (`eulerLagrange_nonlocal_elastodynamics`).
-/

public section

namespace Papers.arxiv_2104_05818

open Elasticity Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Section 1: Action Functional and Quadratic Variation Expansions -/

section ActionAndVariations

/-- Kinetic energy `T(v) = (1/2) ∫_Ω ρ(x) ⟪v(x), v(x)⟫_ℝ dx` in Eq. (28) (`Main.tex:352`). -/
noncomputable def nonlocalKineticEnergy {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Ω, ρ x * ⟪v x, v x⟫_ℝ
theorem nonlocalKineticEnergy_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    nonlocalKineticEnergy Ω ρ v = (1 / 2 : ℝ) * ∫ x in Ω, ρ x * ⟪v x, v x⟫_ℝ := by rfl

/-- External work `V(u) = ∫_Ω ⟪b̄, u⟫_ℝ dV + ∫_{∂Ω} ⟪t̄, u⟫_ℝ dA` on `boxDomain a b` in Eq. (28)
(`Main.tex:352`). -/
noncomputable def boxExternalWork {m : ℕ} (a b : Fin (m + 1) → ℝ)
    (bodyForce : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (surfaceTraction : Fin (m + 1) → Bool → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (m + 1)))
    (u : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  (∫ x in boxDomain a b, ⟪bodyForce x, u x⟫_ℝ) +
    ∑ j : Fin (m + 1),
      ((∫ w in faceBoxDomain a b j, ⟪surfaceTraction j true w, u (faceParam a b j true w)⟫_ℝ) +
        (∫ w in faceBoxDomain a b j, ⟪surfaceTraction j false w, u (faceParam a b j false w)⟫_ℝ))
theorem boxExternalWork_def {m : ℕ} (a b : Fin (m + 1) → ℝ)
    (bodyForce : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (surfaceTraction : Fin (m + 1) → Bool → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (m + 1)))
    (u : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) :
    boxExternalWork a b bodyForce surfaceTraction u =
      (∫ x in boxDomain a b, ⟪bodyForce x, u x⟫_ℝ) +
        ∑ j : Fin (m + 1),
          ((∫ w in faceBoxDomain a b j, ⟪surfaceTraction j true w, u (faceParam a b j true w)⟫_ℝ) +
            (∫ w in faceBoxDomain a b j,
              ⟪surfaceTraction j false w, u (faceParam a b j false w)⟫_ℝ)) := by rfl

/-- Partial time derivative `∂_t u(t, x)` at fixed material point `x`. -/
noncomputable def timeDeriv {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  deriv (fun τ ↦ u τ x) t
theorem timeDeriv_def {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    timeDeriv u t x = deriv (fun τ ↦ u τ x) t := by rfl

/-- Hamilton's action functional `∫_{t1}^{t2} (Π(u(t)) - V(u(t)) - T(u̇(t))) dt` on
`boxDomain a b` (`Eqs. (27)–(28)`, `Main.tex:347–352`). -/
noncomputable def boxHamiltonAction {m : ℕ} (t1 t2 : ℝ) (a b : Fin (m + 1) → ℝ)
    (C : FourthOrderTensor (Fin (m + 1)))
    (K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (bodyForce : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (surfaceTraction : ℝ → Fin (m + 1) → Bool → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (m + 1)))
    (u : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  ∫ t in t1..t2,
    (nonlocalTotalEnergy C K lMinus lPlus cMinus cPlus (boxDomain a b) (u t) -
      boxExternalWork a b (bodyForce t) (surfaceTraction t) (u t) -
      nonlocalKineticEnergy (boxDomain a b) ρ (timeDeriv u t))
theorem boxHamiltonAction_def {m : ℕ} (t1 t2 : ℝ) (a b : Fin (m + 1) → ℝ)
    (C : FourthOrderTensor (Fin (m + 1)))
    (K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (bodyForce : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (surfaceTraction : ℝ → Fin (m + 1) → Bool → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (m + 1)))
    (u : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) :
    boxHamiltonAction t1 t2 a b C K lMinus lPlus cMinus cPlus ρ bodyForce surfaceTraction u =
      ∫ t in t1..t2,
        (nonlocalTotalEnergy C K lMinus lPlus cMinus cPlus (boxDomain a b) (u t) -
          boxExternalWork a b (bodyForce t) (surfaceTraction t) (u t) -
          nonlocalKineticEnergy (boxDomain a b) ρ (timeDeriv u t)) := by rfl

/-- Regularity and interval-integrability predicate ensuring linearity of `nonlocalStrain` in the
displacement field. -/
def IsAdmissibleNonlocalDisp {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lMinus lPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)),
    DifferentiableAt ℝ (fun s ↦ u (updateCoord x j s) i) (x j)) ∧
  (∀ (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)),
    IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ u y i) (updateCoord x j s))
      volume (x j - lMinus j x) (x j)) ∧
  (∀ (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)),
    IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ u y i) (updateCoord x j s))
      volume (x j) (x j + lPlus j x))

theorem isAdmissibleNonlocalDisp_def {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lMinus lPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsAdmissibleNonlocalDisp K lMinus lPlus u =
      ((∀ (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)),
        DifferentiableAt ℝ (fun s ↦ u (updateCoord x j s) i) (x j)) ∧
      (∀ (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable
          (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ u y i) (updateCoord x j s))
          volume (x j - lMinus j x) (x j)) ∧
      (∀ (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable
          (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ u y i) (updateCoord x j s))
          volume (x j) (x j + lPlus j x))) := by rfl

@[simp, grind =] theorem isAdmissibleNonlocalDisp_iff {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {lMinus lPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsAdmissibleNonlocalDisp K lMinus lPlus u ↔
      ((∀ (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)),
        DifferentiableAt ℝ (fun s ↦ u (updateCoord x j s) i) (x j)) ∧
      (∀ (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable
          (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ u y i) (updateCoord x j s))
          volume (x j - lMinus j x) (x j)) ∧
      (∀ (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable
          (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ u y i) (updateCoord x j s))
          volume (x j) (x j + lPlus j x))) := Iff.rfl

lemma nonlocalStrain_add_smul {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {lMinus lPlus cMinus cPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {u η : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : IsAdmissibleNonlocalDisp K lMinus lPlus u)
    (hη : IsAdmissibleNonlocalDisp K lMinus lPlus η) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalStrain K lMinus lPlus cMinus cPlus (fun y ↦ u y + ε • η y) x =
      nonlocalStrain K lMinus lPlus cMinus cPlus u x +
        ε • nonlocalStrain K lMinus lPlus cMinus cPlus η x := by
  have hpart : ∀ (i j : Fin d) (z : EuclideanSpace ℝ (Fin d)),
      nonlocalPartDeriv K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j
        (fun y ↦ (u y + ε • η y) i) z =
      nonlocalPartDeriv K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j (fun y ↦ u y i) z +
        ε * nonlocalPartDeriv K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j
          (fun y ↦ η y i) z := fun i j z ↦ by
    have hcd : ∀ s : ℝ,
        coordDeriv j (fun y ↦ (u y + ε • η y) i) (updateCoord z j s) =
          coordDeriv j (fun y ↦ u y i) (updateCoord z j s) +
            ε * coordDeriv j (fun y ↦ η y i) (updateCoord z j s) := fun s ↦ by
      have hfu : DifferentiableAt ℝ (fun t ↦ u (updateCoord (updateCoord z j s) j t) i)
          ((updateCoord z j s) j) := hu.1 i j (updateCoord z j s)
      have hfη : DifferentiableAt ℝ (fun t ↦ η (updateCoord (updateCoord z j s) j t) i)
          ((updateCoord z j s) j) := hη.1 i j (updateCoord z j s)
      rw [coordDeriv_def, coordDeriv_def, coordDeriv_def]
      have hfun : (fun t ↦ (u (updateCoord (updateCoord z j s) j t) +
            ε • η (updateCoord (updateCoord z j s) j t)) i) =
          (fun t ↦ u (updateCoord (updateCoord z j s) j t) i) +
            ε • (fun t ↦ η (updateCoord (updateCoord z j s) j t) i) := by
        ext t; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hfun, deriv_add hfu (hfη.const_smul ε), deriv_const_smul _ hfη, smul_eq_mul]
    rw [nonlocalPartDeriv_def, nonlocalPartDeriv_def, nonlocalPartDeriv_def]
    have h1 : (fun s ↦ K z (updateCoord z j s) *
          coordDeriv j (fun y ↦ (u y + ε • η y) i) (updateCoord z j s)) =
        fun s ↦ K z (updateCoord z j s) * coordDeriv j (fun y ↦ u y i) (updateCoord z j s) +
          ε * (K z (updateCoord z j s) * coordDeriv j (fun y ↦ η y i) (updateCoord z j s)) := by
      ext s; rw [hcd s]; ring
    rw [h1, intervalIntegral.integral_add (hu.2.1 i j z) ((hη.2.1 i j z).const_mul ε),
      intervalIntegral.integral_add (hu.2.2 i j z) ((hη.2.2 i j z).const_mul ε),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, nonlocalStrain_apply, smul_eq_mul, hpart]
  ring

/-- Quadratic expansion of the nonlocal strain energy functional under `u ↦ u + ε • η`. -/
theorem nonlocalTotalEnergy_add_smul {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {C : FourthOrderTensor (Fin d)} (hC : IsHookeTensor C)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {lMinus lPlus cMinus cPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {u η : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : IsAdmissibleNonlocalDisp K lMinus lPlus u)
    (hη : IsAdmissibleNonlocalDisp K lMinus lPlus η)
    (hint_uu : IntegrableOn (nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u) Ω)
    (hint_uη : IntegrableOn (fun x ↦
      ⟪nonlocalStress C K lMinus lPlus cMinus cPlus u x,
        nonlocalStrain K lMinus lPlus cMinus cPlus η x⟫_ℝ) Ω)
    (hint_ηη : IntegrableOn (nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus η) Ω)
    (ε : ℝ) :
    nonlocalTotalEnergy C K lMinus lPlus cMinus cPlus Ω (fun x ↦ u x + ε • η x) =
      nonlocalTotalEnergy C K lMinus lPlus cMinus cPlus Ω u +
        ε * (∫ x in Ω, ⟪nonlocalStress C K lMinus lPlus cMinus cPlus u x,
          nonlocalStrain K lMinus lPlus cMinus cPlus η x⟫_ℝ) +
        ε ^ 2 * nonlocalTotalEnergy C K lMinus lPlus cMinus cPlus Ω η := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus (fun y ↦ u y + ε • η y) x =
        nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x +
          ε * ⟪nonlocalStress C K lMinus lPlus cMinus cPlus u x,
            nonlocalStrain K lMinus lPlus cMinus cPlus η x⟫_ℝ +
          ε ^ 2 * nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus η x := fun x ↦ by
    have hcomm :
        (∑ i, ∑ j, applyMatrix C (nonlocalStrain K lMinus lPlus cMinus cPlus u x) i j *
          nonlocalStrain K lMinus lPlus cMinus cPlus η x i j) =
        ∑ i, ∑ j, applyMatrix C (nonlocalStrain K lMinus lPlus cMinus cPlus η x) i j *
          nonlocalStrain K lMinus lPlus cMinus cPlus u x i j := by
      simpa only [Matrix.frobenius_real_inner_eq_sum_mul] using
        frobenius_inner_applyMatrix_comm (isHookeTensor_iff.mp hC).2
          (nonlocalStrain K lMinus lPlus cMinus cPlus u x)
          (nonlocalStrain K lMinus lPlus cMinus cPlus η x)
    have hpt1 : ∀ i j : Fin d,
        (applyMatrix C (nonlocalStrain K lMinus lPlus cMinus cPlus u x) i j +
          ε * applyMatrix C (nonlocalStrain K lMinus lPlus cMinus cPlus η x) i j) *
        (nonlocalStrain K lMinus lPlus cMinus cPlus u x i j +
          ε * nonlocalStrain K lMinus lPlus cMinus cPlus η x i j) =
        applyMatrix C (nonlocalStrain K lMinus lPlus cMinus cPlus u x) i j *
          nonlocalStrain K lMinus lPlus cMinus cPlus u x i j +
        ε * (applyMatrix C (nonlocalStrain K lMinus lPlus cMinus cPlus u x) i j *
          nonlocalStrain K lMinus lPlus cMinus cPlus η x i j +
          applyMatrix C (nonlocalStrain K lMinus lPlus cMinus cPlus η x) i j *
          nonlocalStrain K lMinus lPlus cMinus cPlus u x i j) +
        ε ^ 2 * (applyMatrix C (nonlocalStrain K lMinus lPlus cMinus cPlus η x) i j *
          nonlocalStrain K lMinus lPlus cMinus cPlus η x i j) := fun i j ↦ by ring
    rw [nonlocalEnergyDensity_def, nonlocalEnergyDensity_def, nonlocalEnergyDensity_def,
      hookeStoredEnergy_def, hookeStoredEnergy_def, hookeStoredEnergy_def,
      nonlocalStress_def, nonlocalStrain_add_smul hu hη ε x, applyMatrix_add_right,
      applyMatrix_smul_right]
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, hpt1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hcomm]
    ring
  have hint12 : IntegrableOn (fun x ↦
      nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x +
        ε * ⟪nonlocalStress C K lMinus lPlus cMinus cPlus u x,
          nonlocalStrain K lMinus lPlus cMinus cPlus η x⟫_ℝ) Ω :=
    hint_uu.add (hint_uη.const_mul ε)
  rw [nonlocalTotalEnergy_def, nonlocalTotalEnergy_def, nonlocalTotalEnergy_def]
  simp_rw [hpt]
  rw [MeasureTheory.integral_add hint12 (hint_ηη.const_mul (ε ^ 2)),
    MeasureTheory.integral_add hint_uu (hint_uη.const_mul ε),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

/-- Linearity of `boxExternalWork` under `u ↦ u + ε • η`. -/
theorem boxExternalWork_add_smul {m : ℕ} {a b : Fin (m + 1) → ℝ}
    {bodyForce : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {surfaceTraction : Fin (m + 1) → Bool → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (m + 1))}
    {u η : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hint_bu : IntegrableOn (fun x ↦ ⟪bodyForce x, u x⟫_ℝ) (boxDomain a b))
    (hint_bη : IntegrableOn (fun x ↦ ⟪bodyForce x, η x⟫_ℝ) (boxDomain a b))
    (hint_tu : ∀ j upper, IntegrableOn
      (fun w ↦ ⟪surfaceTraction j upper w, u (faceParam a b j upper w)⟫_ℝ) (faceBoxDomain a b j))
    (hint_tη : ∀ j upper, IntegrableOn
      (fun w ↦ ⟪surfaceTraction j upper w, η (faceParam a b j upper w)⟫_ℝ) (faceBoxDomain a b j))
    (ε : ℝ) :
    boxExternalWork a b bodyForce surfaceTraction (fun x ↦ u x + ε • η x) =
      boxExternalWork a b bodyForce surfaceTraction u +
        ε * boxExternalWork a b bodyForce surfaceTraction η := by
  rw [boxExternalWork_def, boxExternalWork_def, boxExternalWork_def]
  have hb : (∫ x in boxDomain a b, ⟪bodyForce x, u x + ε • η x⟫_ℝ) =
      (∫ x in boxDomain a b, ⟪bodyForce x, u x⟫_ℝ) +
        ε * (∫ x in boxDomain a b, ⟪bodyForce x, η x⟫_ℝ) := by
    simp_rw [inner_add_right, real_inner_smul_right]
    rw [MeasureTheory.integral_add hint_bu (hint_bη.const_mul ε), MeasureTheory.integral_const_mul]
  have hf : ∀ (j : Fin (m + 1)) (upper : Bool),
      (∫ w in faceBoxDomain a b j,
        ⟪surfaceTraction j upper w, u (faceParam a b j upper w) +
          ε • η (faceParam a b j upper w)⟫_ℝ) =
      (∫ w in faceBoxDomain a b j, ⟪surfaceTraction j upper w, u (faceParam a b j upper w)⟫_ℝ) +
        ε * (∫ w in faceBoxDomain a b j,
          ⟪surfaceTraction j upper w, η (faceParam a b j upper w)⟫_ℝ) := fun j upper ↦ by
    simp_rw [inner_add_right, real_inner_smul_right]
    rw [MeasureTheory.integral_add (hint_tu j upper) ((hint_tη j upper).const_mul ε),
      MeasureTheory.integral_const_mul]
  have hsum : (∑ j : Fin (m + 1),
      ((∫ w in faceBoxDomain a b j,
          ⟪surfaceTraction j true w, u (faceParam a b j true w) +
            ε • η (faceParam a b j true w)⟫_ℝ) +
        (∫ w in faceBoxDomain a b j,
          ⟪surfaceTraction j false w, u (faceParam a b j false w) +
            ε • η (faceParam a b j false w)⟫_ℝ))) =
      (∑ j : Fin (m + 1),
        ((∫ w in faceBoxDomain a b j,
            ⟪surfaceTraction j true w, u (faceParam a b j true w)⟫_ℝ) +
          (∫ w in faceBoxDomain a b j,
            ⟪surfaceTraction j false w, u (faceParam a b j false w)⟫_ℝ))) +
      ε * (∑ j : Fin (m + 1),
        ((∫ w in faceBoxDomain a b j,
            ⟪surfaceTraction j true w, η (faceParam a b j true w)⟫_ℝ) +
          (∫ w in faceBoxDomain a b j,
            ⟪surfaceTraction j false w, η (faceParam a b j false w)⟫_ℝ))) := by
    simp_rw [hf, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hb, hsum]; ring

/-- Quadratic expansion of the kinetic energy functional under `u ↦ u + ε • η`. -/
theorem nonlocalKineticEnergy_add_smul {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u η : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hu : ∀ x, DifferentiableAt ℝ (fun τ ↦ u τ x) t)
    (hη : ∀ x, DifferentiableAt ℝ (fun τ ↦ η τ x) t)
    (hint_uu : IntegrableOn (fun x ↦ ρ x * ⟪timeDeriv u t x, timeDeriv u t x⟫_ℝ) Ω)
    (hint_uη : IntegrableOn (fun x ↦ ρ x * ⟪timeDeriv u t x, timeDeriv η t x⟫_ℝ) Ω)
    (hint_ηη : IntegrableOn (fun x ↦ ρ x * ⟪timeDeriv η t x, timeDeriv η t x⟫_ℝ) Ω)
    (ε : ℝ) :
    nonlocalKineticEnergy Ω ρ (timeDeriv (fun τ x ↦ u τ x + ε • η τ x) t) =
      nonlocalKineticEnergy Ω ρ (timeDeriv u t) +
        ε * (∫ x in Ω, ρ x * ⟪timeDeriv u t x, timeDeriv η t x⟫_ℝ) +
        ε ^ 2 * nonlocalKineticEnergy Ω ρ (timeDeriv η t) := by
  have htd : ∀ x : EuclideanSpace ℝ (Fin d),
      timeDeriv (fun τ y ↦ u τ y + ε • η τ y) t x = timeDeriv u t x + ε • timeDeriv η t x :=
    fun x ↦ by
      rw [timeDeriv_def, timeDeriv_def, timeDeriv_def]
      have hfun : (fun τ ↦ u τ x + ε • η τ x) = (fun τ ↦ u τ x) + ε • (fun τ ↦ η τ x) := rfl
      rw [hfun, deriv_add (hu x) ((hη x).const_smul ε), deriv_const_smul _ (hη x)]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ρ x * ⟪timeDeriv (fun τ y ↦ u τ y + ε • η τ y) t x,
        timeDeriv (fun τ y ↦ u τ y + ε • η τ y) t x⟫_ℝ =
      ρ x * ⟪timeDeriv u t x, timeDeriv u t x⟫_ℝ +
        ε * (2 * (ρ x * ⟪timeDeriv u t x, timeDeriv η t x⟫_ℝ)) +
        ε ^ 2 * (ρ x * ⟪timeDeriv η t x, timeDeriv η t x⟫_ℝ) := fun x ↦ by
    rw [htd x, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      real_inner_comm (timeDeriv η t x) (timeDeriv u t x)]
    ring
  have hint12 : IntegrableOn (fun x ↦
      ρ x * ⟪timeDeriv u t x, timeDeriv u t x⟫_ℝ +
        ε * (2 * (ρ x * ⟪timeDeriv u t x, timeDeriv η t x⟫_ℝ))) Ω :=
    hint_uu.add ((hint_uη.const_mul 2).const_mul ε)
  rw [nonlocalKineticEnergy_def, nonlocalKineticEnergy_def, nonlocalKineticEnergy_def]
  simp_rw [hpt]
  rw [MeasureTheory.integral_add hint12 (hint_ηη.const_mul (ε ^ 2)),
    MeasureTheory.integral_add hint_uu ((hint_uη.const_mul 2).const_mul ε),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]
  ring

end ActionAndVariations

/-! ### Section 2: Strong-Form Euler–Lagrange Governing Equation and Natural Boundary Conditions -/

section EulerLagrangeEquations

private lemma integrableOn_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    (∫ x in s, ∑ i ∈ t, f i x ∂μ) = ∑ i ∈ t, ∫ x in s, f i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    simp_rw [Finset.sum_insert hk]
    rw [MeasureTheory.integral_add (hf k (Finset.mem_insert_self k t))
      (integrableOn_finset_sum_real t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma intervalIntegral_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b ∧
      (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨IntervalIntegrable.zero, by simp⟩
  | @insert k s hk ih =>
    have hrest := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hkInt := hf k (Finset.mem_insert_self k s)
    simp_rw [Finset.sum_insert hk]
    exact ⟨hkInt.add hrest.1, by rw [intervalIntegral.integral_add hkInt hrest.1, hrest.2]⟩

private lemma continuousOn_finset_sum_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} {T : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) T) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_setIntegral_of_isCompact {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {t1 t2 : ℝ} (ht12 : t1 ≤ t2)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (ht : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2)
      (Set.Icc t1 t2 ×ˢ K)) :
    ContinuousOn (fun t ↦ ∫ x in K, f t x) (Set.Icc t1 t2) := by
  by_cases hKne : K.Nonempty
  · have hprod_ne : (Set.Icc t1 t2 ×ˢ K).Nonempty :=
      ⟨(t1, hKne.some), Set.left_mem_Icc.mpr ht12, hKne.some_mem⟩
    rcases (isCompact_Icc.prod hK).exists_isMaxOn hprod_ne ht.norm with ⟨p0, _, hp0max⟩
    let M : ℝ := ‖f p0.1 p0.2‖
    intro t0 ht0
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with t htm
      have htx : ContinuousOn (fun x ↦ f t x) K :=
        ht.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ Set.mk_mem_prod htm hx
      exact htx.aestronglyMeasurable hK.measurableSet
    · filter_upwards [eventually_mem_nhdsWithin] with t htm
      refine ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ ?_
      exact hp0max (Set.mk_mem_prod htm hx)
    · exact integrableOn_const hK.measure_ne_top
    · refine ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ ?_
      exact (ht.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t htm ↦ Set.mk_mem_prod htm hx) t0 ht0
  · have hKemp : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    simp only [hKemp, MeasureTheory.setIntegral_empty]
    exact continuousOn_const

/-- Integration by parts in time for the kinetic variation (`Main.tex:352–356`): for variations
`η` vanishing at the initial and final times `t1` and `t2`,
`∫_{t1}^{t2} (∫_Ω ρ(x) ⟪u̇(t, x), η̇(t, x)⟫_ℝ dx) dt =
  -∫_{t1}^{t2} (∫_Ω ⟪ρ(x) • ü(t, x), η(t, x)⟫_ℝ dx) dt`. -/
theorem kinetic_variation_time_ibp {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) {t1 t2 : ℝ} (ht12 : t1 ≤ t2)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u η : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ : ContinuousOn ρ Ω)
    (hu1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ timeDeriv u p.1 p.2)
      (Set.Icc t1 t2 ×ˢ Ω))
    (hu2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ timeDeriv (timeDeriv u) p.1 p.2)
      (Set.Icc t1 t2 ×ˢ Ω))
    (huDiff : ∀ x ∈ Ω, ∀ t ∈ Set.uIcc t1 t2,
      HasDerivAt (fun τ ↦ timeDeriv u τ x) (timeDeriv (timeDeriv u) t x) t)
    (hη0 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ η p.1 p.2) (Set.Icc t1 t2 ×ˢ Ω))
    (hη1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ timeDeriv η p.1 p.2)
      (Set.Icc t1 t2 ×ˢ Ω))
    (hηDiff : ∀ x ∈ Ω, ∀ t ∈ Set.uIcc t1 t2, HasDerivAt (fun τ ↦ η τ x) (timeDeriv η t x) t)
    (hη_t1 : ∀ x ∈ Ω, η t1 x = 0) (hη_t2 : ∀ x ∈ Ω, η t2 x = 0) :
    (∫ t in t1..t2, ∫ x in Ω, ρ x * ⟪timeDeriv u t x, timeDeriv η t x⟫_ℝ) =
      -(∫ t in t1..t2, ∫ x in Ω, ⟪ρ x • timeDeriv (timeDeriv u) t x, η t x⟫_ℝ) := by
  let F1 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ ρ x * ⟪timeDeriv u t x, timeDeriv η t x⟫_ℝ
  let F2 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ ⟪ρ x • timeDeriv (timeDeriv u) t x, η t x⟫_ℝ
  have hF1_cont : ContinuousOn (Function.uncurry F1) (Set.Icc t1 t2 ×ˢ Ω) :=
    (hρ.comp continuousOn_snd fun _ (hp : _ ∈ Set.Icc t1 t2 ×ˢ Ω) ↦ hp.2).mul (hu1.inner hη1)
  have hF2_cont : ContinuousOn (Function.uncurry F2) (Set.Icc t1 t2 ×ˢ Ω) :=
    ((hρ.comp continuousOn_snd fun _ (hp : _ ∈ Set.Icc t1 t2 ×ˢ Ω) ↦ hp.2).smul hu2).inner hη0
  have hF1_int : Integrable (Function.uncurry F1)
      ((volume.restrict (Set.uIoc t1 t2)).prod (volume.restrict Ω)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hF1_cont.integrableOn_compact (isCompact_Icc.prod hΩ)).mono_set
      (Set.prod_mono_left (by rw [Set.uIoc_of_le ht12]; exact Set.Ioc_subset_Icc_self))
  have hF2_int : Integrable (Function.uncurry F2)
      ((volume.restrict (Set.uIoc t1 t2)).prod (volume.restrict Ω)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hF2_cont.integrableOn_compact (isCompact_Icc.prod hΩ)).mono_set
      (Set.prod_mono_left (by rw [Set.uIoc_of_le ht12]; exact Set.Ioc_subset_Icc_self))
  rw [intervalIntegral_integral_swap hF1_int, intervalIntegral_integral_swap hF2_int,
    ← MeasureTheory.integral_neg]
  refine MeasureTheory.setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
  have hu1_x : ContinuousOn (fun τ ↦ timeDeriv u τ x) (Set.uIcc t1 t2) := by
    rw [Set.uIcc_of_le ht12]
    exact hu1.comp (continuous_id.prodMk continuous_const).continuousOn
      fun τ hτ ↦ Set.mk_mem_prod hτ hx
  have hu2_x : ContinuousOn (fun τ ↦ timeDeriv (timeDeriv u) τ x) (Set.Icc t1 t2) :=
    hu2.comp (continuous_id.prodMk continuous_const).continuousOn
      fun τ hτ ↦ Set.mk_mem_prod hτ hx
  have hη0_x : ContinuousOn (fun τ ↦ η τ x) (Set.uIcc t1 t2) := by
    rw [Set.uIcc_of_le ht12]
    exact hη0.comp (continuous_id.prodMk continuous_const).continuousOn
      fun τ hτ ↦ Set.mk_mem_prod hτ hx
  have hη1_x : ContinuousOn (fun τ ↦ timeDeriv η τ x) (Set.Icc t1 t2) :=
    hη1.comp (continuous_id.prodMk continuous_const).continuousOn
      fun τ hτ ↦ Set.mk_mem_prod hτ hx
  have hibp_coord : ∀ i : Fin d,
      (∫ t in t1..t2, timeDeriv u t x i * timeDeriv η t x i) =
        -(∫ t in t1..t2, timeDeriv (timeDeriv u) t x i * η t x i) := fun i ↦ by
    let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap
    have hdu : ∀ t ∈ Set.Ioo (min t1 t2) (max t1 t2),
        HasDerivAt (fun τ ↦ timeDeriv u τ x i) (timeDeriv (timeDeriv u) t x i) t :=
      fun t ht ↦ proj.hasFDerivAt.comp_hasDerivAt t (huDiff x hx t (Set.Ioo_subset_Icc_self ht))
    have hdη : ∀ t ∈ Set.Ioo (min t1 t2) (max t1 t2),
        HasDerivAt (fun τ ↦ η τ x i) (timeDeriv η t x i) t :=
      fun t ht ↦ proj.hasFDerivAt.comp_hasDerivAt t (hηDiff x hx t (Set.Ioo_subset_Icc_self ht))
    have hu1_i : ContinuousOn (fun τ ↦ timeDeriv u τ x i) (Set.uIcc t1 t2) :=
      (PiLp.continuous_apply 2 _ i).comp_continuousOn hu1_x
    have hη0_i : ContinuousOn (fun τ ↦ η τ x i) (Set.uIcc t1 t2) :=
      (PiLp.continuous_apply 2 _ i).comp_continuousOn hη0_x
    have hdu_int : IntervalIntegrable (fun τ ↦ timeDeriv (timeDeriv u) τ x i) volume t1 t2 :=
      ((PiLp.continuous_apply 2 _ i).comp_continuousOn hu2_x).intervalIntegrable_of_Icc ht12
    have hdη_int : IntervalIntegrable (fun τ ↦ timeDeriv η τ x i) volume t1 t2 :=
      ((PiLp.continuous_apply 2 _ i).comp_continuousOn hη1_x).intervalIntegrable_of_Icc ht12
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu1_i hη0_i hdu hdη hdu_int hdη_int
    rw [hibp, hη_t2 x hx, hη_t1 x hx]
    simp
  have hlhs : (∫ t in t1..t2, F1 t x) =
      ρ x * ∑ i : Fin d, ∫ t in t1..t2, timeDeriv u t x i * timeDeriv η t x i := by
    have hpt : (fun t ↦ F1 t x) =
        fun t ↦ ρ x * ∑ i : Fin d, timeDeriv u t x i * timeDeriv η t x i := by
      ext t; simp [F1, PiLp.inner_apply, mul_comm]
    have hsum := intervalIntegral_finset_sum_real Finset.univ
      (f := fun i t ↦ timeDeriv u t x i * timeDeriv η t x i) (a := t1) (b := t2) fun i _ ↦
        (((PiLp.continuous_apply 2 _ i).comp_continuousOn
          (by rwa [Set.uIcc_of_le ht12] at hu1_x)).mul
          ((PiLp.continuous_apply 2 _ i).comp_continuousOn hη1_x)).intervalIntegrable_of_Icc ht12
    rw [hpt, intervalIntegral.integral_const_mul, hsum.2]
  have hrhs : (∫ t in t1..t2, F2 t x) =
      ρ x * ∑ i : Fin d, ∫ t in t1..t2, timeDeriv (timeDeriv u) t x i * η t x i := by
    have hpt : (fun t ↦ F2 t x) =
        fun t ↦ ρ x * ∑ i : Fin d, timeDeriv (timeDeriv u) t x i * η t x i := by
      ext t
      simp only [F2, PiLp.inner_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply,
        conj_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum := intervalIntegral_finset_sum_real Finset.univ
      (f := fun i t ↦ timeDeriv (timeDeriv u) t x i * η t x i) (a := t1) (b := t2) fun i _ ↦
        (((PiLp.continuous_apply 2 _ i).comp_continuousOn hu2_x).mul
          ((PiLp.continuous_apply 2 _ i).comp_continuousOn
            (by rwa [Set.uIcc_of_le ht12] at hη0_x))).intervalIntegrable_of_Icc ht12
    rw [hpt, intervalIntegral.integral_const_mul, hsum.2]
  change (∫ t in t1..t2, F1 t x) = -(∫ t in t1..t2, F2 t x)
  rw [hlhs, hrhs]
  simp_rw [hibp_coord, Finset.sum_neg_distrib]
  ring

/-- Gateaux first variation of Hamilton's action functional integrated by parts in space and time
(`Eqs. (27)–(30)`, `Main.tex:347–365`, Appendix B `Main.tex:660–710`): for variations `η`
vanishing at `t1` and `t2` with `coordDeriv j (η t) = 0` outside `openBoxDomain a b`, the
Gateaux derivative `d/dε|_{ε=0} boxHamiltonAction (u + ε • η)` equals the space-time bulk plus
boundary residual pairing. -/
theorem hasDerivAt_boxHamiltonAction_eq_ibp {m : ℕ} {t1 t2 : ℝ} (ht12 : t1 ≤ t2)
    {a b : Fin (m + 1) → ℝ} (hab : ∀ k, a k ≤ b k)
    {C : FourthOrderTensor (Fin (m + 1))} (hC : IsHookeTensor C)
    {K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {ℓMinus ℓPlus : Fin (m + 1) → ℝ}
    (hℓM : ∀ j, 0 ≤ ℓMinus j) (hℓP : ∀ j, 0 ≤ ℓPlus j)
    {cMinus cPlus : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hK : Continuous (Function.uncurry K))
    (hcM : ∀ j, Continuous (cMinus j)) (hcP : ∀ j, Continuous (cPlus j))
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hρ : ContinuousOn ρ (boxDomain a b))
    {bodyForce : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {surfaceTraction : ℝ → Fin (m + 1) → Bool → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (m + 1))}
    {u η : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (huAdm : ∀ t ∈ Set.Icc t1 t2,
      IsAdmissibleNonlocalDisp K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) (u t))
    (hηAdm : ∀ t ∈ Set.Icc t1 t2,
      IsAdmissibleNonlocalDisp K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) (η t))
    (huDiffT : ∀ t ∈ Set.Icc t1 t2, ∀ x, DifferentiableAt ℝ (fun τ ↦ u τ x) t)
    (hηDiffT : ∀ t ∈ Set.Icc t1 t2, ∀ x, DifferentiableAt ℝ (fun τ ↦ η τ x) t)
    (hUuu : ContinuousOn (fun t ↦ nonlocalTotalEnergy C K
      (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (boxDomain a b) (u t))
      (Set.Icc t1 t2))
    (hUηη : ContinuousOn (fun t ↦ nonlocalTotalEnergy C K
      (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (boxDomain a b) (η t))
      (Set.Icc t1 t2))
    (hUu_int : ∀ t ∈ Set.Icc t1 t2, IntegrableOn (nonlocalEnergyDensity C K
      (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) (boxDomain a b))
    (hUη_int : ∀ t ∈ Set.Icc t1 t2, IntegrableOn (nonlocalEnergyDensity C K
      (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (η t)) (boxDomain a b))
    (hVu : ContinuousOn (fun t ↦ boxExternalWork a b (bodyForce t) (surfaceTraction t) (u t))
      (Set.Icc t1 t2))
    (hVη : ContinuousOn (fun t ↦ boxExternalWork a b (bodyForce t) (surfaceTraction t) (η t))
      (Set.Icc t1 t2))
    (hbfCont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ bodyForce p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (htracCont : ∀ j upper, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ surfaceTraction p.1 j upper p.2)
      (Set.Icc t1 t2 ×ˢ faceBoxDomain a b j))
    (huCont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ u p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (hηCont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ η p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (hu1Cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ timeDeriv u p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (hu2Cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ timeDeriv (timeDeriv u) p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (hu2Diff : ∀ x ∈ boxDomain a b, ∀ t ∈ Set.uIcc t1 t2,
      HasDerivAt (fun τ ↦ timeDeriv u τ x) (timeDeriv (timeDeriv u) t x) t)
    (hη1Cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ timeDeriv η p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (hη1Diff : ∀ x ∈ boxDomain a b, ∀ t ∈ Set.uIcc t1 t2,
      HasDerivAt (fun τ ↦ η τ x) (timeDeriv η t x) t)
    (hη_t1 : ∀ x ∈ boxDomain a b, η t1 x = 0) (hη_t2 : ∀ x ∈ boxDomain a b, η t2 x = 0)
    (hσCont : ∀ t ∈ Set.Icc t1 t2, ContinuousOn
      (nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))
      (boxDomain a b))
    (hηSmoothX : ∀ t ∈ Set.Icc t1 t2, ContDiff ℝ 1 (η t))
    (hηDerivOut : ∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin (m + 1))
      (x : EuclideanSpace ℝ (Fin (m + 1))),
      x j ∉ Set.Ioo (a j) (b j) → coordDeriv j (fun y ↦ η t y i) x = 0)
    (hAdjCont : ∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin (m + 1)),
      ContinuousOn (adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j
        (fun y ↦ zeroOutsideBox a b
          (nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y i j))
        (boxDomain a b))
    (hAdjSliceSmooth : ∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin (m + 1)) (w : EuclideanSpace ℝ (Fin m)),
      w ∈ faceBoxDomain a b j →
        ContDiff ℝ 1 (adjointNonlocalIntOp1D
          (fun s s' ↦ K (insertCoord j w s) (insertCoord j w s'))
          (ℓMinus j) (ℓPlus j) (fun s ↦ cMinus j (insertCoord j w s))
          (fun s ↦ cPlus j (insertCoord j w s))
          (fun s ↦ zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) (insertCoord j w s) i j)))
    (hPartDerivCont : ∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin (m + 1)),
      ContinuousOn (adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j
        (fun y ↦ zeroOutsideBox a b
          (nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y i j))
        (boxDomain a b))
    (hStrainCont : ∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin (m + 1)),
      ContinuousOn (nonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j (fun y ↦ η t y i)) (boxDomain a b))
    (hStressVarCont : ContinuousOn (fun t ↦ ∫ x in boxDomain a b,
      ⟪nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t) x,
        nonlocalStrain K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (η t) x⟫_ℝ)
      (Set.Icc t1 t2)) :
    HasDerivAt
      (fun ε : ℝ ↦ boxHamiltonAction t1 t2 a b C K
        (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus ρ bodyForce surfaceTraction
        (fun t x ↦ u t x + ε • η t x))
      (∫ t in t1..t2,
        ((∫ x in boxDomain a b,
            ⟪ρ x • timeDeriv (timeDeriv u) t x -
              adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
                (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                  (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x -
              bodyForce t x, η t x⟫_ℝ) +
          ∑ j : Fin (m + 1),
            ((∫ w in faceBoxDomain a b j,
                ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
                  cMinus cPlus (outwardFaceNormal j true)
                  (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                    (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)))
                  (faceParam a b j true w) - surfaceTraction t j true w,
                  η t (faceParam a b j true w)⟫_ℝ) +
              (∫ w in faceBoxDomain a b j,
                ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
                  cMinus cPlus (outwardFaceNormal j false)
                  (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                    (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)))
                  (faceParam a b j false w) - surfaceTraction t j false w,
                  η t (faceParam a b j false w)⟫_ℝ))))
      0 := by
  have hcompBox := isCompact_boxDomain a b
  have hcompFace := isCompact_faceBoxDomain a b
  let lM : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun j _ ↦ ℓMinus j
  let lP : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun j _ ↦ ℓPlus j
  let A0 : ℝ := boxHamiltonAction t1 t2 a b C K lM lP cMinus cPlus ρ bodyForce surfaceTraction u
  let L_strain : ℝ → ℝ := fun t ↦ ∫ x in boxDomain a b,
    ⟪nonlocalStress C K lM lP cMinus cPlus (u t) x,
      nonlocalStrain K lM lP cMinus cPlus (η t) x⟫_ℝ
  let L_work : ℝ → ℝ := fun t ↦ boxExternalWork a b (bodyForce t) (surfaceTraction t) (η t)
  let L_kin : ℝ → ℝ := fun t ↦ ∫ x in boxDomain a b, ρ x * ⟪timeDeriv u t x, timeDeriv η t x⟫_ℝ
  let Q2 : ℝ → ℝ := fun t ↦
    nonlocalTotalEnergy C K lM lP cMinus cPlus (boxDomain a b) (η t) -
      nonlocalKineticEnergy (boxDomain a b) ρ (timeDeriv η t)
  let B1 : ℝ := ∫ t in t1..t2, (L_strain t - L_work t - L_kin t)
  let C2 : ℝ := ∫ t in t1..t2, Q2 t
  have hT_cont : ∀ v : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)),
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ v p.1 p.2)
        (Set.Icc t1 t2 ×ˢ boxDomain a b) →
      ContinuousOn (fun t ↦ ∫ x in boxDomain a b, ρ x * ⟪v t x, v t x⟫_ℝ) (Set.Icc t1 t2) :=
    fun v hv ↦ continuousOn_setIntegral_of_isCompact hcompBox ht12
      ((hρ.comp continuousOn_snd fun _ (hp : _ ∈ Set.Icc t1 t2 ×ˢ boxDomain a b) ↦ hp.2).mul
        (hv.inner hv))
  have hL_kin_cont : ContinuousOn L_kin (Set.Icc t1 t2) :=
    continuousOn_setIntegral_of_isCompact hcompBox ht12
      ((hρ.comp continuousOn_snd fun _ (hp : _ ∈ Set.Icc t1 t2 ×ˢ boxDomain a b) ↦ hp.2).mul
        (hu1Cont.inner hη1Cont))
  have hKu_cont : ContinuousOn (fun t ↦ nonlocalKineticEnergy (boxDomain a b) ρ (timeDeriv u t))
      (Set.Icc t1 t2) := by
    simp only [nonlocalKineticEnergy_def]
    exact continuousOn_const.mul (hT_cont _ hu1Cont)
  have hKη_cont : ContinuousOn (fun t ↦ nonlocalKineticEnergy (boxDomain a b) ρ (timeDeriv η t))
      (Set.Icc t1 t2) := by
    simp only [nonlocalKineticEnergy_def]
    exact continuousOn_const.mul (hT_cont _ hη1Cont)
  have hQ2_cont : ContinuousOn Q2 (Set.Icc t1 t2) := hUηη.sub hKη_cont
  have hA0_cont : ContinuousOn (fun t ↦
      nonlocalTotalEnergy C K lM lP cMinus cPlus (boxDomain a b) (u t) -
        boxExternalWork a b (bodyForce t) (surfaceTraction t) (u t) -
        nonlocalKineticEnergy (boxDomain a b) ρ (timeDeriv u t)) (Set.Icc t1 t2) :=
    (hUuu.sub hVu).sub hKu_cont
  have hL_cont : ContinuousOn (fun t ↦ L_strain t - L_work t - L_kin t) (Set.Icc t1 t2) :=
    (hStressVarCont.sub hVη).sub hL_kin_cont
  have hbf_x : ∀ t ∈ Set.Icc t1 t2, ContinuousOn (bodyForce t) (boxDomain a b) := fun t ht ↦
    hbfCont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ Set.mk_mem_prod ht hx
  have hu_x : ∀ t ∈ Set.Icc t1 t2, ContinuousOn (u t) (boxDomain a b) := fun t ht ↦
    huCont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ Set.mk_mem_prod ht hx
  have hη_x : ∀ t ∈ Set.Icc t1 t2, ContinuousOn (η t) (boxDomain a b) := fun t ht ↦
    hηCont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ Set.mk_mem_prod ht hx
  have hu1_x : ∀ t ∈ Set.Icc t1 t2, ContinuousOn (timeDeriv u t) (boxDomain a b) := fun t ht ↦
    hu1Cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ Set.mk_mem_prod ht hx
  have hu2_x : ∀ t ∈ Set.Icc t1 t2, ContinuousOn (timeDeriv (timeDeriv u) t) (boxDomain a b) :=
    fun t ht ↦ hu2Cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ Set.mk_mem_prod ht hx
  have hη1_x : ∀ t ∈ Set.Icc t1 t2, ContinuousOn (timeDeriv η t) (boxDomain a b) := fun t ht ↦
    hη1Cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ Set.mk_mem_prod ht hx
  have hpoly : ∀ ε : ℝ, boxHamiltonAction t1 t2 a b C K lM lP cMinus cPlus ρ bodyForce
      surfaceTraction (fun t x ↦ u t x + ε • η t x) = A0 + ε * B1 + ε ^ 2 * C2 := fun ε ↦ by
    have hpt : ∀ t ∈ Set.uIcc t1 t2,
        (nonlocalTotalEnergy C K lM lP cMinus cPlus (boxDomain a b) (fun x ↦ u t x + ε • η t x) -
          boxExternalWork a b (bodyForce t) (surfaceTraction t) (fun x ↦ u t x + ε • η t x) -
          nonlocalKineticEnergy (boxDomain a b) ρ
            (timeDeriv (fun τ x ↦ u τ x + ε • η τ x) t)) =
        (nonlocalTotalEnergy C K lM lP cMinus cPlus (boxDomain a b) (u t) -
          boxExternalWork a b (bodyForce t) (surfaceTraction t) (u t) -
          nonlocalKineticEnergy (boxDomain a b) ρ (timeDeriv u t)) +
          ε * (L_strain t - L_work t - L_kin t) + ε ^ 2 * Q2 t := fun t ht ↦ by
      rw [Set.uIcc_of_le ht12] at ht
      have hstrainη : ContinuousOn (nonlocalStrain K lM lP cMinus cPlus (η t)) (boxDomain a b) := by
        refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
        have hsum : (fun x ↦ nonlocalStrain K lM lP cMinus cPlus (η t) x i j) = fun x ↦
            (1 / 2 : ℝ) * (nonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
                (cMinus j) (cPlus j) j (fun y ↦ η t y i) x +
              nonlocalPartDeriv K (fun _ ↦ ℓMinus i) (fun _ ↦ ℓPlus i)
                (cMinus i) (cPlus i) i (fun y ↦ η t y j) x) :=
          funext fun x ↦ nonlocalStrain_apply K lM lP cMinus cPlus (η t) x i j
        rw [hsum]
        exact continuousOn_const.mul ((hStrainCont t ht i j).add (hStrainCont t ht j i))
      have hint_uη : IntegrableOn (fun x ↦
          ⟪nonlocalStress C K lM lP cMinus cPlus (u t) x,
            nonlocalStrain K lM lP cMinus cPlus (η t) x⟫_ℝ) (boxDomain a b) :=
        ((hσCont t ht).inner hstrainη).integrableOn_compact hcompBox
      have hE := nonlocalTotalEnergy_add_smul hC (huAdm t ht) (hηAdm t ht) (hUu_int t ht)
        hint_uη (hUη_int t ht) ε
      have hint_bu : IntegrableOn (fun x ↦ ⟪bodyForce t x, u t x⟫_ℝ) (boxDomain a b) :=
        ((hbf_x t ht).inner (hu_x t ht)).integrableOn_compact hcompBox
      have hint_bη : IntegrableOn (fun x ↦ ⟪bodyForce t x, η t x⟫_ℝ) (boxDomain a b) :=
        ((hbf_x t ht).inner (hη_x t ht)).integrableOn_compact hcompBox
      have hint_tu : ∀ j upper, IntegrableOn
          (fun w ↦ ⟪surfaceTraction t j upper w, u t (faceParam a b j upper w)⟫_ℝ)
          (faceBoxDomain a b j) := fun j upper ↦
        (((htracCont j upper).comp (continuous_const.prodMk continuous_id).continuousOn
            fun w hw ↦ Set.mk_mem_prod ht hw).inner
          ((hu_x t ht).comp (continuous_faceParam a b j upper).continuousOn
            fun _ hw ↦ faceParam_mem_boxDomain hab j upper hw)).integrableOn_compact
          (hcompFace j)
      have hint_tη : ∀ j upper, IntegrableOn
          (fun w ↦ ⟪surfaceTraction t j upper w, η t (faceParam a b j upper w)⟫_ℝ)
          (faceBoxDomain a b j) := fun j upper ↦
        (((htracCont j upper).comp (continuous_const.prodMk continuous_id).continuousOn
            fun w hw ↦ Set.mk_mem_prod ht hw).inner
          ((hη_x t ht).comp (continuous_faceParam a b j upper).continuousOn
            fun _ hw ↦ faceParam_mem_boxDomain hab j upper hw)).integrableOn_compact
          (hcompFace j)
      have hV := boxExternalWork_add_smul hint_bu hint_bη hint_tu hint_tη ε
      have hint_kuu : IntegrableOn
          (fun x ↦ ρ x * ⟪timeDeriv u t x, timeDeriv u t x⟫_ℝ) (boxDomain a b) :=
        (hρ.mul ((hu1_x t ht).inner (hu1_x t ht))).integrableOn_compact hcompBox
      have hint_kuη : IntegrableOn
          (fun x ↦ ρ x * ⟪timeDeriv u t x, timeDeriv η t x⟫_ℝ) (boxDomain a b) :=
        (hρ.mul ((hu1_x t ht).inner (hη1_x t ht))).integrableOn_compact hcompBox
      have hint_kηη : IntegrableOn
          (fun x ↦ ρ x * ⟪timeDeriv η t x, timeDeriv η t x⟫_ℝ) (boxDomain a b) :=
        (hρ.mul ((hη1_x t ht).inner (hη1_x t ht))).integrableOn_compact hcompBox
      have hK_exp := nonlocalKineticEnergy_add_smul (huDiffT t ht) (hηDiffT t ht)
        hint_kuu hint_kuη hint_kηη ε
      rw [hE, hV, hK_exp]
      dsimp only [L_strain, L_work, L_kin, Q2]
      ring
    rw [boxHamiltonAction_def, intervalIntegral.integral_congr hpt]
    have hI0 : IntervalIntegrable _ MeasureTheory.volume t1 t2 :=
      hA0_cont.intervalIntegrable_of_Icc ht12
    have hI1 : IntervalIntegrable _ MeasureTheory.volume t1 t2 :=
      (hL_cont.const_mul ε).intervalIntegrable_of_Icc ht12
    have hI2 : IntervalIntegrable _ MeasureTheory.volume t1 t2 :=
      (hQ2_cont.const_mul (ε ^ 2)).intervalIntegrable_of_Icc ht12
    have hI01 : IntervalIntegrable (fun t ↦
        (nonlocalTotalEnergy C K lM lP cMinus cPlus (boxDomain a b) (u t) -
          boxExternalWork a b (bodyForce t) (surfaceTraction t) (u t) -
          nonlocalKineticEnergy (boxDomain a b) ρ (timeDeriv u t)) +
        ε * (L_strain t - L_work t - L_kin t)) volume t1 t2 := hI0.add hI1
    rw [intervalIntegral.integral_add hI01 hI2, intervalIntegral.integral_add hI0 hI1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    dsimp only [A0, B1, C2]
    rw [boxHamiltonAction_def]
  have hderivPoly : HasDerivAt (fun ε : ℝ ↦ A0 + ε * B1 + ε ^ 2 * C2) B1 0 := by
    have hd : HasDerivAt (fun ε : ℝ ↦ A0 + ε * B1 + ε ^ 2 * C2)
        (0 + 1 * B1 + 2 * (0 : ℝ) ^ 1 * C2) 0 :=
      ((hasDerivAt_const 0 A0).add ((hasDerivAt_id' (0 : ℝ)).mul_const B1)).add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const C2)
    exact hd.congr_deriv (by ring)
  have hderivAct : HasDerivAt
      (fun ε : ℝ ↦ boxHamiltonAction t1 t2 a b C K lM lP cMinus cPlus ρ bodyForce surfaceTraction
        (fun t x ↦ u t x + ε • η t x)) B1 0 := by
    rw [show (fun ε : ℝ ↦ boxHamiltonAction t1 t2 a b C K lM lP cMinus cPlus ρ bodyForce
          surfaceTraction (fun t x ↦ u t x + ε • η t x)) =
        fun ε : ℝ ↦ A0 + ε * B1 + ε ^ 2 * C2 from funext hpoly]
    exact hderivPoly
  have hkin_ibp : (∫ t in t1..t2, L_kin t) =
      -(∫ t in t1..t2, ∫ x in boxDomain a b, ⟪ρ x • timeDeriv (timeDeriv u) t x, η t x⟫_ℝ) :=
    kinetic_variation_time_ibp hcompBox ht12 hρ hu1Cont hu2Cont hu2Diff hηCont hη1Cont hη1Diff
      hη_t1 hη_t2
  have hB1_eq : B1 = ∫ t in t1..t2,
      ((∫ x in boxDomain a b,
          ⟪ρ x • timeDeriv (timeDeriv u) t x -
            adjointNonlocalDiv K lM lP cMinus cPlus
              (zeroOutsideBox a b (nonlocalStress C K lM lP cMinus cPlus (u t))) x -
            bodyForce t x, η t x⟫_ℝ) +
        ∑ j : Fin (m + 1),
          ((∫ w in faceBoxDomain a b j,
              ⟪adjointNonlocalNormalTraction K lM lP cMinus cPlus (outwardFaceNormal j true)
                (zeroOutsideBox a b (nonlocalStress C K lM lP cMinus cPlus (u t)))
                (faceParam a b j true w) - surfaceTraction t j true w,
                η t (faceParam a b j true w)⟫_ℝ) +
            (∫ w in faceBoxDomain a b j,
              ⟪adjointNonlocalNormalTraction K lM lP cMinus cPlus (outwardFaceNormal j false)
                (zeroOutsideBox a b (nonlocalStress C K lM lP cMinus cPlus (u t)))
                (faceParam a b j false w) - surfaceTraction t j false w,
                η t (faceParam a b j false w)⟫_ℝ))) := by
    have hsplit_t : B1 = (∫ t in t1..t2, (L_strain t - L_work t)) - (∫ t in t1..t2, L_kin t) :=
      intervalIntegral.integral_sub ((hStressVarCont.sub hVη).intervalIntegrable_of_Icc ht12)
        (hL_kin_cont.intervalIntegrable_of_Icc ht12)
    have hacc_cont : ContinuousOn
        (fun t ↦ ∫ x in boxDomain a b, ⟪ρ x • timeDeriv (timeDeriv u) t x, η t x⟫_ℝ)
        (Set.Icc t1 t2) :=
      continuousOn_setIntegral_of_isCompact hcompBox ht12
        (((hρ.comp continuousOn_snd
          fun _ (hp : _ ∈ Set.Icc t1 t2 ×ˢ boxDomain a b) ↦ hp.2).smul hu2Cont).inner hηCont)
    have hcombine_t :
        (∫ t in t1..t2, (L_strain t - L_work t)) - (∫ t in t1..t2, L_kin t) =
        ∫ t in t1..t2, ((L_strain t - L_work t) +
          ∫ x in boxDomain a b, ⟪ρ x • timeDeriv (timeDeriv u) t x, η t x⟫_ℝ) := by
      rw [hkin_ibp, sub_neg_eq_add]
      exact (intervalIntegral.integral_add
        ((hStressVarCont.sub hVη).intervalIntegrable_of_Icc ht12)
        (hacc_cont.intervalIntegrable_of_Icc ht12)).symm
    rw [hsplit_t, hcombine_t]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le ht12] at ht
    let σt := zeroOutsideBox a b (nonlocalStress C K lM lP cMinus cPlus (u t))
    have hσSymm : ∀ x, (σt x).IsSymm := fun x ↦ by
      by_cases hx : x ∈ boxDomain a b
      · simpa only [σt, zeroOutsideBox_eq_of_mem _ hx] using
          isSymm_nonlocalStress (isHookeTensor_iff.mp hC).1 (u t) x
      · simp only [σt, zeroOutsideBox_eq_zero_of_notMem _ hx]; exact Matrix.isSymm_zero
    have hσCont_t : ContinuousOn σt (boxDomain a b) :=
      (hσCont t ht).congr fun x hx ↦ zeroOutsideBox_eq_of_mem _ hx
    have hσOut_t : ∀ x ∉ boxDomain a b, σt x = 0 := fun x hx ↦
      zeroOutsideBox_eq_zero_of_notMem _ hx
    have hLstrain_eq : L_strain t =
        ∫ x in boxDomain a b, ⟪σt x, nonlocalStrain K lM lP cMinus cPlus (η t) x⟫_ℝ :=
      MeasureTheory.setIntegral_congr_fun (measurableSet_boxDomain a b) fun x hx ↦ by
        simp only [σt, zeroOutsideBox_eq_of_mem _ hx]
    have hibp_x := integral_boxDomain_inner_stress_nonlocalStrain_eq_ibp hab hℓM hℓP hK hcM hcP
      hσSymm hσCont_t hσOut_t (hηSmoothX t ht) (hηDerivOut t ht) (hAdjCont t ht)
      (hAdjSliceSmooth t ht) (hPartDerivCont t ht) (hStrainCont t ht)
    rw [boxBoundaryFluxInner_def] at hibp_x
    have hdiv_cont : ContinuousOn (adjointNonlocalDiv K lM lP cMinus cPlus σt) (boxDomain a b) := by
      refine (PiLp.continuous_toLp 2 _).continuousOn.comp (continuousOn_pi.mpr fun i ↦ ?_)
        fun _ _ ↦ Set.mem_univ _
      have hsum : (fun x ↦ ∑ j : Fin (m + 1),
          adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
            (cMinus j) (cPlus j) j (fun y ↦ σt y i j) x) =
          fun x ↦ adjointNonlocalDiv K lM lP cMinus cPlus σt x i :=
        funext fun x ↦ (adjointNonlocalDiv_apply K lM lP cMinus cPlus σt x i).symm
      rw [← hsum]
      exact continuousOn_finset_sum_real Finset.univ fun j _ ↦ hPartDerivCont t ht i j
    have hint_div : IntegrableOn (fun x ↦
        ⟪adjointNonlocalDiv K lM lP cMinus cPlus σt x, η t x⟫_ℝ) (boxDomain a b) :=
      (hdiv_cont.inner (hη_x t ht)).integrableOn_compact hcompBox
    have hint_bf : IntegrableOn (fun x ↦ ⟪bodyForce t x, η t x⟫_ℝ) (boxDomain a b) :=
      ((hbf_x t ht).inner (hη_x t ht)).integrableOn_compact hcompBox
    have hint_acc : IntegrableOn (fun x ↦
        ⟪ρ x • timeDeriv (timeDeriv u) t x, η t x⟫_ℝ) (boxDomain a b) :=
      ((hρ.smul (hu2_x t ht)).inner (hη_x t ht)).integrableOn_compact hcompBox
    have hbulk : -(∫ x in boxDomain a b,
          ⟪adjointNonlocalDiv K lM lP cMinus cPlus σt x, η t x⟫_ℝ) -
        (∫ x in boxDomain a b, ⟪bodyForce t x, η t x⟫_ℝ) +
        (∫ x in boxDomain a b, ⟪ρ x • timeDeriv (timeDeriv u) t x, η t x⟫_ℝ) =
        ∫ x in boxDomain a b,
          ⟪ρ x • timeDeriv (timeDeriv u) t x -
            adjointNonlocalDiv K lM lP cMinus cPlus σt x -
            bodyForce t x, η t x⟫_ℝ := by
      have hpt : (fun x ↦
          ⟪ρ x • timeDeriv (timeDeriv u) t x -
            adjointNonlocalDiv K lM lP cMinus cPlus σt x -
            bodyForce t x, η t x⟫_ℝ) =
          fun x ↦ ⟪ρ x • timeDeriv (timeDeriv u) t x, η t x⟫_ℝ -
            ⟪adjointNonlocalDiv K lM lP cMinus cPlus σt x, η t x⟫_ℝ -
            ⟪bodyForce t x, η t x⟫_ℝ := funext fun x ↦ by
        simp only [inner_sub_left]
      have hint_sub : IntegrableOn (fun x ↦
          ⟪ρ x • timeDeriv (timeDeriv u) t x, η t x⟫_ℝ -
            ⟪adjointNonlocalDiv K lM lP cMinus cPlus σt x, η t x⟫_ℝ) (boxDomain a b) :=
        hint_acc.sub hint_div
      rw [hpt, MeasureTheory.integral_sub hint_sub hint_bf,
        MeasureTheory.integral_sub hint_acc hint_div]
      ring
    have htrac_cont : ∀ j upper, ContinuousOn
        (fun w ↦ adjointNonlocalNormalTraction K lM lP cMinus cPlus
          (outwardFaceNormal j upper) σt (faceParam a b j upper w)) (faceBoxDomain a b j) :=
      fun j upper ↦ by
        refine (PiLp.continuous_toLp 2 _).continuousOn.comp (continuousOn_pi.mpr fun i ↦ ?_)
          fun _ _ ↦ Set.mem_univ _
        have hsum : (fun w ↦ adjointNonlocalNormalTraction K lM lP cMinus cPlus
            (outwardFaceNormal j upper) σt (faceParam a b j upper w) i) =
            fun w ↦ ∑ k : Fin (m + 1),
              outwardFaceNormal j upper k * adjointNonlocalIntOp K (fun _ ↦ ℓMinus k)
                (fun _ ↦ ℓPlus k) (cMinus k) (cPlus k) k (fun y ↦ σt y i k)
                (faceParam a b j upper w) := funext fun w ↦
          adjointNonlocalNormalTraction_apply K lM lP cMinus cPlus
            (outwardFaceNormal j upper) σt (faceParam a b j upper w) i
        rw [hsum]
        refine continuousOn_finset_sum_real Finset.univ fun k _ ↦ continuousOn_const.mul ?_
        exact (hAdjCont t ht i k).comp (continuous_faceParam a b j upper).continuousOn
          fun w hw ↦ faceParam_mem_boxDomain hab j upper hw
    have hint_trac : ∀ j upper, IntegrableOn (fun w ↦
        ⟪adjointNonlocalNormalTraction K lM lP cMinus cPlus
          (outwardFaceNormal j upper) σt (faceParam a b j upper w),
          η t (faceParam a b j upper w)⟫_ℝ) (faceBoxDomain a b j) := fun j upper ↦
      ((htrac_cont j upper).inner ((hη_x t ht).comp (continuous_faceParam a b j upper).continuousOn
        fun _ hw ↦ faceParam_mem_boxDomain hab j upper hw)).integrableOn_compact (hcompFace j)
    have hint_surf : ∀ j upper, IntegrableOn (fun w ↦
        ⟪surfaceTraction t j upper w, η t (faceParam a b j upper w)⟫_ℝ)
        (faceBoxDomain a b j) := fun j upper ↦
      (((htracCont j upper).comp (continuous_const.prodMk continuous_id).continuousOn
          fun w hw ↦ Set.mk_mem_prod ht hw).inner
        ((hη_x t ht).comp (continuous_faceParam a b j upper).continuousOn
          fun _ hw ↦ faceParam_mem_boxDomain hab j upper hw)).integrableOn_compact (hcompFace j)
    have hface_sub : ∀ j upper,
        (∫ w in faceBoxDomain a b j,
          ⟪adjointNonlocalNormalTraction K lM lP cMinus cPlus
            (outwardFaceNormal j upper) σt (faceParam a b j upper w),
            η t (faceParam a b j upper w)⟫_ℝ) -
        (∫ w in faceBoxDomain a b j,
          ⟪surfaceTraction t j upper w, η t (faceParam a b j upper w)⟫_ℝ) =
        ∫ w in faceBoxDomain a b j,
          ⟪adjointNonlocalNormalTraction K lM lP cMinus cPlus
            (outwardFaceNormal j upper) σt (faceParam a b j upper w) -
            surfaceTraction t j upper w,
            η t (faceParam a b j upper w)⟫_ℝ := fun j upper ↦ by
      simp_rw [inner_sub_left]
      exact (MeasureTheory.integral_sub (hint_trac j upper) (hint_surf j upper)).symm
    have hbdry :
        (∑ j : Fin (m + 1),
          ((∫ w in faceBoxDomain a b j,
              ⟪adjointNonlocalNormalTraction K lM lP cMinus cPlus
                (outwardFaceNormal j true) σt (faceParam a b j true w),
                η t (faceParam a b j true w)⟫_ℝ) +
            (∫ w in faceBoxDomain a b j,
              ⟪adjointNonlocalNormalTraction K lM lP cMinus cPlus
                (outwardFaceNormal j false) σt (faceParam a b j false w),
                η t (faceParam a b j false w)⟫_ℝ))) -
        (∑ j : Fin (m + 1),
          ((∫ w in faceBoxDomain a b j,
              ⟪surfaceTraction t j true w, η t (faceParam a b j true w)⟫_ℝ) +
            (∫ w in faceBoxDomain a b j,
              ⟪surfaceTraction t j false w, η t (faceParam a b j false w)⟫_ℝ))) =
        ∑ j : Fin (m + 1),
          ((∫ w in faceBoxDomain a b j,
              ⟪adjointNonlocalNormalTraction K lM lP cMinus cPlus
                (outwardFaceNormal j true) σt (faceParam a b j true w) -
                surfaceTraction t j true w,
                η t (faceParam a b j true w)⟫_ℝ) +
            (∫ w in faceBoxDomain a b j,
              ⟪adjointNonlocalNormalTraction K lM lP cMinus cPlus
                (outwardFaceNormal j false) σt (faceParam a b j false w) -
                surfaceTraction t j false w,
                η t (faceParam a b j false w)⟫_ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hface_sub j true, ← hface_sub j false]
      ring
    rw [hLstrain_eq, hibp_x]
    dsimp only [L_work]
    rw [boxExternalWork_def]
    linarith [hbulk, hbdry]
  exact hderivAct.congr_deriv hB1_eq

/-- Strong-form nonlocal elastodynamic governing equation (`Eq. (29)`): if the
Euler–Lagrange action variation vanishes for all smooth compactly supported space-time variations
`η(t, x) = φ(t) • ψ(x)` supported in `(t1, t2) × openBoxDomain a b`, then
`(\widetilde{\nabla} \cdot \sigma)(t, x) + \overline{b}(t, x) = \rho(x) \ddot{u}(t, x)`
pointwise for all `t ∈ (t1, t2)` and `x ∈ openBoxDomain a b`. -/
theorem eulerLagrange_nonlocal_elastodynamics {m : ℕ} {t1 t2 : ℝ}
    {a b : Fin (m + 1) → ℝ}
    {C : FourthOrderTensor (Fin (m + 1))}
    {K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {ℓMinus ℓPlus : Fin (m + 1) → ℝ}
    {cMinus cPlus : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {bodyForce : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {surfaceTraction : ℝ → Fin (m + 1) → Bool → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (m + 1))}
    {u : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hResCont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
        ρ p.2 • timeDeriv (timeDeriv u) p.1 p.2 -
          adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
            (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
              (fun j _ ↦ ℓPlus j) cMinus cPlus (u p.1))) p.2 -
          bodyForce p.1 p.2)
      (Set.Ioo t1 t2 ×ˢ openBoxDomain a b))
    (hstat : ∀ (φ : ℝ → ℝ)
      (ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo t1 t2 →
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ openBoxDomain a b →
      (∫ t in t1..t2,
        ((∫ x in boxDomain a b,
            ⟪ρ x • timeDeriv (timeDeriv u) t x -
              adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
                (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                  (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x -
              bodyForce t x, φ t • ψ x⟫_ℝ) +
          ∑ j : Fin (m + 1),
            ((∫ w in faceBoxDomain a b j,
                ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
                  cMinus cPlus (outwardFaceNormal j true)
                  (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                    (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)))
                  (faceParam a b j true w) - surfaceTraction t j true w,
                  φ t • ψ (faceParam a b j true w)⟫_ℝ) +
              (∫ w in faceBoxDomain a b j,
                ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
                  cMinus cPlus (outwardFaceNormal j false)
                  (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                    (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)))
                  (faceParam a b j false w) - surfaceTraction t j false w,
                  φ t • ψ (faceParam a b j false w)⟫_ℝ)))) = 0) :
    ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))),
      t ∈ Set.Ioo t1 t2 → x ∈ openBoxDomain a b →
        adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x +
          bodyForce t x = ρ x • timeDeriv (timeDeriv u) t x := by
  let R : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun t x ↦ ρ x • timeDeriv (timeDeriv u) t x -
      adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
        (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
          (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x -
      bodyForce t x
  suffices hzero : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))),
      t ∈ Set.Ioo t1 t2 → x ∈ openBoxDomain a b → R t x = 0 by
    intro t x ht hx
    have h1 : ρ x • timeDeriv (timeDeriv u) t x -
        adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x = bodyForce t x :=
      sub_eq_zero.mp (hzero t x ht hx)
    have h2 := eq_add_of_sub_eq h1
    rw [add_comm (bodyForce t x)] at h2
    exact h2.symm
  intro t x ht hx
  have ht12 : t1 ≤ t2 := le_of_lt (lt_trans ht.1 ht.2)
  refine duBoisReymond_vector_of_open (isOpen_openBoxDomain a b)
    (hResCont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ Set.mk_mem_prod ht hy)
    (fun ψ hψ hψSupp hψSub ↦ ?_) x hx
  let f : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun τ y ↦ ⟪R τ y, ψ y⟫_ℝ
  have hf_zero_out : ∀ τ y, y ∉ tsupport ψ → f τ y = 0 := fun τ y hy ↦ by
    have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [f, hψy]
  have hf_cont : ContinuousOn (Function.uncurry f) (Set.Ioo t1 t2 ×ˢ Set.univ) := by
    intro p hp
    by_cases hy : p.2 ∈ openBoxDomain a b
    · have hmem : p ∈ Set.Ioo t1 t2 ×ˢ openBoxDomain a b := ⟨hp.1, hy⟩
      have hopen : IsOpen (Set.Ioo t1 t2 ×ˢ openBoxDomain a b) :=
        isOpen_Ioo.prod (isOpen_openBoxDomain a b)
      have hc : ContinuousOn (Function.uncurry f) (Set.Ioo t1 t2 ×ˢ openBoxDomain a b) :=
        hResCont.inner (hψ.continuous.comp continuous_snd).continuousOn
      exact (hc.continuousAt (hopen.mem_nhds hmem)).continuousWithinAt
    · have hnot : p.2 ∉ tsupport ψ := fun h ↦ hy (hψSub h)
      have hnhds : Set.univ ×ˢ (tsupport ψ)ᶜ ∈ nhds p := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod Filter.univ_mem
          ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot)
      have hev : Function.uncurry f =ᶠ[nhds p] 0 :=
        Filter.mem_of_superset hnhds fun q hq ↦ hf_zero_out q.1 q.2 hq.2
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hgCont_univ : ContinuousOn (fun τ ↦ ∫ y, f τ y) (Set.Ioo t1 t2) :=
    continuousOn_integral_of_compact_support hψSupp.isCompact hf_cont
      fun τ y _ hy ↦ hf_zero_out τ y hy
  have hsubBox : openBoxDomain a b ⊆ boxDomain a b := fun y hy ↦ by
    rw [openBoxDomain_def] at hy
    rw [boxDomain_def]
    exact fun k ↦ Set.Ioo_subset_Icc_self (hy k)
  have heq_open : ∀ τ : ℝ, (∫ y in openBoxDomain a b, f τ y) = ∫ y, f τ y := fun τ ↦
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
      hf_zero_out τ y fun h ↦ hy (hψSub h)
  have heq_box : ∀ τ : ℝ, (∫ y in boxDomain a b, f τ y) = ∫ y, f τ y := fun τ ↦
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
      hf_zero_out τ y fun h ↦ hy (hsubBox (hψSub h))
  refine duBoisReymond_real_of_open isOpen_Ioo
    (hgCont_univ.congr fun τ _ ↦ heq_open τ) (fun φ hφ hφSupp hφSub ↦ ?_) t ht
  have hface_zero : ∀ (j : Fin (m + 1)) (upper : Bool) (w : EuclideanSpace ℝ (Fin m)),
      ψ (faceParam a b j upper w) = 0 := fun j upper w ↦ by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hopen := hψSub hmem
    rw [openBoxDomain_def] at hopen
    have hopenj := hopen j
    simp only [faceParam_def, insertCoord_apply_same] at hopenj
    cases upper
    · exact lt_irrefl (a j) hopenj.1
    · exact lt_irrefl (b j) hopenj.2
  have hstat_app := hstat φ ψ hφ hφSupp hφSub hψ hψSupp hψSub
  have hsum_zero : ∀ τ : ℝ,
      ∑ j : Fin (m + 1),
        ((∫ w in faceBoxDomain a b j,
            ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
              cMinus cPlus (outwardFaceNormal j true)
              (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                (fun j _ ↦ ℓPlus j) cMinus cPlus (u τ)))
              (faceParam a b j true w) - surfaceTraction τ j true w,
              φ τ • ψ (faceParam a b j true w)⟫_ℝ) +
          (∫ w in faceBoxDomain a b j,
            ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
              cMinus cPlus (outwardFaceNormal j false)
              (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                (fun j _ ↦ ℓPlus j) cMinus cPlus (u τ)))
              (faceParam a b j false w) - surfaceTraction τ j false w,
              φ τ • ψ (faceParam a b j false w)⟫_ℝ)) = 0 := fun τ ↦ by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hface_zero j true, hface_zero j false]
  simp_rw [hsum_zero, add_zero] at hstat_app
  have hpull : ∀ τ : ℝ,
      (∫ y in boxDomain a b, ⟪ρ y • timeDeriv (timeDeriv u) τ y -
        adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
          (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
            (fun j _ ↦ ℓPlus j) cMinus cPlus (u τ))) y -
        bodyForce τ y, φ τ • ψ y⟫_ℝ) = (∫ y in openBoxDomain a b, f τ y) * φ τ :=
    fun τ ↦ by
      simp_rw [real_inner_smul_right]
      rw [MeasureTheory.integral_const_mul, heq_box τ, heq_open τ, mul_comm]
  simp_rw [hpull] at hstat_app
  rw [intervalIntegral.integral_of_le ht12] at hstat_app
  have heq_Ioo : (∫ τ in Set.Ioc t1 t2, (∫ y in openBoxDomain a b, f τ y) * φ τ) =
      ∫ τ in Set.Ioo t1 t2, (∫ y in openBoxDomain a b, f τ y) * φ τ := by
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      measurableSet_Ioc Set.Ioo_subset_Ioc_self fun τ hτ ↦ ?_
    have hφ0 : φ τ = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hτ.2 (hφSub h)
    rw [hφ0, mul_zero]
  rw [← heq_Ioo]
  exact hstat_app

end EulerLagrangeEquations

end Papers.arxiv_2104_05818
