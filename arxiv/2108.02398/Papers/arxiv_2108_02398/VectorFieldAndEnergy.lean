module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Pandey, Shibabrat Naik, Srihari
   Keshavamurthy, "Influence of low frequency modes on dynamical concertedness in double proton
   transfer dynamics", arXiv:2108.02398 (v1), https://arxiv.org/abs/2108.02398, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106326. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2108_02398.HamiltonianModel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hamiltonian Vector Field, Canonical Symplectic Flow, and Energy Conservation

This module formalizes the three-degree-of-freedom double proton transfer (DPT) Hamiltonian
vector field, its identification with the canonical `TauCeti.stdSymplecticForm` Hamiltonian
vector field for symmetric masses, and exact energy conservation along trajectories.

## Main declarations

- `phasePointQP`: coordinate equivalence between `PhasePoint` and canonical symplectic space
  `EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)`.
- `vectorField3D`: 3-DOF Hamiltonian vector field `(Ẋ_s, Ẋ_a, Ẏ, Ṗ_s, Ṗ_a, Ṗ_y)` for general
  proton masses `(m_1, m_2)`.
- `IsEquilibrium`: equilibrium predicate `vectorField3D p z = ⟨0, 0, 0, 0, 0, 0⟩`.
- `vectorField3D_eq_stdSymplecticForm_hamiltonianVectorField`: identification of `vectorField3D`
  with `TauCeti.stdSymplecticForm.hamiltonianVectorField` of `ham3D` for symmetric masses.
- `ham3DGeneralMass_eq_const_of_hasDerivAt`, `ham3D_eq_const_of_hasDerivAt`: exact energy
  conservation along integral curves of `vectorField3D`.

## Source correspondence

- `manuscript.tex`, Section 2 (`sec:modham`, Eq. `massscaledham3D`)
  and Appendix B (`jacobian_vf`, Eq. `eqn:massscaled_vf3dof`).
-/

namespace Papers.arxiv_2108_02398

noncomputable section

public section

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- Equivalence between `PhasePoint` and canonical symplectic coordinates
`((X_s, X_a, Y), (P_s, P_a, P_y))` in `EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)`. -/
def phasePointQP : PhasePoint ≃ (V3 × V3) where
  toFun z :=
    ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![z.Xs, z.Xa, z.Y],
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![z.Ps, z.Pa, z.Py])
  invFun qp := ⟨qp.1 0, qp.1 1, qp.1 2, qp.2 0, qp.2 1, qp.2 2⟩
  left_inv z := by ext <;> rfl
  right_inv qp := by
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> rfl

@[simp]
theorem phasePointQP_symm_apply (qp : V3 × V3) :
    phasePointQP.symm qp = ⟨qp.1 0, qp.1 1, qp.1 2, qp.2 0, qp.2 1, qp.2 2⟩ := by
  unfold phasePointQP; rfl

@[simp]
theorem phasePointQP_fst_zero (z : PhasePoint) : (phasePointQP z).1 0 = z.Xs := by
  cases z; unfold phasePointQP; rfl

@[simp]
theorem phasePointQP_fst_one (z : PhasePoint) : (phasePointQP z).1 1 = z.Xa := by
  cases z; unfold phasePointQP; rfl

@[simp]
theorem phasePointQP_fst_two (z : PhasePoint) : (phasePointQP z).1 2 = z.Y := by
  cases z; unfold phasePointQP; rfl

@[simp]
theorem phasePointQP_snd_zero (z : PhasePoint) : (phasePointQP z).2 0 = z.Ps := by
  cases z; unfold phasePointQP; rfl

@[simp]
theorem phasePointQP_snd_one (z : PhasePoint) : (phasePointQP z).2 1 = z.Pa := by
  cases z; unfold phasePointQP; rfl

@[simp]
theorem phasePointQP_snd_two (z : PhasePoint) : (phasePointQP z).2 2 = z.Py := by
  cases z; unfold phasePointQP; rfl

/-- Three-degree-of-freedom Hamiltonian vector field `(Ẋ_s, Ẋ_a, Ẏ, Ṗ_s, Ṗ_a, Ṗ_y)` for general
proton masses `(m_1, m_2)` (Appendix B, Eq. `eqn:massscaled_vf3dof`). -/
def vectorField3D (p : DptParameters) (z : PhasePoint) : PhasePoint where
  Xs := z.Ps + (p.massDiff / p.totalMass) * z.Pa
  Xa := z.Pa + (p.massDiff / p.totalMass) * z.Ps
  Y := z.Py
  Ps := -4 * (p.alphaBarS * (z.Xs ^ 3 - z.Xs * p.deltaXs ^ 2) + p.rBar * z.Xs * z.Xa ^ 2) +
    2 * p.lam * z.Xs * (z.Y - p.lam / p.ωY ^ 2 * z.Xs ^ 2 - p.lam' / p.ωY ^ 2 * z.Xa ^ 2)
  Pa := -4 * (p.alphaBarA * (z.Xa ^ 3 - z.Xa * p.deltaXa ^ 2) + p.rBar * z.Xa * z.Xs ^ 2) +
    2 * p.lam' * z.Xa * (z.Y - p.lam / p.ωY ^ 2 * z.Xs ^ 2 - p.lam' / p.ωY ^ 2 * z.Xa ^ 2)
  Py := -p.ωY ^ 2 * (z.Y - p.lam / p.ωY ^ 2 * z.Xs ^ 2 - p.lam' / p.ωY ^ 2 * z.Xa ^ 2)

theorem vectorField3D_def (p : DptParameters) (z : PhasePoint) :
    vectorField3D p z =
      { Xs := z.Ps + (p.massDiff / p.totalMass) * z.Pa
        Xa := z.Pa + (p.massDiff / p.totalMass) * z.Ps
        Y := z.Py
        Ps := -4 * (p.alphaBarS * (z.Xs ^ 3 - z.Xs * p.deltaXs ^ 2) + p.rBar * z.Xs * z.Xa ^ 2) +
          2 * p.lam * z.Xs * (z.Y - p.lam / p.ωY ^ 2 * z.Xs ^ 2 - p.lam' / p.ωY ^ 2 * z.Xa ^ 2)
        Pa := -4 * (p.alphaBarA * (z.Xa ^ 3 - z.Xa * p.deltaXa ^ 2) + p.rBar * z.Xa * z.Xs ^ 2) +
          2 * p.lam' * z.Xa * (z.Y - p.lam / p.ωY ^ 2 * z.Xs ^ 2 - p.lam' / p.ωY ^ 2 * z.Xa ^ 2)
        Py := -p.ωY ^ 2 * (z.Y - p.lam / p.ωY ^ 2 * z.Xs ^ 2 - p.lam' / p.ωY ^ 2 * z.Xa ^ 2) }
    := by
  cases p; cases z; unfold vectorField3D; rfl

@[simp]
theorem vectorField3D_Xs (p : DptParameters) (z : PhasePoint) :
    (vectorField3D p z).Xs = z.Ps + (p.massDiff / p.totalMass) * z.Pa := by
  cases p; cases z; unfold vectorField3D; rfl

@[simp]
theorem vectorField3D_Xa (p : DptParameters) (z : PhasePoint) :
    (vectorField3D p z).Xa = z.Pa + (p.massDiff / p.totalMass) * z.Ps := by
  cases p; cases z; unfold vectorField3D; rfl

@[simp]
theorem vectorField3D_Y (p : DptParameters) (z : PhasePoint) :
    (vectorField3D p z).Y = z.Py := by
  cases p; cases z; unfold vectorField3D; rfl

@[simp]
theorem vectorField3D_Ps (p : DptParameters) (z : PhasePoint) :
    (vectorField3D p z).Ps =
      -4 * (p.alphaBarS * (z.Xs ^ 3 - z.Xs * p.deltaXs ^ 2) + p.rBar * z.Xs * z.Xa ^ 2) +
        2 * p.lam * z.Xs *
          (z.Y - p.lam / p.ωY ^ 2 * z.Xs ^ 2 - p.lam' / p.ωY ^ 2 * z.Xa ^ 2) := by
  cases p; cases z; unfold vectorField3D; rfl

@[simp]
theorem vectorField3D_Pa (p : DptParameters) (z : PhasePoint) :
    (vectorField3D p z).Pa =
      -4 * (p.alphaBarA * (z.Xa ^ 3 - z.Xa * p.deltaXa ^ 2) + p.rBar * z.Xa * z.Xs ^ 2) +
        2 * p.lam' * z.Xa *
          (z.Y - p.lam / p.ωY ^ 2 * z.Xs ^ 2 - p.lam' / p.ωY ^ 2 * z.Xa ^ 2) := by
  cases p; cases z; unfold vectorField3D; rfl

@[simp]
theorem vectorField3D_Py (p : DptParameters) (z : PhasePoint) :
    (vectorField3D p z).Py =
      -p.ωY ^ 2 * (z.Y - p.lam / p.ωY ^ 2 * z.Xs ^ 2 - p.lam' / p.ωY ^ 2 * z.Xa ^ 2) := by
  cases p; cases z; unfold vectorField3D; rfl

/-- For symmetric proton masses `m_1 = m_2`, `Ẋ_s = P_s` and `Ẋ_a = P_a`. -/
theorem vectorField3D_Xs_Xa_of_isSymmetricMass {p : DptParameters} (hs : p.IsSymmetricMass)
    (z : PhasePoint) :
    (vectorField3D p z).Xs = z.Ps ∧ (vectorField3D p z).Xa = z.Pa := by
  have hdm : p.massDiff = 0 := hs.massDiff_eq_zero
  simp only [vectorField3D_Xs, vectorField3D_Xa, hdm, zero_div, zero_mul, add_zero, and_self]

/-- Equilibrium condition `f(z) = 0` for the 3-DOF Hamiltonian vector field. -/
def IsEquilibrium (p : DptParameters) (z : PhasePoint) : Prop :=
  vectorField3D p z = ⟨0, 0, 0, 0, 0, 0⟩

@[simp]
theorem isEquilibrium_iff (p : DptParameters) (z : PhasePoint) :
    IsEquilibrium p z ↔
      (vectorField3D p z).Xs = 0 ∧ (vectorField3D p z).Xa = 0 ∧ (vectorField3D p z).Y = 0 ∧
        (vectorField3D p z).Ps = 0 ∧ (vectorField3D p z).Pa = 0 ∧
        (vectorField3D p z).Py = 0 := by
  cases p; cases z; unfold IsEquilibrium; rw [PhasePoint.ext_iff]

/-! ### Identification with Canonical `TauCeti.stdSymplecticForm` Hamiltonian Flow -/

private theorem hasFDerivAt_ham3D_qp {p : DptParameters} (hω : p.ωY ≠ 0) (z : PhasePoint) :
    let qp := phasePointQP z
    let f := vectorField3D p z
    let gradQ : V3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-f.Ps, -f.Pa, -f.Py]
    let gradP : V3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![z.Ps, z.Pa, z.Py]
    HasFDerivAt (fun w : V3 × V3 ↦ ham3D p (phasePointQP.symm w))
      ((innerSL ℝ gradQ).coprod (innerSL ℝ gradP)) qp := by
  intro qp f gradQ gradP
  have hq0 : HasFDerivAt (fun w : V3 × V3 ↦ w.1 0)
      ((EuclideanSpace.proj (0 : Fin 3) : V3 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ V3 V3)) qp :=
    (EuclideanSpace.proj (0 : Fin 3) : V3 →L[ℝ] ℝ).hasFDerivAt.comp qp
      (ContinuousLinearMap.fst ℝ V3 V3).hasFDerivAt
  have hq1 : HasFDerivAt (fun w : V3 × V3 ↦ w.1 1)
      ((EuclideanSpace.proj (1 : Fin 3) : V3 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ V3 V3)) qp :=
    (EuclideanSpace.proj (1 : Fin 3) : V3 →L[ℝ] ℝ).hasFDerivAt.comp qp
      (ContinuousLinearMap.fst ℝ V3 V3).hasFDerivAt
  have hq2 : HasFDerivAt (fun w : V3 × V3 ↦ w.1 2)
      ((EuclideanSpace.proj (2 : Fin 3) : V3 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ V3 V3)) qp :=
    (EuclideanSpace.proj (2 : Fin 3) : V3 →L[ℝ] ℝ).hasFDerivAt.comp qp
      (ContinuousLinearMap.fst ℝ V3 V3).hasFDerivAt
  have hp0 : HasFDerivAt (fun w : V3 × V3 ↦ w.2 0)
      ((EuclideanSpace.proj (0 : Fin 3) : V3 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ V3 V3)) qp :=
    (EuclideanSpace.proj (0 : Fin 3) : V3 →L[ℝ] ℝ).hasFDerivAt.comp qp
      (ContinuousLinearMap.snd ℝ V3 V3).hasFDerivAt
  have hp1 : HasFDerivAt (fun w : V3 × V3 ↦ w.2 1)
      ((EuclideanSpace.proj (1 : Fin 3) : V3 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ V3 V3)) qp :=
    (EuclideanSpace.proj (1 : Fin 3) : V3 →L[ℝ] ℝ).hasFDerivAt.comp qp
      (ContinuousLinearMap.snd ℝ V3 V3).hasFDerivAt
  have hp2 : HasFDerivAt (fun w : V3 × V3 ↦ w.2 2)
      ((EuclideanSpace.proj (2 : Fin 3) : V3 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ V3 V3)) qp :=
    (EuclideanSpace.proj (2 : Fin 3) : V3 →L[ℝ] ℝ).hasFDerivAt.comp qp
      (ContinuousLinearMap.snd ℝ V3 V3).hasFDerivAt
  have hkin := (((hp0.pow 2).add (hp1.pow 2)).add (hp2.pow 2)).const_mul (1 / 2)
  have hs := (((hq0.pow 2).sub_const (p.deltaXs ^ 2)).pow 2).const_mul p.alphaBarS
  have ha := (((hq1.pow 2).sub_const (p.deltaXa ^ 2)).pow 2).const_mul p.alphaBarA
  have hcr := ((hq0.pow 2).mul (hq1.pow 2)).const_mul (2 * p.rBar)
  have hsh : HasFDerivAt (fun _ : V3 × V3 ↦ p.energyShift) 0 qp :=
    hasFDerivAt_const (𝕜 := ℝ) p.energyShift qp
  have htr := ((((hq2.sub ((hq0.pow 2).const_mul (p.lam / p.ωY ^ 2))).sub
    ((hq1.pow 2).const_mul (p.lam' / p.ωY ^ 2))).pow 2).const_mul (p.ωY ^ 2)).const_mul (1 / 2)
  have htot := hkin.add ((((hs.add ha).add hcr).add hsh).add htr)
  have hfun : (fun w : V3 × V3 ↦ ham3D p (phasePointQP.symm w)) =
      (fun w : V3 × V3 ↦
        (1 / 2) * (w.2 0 ^ 2 + w.2 1 ^ 2 + w.2 2 ^ 2) +
          ((p.alphaBarS * (w.1 0 ^ 2 - p.deltaXs ^ 2) ^ 2 +
            p.alphaBarA * (w.1 1 ^ 2 - p.deltaXa ^ 2) ^ 2 +
            2 * p.rBar * (w.1 0 ^ 2 * w.1 1 ^ 2) + p.energyShift) +
            (1 / 2) * (p.ωY ^ 2 * (w.1 2 - p.lam / p.ωY ^ 2 * w.1 0 ^ 2 -
              p.lam' / p.ωY ^ 2 * w.1 1 ^ 2) ^ 2))) := by
    ext w
    simp only [ham3D_def, potential3D_def, potential2D_def, phasePointQP_symm_apply]
    ring
  rw [hfun]
  convert htot using 1
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
  dsimp only [gradQ, gradP, f, qp]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  have hω2 : p.ωY ^ 2 ≠ 0 := pow_ne_zero 2 hω
  field_simp [hω2]
  ring

/-- For symmetric proton masses `m_1 = m_2` (`δm = 0`), `vectorField3D` coincides under
`phasePointQP` with the canonical Hamiltonian vector field of `ham3D` with respect to
`TauCeti.stdSymplecticForm` on `EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)`. -/
theorem vectorField3D_eq_stdSymplecticForm_hamiltonianVectorField {p : DptParameters}
    (hs : p.IsSymmetricMass) (hω : p.ωY ≠ 0) (z : PhasePoint) :
    (TauCeti.stdSymplecticForm (V := V3)).hamiltonianVectorField
        (fun qp ↦ ham3D p (phasePointQP.symm qp)) (phasePointQP z) =
      phasePointQP (vectorField3D p z) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_ham3D_qp hω z)]
  have hm : p.m1 = p.m2 := (DptParameters.isSymmetricMass_iff p).mp hs
  rw [Prod.ext_iff]
  constructor <;> (ext i; fin_cases i <;> simp [hm])

private theorem hasDerivAt_ham3DGeneralMass_comp {p : DptParameters} (hω : p.ωY ≠ 0)
    (γ : ℝ → PhasePoint) {t : ℝ}
    (hγ : HasDerivAt (fun s ↦ phasePointEquiv (γ s)) (phasePointEquiv (vectorField3D p (γ t))) t) :
    HasDerivAt (fun s ↦ ham3DGeneralMass p (γ s)) 0 t := by
  have hpi := hasDerivAt_pi.mp hγ
  have hXs : HasDerivAt (fun s ↦ (γ s).Xs) (vectorField3D p (γ t)).Xs t := by
    simpa only [phasePointEquiv_apply_zero] using hpi 0
  have hXa : HasDerivAt (fun s ↦ (γ s).Xa) (vectorField3D p (γ t)).Xa t := by
    simpa only [phasePointEquiv_apply_one] using hpi 1
  have hY : HasDerivAt (fun s ↦ (γ s).Y) (vectorField3D p (γ t)).Y t := by
    simpa only [phasePointEquiv_apply_two] using hpi 2
  have hPs : HasDerivAt (fun s ↦ (γ s).Ps) (vectorField3D p (γ t)).Ps t := by
    simpa only [phasePointEquiv_apply_three] using hpi 3
  have hPa : HasDerivAt (fun s ↦ (γ s).Pa) (vectorField3D p (γ t)).Pa t := by
    simpa only [phasePointEquiv_apply_four] using hpi 4
  have hPy : HasDerivAt (fun s ↦ (γ s).Py) (vectorField3D p (γ t)).Py t := by
    simpa only [phasePointEquiv_apply_five] using hpi 5
  have hkin := (((hPs.pow 2).add (hPa.pow 2)).add (hPy.pow 2)).div_const 2
  have hmix := (hPs.mul hPa).const_mul (p.massDiff / p.totalMass)
  have hs := (((hXs.pow 2).sub_const (p.deltaXs ^ 2)).pow 2).const_mul p.alphaBarS
  have ha := (((hXa.pow 2).sub_const (p.deltaXa ^ 2)).pow 2).const_mul p.alphaBarA
  have hcr := ((hXs.pow 2).mul (hXa.pow 2)).const_mul (2 * p.rBar)
  have hsh : HasDerivAt (fun _ : ℝ ↦ p.energyShift) 0 t := hasDerivAt_const t p.energyShift
  have htr := ((((hY.sub ((hXs.pow 2).const_mul (p.lam / p.ωY ^ 2))).sub
    ((hXa.pow 2).const_mul (p.lam' / p.ωY ^ 2))).pow 2).const_mul (p.ωY ^ 2)).div_const 2
  have htot := (hkin.add hmix).add ((((hs.add ha).add hcr).add hsh).add htr)
  have heq : (fun s ↦ ham3DGeneralMass p (γ s)) =
      (fun s ↦
        ((γ s).Ps ^ 2 + (γ s).Pa ^ 2 + (γ s).Py ^ 2) / 2 +
          (p.massDiff / p.totalMass) * ((γ s).Ps * (γ s).Pa) +
          ((p.alphaBarS * ((γ s).Xs ^ 2 - p.deltaXs ^ 2) ^ 2 +
            p.alphaBarA * ((γ s).Xa ^ 2 - p.deltaXa ^ 2) ^ 2 +
            2 * p.rBar * ((γ s).Xs ^ 2 * (γ s).Xa ^ 2) + p.energyShift) +
            p.ωY ^ 2 * ((γ s).Y - p.lam / p.ωY ^ 2 * (γ s).Xs ^ 2 -
              p.lam' / p.ωY ^ 2 * (γ s).Xa ^ 2) ^ 2 / 2)) := by
    ext s
    simp only [ham3DGeneralMass_def, potential3D_def, potential2D_def]
    ring
  rw [heq]
  convert htot using 1
  simp only [Pi.sub_apply, Pi.pow_apply, vectorField3D_Xs, vectorField3D_Xa, vectorField3D_Y,
    vectorField3D_Ps, vectorField3D_Pa, vectorField3D_Py]
  set a := p.lam / p.ωY ^ 2
  set b := p.lam' / p.ωY ^ 2
  have ha_lam : p.lam = p.ωY ^ 2 * a := (mul_div_cancel₀ p.lam (pow_ne_zero 2 hω)).symm
  have hb_lam' : p.lam' = p.ωY ^ 2 * b := (mul_div_cancel₀ p.lam' (pow_ne_zero 2 hω)).symm
  rw [ha_lam, hb_lam']
  ring

/-- Conservation of total energy `ham3DGeneralMass p` along any global integral curve of
`vectorField3D p`. -/
theorem ham3DGeneralMass_eq_const_of_hasDerivAt {p : DptParameters} (hω : p.ωY ≠ 0)
    {γ : ℝ → PhasePoint}
    (hγ : ∀ t : ℝ,
      HasDerivAt (fun s ↦ phasePointEquiv (γ s)) (phasePointEquiv (vectorField3D p (γ t))) t)
    (t t₀ : ℝ) :
    ham3DGeneralMass p (γ t) = ham3DGeneralMass p (γ t₀) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_ham3DGeneralMass_comp hω γ (hγ s)).differentiableAt)
    (fun s ↦ (hasDerivAt_ham3DGeneralMass_comp hω γ (hγ s)).deriv) t t₀

/-- Conservation of total energy `ham3D p` along any integral curve of `vectorField3D p` for
symmetric proton masses `m_1 = m_2`. -/
theorem ham3D_eq_const_of_hasDerivAt {p : DptParameters} (hs : p.IsSymmetricMass) (hω : p.ωY ≠ 0)
    {γ : ℝ → PhasePoint}
    (hγ : ∀ t : ℝ,
      HasDerivAt (fun s ↦ phasePointEquiv (γ s)) (phasePointEquiv (vectorField3D p (γ t))) t)
    (t t₀ : ℝ) :
    ham3D p (γ t) = ham3D p (γ t₀) := by
  simpa only [ham3DGeneralMass_eq_ham3D_of_isSymmetricMass hs] using
    ham3DGeneralMass_eq_const_of_hasDerivAt hω hγ t t₀

end

end

end Papers.arxiv_2108_02398
