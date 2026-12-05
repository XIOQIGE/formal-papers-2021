module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Waruszewski, Jeremy E. Kozdon, Lucas
   C. Wilcox, Thomas H. Gibson, Francis X. Giraldo, "Entropy Stable Discontinuous Galerkin
   Methods for Balance Laws in Non-Conservative Form: Applications to the Euler Equations with
   Gravity", arXiv:2110.15920, https://arxiv.org/abs/2110.15920, DOI:
   https://doi.org/10.1016/j.jcp.2022.111507. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import PaperLib.Analysis.PDE.PiolaNullLagrangian
public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2110_15920.ContinuousBalanceLaw

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Rotating Gravitating Atmospheric Euler Balance-Law Formulation (`arXiv:2110.15920v2`)

Prognostic state, equation-of-state pressure, admissibility, Coriolis cross-product source, and
non-conservative balance-law embedding `(A_k, h_k, g)` for the rotating compressible dry
atmospheric Euler equations from Waruszewski et al. (`arXiv:2110.15920v2`, `blesdg.tex`, Section 2).

## Main declarations

- `Papers.arxiv_2110_15920`: `momIdx`, `fin5_ext`, `fin6_ext`, `dotProduct_fin5`,
  `atmosDensity`, `atmosMomentum`, `atmosVelocity`, `atmosTotalEnergy`, `atmosPressure`,
  `atmosPressure_eq_primitive`, `atmosAdmissibleSet`, `atmosPressure_pos`,
  `atmosSpecificEntropy`, `atmosSpecificEntropy_eq_thermoEntropy`, `leviCivita3_eq_source_cases`,
  `leviCivita3_eq_zero_of_lt_two`, `atmosCoriolis`, `atmosCoriolis_eq_smul_crossProduct`,
  `dotProduct_atmosCoriolis`, `coriolis_sum_eq_zero_of_le_two`, `atmosA`, `atmosH`,
  `atmosSource`, `IsAtmosEulerAt`, `IsAtmosEulerAt.isBalanceLawAt`, `isBalanceLawAt_atmos_iff`.

## Source correspondence (`blesdg.tex`, ll. 323–442)

- Eqs. (1a–c), (2), (3), (5)–(7) (Sec. 2):
  `atmosDensity`, `atmosMomentum`, `atmosVelocity`, `atmosTotalEnergy`, `atmosPressure`,
  `atmosAdmissibleSet`, `atmosCoriolis`, `atmosA`, `atmosH`, `atmosSource`, `IsAtmosEulerAt`,
  `isBalanceLawAt_atmos_iff`.

## Formalization notes

Eqs. (1b) and (7) write the Coriolis term with `u_k` rather than `ρ u_k`; formalized faithfully as
written.
-/

@[expose] public section

namespace Papers.arxiv_2110_15920

open MeasureTheory Set Filter Topology
open scoped Matrix

noncomputable section

/-! ### 1. Prognostic State, Pressure, Admissibility, and Specific Physical Entropy -/

section StateAndPressure

/-- Embedding of spatial momentum index `i : Fin 3` into conservative state index `Fin 5`
(`1, 2, 3`). -/
def momIdx (i : Fin 3) : Fin 5 := i.succ.castSucc

theorem momIdx_def (i : Fin 3) : momIdx i = i.succ.castSucc := rfl
@[simp, grind =] theorem momIdx_zero : momIdx 0 = 1 := rfl
@[simp, grind =] theorem momIdx_one : momIdx 1 = 2 := rfl
@[simp, grind =] theorem momIdx_two : momIdx 2 = 3 := rfl

/-- Alternate `Fin` embedding form `momIdx i = i.castSucc.succ` matching `consToFin`. -/
theorem momIdx_eq_castSucc_succ (i : Fin 3) : momIdx i = i.castSucc.succ := by
  fin_cases i <;> rfl

/-- `momIdx i` is never the density index `0`. -/
theorem momIdx_ne_zero (i : Fin 3) : momIdx i ≠ 0 := by fin_cases i <;> decide

/-- `momIdx i` is never the total energy index `4`. -/
theorem momIdx_ne_four (i : Fin 3) : momIdx i ≠ 4 := by fin_cases i <;> decide

/-- `momIdx` is injective on `Fin 3`. -/
theorem momIdx_injective : Function.Injective momIdx := fun i j h ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [momIdx_def]

@[simp, grind =]
theorem momIdx_inj {i j : Fin 3} : momIdx i = momIdx j ↔ i = j := momIdx_injective.eq_iff

/-- Extensionality on `Fin 5 → ℝ` via density `0`, momentum `momIdx i`, and energy `4`. -/
theorem fin5_ext {v w : Fin 5 → ℝ} (h0 : v 0 = w 0)
    (hm : ∀ i : Fin 3, v (momIdx i) = w (momIdx i)) (h4 : v 4 = w 4) : v = w := by
  ext k; fin_cases k
  · exact h0
  · exact hm 0
  · exact hm 1
  · exact hm 2
  · exact h4

/-- Extensionality on `Fin 6 → ℝ` via density, momentum, energy, and geopotential slots. -/
theorem fin6_ext {v w : Fin 6 → ℝ} (h0 : v 0 = w 0)
    (hm : ∀ i : Fin 3, v (momIdx i).castSucc = w (momIdx i).castSucc)
    (h4 : v 4 = w 4) (h5 : v 5 = w 5) : v = w := by
  ext k; fin_cases k
  · exact h0
  · exact hm 0
  · exact hm 1
  · exact hm 2
  · exact h4
  · exact h5

/-- Decomposition of `v ⬝ᵥ w` on `Fin 5 → ℝ` into mass, momentum, and energy slots. -/
theorem dotProduct_fin5 (v w : Fin 5 → ℝ) :
    v ⬝ᵥ w = v 0 * w 0 + (∑ i : Fin 3, v (momIdx i) * w (momIdx i)) + v 4 * w 4 := by
  rw [dotProduct, Fin.sum_univ_five, Fin.sum_univ_three]; simp; ring

/-- Prognostic mass density `ρ = q 0`. -/
def atmosDensity (q : Fin 5 → ℝ) : ℝ := q 0
theorem atmosDensity_def (q : Fin 5 → ℝ) : atmosDensity q = q 0 := rfl

/-- Prognostic 3D momentum vector `(ρ u₁, ρ u₂, ρ u₃)`. -/
def atmosMomentum (q : Fin 5 → ℝ) : Fin 3 → ℝ := fun i ↦ q (momIdx i)
theorem atmosMomentum_def (q : Fin 5 → ℝ) : atmosMomentum q = fun i ↦ q (momIdx i) := rfl
@[simp, grind =]
theorem atmosMomentum_apply (q : Fin 5 → ℝ) (i : Fin 3) : atmosMomentum q i = q (momIdx i) := rfl

/-- Fluid velocity `u_i = m_i / ρ` extracted from the prognostic state `q`. -/
def atmosVelocity (q : Fin 5 → ℝ) : Fin 3 → ℝ := fun i ↦ q (momIdx i) / q 0
theorem atmosVelocity_def (q : Fin 5 → ℝ) : atmosVelocity q = fun i ↦ q (momIdx i) / q 0 := rfl
@[simp, grind =]
theorem atmosVelocity_apply (q : Fin 5 → ℝ) (i : Fin 3) :
    atmosVelocity q i = q (momIdx i) / q 0 := rfl

/-- Recovering momentum `ρ u_i = m_i` whenever density `ρ ≠ 0`. -/
theorem atmosDensity_mul_atmosVelocity {q : Fin 5 → ℝ} (hρ : q 0 ≠ 0) (i : Fin 3) :
    atmosDensity q * atmosVelocity q i = atmosMomentum q i := by
  rw [atmosDensity_def, atmosVelocity_apply, atmosMomentum_apply, mul_div_cancel₀ _ hρ]

/-- Prognostic total energy `E = ρ e = q 4`. -/
def atmosTotalEnergy (q : Fin 5 → ℝ) : ℝ := q 4
theorem atmosTotalEnergy_def (q : Fin 5 → ℝ) : atmosTotalEnergy q = q 4 := rfl

/-- Equation-of-state pressure `p = (γ - 1) (E - ρ φ - (1 / 2) ∑ m_i² / ρ)`. -/
def atmosPressure (γ φx : ℝ) (q : Fin 5 → ℝ) : ℝ :=
  (γ - 1) * (q 4 - q 0 * φx - 2⁻¹ * (∑ i : Fin 3, q (momIdx i) ^ 2) / q 0)

theorem atmosPressure_def (γ φx : ℝ) (q : Fin 5 → ℝ) :
    atmosPressure γ φx q =
      (γ - 1) * (q 4 - q 0 * φx - 2⁻¹ * (∑ i : Fin 3, q (momIdx i) ^ 2) / q 0) := rfl

/-- Equivalence of `atmosPressure` with `(γ - 1) (ρ e - ρ φ - (1 / 2) ∑ ρ u_j²)` for `ρ ≠ 0`. -/
theorem atmosPressure_eq_primitive {γ φx : ℝ} {q : Fin 5 → ℝ} (hρ : q 0 ≠ 0) :
    atmosPressure γ φx q =
      (γ - 1) * (atmosTotalEnergy q - atmosDensity q * φx -
        (1 / 2 : ℝ) * ∑ j : Fin 3, atmosDensity q * atmosVelocity q j ^ 2) := by
  rw [atmosPressure_def, atmosTotalEnergy_def, atmosDensity_def]
  have hkin : ∑ j : Fin 3, q 0 * atmosVelocity q j ^ 2 =
      (∑ i : Fin 3, q (momIdx i) ^ 2) / q 0 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [atmosVelocity_apply]; field_simp [hρ]
  rw [hkin]; ring

/-- Physically admissible state set at geopotential value `φx`: positive density `ρ > 0` and
positive internal energy `E - ρ φx - ∑ m_i² / (2 ρ) > 0`. -/
def atmosAdmissibleSet (φx : ℝ) : Set (Fin 5 → ℝ) :=
  {q | 0 < q 0 ∧ 0 < q 4 - q 0 * φx - (∑ i : Fin 3, q (momIdx i) ^ 2) / (2 * q 0)}

theorem atmosAdmissibleSet_def (φx : ℝ) :
    atmosAdmissibleSet φx =
      {q | 0 < q 0 ∧ 0 < q 4 - q 0 * φx - (∑ i : Fin 3, q (momIdx i) ^ 2) / (2 * q 0)} := rfl

@[simp, grind =]
theorem mem_atmosAdmissibleSet_iff {φx : ℝ} {q : Fin 5 → ℝ} :
    q ∈ atmosAdmissibleSet φx ↔
      0 < q 0 ∧ 0 < q 4 - q 0 * φx - (∑ i : Fin 3, q (momIdx i) ^ 2) / (2 * q 0) := Iff.rfl

/-- Positivity of atmospheric pressure on `atmosAdmissibleSet φx` for `1 < γ`. -/
theorem atmosPressure_pos {γ φx : ℝ} (hγ : 1 < γ) {q : Fin 5 → ℝ}
    (hq : q ∈ atmosAdmissibleSet φx) : 0 < atmosPressure γ φx q := by
  rw [atmosPressure_def]
  have hint : 0 < q 4 - q 0 * φx - 2⁻¹ * (∑ i : Fin 3, q (momIdx i) ^ 2) / q 0 := by
    have hq2 := (mem_atmosAdmissibleSet_iff.mp hq).2
    rwa [show (∑ i : Fin 3, q (momIdx i) ^ 2) / (2 * q 0) =
      2⁻¹ * (∑ i : Fin 3, q (momIdx i) ^ 2) / q 0 by ring] at hq2
  exact mul_pos (sub_pos.mpr hγ) hint

/-- Specific physical entropy `s = log (p / ρ ^ γ)`. -/
def atmosSpecificEntropy (γ φx : ℝ) (q : Fin 5 → ℝ) : ℝ :=
  Real.log (atmosPressure γ φx q / q 0 ^ γ)

theorem atmosSpecificEntropy_def (γ φx : ℝ) (q : Fin 5 → ℝ) :
    atmosSpecificEntropy γ φx q = Real.log (atmosPressure γ φx q / q 0 ^ γ) := rfl

/-- On `atmosAdmissibleSet φx` with `1 < γ`, `atmosSpecificEntropy` coincides with
`CompressibleEuler.thermoEntropy γ 1 1 (q 0) (atmosPressure γ φx q)`. -/
theorem atmosSpecificEntropy_eq_thermoEntropy {γ φx : ℝ} (hγ : 1 < γ) {q : Fin 5 → ℝ}
    (hq : q ∈ atmosAdmissibleSet φx) :
    atmosSpecificEntropy γ φx q =
      CompressibleEuler.thermoEntropy γ 1 1 (q 0) (atmosPressure γ φx q) := by
  have hρ := (mem_atmosAdmissibleSet_iff.mp hq).1
  have hp := atmosPressure_pos hγ hq
  rw [atmosSpecificEntropy_def, CompressibleEuler.thermoEntropy_def, div_one, div_one,
    Real.log_div hp.ne' (Real.rpow_pos_of_pos hρ γ).ne', Real.log_rpow hρ]

end StateAndPressure

/-! ### 2. Levi–Civita Symbol, Coriolis Source, and 1D/2D Vanishing -/

section CoriolisAndLeviCivita

/-- `Matrix.leviCivita3` matches the 6 nonzero permutation cases and vanishes elsewhere. -/
theorem leviCivita3_eq_source_cases (i j k : Fin 3) :
    Matrix.leviCivita3 i j k =
      if (i, j, k) = (0, 1, 2) ∨ (i, j, k) = (2, 0, 1) ∨ (i, j, k) = (1, 2, 0) then 1
      else if (i, j, k) = (2, 1, 0) ∨ (i, j, k) = (0, 2, 1) ∨ (i, j, k) = (1, 0, 2) then -1
      else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-- For any triple of indices strictly below `2`, `Matrix.leviCivita3 i j k = 0`. -/
theorem leviCivita3_eq_zero_of_lt_two {i j k : Fin 3} (hi : i.val < 2) (hj : j.val < 2)
    (hk : k.val < 2) : Matrix.leviCivita3 i j k = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hi hj hk ⊢

/-- Coriolis acceleration `-2 ∑ j, ∑ k, ε_{ijk} ω_j u_k` in 3D. -/
def atmosCoriolis (ωx u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  -2 * ∑ j : Fin 3, ∑ k : Fin 3, Matrix.leviCivita3 i j k * ωx j * u k

theorem atmosCoriolis_def (ωx u : Fin 3 → ℝ) :
    atmosCoriolis ωx u =
      fun i ↦ -2 * ∑ j : Fin 3, ∑ k : Fin 3, Matrix.leviCivita3 i j k * ωx j * u k := rfl

@[simp, grind =]
theorem atmosCoriolis_apply (ωx u : Fin 3 → ℝ) (i : Fin 3) :
    atmosCoriolis ωx u i =
      -2 * ∑ j : Fin 3, ∑ k : Fin 3, Matrix.leviCivita3 i j k * ωx j * u k := rfl

/-- Vector identity equating `atmosCoriolis ωx u` to `-2 • (ωx ⨯₃ u)`. -/
theorem atmosCoriolis_eq_smul_crossProduct (ωx u : Fin 3 → ℝ) :
    atmosCoriolis ωx u = (-2 : ℝ) • (ωx ⨯₃ u) := by
  ext i
  fin_cases i <;> simp [atmosCoriolis_apply, Fin.sum_univ_three, _root_.cross_apply] <;> ring

@[simp, grind =]
theorem dotProduct_atmosCoriolis (ωx u : Fin 3 → ℝ) : u ⬝ᵥ atmosCoriolis ωx u = 0 := by
  rw [atmosCoriolis_eq_smul_crossProduct, dotProduct_smul, _root_.dot_cross_self, smul_zero]

/-- In dimensions `d ≤ 2` (`d = 1` or `d = 2`), the `ε_{ijk}` Coriolis sum vanishes identically.
-/
theorem coriolis_sum_eq_zero_of_le_two {d : ℕ} (hd : d ≤ 2) (ωx u : Fin d → ℝ) (i : Fin d) :
    -2 * ∑ j : Fin d, ∑ k : Fin d,
      Matrix.leviCivita3 (Fin.castLE (by omega) i) (Fin.castLE (by omega) j)
        (Fin.castLE (by omega) k) * ωx j * u k = 0 := by
  have hzero : ∀ j k : Fin d,
      Matrix.leviCivita3 (Fin.castLE (by omega) i) (Fin.castLE (by omega) j)
        (Fin.castLE (by omega) k) * ωx j * u k = 0 := fun j k ↦ by
    rw [leviCivita3_eq_zero_of_lt_two (by simp; omega) (by simp; omega) (by simp; omega),
      zero_mul, zero_mul]
  simp [hzero]

end CoriolisAndLeviCivita

/-! ### 3. Non-Conservative Balance-Law Embedding and PDE Equivalence -/

section BalanceLawEmbedding

/-- Non-conservative matrix `A_k(q, x) : Matrix (Fin 5) (Fin 6) ℝ` (`nc = 5, nd = 6`) for
spatial direction `k : Fin 3`. -/
def atmosA (k : Fin 3) (q : Fin 5 → ℝ) (_ : Fin 3 → ℝ) : Matrix (Fin 5) (Fin 6) ℝ :=
  Matrix.of fun r c ↦
    if c = 5 then (if r = momIdx k then q 0 else 0)
    else if r.castSucc = c then 1 else 0

theorem atmosA_def (k : Fin 3) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) :
    atmosA k q x = Matrix.of fun r c ↦
      if c = 5 then (if r = momIdx k then q 0 else 0)
      else if r.castSucc = c then 1 else 0 := rfl

@[simp, grind =]
theorem atmosA_apply (k : Fin 3) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) (r : Fin 5) (c : Fin 6) :
    atmosA k q x r c =
      if c = 5 then (if r = momIdx k then q 0 else 0)
      else if r.castSucc = c then 1 else 0 := rfl

@[simp, grind =]
theorem atmosA_mulVec_zero (k : Fin 3) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) (v : Fin 6 → ℝ) :
    (atmosA k q x *ᵥ v) 0 = v 0 := by
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]

@[simp, grind =]
theorem atmosA_mulVec_momIdx (k : Fin 3) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) (v : Fin 6 → ℝ)
    (i : Fin 3) :
    (atmosA k q x *ᵥ v) (momIdx i) =
      v (momIdx i).castSucc + (if i = k then q 0 * v 5 else 0) := by
  fin_cases i <;> fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]

@[simp, grind =]
theorem atmosA_mulVec_four (k : Fin 3) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) (v : Fin 6 → ℝ) :
    (atmosA k q x *ᵥ v) 4 = v 4 := by
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]

/-- Augmented 6-component flux vector `h_k(q, x)` (`k : Fin 3`). -/
def atmosH (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) :
    Fin 6 → ℝ :=
  ![q (momIdx k),
    q (momIdx 0) * atmosVelocity q k + (if k = 0 then atmosPressure γ (φ x) q else 0),
    q (momIdx 1) * atmosVelocity q k + (if k = 1 then atmosPressure γ (φ x) q else 0),
    q (momIdx 2) * atmosVelocity q k + (if k = 2 then atmosPressure γ (φ x) q else 0),
    atmosVelocity q k * (q 4 + atmosPressure γ (φ x) q),
    φ x]

theorem atmosH_def (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) :
    atmosH γ φ k q x =
      ![q (momIdx k),
        q (momIdx 0) * atmosVelocity q k + (if k = 0 then atmosPressure γ (φ x) q else 0),
        q (momIdx 1) * atmosVelocity q k + (if k = 1 then atmosPressure γ (φ x) q else 0),
        q (momIdx 2) * atmosVelocity q k + (if k = 2 then atmosPressure γ (φ x) q else 0),
        atmosVelocity q k * (q 4 + atmosPressure γ (φ x) q),
        φ x] := rfl

@[simp, grind =]
theorem atmosH_zero (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) :
    atmosH γ φ k q x 0 = q (momIdx k) := rfl

@[simp, grind =]
theorem atmosH_momIdx (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ)
    (i : Fin 3) :
    atmosH γ φ k q x (momIdx i).castSucc =
      q (momIdx i) * atmosVelocity q k + (if i = k then atmosPressure γ (φ x) q else 0) := by
  fin_cases i <;> fin_cases k <;> rfl

@[simp, grind =]
theorem atmosH_four (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) :
    atmosH γ φ k q x 4 = atmosVelocity q k * (q 4 + atmosPressure γ (φ x) q) := rfl

@[simp, grind =]
theorem atmosH_five (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : Fin 3) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) :
    atmosH γ φ k q x 5 = φ x := rfl

/-- Coriolis balance-law source vector `g(q, x) = (0, (-2 (ω × u))ᵀ, 0)ᵀ`. -/
def atmosSource (ω : (Fin 3 → ℝ) → Fin 3 → ℝ) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![0, atmosCoriolis (ω x) (atmosVelocity q) 0, atmosCoriolis (ω x) (atmosVelocity q) 1,
    atmosCoriolis (ω x) (atmosVelocity q) 2, 0]

theorem atmosSource_def (ω : (Fin 3 → ℝ) → Fin 3 → ℝ) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) :
    atmosSource ω q x = ![0, atmosCoriolis (ω x) (atmosVelocity q) 0,
      atmosCoriolis (ω x) (atmosVelocity q) 1, atmosCoriolis (ω x) (atmosVelocity q) 2, 0] := rfl

@[simp, grind =]
theorem atmosSource_zero (ω : (Fin 3 → ℝ) → Fin 3 → ℝ) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) :
    atmosSource ω q x 0 = 0 := rfl

@[simp, grind =]
theorem atmosSource_momIdx (ω : (Fin 3 → ℝ) → Fin 3 → ℝ) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ)
    (i : Fin 3) :
    atmosSource ω q x (momIdx i) = atmosCoriolis (ω x) (atmosVelocity q) i := by
  fin_cases i <;> rfl

@[simp, grind =]
theorem atmosSource_four (ω : (Fin 3 → ℝ) → Fin 3 → ℝ) (q : Fin 5 → ℝ) (x : Fin 3 → ℝ) :
    atmosSource ω q x 4 = 0 := rfl

private lemma differentiableAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hgx : g x ≠ 0) : DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
  simp_rw [div_eq_mul_inv]; exact hf.fun_mul (hg.fun_inv hgx)

private lemma differentiableAt_coord5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Fin 5 → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (k : Fin 5) :
    DifferentiableAt ℝ (fun y ↦ f y k) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) k).differentiableAt.comp x hf

/-- Differentiability of composed atmospheric pressure `y ↦ atmosPressure γ (φ (g y)) (f y)`. -/
theorem differentiableAt_atmosPressure_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ} {φ : (Fin 3 → ℝ) → ℝ} {f : E → Fin 5 → ℝ} {g : E → Fin 3 → ℝ}
    {z : E} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hρ : 0 < f z 0)
    (hφ : DifferentiableAt ℝ φ (g z)) :
    DifferentiableAt ℝ (fun y ↦ atmosPressure γ (φ (g y)) (f y)) z := by
  have h0 := differentiableAt_coord5 hf 0
  have h4 := differentiableAt_coord5 hf 4
  have hm : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ f y (momIdx i)) z := fun i ↦
    differentiableAt_coord5 hf (momIdx i)
  simp only [atmosPressure_def]
  exact ((h4.fun_sub (h0.fun_mul (hφ.comp z hg))).fun_sub
    (differentiableAt_fun_div
      ((DifferentiableAt.fun_sum fun i _ ↦ (hm i).pow 2).const_mul (2⁻¹ : ℝ))
      h0 hρ.ne')).const_mul (γ - 1)

/-- Differentiability of composed atmospheric flux vector `y ↦ atmosH γ φ k (f y) (g y)`. -/
theorem differentiableAt_atmosH_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ} {φ : (Fin 3 → ℝ) → ℝ} {f : E → Fin 5 → ℝ} {g : E → Fin 3 → ℝ} {z : E}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hρ : 0 < f z 0)
    (hφ : DifferentiableAt ℝ φ (g z)) (k : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ atmosH γ φ k (f y) (g y)) z := by
  have h0 := differentiableAt_coord5 hf 0
  have h4 := differentiableAt_coord5 hf 4
  have hm : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ f y (momIdx i)) z := fun i ↦
    differentiableAt_coord5 hf (momIdx i)
  have hu : DifferentiableAt ℝ (fun y ↦ atmosVelocity (f y) k) z :=
    differentiableAt_fun_div (hm k) h0 hρ.ne'
  have hp := differentiableAt_atmosPressure_comp (γ := γ) hf hg hρ hφ
  rw [differentiableAt_pi]; intro idx; fin_cases idx
  · exact hm k
  · exact ((hm 0).fun_mul hu).fun_add (by by_cases hk : k = 0 <;> simp [hk, hp])
  · exact ((hm 1).fun_mul hu).fun_add (by by_cases hk : k = 1 <;> simp [hk, hp])
  · exact ((hm 2).fun_mul hu).fun_add (by by_cases hk : k = 2 <;> simp [hk, hp])
  · exact hu.fun_mul (h4.fun_add hp)
  · have h5 : (fun y ↦ atmosH γ φ k (f y) (g y) ⟨5, by decide⟩) = fun y ↦ φ (g y) :=
      funext fun y ↦ atmosH_five ..
    rw [h5]; exact hφ.comp z hg

private lemma differentiableAt_atmosVelocity_spatial {q : (Fin 3 → ℝ) → ℝ → Fin 5 → ℝ}
    {x : Fin 3 → ℝ} {t : ℝ} (hρ : 0 < q x t 0)
    (hqx : DifferentiableAt ℝ (fun y ↦ q y t) x) (k : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ atmosVelocity (q y t) k) x :=
  differentiableAt_fun_div (differentiableAt_coord5 hqx (momIdx k))
    (differentiableAt_coord5 hqx 0) hρ.ne'

/-- Direct classical 3D PDE predicate for the rotating gravitating atmospheric Euler equations
in terms of density `ρ`, momentum `ρ u_i`, total energy `ρ e`, pressure `p`, geopotential `φ`,
and rotation `ω`. -/
def IsAtmosEulerAt (γ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (ω : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (q : (Fin 3 → ℝ) → ℝ → Fin 5 → ℝ) (x : Fin 3 → ℝ) (t : ℝ) (qt : Fin 5 → ℝ) : Prop :=
  0 < q x t 0 ∧ HasDerivAt (fun τ ↦ q x τ) qt t ∧ DifferentiableAt ℝ (fun y ↦ q y t) x ∧
    DifferentiableAt ℝ φ x ∧
    qt 0 + ∑ k : Fin 3, fderiv ℝ (fun y ↦ atmosMomentum (q y t) k) x (Pi.single k 1) = 0 ∧
    (∀ i : Fin 3, qt (momIdx i) +
        (∑ k : Fin 3, fderiv ℝ (fun y ↦ atmosMomentum (q y t) i * atmosVelocity (q y t) k) x
          (Pi.single k 1)) +
        fderiv ℝ (fun y ↦ atmosPressure γ (φ y) (q y t)) x (Pi.single i 1) +
        q x t 0 * fderiv ℝ φ x (Pi.single i 1) = atmosCoriolis (ω x) (atmosVelocity (q x t)) i) ∧
    qt 4 + ∑ k : Fin 3, fderiv ℝ (fun y ↦ atmosVelocity (q y t) k *
      (atmosTotalEnergy (q y t) + atmosPressure γ (φ y) (q y t))) x (Pi.single k 1) = 0

@[grind =]
theorem isAtmosEulerAt_iff {γ : ℝ} {φ : (Fin 3 → ℝ) → ℝ} {ω : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {q : (Fin 3 → ℝ) → ℝ → Fin 5 → ℝ} {x : Fin 3 → ℝ} {t : ℝ} {qt : Fin 5 → ℝ} :
    IsAtmosEulerAt γ φ ω q x t qt ↔
      0 < q x t 0 ∧ HasDerivAt (fun τ ↦ q x τ) qt t ∧ DifferentiableAt ℝ (fun y ↦ q y t) x ∧
        DifferentiableAt ℝ φ x ∧
        qt 0 + ∑ k : Fin 3, fderiv ℝ (fun y ↦ atmosMomentum (q y t) k) x (Pi.single k 1) = 0 ∧
        (∀ i : Fin 3, qt (momIdx i) +
            (∑ k : Fin 3, fderiv ℝ (fun y ↦ atmosMomentum (q y t) i * atmosVelocity (q y t) k) x
              (Pi.single k 1)) +
            fderiv ℝ (fun y ↦ atmosPressure γ (φ y) (q y t)) x (Pi.single i 1) +
            q x t 0 * fderiv ℝ φ x (Pi.single i 1) =
          atmosCoriolis (ω x) (atmosVelocity (q x t)) i) ∧
        qt 4 + ∑ k : Fin 3, fderiv ℝ (fun y ↦ atmosVelocity (q y t) k *
          (atmosTotalEnergy (q y t) + atmosPressure γ (φ y) (q y t))) x (Pi.single k 1) = 0 :=
  Iff.rfl

/-- Pressure differentiability extracted from `IsAtmosEulerAt`. -/
theorem IsAtmosEulerAt.differentiableAt_pressure {γ : ℝ} {φ : (Fin 3 → ℝ) → ℝ}
    {ω : (Fin 3 → ℝ) → Fin 3 → ℝ} {q : (Fin 3 → ℝ) → ℝ → Fin 5 → ℝ}
    {x : Fin 3 → ℝ} {t : ℝ} {qt : Fin 5 → ℝ} (hsol : IsAtmosEulerAt γ φ ω q x t qt) :
    DifferentiableAt ℝ (fun y ↦ atmosPressure γ (φ y) (q y t)) x :=
  differentiableAt_atmosPressure_comp hsol.2.2.1 differentiableAt_id hsol.1 hsol.2.2.2.1

private lemma fderiv_atmosH_coords {γ : ℝ} {φ : (Fin 3 → ℝ) → ℝ}
    {q : (Fin 3 → ℝ) → ℝ → Fin 5 → ℝ} {x : Fin 3 → ℝ} {t : ℝ}
    (hρ : 0 < q x t 0) (hφ : DifferentiableAt ℝ φ x)
    (hqx : DifferentiableAt ℝ (fun y ↦ q y t) x) (k : Fin 3) :
    let Dh := fderiv ℝ (fun y ↦ atmosH γ φ k (q y t) y) x (Pi.single k 1)
    Dh 0 = fderiv ℝ (fun y ↦ atmosMomentum (q y t) k) x (Pi.single k 1) ∧
      (∀ i : Fin 3, Dh (momIdx i).castSucc =
        fderiv ℝ (fun y ↦ atmosMomentum (q y t) i * atmosVelocity (q y t) k) x (Pi.single k 1) +
          (if i = k then fderiv ℝ (fun y ↦ atmosPressure γ (φ y) (q y t)) x (Pi.single k 1)
            else 0)) ∧
      Dh 4 = fderiv ℝ (fun y ↦ atmosVelocity (q y t) k *
        (atmosTotalEnergy (q y t) + atmosPressure γ (φ y) (q y t))) x (Pi.single k 1) ∧
      Dh 5 = fderiv ℝ φ x (Pi.single k 1) := by
  have hh : DifferentiableAt ℝ (fun y ↦ atmosH γ φ k (q y t) y) x :=
    differentiableAt_atmosH_comp (γ := γ) hqx differentiableAt_id hρ hφ k
  have hp : DifferentiableAt ℝ (fun y ↦ atmosPressure γ (φ y) (q y t)) x :=
    differentiableAt_atmosPressure_comp (γ := γ) hqx differentiableAt_id hρ hφ
  have hu := differentiableAt_atmosVelocity_spatial hρ hqx k
  have hcoord : ∀ c : Fin 6, fderiv ℝ (fun y ↦ atmosH γ φ k (q y t) y) x (Pi.single k 1) c =
      fderiv ℝ (fun y ↦ atmosH γ φ k (q y t) y c) x (Pi.single k 1) := fun c ↦ by
    have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) c).hasFDerivAt.comp
      (f := fun y ↦ atmosH γ φ k (q y t) y) x hh.hasFDerivAt
    simpa [Function.comp_def] using
      congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single k 1)) hcomp.fderiv.symm
  refine ⟨by rw [hcoord 0]; rfl, fun i ↦ ?_, by rw [hcoord 4]; rfl, by rw [hcoord 5]; rfl⟩
  rw [hcoord (momIdx i).castSucc]
  have h1 : DifferentiableAt ℝ (fun y ↦ atmosMomentum (q y t) i * atmosVelocity (q y t) k) x :=
    (differentiableAt_coord5 hqx (momIdx i)).fun_mul hu
  by_cases hik : i = k
  · subst hik
    have heq : (fun y ↦ atmosH γ φ i (q y t) y (momIdx i).castSucc) =
        (fun y ↦ atmosMomentum (q y t) i * atmosVelocity (q y t) i +
          atmosPressure γ (φ y) (q y t)) := funext fun y ↦ by simp
    rw [heq, (h1.hasFDerivAt.fun_add hp.hasFDerivAt).fderiv]; simp
  · have heq : (fun y ↦ atmosH γ φ k (q y t) y (momIdx i).castSucc) =
        (fun y ↦ atmosMomentum (q y t) i * atmosVelocity (q y t) k) :=
      funext fun y ↦ by simp [hik]
    rw [heq]; simp [hik]

/-- Equivalence between the 3D non-conservative balance-law embedding and the direct
atmospheric Euler PDE under positivity of density and spatial differentiability of `φ`
and `q(·, t)`. -/
theorem isBalanceLawAt_atmos_iff {γ : ℝ} {φ : (Fin 3 → ℝ) → ℝ} {ω : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {q : (Fin 3 → ℝ) → ℝ → Fin 5 → ℝ} {x : Fin 3 → ℝ} {t : ℝ} {qt : Fin 5 → ℝ}
    (hρ : 0 < q x t 0) (hφ : DifferentiableAt ℝ φ x)
    (hqx : DifferentiableAt ℝ (fun y ↦ q y t) x) :
    IsBalanceLawAt atmosA (atmosH γ φ) (atmosSource ω) q x t qt ↔
      IsAtmosEulerAt γ φ ω q x t qt := by
  rw [isBalanceLawAt_iff, isAtmosEulerAt_iff]
  have hh : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ atmosH γ φ k (q y t) y) x :=
    differentiableAt_atmosH_comp hqx differentiableAt_id hρ hφ
  have h0_eq : (∑ k : Fin 3,
      fderiv ℝ (fun y ↦ atmosH γ φ k (q y t) y) x (Pi.single k 1) 0) =
      ∑ k : Fin 3, fderiv ℝ (fun y ↦ atmosMomentum (q y t) k) x (Pi.single k 1) :=
    Finset.sum_congr rfl fun k _ ↦ (fderiv_atmosH_coords hρ hφ hqx k).1
  have h4_eq : (∑ k : Fin 3,
      fderiv ℝ (fun y ↦ atmosH γ φ k (q y t) y) x (Pi.single k 1) 4) =
      ∑ k : Fin 3, fderiv ℝ (fun y ↦ atmosVelocity (q y t) k *
        (atmosTotalEnergy (q y t) + atmosPressure γ (φ y) (q y t))) x (Pi.single k 1) :=
    Finset.sum_congr rfl fun k _ ↦ (fderiv_atmosH_coords hρ hφ hqx k).2.2.1
  have hm_eq : ∀ i : Fin 3, (∑ k : Fin 3,
        (fderiv ℝ (fun y ↦ atmosH γ φ k (q y t) y) x (Pi.single k 1) (momIdx i).castSucc +
          if i = k then
            q x t 0 * fderiv ℝ (fun y ↦ atmosH γ φ k (q y t) y) x (Pi.single k 1) 5
          else 0)) =
      (∑ k : Fin 3,
        fderiv ℝ (fun y ↦ atmosMomentum (q y t) i * atmosVelocity (q y t) k) x (Pi.single k 1)) +
        fderiv ℝ (fun y ↦ atmosPressure γ (φ y) (q y t)) x (Pi.single i 1) +
        q x t 0 * fderiv ℝ φ x (Pi.single i 1) := fun i ↦ by
    have hterm : ∀ k : Fin 3,
        fderiv ℝ (fun y ↦ atmosH γ φ k (q y t) y) x (Pi.single k 1) (momIdx i).castSucc +
            (if i = k then
              q x t 0 * fderiv ℝ (fun y ↦ atmosH γ φ k (q y t) y) x (Pi.single k 1) 5
            else 0) =
          fderiv ℝ (fun y ↦ atmosMomentum (q y t) i * atmosVelocity (q y t) k) x (Pi.single k 1) +
            (if i = k then fderiv ℝ (fun y ↦ atmosPressure γ (φ y) (q y t)) x (Pi.single k 1) +
              q x t 0 * fderiv ℝ φ x (Pi.single k 1) else 0) := fun k ↦ by
      rcases fderiv_atmosH_coords (γ := γ) hρ hφ hqx k with ⟨_, hm, _, h5⟩
      rw [hm i, h5]; by_cases hik : i = k <;> simp [hik]; ring
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_assoc]
  constructor
  · rintro ⟨hqt, _, hpde⟩
    have h0 := congrFun hpde 0
    have hm := fun i ↦ congrFun hpde (momIdx i)
    have h4 := congrFun hpde 4
    simp only [Pi.add_apply, Finset.sum_apply, atmosA_mulVec_zero, atmosA_mulVec_momIdx,
      atmosA_mulVec_four, atmosSource_zero, atmosSource_momIdx, atmosSource_four,
      h0_eq, hm_eq, h4_eq] at h0 hm h4
    exact ⟨hρ, hqt, hqx, hφ, h0, fun i ↦ by linarith [hm i], h4⟩
  · rintro ⟨_, hqt, _, _, h0, hm, h4⟩
    refine ⟨hqt, hh, fin5_ext ?_ (fun i ↦ ?_) ?_⟩
    · simp only [Pi.add_apply, Finset.sum_apply, atmosA_mulVec_zero, atmosSource_zero, h0_eq]
      exact h0
    · simp only [Pi.add_apply, Finset.sum_apply, atmosA_mulVec_momIdx, atmosSource_momIdx, hm_eq]
      linarith [hm i]
    · simp only [Pi.add_apply, Finset.sum_apply, atmosA_mulVec_four, atmosSource_four, h4_eq]
      exact h4

/-- Every classical solution of `IsAtmosEulerAt` satisfies `IsBalanceLawAt`. -/
theorem IsAtmosEulerAt.isBalanceLawAt {γ : ℝ} {φ : (Fin 3 → ℝ) → ℝ}
    {ω : (Fin 3 → ℝ) → Fin 3 → ℝ} {q : (Fin 3 → ℝ) → ℝ → Fin 5 → ℝ} {x : Fin 3 → ℝ}
    {t : ℝ} {qt : Fin 5 → ℝ} (hsol : IsAtmosEulerAt γ φ ω q x t qt) :
    IsBalanceLawAt atmosA (atmosH γ φ) (atmosSource ω) q x t qt :=
  (isBalanceLawAt_atmos_iff hsol.1 hsol.2.2.2.1 hsol.2.2.1).mpr hsol

end BalanceLawEmbedding

end

end Papers.arxiv_2110_15920
