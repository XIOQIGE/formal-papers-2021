module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios G. Patsatzis, "On the relation of
   the COVID-19 reproduction number to the explosive timescales: the case of Italy",
   arXiv:2101.06101 (v1), https://arxiv.org/abs/2101.06101. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06101.Models
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Next Generation Matrix Derivation of Effective Reproduction Numbers (`arXiv:2101.06101v1`)

Formalizes the Next Generation Matrix (NGM) decomposition `dy_i/dt = F_i(y) + V^+_i(y) - V^-_i(y)`,
the disease-free equilibrium Jacobian matrices `F` and `V`, the explicit inverse matrices `V⁻¹`,
and the spectral radius formulas `R_t = ρ(F · V⁻¹)` for the SIRD, SEIRD, SEInsRD, and SIDARTHE
models in Section 2.3 (`ss:Rt`) and Appendix A (`app:Rt`) of Patsatzis (`arXiv:2101.06101v1`).

## Main declarations

* `Papers.«arxiv-2101.06101».IsSpectralRadius`: Spectral radius characterization `ρ(K) = r` via
  the complex eigenvalues `(K.charpoly.aroots ℂ)`.
* `Papers.«arxiv-2101.06101».sirdRt`, `sird_ngm_decomp`, `sird_fderiv_F`, `sird_fderiv_V`,
  `sird_ngm_spectralRadius`: NGM derivation of `R_t^{SIRD} = β / (γ + μ)`.
* `Papers.«arxiv-2101.06101».seirdRt`, `seird_ngm_decomp`, `seird_fderiv_F`, `seird_fderiv_V`,
  `seird_ngm_spectralRadius`: NGM derivation of `R_t^{SEIRD} = β / (γ + μ)`.
* `Papers.«arxiv-2101.06101».seinsrdRt`, `seinsrd_ngm_decomp`, `seinsrd_fderiv_F`,
  `seinsrd_fderiv_V`, `seinsrd_ngm_spectralRadius`: NGM derivation of `R_t^{SEInsRD}`.
* `Papers.«arxiv-2101.06101».sidartheRt`, `sidarthe_ngm_decomp`, `sidarthe_fderiv_F`,
  `sidarthe_fderiv_V`, `sidarthe_ngm_spectralRadius`: NGM derivation of `R_t^{SIDARTHE}`.

## Source correspondence

* Section 2.3 (`ss:Rt`), Eq. `eq:Rt`, and Appendix A (`app:Rt`), Eqs. `eq:NG1`–`eq:SIDARTHE3`
  in `elsarticle-template.tex`.

## Formalization notes

* In Eq. `eq:SEInsRD3` (line 433 of `elsarticle-template.tex`), the prefactor denominator is
  printed as `\sigma + \mu` instead of `\sigma + \mu_{TP}` (compare Eq. `eq:Rt`, line 192);
  we prove the exact formula with `\sigma + \mu_{TP}`.
-/

public section

namespace Papers.arxiv_2101_06101

open Polynomial Matrix

/-! ### Spectral radius of real matrices via complex eigenvalues -/

/-- `IsSpectralRadius K r` asserts that `r` is the maximum modulus among all complex
eigenvalues `z ∈ K.charpoly.aroots ℂ` of the real square matrix `K`. -/
def IsSpectralRadius {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (r : ℝ) : Prop :=
  (∀ z ∈ K.charpoly.aroots ℂ, ‖z‖ ≤ r) ∧ (∃ z ∈ K.charpoly.aroots ℂ, ‖z‖ = r)

/-- The spectral radius of a matrix is unique. -/
theorem IsSpectralRadius.unique {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} {r₁ r₂ : ℝ}
    (h₁ : IsSpectralRadius K r₁) (h₂ : IsSpectralRadius K r₂) : r₁ = r₂ := by
  obtain ⟨h₁_le, z₁, hz₁, rfl⟩ := h₁
  obtain ⟨h₂_le, z₂, hz₂, rfl⟩ := h₂
  exact le_antisymm (h₂_le z₁ hz₁) (h₁_le z₂ hz₂)

private lemma charpoly_of_rows_zero {m : ℕ} (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hrow : ∀ i : Fin (m + 1), i ≠ 0 → ∀ j, K i j = 0) :
    K.charpoly = (X - C (K 0 0)) * X ^ m := by
  have htri : K.IsUpperTriangular := by
    intro i j hij
    have hi : i ≠ 0 := by
      intro h0
      subst h0
      exact not_lt_of_ge (Fin.zero_le j) hij
    exact hrow i hi j
  rw [Matrix.charpoly_of_isUpperTriangular K htri, Fin.prod_univ_succ]
  congr 1
  have hdiag : ∀ k : Fin m, (X - C (K k.succ k.succ) : ℝ[X]) = X := by
    intro k
    rw [hrow k.succ (Fin.succ_ne_zero k) k.succ, map_zero, sub_zero]
  simp [hdiag]

private lemma aroots_of_rows_zero {m : ℕ} (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hrow : ∀ i : Fin (m + 1), i ≠ 0 → ∀ j, K i j = 0) :
    K.charpoly.aroots ℂ = (K 0 0 : ℂ) ::ₘ Multiset.replicate m 0 := by
  have hcp : K.charpoly.map (algebraMap ℝ ℂ) =
      (X - C (K 0 0 : ℂ)) * X ^ m := by
    rw [charpoly_of_rows_zero K hrow, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    rfl
  rw [Polynomial.aroots_def, hcp, Polynomial.roots_mul, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X, Multiset.nsmul_singleton, Multiset.singleton_add]
  exact mul_ne_zero (Polynomial.X_sub_C_ne_zero (K 0 0 : ℂ))
    (pow_ne_zero m Polynomial.X_ne_zero)

private theorem isSpectralRadius_of_rows_zero {m : ℕ}
    (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hrow : ∀ i : Fin (m + 1), i ≠ 0 → ∀ j, K i j = 0)
    (hnonneg : 0 ≤ K 0 0) :
    IsSpectralRadius K (K 0 0) := by
  rw [IsSpectralRadius, aroots_of_rows_zero K hrow]
  refine ⟨?_, (K 0 0 : ℂ), Multiset.mem_cons_self _ _, ?_⟩
  · intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hz'
    · rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
    · rw [Multiset.eq_of_mem_replicate hz', norm_zero]
      exact hnonneg
  · rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]

/-! ### 1. SIRD Next Generation Matrix (`eq:SIRD1`–`eq:SIRD3`) -/

/-- Effective reproduction number `R_t^{SIRD} = β / (γ + μ)` (`eq:Rt`, `eq:SIRD3`). -/
noncomputable def sirdRt (p : SIRDParams) : ℝ := p.β / (p.γ + p.μ)

theorem sirdRt_def (p : SIRDParams) : sirdRt p = p.β / (p.γ + p.μ) := by simp [sirdRt]

/-- New-infection rate `F(y)` on the infected compartment `I` in SIRD (`eq:SIRD1`). -/
def sirdInfF (p : SIRDParams) (y : Fin 4 → ℝ) : Fin 1 → ℝ := ![p.β * y 0 * y 1]

/-- Inflow transition rate `V^+(y)` into the infected compartment `I` in SIRD (`eq:SIRD1`). -/
def sirdInfVPlus : (Fin 4 → ℝ) → Fin 1 → ℝ := fun _ ↦ ![0]

/-- Outflow transition rate `V^-(y)` out of the infected compartment `I` in SIRD (`eq:SIRD1`). -/
def sirdInfVMinus (p : SIRDParams) (y : Fin 4 → ℝ) : Fin 1 → ℝ := ![(p.γ + p.μ) * y 1]

/-- Net transition rate `V(y) = V^-(y) - V^+(y)` in SIRD (`eq:NG1`). -/
def sirdInfV (p : SIRDParams) (y : Fin 4 → ℝ) : Fin 1 → ℝ :=
  sirdInfVMinus p y - sirdInfVPlus y

/-- Infected subsystem decomposition `dI/dt = F(y) + V^+(y) - V^-(y)` (`eq:SIRD1`). -/
theorem sird_ngm_decomp (p : SIRDParams) (y : Fin 4 → ℝ) :
    sirdInfF p y + sirdInfVPlus y - sirdInfVMinus p y = ![sirdField p y 1] := by
  ext i
  fin_cases i
  simp [sirdInfF, sirdInfVPlus, sirdInfVMinus]

/-- NGM new-infection Jacobian matrix `F = [β S₀]` at DFE `(S₀, 0, 0, 0)` (`eq:SIRD2`). -/
def sirdMatF (p : SIRDParams) (S₀ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := !![p.β * S₀]

/-- NGM transition Jacobian matrix `V = [γ + μ]` at DFE (`eq:SIRD2`). -/
def sirdMatV (p : SIRDParams) : Matrix (Fin 1) (Fin 1) ℝ := !![p.γ + p.μ]

/-- Explicit inverse matrix `V⁻¹ = [(γ + μ)⁻¹]` for SIRD. -/
noncomputable def sirdMatVInv (p : SIRDParams) : Matrix (Fin 1) (Fin 1) ℝ := !![(p.γ + p.μ)⁻¹]

/-- Fréchet derivative of `y_inf ↦ F(S₀, y_inf)` at `0` equals `sirdMatF p S₀` (`eq:NG2`). -/
theorem sird_fderiv_F (p : SIRDParams) (S₀ : ℝ) :
    HasFDerivAt (fun x : Fin 1 → ℝ ↦ sirdInfF p ![S₀, x 0, 0, 0])
      (Matrix.toLin' (sirdMatF p S₀)).toContinuousLinearMap 0 := by
  have hlin : (Matrix.toLin' (sirdMatF p S₀)).toContinuousLinearMap =
      ContinuousLinearMap.pi fun _ : Fin 1 ↦
        (p.β * S₀) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1) := by
    ext x i
    fin_cases i
    simp [sirdMatF, Matrix.mulVec, dotProduct]
  rw [hlin, hasFDerivAt_pi]
  intro i
  fin_cases i
  simpa [sirdInfF] using (hasFDerivAt_apply (0 : Fin 1) 0).const_mul (p.β * S₀)

/-- Fréchet derivative of `y_inf ↦ V(S₀, y_inf)` at `0` equals `sirdMatV p` (`eq:NG2`). -/
theorem sird_fderiv_V (p : SIRDParams) (S₀ : ℝ) :
    HasFDerivAt (fun x : Fin 1 → ℝ ↦ sirdInfV p ![S₀, x 0, 0, 0])
      (Matrix.toLin' (sirdMatV p)).toContinuousLinearMap 0 := by
  have hlin : (Matrix.toLin' (sirdMatV p)).toContinuousLinearMap =
      ContinuousLinearMap.pi fun _ : Fin 1 ↦
        (p.γ + p.μ) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1) := by
    ext x i
    fin_cases i
    simp [sirdMatV, Matrix.mulVec, dotProduct]
  rw [hlin, hasFDerivAt_pi]
  intro i
  fin_cases i
  simpa [sirdInfV, sirdInfVMinus, sirdInfVPlus] using
    ((hasFDerivAt_apply (0 : Fin 1) 0).const_mul (p.γ + p.μ)).sub_const 0

theorem sirdMatV_mul_inv {p : SIRDParams} (h : p.γ + p.μ ≠ 0) :
    sirdMatV p * sirdMatVInv p = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [sirdMatV, sirdMatVInv, mul_inv_cancel₀ h]

/-- Spectral radius of `F · V⁻¹` at `S₀ = 1` equals `R_t^{SIRD} = β / (γ + μ)` (`eq:SIRD3`). -/
theorem sird_ngm_spectralRadius {p : SIRDParams} (hp : p.IsPositive) :
    IsSpectralRadius (sirdMatF p 1 * sirdMatVInv p) (sirdRt p) := by
  have hrow : ∀ i : Fin 1, i ≠ 0 → ∀ j, (sirdMatF p 1 * sirdMatVInv p) i j = 0 := by
    intro i hi
    exact absurd (Subsingleton.elim i 0) hi
  have h00 : (sirdMatF p 1 * sirdMatVInv p) 0 0 = sirdRt p := by
    simp [sirdMatF, sirdMatVInv, sirdRt, div_eq_mul_inv]
  have hnonneg : 0 ≤ (sirdMatF p 1 * sirdMatVInv p) 0 0 := by
    rw [h00, sirdRt]
    exact div_nonneg (le_of_lt hp.1) (le_of_lt hp.2.2.2)
  rw [← h00]
  exact isSpectralRadius_of_rows_zero _ hrow hnonneg

/-! ### 2. SEIRD Next Generation Matrix (`eq:SEIRD1`–`eq:SEIRD3`) -/

/-- Effective reproduction number `R_t^{SEIRD} = β / (γ + μ)` (`eq:Rt`, `eq:SEIRD3`). -/
noncomputable def seirdRt (p : SEIRDParams) : ℝ := p.β / (p.γ + p.μ)

theorem seirdRt_def (p : SEIRDParams) : seirdRt p = p.β / (p.γ + p.μ) := by simp [seirdRt]

/-- New-infection rates `F(y)` on `(E, I)` in SEIRD (`eq:SEIRD1`). -/
def seirdInfF (p : SEIRDParams) (y : Fin 5 → ℝ) : Fin 2 → ℝ := ![p.β * y 0 * y 2, 0]

/-- Inflow rates `V^+(y)` on `(E, I)` in SEIRD (`eq:SEIRD1`). -/
def seirdInfVPlus (p : SEIRDParams) (y : Fin 5 → ℝ) : Fin 2 → ℝ := ![0, p.σ * y 1]

/-- Outflow rates `V^-(y)` on `(E, I)` in SEIRD (`eq:SEIRD1`). -/
def seirdInfVMinus (p : SEIRDParams) (y : Fin 5 → ℝ) : Fin 2 → ℝ :=
  ![p.σ * y 1, (p.γ + p.μ) * y 2]

/-- Net transition rates `V(y) = V^-(y) - V^+(y)` in SEIRD (`eq:NG1`). -/
def seirdInfV (p : SEIRDParams) (y : Fin 5 → ℝ) : Fin 2 → ℝ :=
  seirdInfVMinus p y - seirdInfVPlus p y

/-- Infected subsystem decomposition `d(E,I)/dt = F(y) + V^+(y) - V^-(y)` (`eq:SEIRD1`). -/
theorem seird_ngm_decomp (p : SEIRDParams) (y : Fin 5 → ℝ) :
    seirdInfF p y + seirdInfVPlus p y - seirdInfVMinus p y =
      ![seirdField p y 1, seirdField p y 2] := by
  ext i
  fin_cases i <;> simp [seirdInfF, seirdInfVPlus, seirdInfVMinus]

/-- NGM new-infection Jacobian `F` at DFE `(S₀, 0, 0, 0, 0)` in SEIRD (`eq:SEIRD2`). -/
def seirdMatF (p : SEIRDParams) (S₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, p.β * S₀; 0, 0]

/-- NGM transition Jacobian `V` at DFE in SEIRD (`eq:SEIRD2`). -/
def seirdMatV (p : SEIRDParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.σ, 0; -p.σ, p.γ + p.μ]

/-- Explicit inverse matrix `V⁻¹` for SEIRD. -/
noncomputable def seirdMatVInv (p : SEIRDParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.σ⁻¹, 0; (p.γ + p.μ)⁻¹, (p.γ + p.μ)⁻¹]

private lemma hasFDerivAt_toLin' {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ))
    (hg : ∀ i : Fin m, HasFDerivAt (fun x ↦ g x i)
      (∑ j : Fin n, M i j • ContinuousLinearMap.proj (R := ℝ) j) 0) :
    HasFDerivAt g (Matrix.toLin' M).toContinuousLinearMap 0 := by
  have hlin : (Matrix.toLin' M).toContinuousLinearMap =
      ContinuousLinearMap.pi fun i ↦
        ∑ j : Fin n, M i j • ContinuousLinearMap.proj (R := ℝ) j := by
    ext x i
    simp [Matrix.mulVec, dotProduct]
  rw [hlin, hasFDerivAt_pi]
  exact hg

/-- Fréchet derivative of `y_inf ↦ F(S₀, y_inf)` at `0` equals `seirdMatF p S₀` (`eq:NG2`). -/
theorem seird_fderiv_F (p : SEIRDParams) (S₀ : ℝ) :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ seirdInfF p ![S₀, x 0, x 1, 0, 0])
      (Matrix.toLin' (seirdMatF p S₀)).toContinuousLinearMap 0 := by
  refine hasFDerivAt_toLin' (seirdMatF p S₀) _ fun i ↦ ?_
  fin_cases i
  · have h : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (p.β * S₀) * x 1)
        ((p.β * S₀) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) 0 :=
      (hasFDerivAt_apply (1 : Fin 2) 0).const_mul (p.β * S₀)
    simpa [seirdInfF, seirdMatF, Fin.sum_univ_two] using h
  · simpa [seirdInfF, seirdMatF, Fin.sum_univ_two] using
      hasFDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ)

/-- Fréchet derivative of `y_inf ↦ V(S₀, y_inf)` at `0` equals `seirdMatV p` (`eq:NG2`). -/
theorem seird_fderiv_V (p : SEIRDParams) (S₀ : ℝ) :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ seirdInfV p ![S₀, x 0, x 1, 0, 0])
      (Matrix.toLin' (seirdMatV p)).toContinuousLinearMap 0 := by
  refine hasFDerivAt_toLin' (seirdMatV p) _ fun i ↦ ?_
  fin_cases i
  · have h : HasFDerivAt (fun x : Fin 2 → ℝ ↦ p.σ * x 0 - 0)
        (p.σ • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) 0 := by
      simpa using ((hasFDerivAt_apply (0 : Fin 2) 0).const_mul p.σ).sub_const 0
    simpa [seirdInfV, seirdInfVMinus, seirdInfVPlus, seirdMatV, Fin.sum_univ_two] using h
  · have h : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (p.γ + p.μ) * x 1 - p.σ * x 0)
        ((p.γ + p.μ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) -
          p.σ • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) 0 :=
      ((hasFDerivAt_apply (1 : Fin 2) 0).const_mul (p.γ + p.μ)).sub
        ((hasFDerivAt_apply (0 : Fin 2) 0).const_mul p.σ)
    convert h using 1
    · ext x
      simp [seirdInfV, seirdInfVMinus, seirdInfVPlus]
    · ext x
      simp [seirdMatV, Fin.sum_univ_two]
      ring

theorem seirdMatV_mul_inv {p : SEIRDParams} (hσ : p.σ ≠ 0) (hγμ : p.γ + p.μ ≠ 0) :
    seirdMatV p * seirdMatVInv p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [seirdMatV, seirdMatVInv, mul_inv_cancel₀ hσ, mul_inv_cancel₀ hγμ]

/-- Spectral radius of `F · V⁻¹` at `S₀ = 1` equals `R_t^{SEIRD} = β / (γ + μ)` (`eq:SEIRD3`). -/
theorem seird_ngm_spectralRadius {p : SEIRDParams} (hp : p.IsPositive) :
    IsSpectralRadius (seirdMatF p 1 * seirdMatVInv p) (seirdRt p) := by
  have hrow : ∀ i : Fin 2, i ≠ 0 → ∀ j, (seirdMatF p 1 * seirdMatVInv p) i j = 0 := by
    intro i hi j
    fin_cases i
    · exact absurd rfl hi
    · simp [seirdMatF, seirdMatVInv]
  have h00 : (seirdMatF p 1 * seirdMatVInv p) 0 0 = seirdRt p := by
    simp [seirdMatF, seirdMatVInv, seirdRt, div_eq_mul_inv]
  have hnonneg : 0 ≤ (seirdMatF p 1 * seirdMatVInv p) 0 0 := by
    rw [h00, seirdRt]
    exact div_nonneg (le_of_lt hp.1) (le_of_lt hp.2.2.2.2)
  rw [← h00]
  exact isSpectralRadius_of_rows_zero _ hrow hnonneg

/-! ### 3. SEInsRD Next Generation Matrix (`eq:SEInsRD1`–`eq:SEInsRD3`) -/

/-- Effective reproduction number `R_t^{SEInsRD}` (`eq:Rt`, `eq:SEInsRD3`). -/
noncomputable def seinsrdRt (p : SEInsRDParams) : ℝ :=
  (p.σ / (p.σ + p.μTP)) *
    ((1 - p.ss) * p.βN / (p.γ + p.μN) + p.ss * p.βS / (p.γ + p.μS))

theorem seinsrdRt_def (p : SEInsRDParams) :
    seinsrdRt p = (p.σ / (p.σ + p.μTP)) *
      ((1 - p.ss) * p.βN / (p.γ + p.μN) + p.ss * p.βS / (p.γ + p.μS)) := by
  simp [seinsrdRt]

/-- New-infection rates `F(y)` on `(E, IN, IS)` in SEInsRD (`eq:SEInsRD1`). -/
def seinsrdInfF (p : SEInsRDParams) (y : Fin 6 → ℝ) : Fin 3 → ℝ :=
  ![p.βN * y 0 * y 2 + p.βS * y 0 * y 3, 0, 0]

/-- Inflow rates `V^+(y)` on `(E, IN, IS)` in SEInsRD (`eq:SEInsRD1`). -/
def seinsrdInfVPlus (p : SEInsRDParams) (y : Fin 6 → ℝ) : Fin 3 → ℝ :=
  ![0, (1 - p.ss) * p.σ * y 1, p.ss * p.σ * y 1]

/-- Outflow rates `V^-(y)` on `(E, IN, IS)` in SEInsRD (`eq:SEInsRD1`). -/
def seinsrdInfVMinus (p : SEInsRDParams) (y : Fin 6 → ℝ) : Fin 3 → ℝ :=
  ![(p.σ + p.μTP) * y 1, (p.γ + p.μN) * y 2, (p.γ + p.μS) * y 3]

/-- Net transition rates `V(y) = V^-(y) - V^+(y)` in SEInsRD (`eq:NG1`). -/
def seinsrdInfV (p : SEInsRDParams) (y : Fin 6 → ℝ) : Fin 3 → ℝ :=
  seinsrdInfVMinus p y - seinsrdInfVPlus p y

/-- Infected subsystem decomposition `d(E,IN,IS)/dt = F(y) + V^+(y) - V^-(y)` (`eq:SEInsRD1`). -/
theorem seinsrd_ngm_decomp (p : SEInsRDParams) (y : Fin 6 → ℝ) :
    seinsrdInfF p y + seinsrdInfVPlus p y - seinsrdInfVMinus p y =
      ![seinsrdField p y 1, seinsrdField p y 2, seinsrdField p y 3] := by
  ext i
  fin_cases i <;> simp [seinsrdInfF, seinsrdInfVPlus, seinsrdInfVMinus] <;> ring

/-- NGM new-infection Jacobian `F` at DFE `(S₀, 0, 0, 0, 0, 0)` in SEInsRD (`eq:SEInsRD2`). -/
def seinsrdMatF (p : SEInsRDParams) (S₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, p.βN * S₀, p.βS * S₀; 0, 0, 0; 0, 0, 0]

/-- NGM transition Jacobian `V` at DFE in SEInsRD (`eq:SEInsRD2`). -/
def seinsrdMatV (p : SEInsRDParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![p.σ + p.μTP, 0, 0;
     -(1 - p.ss) * p.σ, p.γ + p.μN, 0;
     -p.ss * p.σ, 0, p.γ + p.μS]

/-- Explicit inverse matrix `V⁻¹` for SEInsRD. -/
noncomputable def seinsrdMatVInv (p : SEInsRDParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(p.σ + p.μTP)⁻¹, 0, 0;
     (1 - p.ss) * p.σ / ((p.σ + p.μTP) * (p.γ + p.μN)), (p.γ + p.μN)⁻¹, 0;
     p.ss * p.σ / ((p.σ + p.μTP) * (p.γ + p.μS)), 0, (p.γ + p.μS)⁻¹]

/-- Fréchet derivative of `y_inf ↦ F(S₀, y_inf)` at `0` equals `seinsrdMatF p S₀` (`eq:NG2`). -/
theorem seinsrd_fderiv_F (p : SEInsRDParams) (S₀ : ℝ) :
    HasFDerivAt (fun x : Fin 3 → ℝ ↦ seinsrdInfF p ![S₀, x 0, x 1, x 2, 0, 0])
      (Matrix.toLin' (seinsrdMatF p S₀)).toContinuousLinearMap 0 := by
  refine hasFDerivAt_toLin' (seinsrdMatF p S₀) _ fun i ↦ ?_
  fin_cases i
  · have h : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (p.βN * S₀) * x 1 + (p.βS * S₀) * x 2)
        ((p.βN * S₀) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) +
          (p.βS * S₀) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) 0 :=
      ((hasFDerivAt_apply (1 : Fin 3) 0).const_mul (p.βN * S₀)).add
        ((hasFDerivAt_apply (2 : Fin 3) 0).const_mul (p.βS * S₀))
    convert h using 1
    · ext x
      simp [seinsrdInfF]
    · ext x
      simp [seinsrdMatF, Fin.sum_univ_three]
  · simpa [seinsrdInfF, seinsrdMatF, Fin.sum_univ_three] using
      hasFDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)
  · simpa [seinsrdInfF, seinsrdMatF, Fin.sum_univ_three] using
      hasFDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)

/-- Fréchet derivative of `y_inf ↦ V(S₀, y_inf)` at `0` equals `seinsrdMatV p` (`eq:NG2`). -/
theorem seinsrd_fderiv_V (p : SEInsRDParams) (S₀ : ℝ) :
    HasFDerivAt (fun x : Fin 3 → ℝ ↦ seinsrdInfV p ![S₀, x 0, x 1, x 2, 0, 0])
      (Matrix.toLin' (seinsrdMatV p)).toContinuousLinearMap 0 := by
  refine hasFDerivAt_toLin' (seinsrdMatV p) _ fun i ↦ ?_
  fin_cases i
  · have h : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (p.σ + p.μTP) * x 0 - 0)
        ((p.σ + p.μTP) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) 0 := by
      simpa using ((hasFDerivAt_apply (0 : Fin 3) 0).const_mul (p.σ + p.μTP)).sub_const 0
    simpa [seinsrdInfV, seinsrdInfVMinus, seinsrdInfVPlus, seinsrdMatV, Fin.sum_univ_three] using h
  · have h : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (p.γ + p.μN) * x 1 - (1 - p.ss) * p.σ * x 0)
        ((p.γ + p.μN) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) -
          ((1 - p.ss) * p.σ) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) 0 :=
      ((hasFDerivAt_apply (1 : Fin 3) 0).const_mul (p.γ + p.μN)).sub
        ((hasFDerivAt_apply (0 : Fin 3) 0).const_mul ((1 - p.ss) * p.σ))
    convert h using 1
    · ext x
      simp [seinsrdInfV, seinsrdInfVMinus, seinsrdInfVPlus]
    · ext x
      simp [seinsrdMatV, Fin.sum_univ_three]
      ring
  · have h : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (p.γ + p.μS) * x 2 - p.ss * p.σ * x 0)
        ((p.γ + p.μS) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3) -
          (p.ss * p.σ) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) 0 :=
      ((hasFDerivAt_apply (2 : Fin 3) 0).const_mul (p.γ + p.μS)).sub
        ((hasFDerivAt_apply (0 : Fin 3) 0).const_mul (p.ss * p.σ))
    convert h using 1
    · ext x
      simp [seinsrdInfV, seinsrdInfVMinus, seinsrdInfVPlus]
    · ext x
      simp [seinsrdMatV, Fin.sum_univ_three]
      ring

theorem seinsrdMatV_mul_inv {p : SEInsRDParams}
    (h1 : p.σ + p.μTP ≠ 0) (h2 : p.γ + p.μN ≠ 0) (h3 : p.γ + p.μS ≠ 0) :
    seinsrdMatV p * seinsrdMatVInv p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [seinsrdMatV, seinsrdMatVInv, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [h1, h2, h3] <;>
    ring

/-- Spectral radius of `F · V⁻¹` at `S₀ = 1` equals `R_t^{SEInsRD}` (`eq:SEInsRD3`). -/
theorem seinsrd_ngm_spectralRadius {p : SEInsRDParams} (hp : p.IsPositive) :
    IsSpectralRadius (seinsrdMatF p 1 * seinsrdMatVInv p) (seinsrdRt p) := by
  have h1 : p.σ + p.μTP ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hp.2.2.1 hp.2.2.2.2.2.2.2.2.2.2)
  have h2 : p.γ + p.μN ≠ 0 := ne_of_gt hp.2.2.2.2.2.2.1
  have h3 : p.γ + p.μS ≠ 0 := ne_of_gt hp.2.2.2.2.2.2.2.1
  have hrow : ∀ i : Fin 3, i ≠ 0 → ∀ j, (seinsrdMatF p 1 * seinsrdMatVInv p) i j = 0 := by
    intro i hi j
    fin_cases i
    · exact absurd rfl hi
    · simp [seinsrdMatF, seinsrdMatVInv]
    · simp [seinsrdMatF, seinsrdMatVInv]
  have h00 : (seinsrdMatF p 1 * seinsrdMatVInv p) 0 0 = seinsrdRt p := by
    simp [seinsrdMatF, seinsrdMatVInv, seinsrdRt, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp [h1, h2, h3]
  have hnonneg : 0 ≤ (seinsrdMatF p 1 * seinsrdMatVInv p) 0 0 := by
    rw [h00, seinsrdRt]
    have hσ_pos : 0 < p.σ + p.μTP :=
      add_pos_of_pos_of_nonneg hp.2.2.1 hp.2.2.2.2.2.2.2.2.2.2
    refine mul_nonneg (div_nonneg (le_of_lt hp.2.2.1) (le_of_lt hσ_pos)) (add_nonneg ?_ ?_)
    · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hp.2.2.2.2.2.2.2.2.2.1) (le_of_lt hp.1))
        (le_of_lt hp.2.2.2.2.2.2.1)
    · exact div_nonneg (mul_nonneg hp.2.2.2.2.2.2.2.2.1 (le_of_lt hp.2.1))
        (le_of_lt hp.2.2.2.2.2.2.2.1)
  rw [← h00]
  exact isSpectralRadius_of_rows_zero _ hrow hnonneg

/-- Reduction of `R_t^{SEInsRD}` at `μ_{TP} = 0` (`app:Rt`, line 438). -/
theorem seinsrdRt_of_muTP_eq_zero {p : SEInsRDParams} (hσ : p.σ ≠ 0) (hμ : p.μTP = 0) :
    seinsrdRt p = (1 - p.ss) * p.βN / (p.γ + p.μN) + p.ss * p.βS / (p.γ + p.μS) := by
  simp [seinsrdRt, hμ, div_self hσ]

/-- Further reduction at `μ_{TP} = 0` and `ss = 0` to `β_N / (γ + μ_N)` (`app:Rt`, line 440). -/
theorem seinsrdRt_of_ss_eq_zero {p : SEInsRDParams} (hσ : p.σ ≠ 0) (hμ : p.μTP = 0)
    (hss : p.ss = 0) :
    seinsrdRt p = p.βN / (p.γ + p.μN) := by
  rw [seinsrdRt_of_muTP_eq_zero hσ hμ, hss]
  ring

/-! ### 4. SIDARTHE Next Generation Matrix (`eq:SIDARTHE1`–`eq:SIDARTHE3`) -/

/-- Effective reproduction number `R_t^{SIDARTHE}` (`eq:Rt`, `eq:SIDARTHE3`). -/
noncomputable def sidartheRt (p : SIDARTHEParams) : ℝ :=
  p.α / p.r₁ + p.β * p.ε / (p.r₁ * p.r₂) + p.γ * p.ζ / (p.r₁ * p.r₃) +
    p.δ * p.θ * p.ζ / (p.r₁ * p.r₃ * p.r₄) + p.δ * p.ε * p.η / (p.r₁ * p.r₂ * p.r₄)

theorem sidartheRt_def (p : SIDARTHEParams) :
    sidartheRt p = p.α / p.r₁ + p.β * p.ε / (p.r₁ * p.r₂) + p.γ * p.ζ / (p.r₁ * p.r₃) +
      p.δ * p.θ * p.ζ / (p.r₁ * p.r₃ * p.r₄) + p.δ * p.ε * p.η / (p.r₁ * p.r₂ * p.r₄) := by
  simp [sidartheRt]

/-- New-infection rates `F(y)` on `(I, D, A, R, T)` in SIDARTHE (`eq:SIDARTHE1`). -/
def sidartheInfF (p : SIDARTHEParams) (y : Fin 8 → ℝ) : Fin 5 → ℝ :=
  ![y 0 * (p.α * y 1 + p.β * y 2 + p.γ * y 3 + p.δ * y 4), 0, 0, 0, 0]

/-- Inflow rates `V^+(y)` on `(I, D, A, R, T)` in SIDARTHE (`eq:SIDARTHE1`). -/
def sidartheInfVPlus (p : SIDARTHEParams) (y : Fin 8 → ℝ) : Fin 5 → ℝ :=
  ![0, p.ε * y 1, p.ζ * y 1, p.η * y 2 + p.θ * y 3, p.μ * y 3 + p.ν * y 4]

/-- Outflow rates `V^-(y)` on `(I, D, A, R, T)` in SIDARTHE (`eq:SIDARTHE1`). -/
def sidartheInfVMinus (p : SIDARTHEParams) (y : Fin 8 → ℝ) : Fin 5 → ℝ :=
  ![p.r₁ * y 1, p.r₂ * y 2, p.r₃ * y 3, p.r₄ * y 4, p.r₅ * y 5]

/-- Net transition rates `V(y) = V^-(y) - V^+(y)` in SIDARTHE (`eq:NG1`). -/
def sidartheInfV (p : SIDARTHEParams) (y : Fin 8 → ℝ) : Fin 5 → ℝ :=
  sidartheInfVMinus p y - sidartheInfVPlus p y

/-- Infected subsystem decomposition `d(I,D,A,R,T)/dt = F(y) + V^+(y) - V^-(y)` (`eq:SIDARTHE1`). -/
theorem sidarthe_ngm_decomp (p : SIDARTHEParams) (y : Fin 8 → ℝ) :
    sidartheInfF p y + sidartheInfVPlus p y - sidartheInfVMinus p y =
      ![sidartheField p y 1, sidartheField p y 2, sidartheField p y 3,
        sidartheField p y 4, sidartheField p y 5] := by
  ext i
  fin_cases i <;>
    simp [sidartheInfF, sidartheInfVPlus, sidartheInfVMinus]

/-- NGM new-infection Jacobian `F` at DFE `(S₀, 0, …, 0)` in SIDARTHE (`eq:SIDARTHE2`). -/
def sidartheMatF (p : SIDARTHEParams) (S₀ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![p.α * S₀, p.β * S₀, p.γ * S₀, p.δ * S₀, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0]

/-- NGM transition Jacobian `V` at DFE in SIDARTHE (`eq:SIDARTHE2`). -/
def sidartheMatV (p : SIDARTHEParams) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![p.r₁, 0, 0, 0, 0;
     -p.ε, p.r₂, 0, 0, 0;
     -p.ζ, 0, p.r₃, 0, 0;
     0, -p.η, -p.θ, p.r₄, 0;
     0, 0, -p.μ, -p.ν, p.r₅]

/-- Explicit inverse matrix `V⁻¹` for the lower-triangular `5 × 5` matrix `sidartheMatV p`. -/
noncomputable def sidartheMatVInv (p : SIDARTHEParams) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![p.r₁⁻¹, 0, 0, 0, 0;
     p.ε / (p.r₁ * p.r₂), p.r₂⁻¹, 0, 0, 0;
     p.ζ / (p.r₁ * p.r₃), 0, p.r₃⁻¹, 0, 0;
     p.η * p.ε / (p.r₁ * p.r₂ * p.r₄) + p.θ * p.ζ / (p.r₁ * p.r₃ * p.r₄),
       p.η / (p.r₂ * p.r₄), p.θ / (p.r₃ * p.r₄), p.r₄⁻¹, 0;
     p.μ * p.ζ / (p.r₁ * p.r₃ * p.r₅) + p.ν * p.η * p.ε / (p.r₁ * p.r₂ * p.r₄ * p.r₅) +
       p.ν * p.θ * p.ζ / (p.r₁ * p.r₃ * p.r₄ * p.r₅),
       p.ν * p.η / (p.r₂ * p.r₄ * p.r₅),
       p.μ / (p.r₃ * p.r₅) + p.ν * p.θ / (p.r₃ * p.r₄ * p.r₅),
       p.ν / (p.r₄ * p.r₅), p.r₅⁻¹]

private lemma vec5_eval (a b c d e : ℝ) :
    ![a, b, c, d, e] 0 = a ∧ ![a, b, c, d, e] 1 = b ∧ ![a, b, c, d, e] 2 = c ∧
      ![a, b, c, d, e] 3 = d ∧ ![a, b, c, d, e] 4 = e :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Fréchet derivative of `y_inf ↦ F(S₀, y_inf)` at `0` equals `sidartheMatF p S₀` (`eq:NG2`). -/
theorem sidarthe_fderiv_F (p : SIDARTHEParams) (S₀ : ℝ) :
    HasFDerivAt (fun x : Fin 5 → ℝ ↦ sidartheInfF p ![S₀, x 0, x 1, x 2, x 3, x 4, 0, 0])
      (Matrix.toLin' (sidartheMatF p S₀)).toContinuousLinearMap 0 := by
  refine hasFDerivAt_toLin' (sidartheMatF p S₀) _ fun i ↦ ?_
  fin_cases i
  · have h : HasFDerivAt
        (fun x : Fin 5 → ℝ ↦ (p.α * S₀) * x 0 + (p.β * S₀) * x 1 +
          (p.γ * S₀) * x 2 + (p.δ * S₀) * x 3)
        ((((p.α * S₀) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 5) +
          (p.β * S₀) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 5)) +
          (p.γ * S₀) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 5)) +
          (p.δ * S₀) • ContinuousLinearMap.proj (R := ℝ) (3 : Fin 5)) 0 :=
      ((((hasFDerivAt_apply (0 : Fin 5) 0).const_mul (p.α * S₀)).add
        ((hasFDerivAt_apply (1 : Fin 5) 0).const_mul (p.β * S₀))).add
        ((hasFDerivAt_apply (2 : Fin 5) 0).const_mul (p.γ * S₀))).add
        ((hasFDerivAt_apply (3 : Fin 5) 0).const_mul (p.δ * S₀))
    convert h using 1
    · ext x
      simp [sidartheInfF]
      ring
    · simp [sidartheMatF, Fin.sum_univ_five, vec5_eval]
  · simpa [sidartheInfF, sidartheMatF, Fin.sum_univ_five, vec5_eval] using
      hasFDerivAt_const (0 : ℝ) (0 : Fin 5 → ℝ)
  · simpa [sidartheInfF, sidartheMatF, Fin.sum_univ_five, vec5_eval] using
      hasFDerivAt_const (0 : ℝ) (0 : Fin 5 → ℝ)
  · simpa [sidartheInfF, sidartheMatF, Fin.sum_univ_five, vec5_eval] using
      hasFDerivAt_const (0 : ℝ) (0 : Fin 5 → ℝ)
  · simpa [sidartheInfF, sidartheMatF, Fin.sum_univ_five, vec5_eval] using
      hasFDerivAt_const (0 : ℝ) (0 : Fin 5 → ℝ)

/-- Fréchet derivative of `y_inf ↦ V(S₀, y_inf)` at `0` equals `sidartheMatV p` (`eq:NG2`). -/
theorem sidarthe_fderiv_V (p : SIDARTHEParams) (S₀ : ℝ) :
    HasFDerivAt (fun x : Fin 5 → ℝ ↦ sidartheInfV p ![S₀, x 0, x 1, x 2, x 3, x 4, 0, 0])
      (Matrix.toLin' (sidartheMatV p)).toContinuousLinearMap 0 := by
  refine hasFDerivAt_toLin' (sidartheMatV p) _ fun i ↦ ?_
  fin_cases i
  · have h : HasFDerivAt (fun x : Fin 5 → ℝ ↦ p.r₁ * x 0 - 0)
        (p.r₁ • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 5)) 0 := by
      simpa using ((hasFDerivAt_apply (0 : Fin 5) 0).const_mul p.r₁).sub_const 0
    simpa [sidartheInfV, sidartheInfVMinus, sidartheInfVPlus, sidartheMatV,
      Fin.sum_univ_five, vec5_eval] using h
  · have h : HasFDerivAt (fun x : Fin 5 → ℝ ↦ p.r₂ * x 1 - p.ε * x 0)
        (p.r₂ • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 5) -
          p.ε • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 5)) 0 :=
      ((hasFDerivAt_apply (1 : Fin 5) 0).const_mul p.r₂).sub
        ((hasFDerivAt_apply (0 : Fin 5) 0).const_mul p.ε)
    convert h using 1
    · ext x
      simp [sidartheInfV, sidartheInfVMinus, sidartheInfVPlus]
    · ext x
      simp [sidartheMatV, Fin.sum_univ_five, vec5_eval]
      ring
  · have h : HasFDerivAt (fun x : Fin 5 → ℝ ↦ p.r₃ * x 2 - p.ζ * x 0)
        (p.r₃ • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 5) -
          p.ζ • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 5)) 0 :=
      ((hasFDerivAt_apply (2 : Fin 5) 0).const_mul p.r₃).sub
        ((hasFDerivAt_apply (0 : Fin 5) 0).const_mul p.ζ)
    convert h using 1
    · ext x
      simp [sidartheInfV, sidartheInfVMinus, sidartheInfVPlus]
    · ext x
      simp [sidartheMatV, Fin.sum_univ_five, vec5_eval]
      ring
  · have h : HasFDerivAt (fun x : Fin 5 → ℝ ↦ p.r₄ * x 3 - (p.η * x 1 + p.θ * x 2))
        (p.r₄ • ContinuousLinearMap.proj (R := ℝ) (3 : Fin 5) -
          (p.η • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 5) +
            p.θ • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 5))) 0 :=
      ((hasFDerivAt_apply (3 : Fin 5) 0).const_mul p.r₄).sub
        (((hasFDerivAt_apply (1 : Fin 5) 0).const_mul p.η).add
          ((hasFDerivAt_apply (2 : Fin 5) 0).const_mul p.θ))
    convert h using 1
    · ext x
      simp [sidartheInfV, sidartheInfVMinus, sidartheInfVPlus]
    · ext x
      simp [sidartheMatV, Fin.sum_univ_five, vec5_eval]
      ring
  · have h : HasFDerivAt (fun x : Fin 5 → ℝ ↦ p.r₅ * x 4 - (p.μ * x 2 + p.ν * x 3))
        (p.r₅ • ContinuousLinearMap.proj (R := ℝ) (4 : Fin 5) -
          (p.μ • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 5) +
            p.ν • ContinuousLinearMap.proj (R := ℝ) (3 : Fin 5))) 0 :=
      ((hasFDerivAt_apply (4 : Fin 5) 0).const_mul p.r₅).sub
        (((hasFDerivAt_apply (2 : Fin 5) 0).const_mul p.μ).add
          ((hasFDerivAt_apply (3 : Fin 5) 0).const_mul p.ν))
    convert h using 1
    · ext x
      simp [sidartheInfV, sidartheInfVMinus, sidartheInfVPlus]
    · ext x
      simp [sidartheMatV, Fin.sum_univ_five, vec5_eval]
      ring

theorem sidartheMatV_mul_inv {p : SIDARTHEParams}
    (hr₁ : p.r₁ ≠ 0) (hr₂ : p.r₂ ≠ 0) (hr₃ : p.r₃ ≠ 0) (hr₄ : p.r₄ ≠ 0) (hr₅ : p.r₅ ≠ 0) :
    sidartheMatV p * sidartheMatVInv p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sidartheMatV, sidartheMatVInv, Matrix.mul_apply, Fin.sum_univ_five, vec5_eval] <;>
    field_simp [hr₁, hr₂, hr₃, hr₄, hr₅] <;>
    ring

/-- Spectral radius of `F · V⁻¹` at `S₀ = 1` equals `R_t^{SIDARTHE}` (`eq:SIDARTHE3`). -/
theorem sidarthe_ngm_spectralRadius {p : SIDARTHEParams} (hp : p.IsPositive) :
    IsSpectralRadius (sidartheMatF p 1 * sidartheMatVInv p) (sidartheRt p) := by
  obtain ⟨hα, hβ, hγ, hδ, hε, hζ, hη, hθ, _, _, _, _, _, _, _, _,
    hr₁, hr₂, hr₃, hr₄, hr₅⟩ := hp
  have hr₁' : p.r₁ ≠ 0 := ne_of_gt hr₁
  have hr₂' : p.r₂ ≠ 0 := ne_of_gt hr₂
  have hr₃' : p.r₃ ≠ 0 := ne_of_gt hr₃
  have hr₄' : p.r₄ ≠ 0 := ne_of_gt hr₄
  have hr₅' : p.r₅ ≠ 0 := ne_of_gt hr₅
  have hrow : ∀ i : Fin 5, i ≠ 0 → ∀ j, (sidartheMatF p 1 * sidartheMatVInv p) i j = 0 := by
    intro i hi j
    fin_cases i
    · exact absurd rfl hi
    · simp [sidartheMatF, sidartheMatVInv]
    · simp [sidartheMatF, sidartheMatVInv]
    · simp [sidartheMatF, sidartheMatVInv]
    · simp [sidartheMatF, sidartheMatVInv]
  have h00 : (sidartheMatF p 1 * sidartheMatVInv p) 0 0 = sidartheRt p := by
    simp [sidartheMatF, sidartheMatVInv, sidartheRt, Matrix.mul_apply, Fin.sum_univ_five,
      vec5_eval]
    field_simp [hr₁', hr₂', hr₃', hr₄', hr₅']
    ring
  have hnonneg : 0 ≤ (sidartheMatF p 1 * sidartheMatVInv p) 0 0 := by
    rw [h00, sidartheRt]
    have t1 : 0 ≤ p.α / p.r₁ := div_nonneg hα (le_of_lt hr₁)
    have t2 : 0 ≤ p.β * p.ε / (p.r₁ * p.r₂) :=
      div_nonneg (mul_nonneg hβ hε) (mul_nonneg (le_of_lt hr₁) (le_of_lt hr₂))
    have t3 : 0 ≤ p.γ * p.ζ / (p.r₁ * p.r₃) :=
      div_nonneg (mul_nonneg hγ hζ) (mul_nonneg (le_of_lt hr₁) (le_of_lt hr₃))
    have t4 : 0 ≤ p.δ * p.θ * p.ζ / (p.r₁ * p.r₃ * p.r₄) :=
      div_nonneg (mul_nonneg (mul_nonneg hδ hθ) hζ)
        (mul_nonneg (mul_nonneg (le_of_lt hr₁) (le_of_lt hr₃)) (le_of_lt hr₄))
    have t5 : 0 ≤ p.δ * p.ε * p.η / (p.r₁ * p.r₂ * p.r₄) :=
      div_nonneg (mul_nonneg (mul_nonneg hδ hε) hη)
        (mul_nonneg (mul_nonneg (le_of_lt hr₁) (le_of_lt hr₂)) (le_of_lt hr₄))
    linarith
  rw [← h00]
  exact isSpectralRadius_of_rows_zero _ hrow hnonneg

end Papers.arxiv_2101_06101
