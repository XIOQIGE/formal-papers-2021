module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. G. Bostrem, E. G. Ekomasov, J. Kishine,
   A. S. Ovchinnikov, V. E. Sinitsyn, "Dark discrete breather modes in monoaxial chiral
   helimagnet with easy-plane anisotropy", arXiv:2112.04341 (v1),
   https://arxiv.org/abs/2112.04341, DOI: https://doi.org/10.1103/PhysRevB.104.214420. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ComplexFloquet
public import PaperLib.Analysis.ODE.Floquet
public import Papers.arxiv_2112_04341.SpinModel

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Floquet Stability Analysis of Discrete Breathers and Forced Ferromagnetism

Formalizes the finite-chain open-boundary Floquet linear stability analysis of Sec. IV of
`arXiv:2112.04341v1` (`\label{Monodromy}`, Eq. (23)): open-chain raising equations `raisingRHS`
and `raisingFlowVec`, realification `realifySpin`/`complexifySpin` and exact
`2L × 2L` Jacobian `fluctuationMatrix` (with `hasFDerivAt_raisingFlowVec_real`, evenness
`fluctuationMatrix_neg`, continuity, and `T = π / ω` breather periodicity), monodromy matrix
`monodromyMatrix` and complex Floquet characterization (`fluctuation_floquet_representation`,
`fluctuation_multiplier_iff_complex`), exact forced-ferromagnetic (`s₀ = 0`) skew-symmetry and
unit-circle stability (`fluctuationMatrix_zero_transpose`,
`fluctuation_zero_multiplier_norm_eq_one`), and `CrNb3S6` (`L = 3`) non-vacuity witnesses.

## Source correspondence

* `DarkBreathers.tex`: Sec. II, Sec. III, Sec. IV (`\label{Monodromy}`, lines 385-411).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_04341

open Complex Real
open scoped Matrix Matrix.Norms.Operator Topology

/-! ### Open-Chain Raising Equations -/

/-- Open-chain right-hand side of `i t₀ dsₙ⁺/dt = ...` on `Fin L`, matching `\label{Sraising}`
with open boundary ends `\label{Boundary}` (absent neighbors are omitted in both hopping and
`s^z` sums). -/
noncomputable def raisingRHS (p : ChiralHelimagnetParams) (L : ℕ) (s : Fin L → ℂ)
    (n : Fin L) : ℂ :=
  let z (m : Fin L) : ℂ := ((√(1 - ‖s m‖ ^ 2) : ℝ) : ℂ)
  let zL : ℂ := if h : 0 < n.1 then z ⟨n.1 - 1, (Nat.sub_lt h Nat.one_pos).trans n.2⟩ else 0
  let zR : ℂ := if h : n.1 + 1 < L then z ⟨n.1 + 1, h⟩ else 0
  let sL : ℂ := if h : 0 < n.1 then s ⟨n.1 - 1, (Nat.sub_lt h Nat.one_pos).trans n.2⟩ else 0
  let sR : ℂ := if h : n.1 + 1 < L then s ⟨n.1 + 1, h⟩ else 0
  s n * (zR + zL) - z n * (sL + sR) - (2 * p.B : ℂ) * s n * z n +
    Complex.I * (p.q0 : ℂ) * z n * (sL - sR) + (p.beta : ℂ) * s n

/-- Definitional unfolding of `raisingRHS`. -/
theorem raisingRHS_def (p : ChiralHelimagnetParams) (L : ℕ) (s : Fin L → ℂ) (n : Fin L) :
    raisingRHS p L s n =
      let z (m : Fin L) : ℂ := ((√(1 - ‖s m‖ ^ 2) : ℝ) : ℂ)
      let zL : ℂ := if h : 0 < n.1 then z ⟨n.1 - 1, (Nat.sub_lt h Nat.one_pos).trans n.2⟩ else 0
      let zR : ℂ := if h : n.1 + 1 < L then z ⟨n.1 + 1, h⟩ else 0
      let sL : ℂ := if h : 0 < n.1 then s ⟨n.1 - 1, (Nat.sub_lt h Nat.one_pos).trans n.2⟩ else 0
      let sR : ℂ := if h : n.1 + 1 < L then s ⟨n.1 + 1, h⟩ else 0
      s n * (zR + zL) - z n * (sL + sR) - (2 * p.B : ℂ) * s n * z n +
        Complex.I * (p.q0 : ℂ) * z n * (sL - sR) + (p.beta : ℂ) * s n := by rfl

/-- Autonomous complex vector field `dsₙ⁺/dt = (-i / t₀) raisingRHS p L s n` for the open spin
chain. -/
noncomputable def raisingFlowVec (p : ChiralHelimagnetParams) (L : ℕ) (s : Fin L → ℂ)
    (n : Fin L) : ℂ := (-Complex.I / (p.t0 : ℂ)) * raisingRHS p L s n

/-- Definitional unfolding of `raisingFlowVec`. -/
theorem raisingFlowVec_def (p : ChiralHelimagnetParams) (L : ℕ) (s : Fin L → ℂ) (n : Fin L) :
    raisingFlowVec p L s n = (-Complex.I / (p.t0 : ℂ)) * raisingRHS p L s n := by rfl

/-- Exact odd symmetry of `raisingRHS` under global sign flip `s ↦ -s`. -/
theorem raisingRHS_neg (p : ChiralHelimagnetParams) (L : ℕ) (s : Fin L → ℂ) :
    raisingRHS p L (-s) = -raisingRHS p L s := by
  ext n; simp only [Pi.neg_apply, raisingRHS_def, norm_neg]
  by_cases hL : 0 < n.1 <;> by_cases hR : n.1 + 1 < L <;>
    simp only [hL, hR, dite_true, dite_false] <;> ring

/-- Exact odd symmetry of `raisingFlowVec` under global sign flip `s ↦ -s`. -/
theorem raisingFlowVec_neg (p : ChiralHelimagnetParams) (L : ℕ) (s : Fin L → ℂ) :
    raisingFlowVec p L (-s) = -raisingFlowVec p L s := by
  ext n; simp [raisingFlowVec_def, raisingRHS_neg]

/-! ### Realification and Complexification on `Fin L × Fin 2` -/

/-- Canonical enumeration `(Fin L × Fin 2) ≃ Fin (2 * L)` pairing real part `(n, 0)` and
imaginary part `(n, 1)` at each lattice site `n`. -/
def finPairEquiv (L : ℕ) : (Fin L × Fin 2) ≃ Fin (2 * L) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun m := (⟨m.1 / 2, by omega⟩, ⟨m.1 % 2, by omega⟩)
  left_inv p := by ext <;> dsimp only <;> omega
  right_inv m := by ext; dsimp only; omega

/-- Definitional formula for `finPairEquiv`. -/
theorem finPairEquiv_apply (L : ℕ) (p : Fin L × Fin 2) :
    (finPairEquiv L p : ℕ) = 2 * p.1.1 + p.2.1 := by rfl

/-- Dimension identity `Fintype.card (Fin L × Fin 2) = 2 * L`. -/
theorem card_finPair (L : ℕ) : Fintype.card (Fin L × Fin 2) = 2 * L := by
  rw [Fintype.card_congr (finPairEquiv L), Fintype.card_fin]

/-- Realification `s ↦ (Re s₀, Im s₀, …, Re s_{L-1}, Im s_{L-1})` mapping `Fin L → ℂ` to
`Fin L × Fin 2 → ℝ`. -/
def realifySpin {L : ℕ} (s : Fin L → ℂ) : Fin L × Fin 2 → ℝ :=
  fun μ ↦ if μ.2 = 0 then (s μ.1).re else (s μ.1).im

theorem realifySpin_def {L : ℕ} (s : Fin L → ℂ) (μ : Fin L × Fin 2) :
    realifySpin s μ = if μ.2 = 0 then (s μ.1).re else (s μ.1).im := by rfl
@[simp] theorem realifySpin_apply_zero {L : ℕ} (s : Fin L → ℂ) (n : Fin L) :
    realifySpin s (n, 0) = (s n).re := by rfl
@[simp] theorem realifySpin_apply_one {L : ℕ} (s : Fin L → ℂ) (n : Fin L) :
    realifySpin s (n, 1) = (s n).im := by rfl
theorem realifySpin_neg {L : ℕ} (s : Fin L → ℂ) : realifySpin (-s) = -realifySpin s := by
  ext ⟨n, k⟩; fin_cases k <;> simp
theorem realifySpin_add {L : ℕ} (s₁ s₂ : Fin L → ℂ) :
    realifySpin (s₁ + s₂) = realifySpin s₁ + realifySpin s₂ := by ext ⟨n, k⟩; fin_cases k <;> simp
theorem realifySpin_smul {L : ℕ} (c : ℝ) (s : Fin L → ℂ) :
    realifySpin (c • s) = c • realifySpin s := by ext ⟨n, k⟩; fin_cases k <;> simp

/-- Complexification mapping `u : Fin L × Fin 2 → ℝ` to `n ↦ u (n, 0) + i u (n, 1)`. -/
def complexifySpin {L : ℕ} (u : Fin L × Fin 2 → ℝ) : Fin L → ℂ := fun n ↦ ⟨u (n, 0), u (n, 1)⟩

theorem complexifySpin_def {L : ℕ} (u : Fin L × Fin 2 → ℝ) (n : Fin L) :
    complexifySpin u n = ⟨u (n, 0), u (n, 1)⟩ := by rfl
@[simp] theorem complexifySpin_re {L : ℕ} (u : Fin L × Fin 2 → ℝ) (n : Fin L) :
    (complexifySpin u n).re = u (n, 0) := by rfl
@[simp] theorem complexifySpin_im {L : ℕ} (u : Fin L × Fin 2 → ℝ) (n : Fin L) :
    (complexifySpin u n).im = u (n, 1) := by rfl
theorem complexifySpin_neg {L : ℕ} (u : Fin L × Fin 2 → ℝ) :
    complexifySpin (-u) = -complexifySpin u := by ext n; apply Complex.ext <;> simp
theorem complexifySpin_add {L : ℕ} (u₁ u₂ : Fin L × Fin 2 → ℝ) :
    complexifySpin (u₁ + u₂) = complexifySpin u₁ + complexifySpin u₂ := by
  ext n; apply Complex.ext <;> simp
theorem complexifySpin_smul {L : ℕ} (c : ℝ) (u : Fin L × Fin 2 → ℝ) :
    complexifySpin (c • u) = c • complexifySpin u := by ext n; apply Complex.ext <;> simp

@[simp] theorem realifySpin_complexifySpin {L : ℕ} (u : Fin L × Fin 2 → ℝ) :
    realifySpin (complexifySpin u) = u := by ext ⟨n, k⟩; fin_cases k <;> rfl
@[simp] theorem complexifySpin_realifySpin {L : ℕ} (s : Fin L → ℂ) :
    complexifySpin (realifySpin s) = s := by ext n; apply Complex.ext <;> rfl

/-! ### Linearization Matrix `fluctuationMatrix` and Fréchet Derivative -/

/-- Directional derivative of `raisingRHS p L · n` at background configuration `s₀` along
perturbation `ε : Fin L → ℂ`. -/
noncomputable def raisingRHSLin (p : ChiralHelimagnetParams) (L : ℕ)
    (s₀ ε : Fin L → ℂ) (n : Fin L) : ℂ :=
  let z (m : Fin L) : ℝ := √(1 - ‖s₀ m‖ ^ 2)
  let dz (m : Fin L) : ℝ := -(((s₀ m).re * (ε m).re + (s₀ m).im * (ε m).im) / z m)
  let zL : ℂ := if h : 0 < n.1 then (z ⟨n.1 - 1, (Nat.sub_lt h Nat.one_pos).trans n.2⟩ : ℂ) else 0
  let zR : ℂ := if h : n.1 + 1 < L then (z ⟨n.1 + 1, h⟩ : ℂ) else 0
  let dzL : ℂ :=
    if h : 0 < n.1 then (dz ⟨n.1 - 1, (Nat.sub_lt h Nat.one_pos).trans n.2⟩ : ℂ) else 0
  let dzR : ℂ := if h : n.1 + 1 < L then (dz ⟨n.1 + 1, h⟩ : ℂ) else 0
  let sL : ℂ := if h : 0 < n.1 then s₀ ⟨n.1 - 1, (Nat.sub_lt h Nat.one_pos).trans n.2⟩ else 0
  let sR : ℂ := if h : n.1 + 1 < L then s₀ ⟨n.1 + 1, h⟩ else 0
  let eL : ℂ := if h : 0 < n.1 then ε ⟨n.1 - 1, (Nat.sub_lt h Nat.one_pos).trans n.2⟩ else 0
  let eR : ℂ := if h : n.1 + 1 < L then ε ⟨n.1 + 1, h⟩ else 0
  ε n * (zR + zL) + s₀ n * (dzR + dzL) - ((z n : ℂ) * (eL + eR) + (dz n : ℂ) * (sL + sR)) -
    (2 * p.B : ℂ) * (ε n * (z n : ℂ) + s₀ n * (dz n : ℂ)) +
    Complex.I * (p.q0 : ℂ) * ((z n : ℂ) * (eL - eR) + (dz n : ℂ) * (sL - sR)) +
    (p.beta : ℂ) * ε n

/-- Definitional unfolding of `raisingRHSLin`. -/
theorem raisingRHSLin_def (p : ChiralHelimagnetParams) (L : ℕ) (s₀ ε : Fin L → ℂ) (n : Fin L) :
    raisingRHSLin p L s₀ ε n =
      let z (m : Fin L) : ℝ := √(1 - ‖s₀ m‖ ^ 2)
      let dz (m : Fin L) : ℝ := -(((s₀ m).re * (ε m).re + (s₀ m).im * (ε m).im) / z m)
      let zL : ℂ :=
        if h : 0 < n.1 then (z ⟨n.1 - 1, (Nat.sub_lt h Nat.one_pos).trans n.2⟩ : ℂ) else 0
      let zR : ℂ := if h : n.1 + 1 < L then (z ⟨n.1 + 1, h⟩ : ℂ) else 0
      let dzL : ℂ :=
        if h : 0 < n.1 then (dz ⟨n.1 - 1, (Nat.sub_lt h Nat.one_pos).trans n.2⟩ : ℂ) else 0
      let dzR : ℂ := if h : n.1 + 1 < L then (dz ⟨n.1 + 1, h⟩ : ℂ) else 0
      let sL : ℂ := if h : 0 < n.1 then s₀ ⟨n.1 - 1, (Nat.sub_lt h Nat.one_pos).trans n.2⟩ else 0
      let sR : ℂ := if h : n.1 + 1 < L then s₀ ⟨n.1 + 1, h⟩ else 0
      let eL : ℂ := if h : 0 < n.1 then ε ⟨n.1 - 1, (Nat.sub_lt h Nat.one_pos).trans n.2⟩ else 0
      let eR : ℂ := if h : n.1 + 1 < L then ε ⟨n.1 + 1, h⟩ else 0
      ε n * (zR + zL) + s₀ n * (dzR + dzL) - ((z n : ℂ) * (eL + eR) + (dz n : ℂ) * (sL + sR)) -
        (2 * p.B : ℂ) * (ε n * (z n : ℂ) + s₀ n * (dz n : ℂ)) +
        Complex.I * (p.q0 : ℂ) * ((z n : ℂ) * (eL - eR) + (dz n : ℂ) * (sL - sR)) +
        (p.beta : ℂ) * ε n := by rfl

private lemma raisingRHSLin_add (p : ChiralHelimagnetParams) (L : ℕ)
    (s₀ ε₁ ε₂ : Fin L → ℂ) (n : Fin L) :
    raisingRHSLin p L s₀ (ε₁ + ε₂) n =
      raisingRHSLin p L s₀ ε₁ n + raisingRHSLin p L s₀ ε₂ n := by
  simp only [raisingRHSLin_def, Pi.add_apply, Complex.add_re, Complex.add_im]
  by_cases hL : 0 < n.1 <;> by_cases hR : n.1 + 1 < L <;>
    simp only [hL, hR, dite_true, dite_false] <;> simp [add_div] <;> ring

private lemma raisingRHSLin_smul (p : ChiralHelimagnetParams) (L : ℕ)
    (s₀ : Fin L → ℂ) (c : ℝ) (ε : Fin L → ℂ) (n : Fin L) :
    raisingRHSLin p L s₀ (c • ε) n = (c : ℂ) * raisingRHSLin p L s₀ ε n := by
  simp only [raisingRHSLin_def, Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  by_cases hL : 0 < n.1 <;> by_cases hR : n.1 + 1 < L <;>
    simp only [hL, hR, dite_true, dite_false] <;> push_cast <;> ring

private noncomputable def raisingFlowLinLM (p : ChiralHelimagnetParams) (L : ℕ)
    (s₀ : Fin L → ℂ) : (Fin L × Fin 2 → ℝ) →ₗ[ℝ] (Fin L × Fin 2 → ℝ) where
  toFun v :=
    realifySpin (fun n ↦ (-Complex.I / (p.t0 : ℂ)) * raisingRHSLin p L s₀ (complexifySpin v) n)
  map_add' u v := by
    rw [complexifySpin_add]; ext ⟨n, k⟩; fin_cases k <;> simp [raisingRHSLin_add, mul_add]
  map_smul' c v := by
    rw [complexifySpin_smul]; ext ⟨n, k⟩; fin_cases k <;> simp [raisingRHSLin_smul] <;> ring

/-- The real `2L × 2L` Jacobian matrix (`fluctuationMatrix`) of the open-chain raising flow
`u ↦ realifySpin (raisingFlowVec p L (complexifySpin u))` around `s₀`, indexed on
`Fin L × Fin 2` (`\label{Monodromy}`, Eq. (23)). -/
noncomputable def fluctuationMatrix (p : ChiralHelimagnetParams) (L : ℕ)
    (s₀ : Fin L → ℂ) : Matrix (Fin L × Fin 2) (Fin L × Fin 2) ℝ :=
  Matrix.of fun μ ν ↦
    realifySpin (fun n ↦ (-Complex.I / (p.t0 : ℂ)) *
      raisingRHSLin p L s₀ (complexifySpin (Pi.single ν 1)) n) μ

/-- Definitional entrywise formula for `fluctuationMatrix`. -/
theorem fluctuationMatrix_def (p : ChiralHelimagnetParams) (L : ℕ) (s₀ : Fin L → ℂ) :
    fluctuationMatrix p L s₀ = Matrix.of fun μ ν ↦
      realifySpin (fun n ↦ (-Complex.I / (p.t0 : ℂ)) *
        raisingRHSLin p L s₀ (complexifySpin (Pi.single ν 1)) n) μ := by rfl

/-- Action of `fluctuationMatrix p L s₀` on any perturbation vector `v : Fin L × Fin 2 → ℝ`. -/
theorem fluctuationMatrix_mulVec (p : ChiralHelimagnetParams) (L : ℕ) (s₀ : Fin L → ℂ)
    (v : Fin L × Fin 2 → ℝ) :
    fluctuationMatrix p L s₀ *ᵥ v =
      realifySpin (fun n ↦ (-Complex.I / (p.t0 : ℂ)) *
        raisingRHSLin p L s₀ (complexifySpin v) n) := by
  have hv : v = ∑ ν : Fin L × Fin 2, v ν • Pi.single ν (1 : ℝ) := by
    ext μ; rw [Finset.sum_apply]; simp [Pi.single_apply]
  change (fluctuationMatrix p L s₀).mulVec v = raisingFlowLinLM p L s₀ v
  conv_rhs => rw [hv, map_sum]
  ext μ
  simp only [Matrix.mulVec, dotProduct, fluctuationMatrix_def, Matrix.of_apply, Finset.sum_apply,
    map_smul, Pi.smul_apply, smul_eq_mul, raisingFlowLinLM, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_; ring

private noncomputable def complexifySpinCLM (L : ℕ) : (Fin L × Fin 2 → ℝ) →L[ℝ] (Fin L → ℂ) :=
  ({ toFun := complexifySpin, map_add' := complexifySpin_add,
     map_smul' := fun c u ↦ by simpa using complexifySpin_smul c u } :
    (Fin L × Fin 2 → ℝ) →ₗ[ℝ] (Fin L → ℂ)).toContinuousLinearMap

private noncomputable def realifySpinCLM (L : ℕ) : (Fin L → ℂ) →L[ℝ] (Fin L × Fin 2 → ℝ) :=
  ({ toFun := realifySpin, map_add' := realifySpin_add,
     map_smul' := fun c s ↦ by simpa using realifySpin_smul c s } :
    (Fin L → ℂ) →ₗ[ℝ] (Fin L × Fin 2 → ℝ)).toContinuousLinearMap

private noncomputable def siteZDerivCLM {L : ℕ} (s₀ : Fin L → ℂ) (m : Fin L) :
    (Fin L → ℂ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (((-(√(1 - ‖s₀ m‖ ^ 2))⁻¹) •
    ((s₀ m).re • Complex.reCLM + (s₀ m).im • Complex.imCLM)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L ↦ ℂ) m))

private lemma siteZDerivCLM_apply {L : ℕ} (s₀ : Fin L → ℂ) (m : Fin L) (ε : Fin L → ℂ) :
    siteZDerivCLM s₀ m ε =
      ((-(((s₀ m).re * (ε m).re + (s₀ m).im * (ε m).im) / √(1 - ‖s₀ m‖ ^ 2)) : ℝ) : ℂ) := by
  simp [siteZDerivCLM, div_eq_mul_inv]; ring

private lemma hasFDerivAt_siteZ_ofReal {L : ℕ} {s₀ : Fin L → ℂ} (m : Fin L) (hm : ‖s₀ m‖ < 1) :
    HasFDerivAt (fun s : Fin L → ℂ ↦ ((√(1 - ‖s m‖ ^ 2) : ℝ) : ℂ)) (siteZDerivCLM s₀ m) s₀ := by
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hpos : 0 < 1 - ((s₀ m).re ^ 2 + (s₀ m).im ^ 2) := by
    rw [← hsq]; nlinarith [norm_nonneg (s₀ m)]
  have hre : HasFDerivAt (fun w : ℂ ↦ w.re ^ 2) ((2 * (s₀ m).re) • Complex.reCLM) (s₀ m) := by
    simpa [two_mul, smul_smul, mul_comm] using (Complex.reCLM.hasFDerivAt (x := s₀ m)).pow 2
  have him : HasFDerivAt (fun w : ℂ ↦ w.im ^ 2) ((2 * (s₀ m).im) • Complex.imCLM) (s₀ m) := by
    simpa [two_mul, smul_smul, mul_comm] using (Complex.imCLM.hasFDerivAt (x := s₀ m)).pow 2
  have hrad : HasFDerivAt (fun w : ℂ ↦ 1 - (w.re ^ 2 + w.im ^ 2))
      (-((2 * (s₀ m).re) • Complex.reCLM + (2 * (s₀ m).im) • Complex.imCLM)) (s₀ m) :=
    ((hasFDerivAt_const (1 : ℝ) (s₀ m)).sub (hre.add him)).congr_fderiv (by ext w; simp)
  have hsqrt : HasFDerivAt (fun w : ℂ ↦ √(1 - ‖w‖ ^ 2))
      ((-(√(1 - ‖s₀ m‖ ^ 2))⁻¹) • ((s₀ m).re • Complex.reCLM + (s₀ m).im • Complex.imCLM))
      (s₀ m) := by
    rw [show (fun w : ℂ ↦ √(1 - ‖w‖ ^ 2)) = fun w ↦ √(1 - (w.re ^ 2 + w.im ^ 2)) from
      funext fun w ↦ by rw [hsq]]
    refine ((Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt (s₀ m) hrad).congr_fderiv ?_
    ext w; rw [← hsq (s₀ m)]; simp; ring
  exact (Complex.ofRealCLM.hasFDerivAt.comp s₀ (hsqrt.comp s₀
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L ↦ ℂ) m).hasFDerivAt)).congr_fderiv rfl

private lemma hasFDerivAt_dite_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Prop} [Decidable P]
    {f : (h : P) → E → F} {f' : (h : P) → E →L[ℝ] F} {x₀ : E}
    (hf : ∀ h, HasFDerivAt (f h) (f' h) x₀) :
    HasFDerivAt (fun x ↦ if h : P then f h x else 0) (if h : P then f' h else 0) x₀ := by
  by_cases h : P <;> simp [h, hf, hasFDerivAt_const]

private lemma hasFDerivAt_raisingRHS (p : ChiralHelimagnetParams) (L : ℕ)
    {s₀ : Fin L → ℂ} (hs₀ : ∀ n, ‖s₀ n‖ < 1) :
    ∃ D : (Fin L → ℂ) →L[ℝ] (Fin L → ℂ),
      HasFDerivAt (raisingRHS p L) D s₀ ∧ ∀ ε n, D ε n = raisingRHSLin p L s₀ ε n := by
  let pr (m : Fin L) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L ↦ ℂ) m
  have hs (m : Fin L) : HasFDerivAt (fun s : Fin L → ℂ ↦ s m) (pr m) s₀ := (pr m).hasFDerivAt
  have hz (m : Fin L) := hasFDerivAt_siteZ_ofReal m (hs₀ m)
  have hcoord : ∀ n : Fin L, ∃ Dn : (Fin L → ℂ) →L[ℝ] ℂ,
      HasFDerivAt (fun s ↦ raisingRHS p L s n) Dn s₀ ∧ ∀ ε, Dn ε = raisingRHSLin p L s₀ ε n := by
    intro n
    have hdzR := hasFDerivAt_dite_zero (P := n.1 + 1 < L) fun h ↦ hz ⟨n.1 + 1, h⟩
    have hdzL := hasFDerivAt_dite_zero (P := 0 < n.1)
      fun h ↦ hz ⟨n.1 - 1, (Nat.sub_lt h Nat.one_pos).trans n.2⟩
    have hsL := hasFDerivAt_dite_zero (P := 0 < n.1)
      fun h ↦ hs ⟨n.1 - 1, (Nat.sub_lt h Nat.one_pos).trans n.2⟩
    have hsR := hasFDerivAt_dite_zero (P := n.1 + 1 < L) fun h ↦ hs ⟨n.1 + 1, h⟩
    refine ⟨_, (((((hs n).mul (hdzR.add hdzL)).sub ((hz n).mul (hsL.add hsR))).sub
      (((hs n).const_mul (2 * p.B : ℂ)).mul (hz n))).add
      (((hz n).const_mul (Complex.I * (p.q0 : ℂ))).mul (hsL.sub hsR))).add
      ((hs n).const_mul (p.beta : ℂ)), fun ε ↦ ?_⟩
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply,
      raisingRHSLin_def, siteZDerivCLM_apply]
    by_cases h1 : n.1 + 1 < L <;> by_cases h2 : 0 < n.1 <;>
      simp only [h1, h2, dite_true, dite_false, zero_apply, siteZDerivCLM_apply, pr,
        ContinuousLinearMap.proj_apply] <;> ring
  choose Dn hDn hDn_eq using hcoord
  exact ⟨ContinuousLinearMap.pi Dn, hasFDerivAt_pi.mpr hDn, fun ε n ↦ by simp [hDn_eq]⟩

/-- Exact Fréchet derivative of the realified open-chain raising flow at any physical
configuration `‖s₀ n‖ < 1`: its Jacobian matrix is `fluctuationMatrix p L s₀`. -/
theorem hasFDerivAt_raisingFlowVec_real (p : ChiralHelimagnetParams) (L : ℕ)
    {s₀ : Fin L → ℂ} (hs₀ : ∀ n, ‖s₀ n‖ < 1) :
    HasFDerivAt (fun u : Fin L × Fin 2 → ℝ ↦ realifySpin (raisingFlowVec p L (complexifySpin u)))
      ((fluctuationMatrix p L s₀).mulVecLin.toContinuousLinearMap) (realifySpin s₀) := by
  obtain ⟨D, hD, hD_eq⟩ := hasFDerivAt_raisingRHS p L hs₀
  let c : ℂ := -Complex.I / (p.t0 : ℂ)
  let Dflow : (Fin L → ℂ) →L[ℝ] (Fin L → ℂ) := ContinuousLinearMap.pi fun n ↦
    c • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L ↦ ℂ) n).comp D)
  have hflow : HasFDerivAt (raisingFlowVec p L) Dflow ((complexifySpinCLM L) (realifySpin s₀)) := by
    rw [show (complexifySpinCLM L) (realifySpin s₀) = s₀ from complexifySpin_realifySpin s₀]
    exact hasFDerivAt_pi.mpr fun n ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L ↦ ℂ) n).hasFDerivAt.comp
        s₀ hD).const_mul c
  refine ((realifySpinCLM L).hasFDerivAt.comp (realifySpin s₀)
    (hflow.comp (realifySpin s₀) (complexifySpinCLM L).hasFDerivAt)).congr_fderiv ?_
  ext v μ; simp [realifySpinCLM, complexifySpinCLM, Dflow, hD_eq, fluctuationMatrix_mulVec, c]

/-- Equivalent `fderiv` identification at any physical configuration `‖s₀ n‖ < 1`. -/
theorem fderiv_raisingFlowVec_real (p : ChiralHelimagnetParams) (L : ℕ)
    {s₀ : Fin L → ℂ} (hs₀ : ∀ n, ‖s₀ n‖ < 1) :
    fderiv ℝ (fun u : Fin L × Fin 2 → ℝ ↦ realifySpin (raisingFlowVec p L (complexifySpin u)))
        (realifySpin s₀) = (fluctuationMatrix p L s₀).mulVecLin.toContinuousLinearMap :=
  (hasFDerivAt_raisingFlowVec_real p L hs₀).fderiv

/-- **Background-spin evenness**: `fluctuationMatrix p L (-s₀) = fluctuationMatrix p L s₀`.
Every `s₀`-dependent term in the linearized raising operator is quadratic in `s₀`. -/
theorem fluctuationMatrix_neg (p : ChiralHelimagnetParams) (L : ℕ) (s₀ : Fin L → ℂ) :
    fluctuationMatrix p L (-s₀) = fluctuationMatrix p L s₀ := by
  ext ⟨n, k⟩ ν; simp only [fluctuationMatrix_def, Matrix.of_apply]; congr 1; ext m; congr 1
  simp only [raisingRHSLin_def, Pi.neg_apply, norm_neg, Complex.neg_re, Complex.neg_im]
  by_cases hL : 0 < m.1 <;> by_cases hR : m.1 + 1 < L <;>
    simp only [hL, hR, dite_true, dite_false] <;> push_cast <;> ring

private lemma continuous_dite_zero {α : Type*} [Zero α] [TopologicalSpace α] {P : Prop}
    [Decidable P] {f : (h : P) → ℝ → α} (hf : ∀ h, Continuous (f h)) :
    Continuous (fun t ↦ if h : P then f h t else 0) := by
  by_cases h : P <;> simp [h, hf, continuous_const]

/-- Continuity of `t ↦ fluctuationMatrix p L (s₀ t)` along any continuous background trajectory
strictly inside the transverse unit disk (`‖s₀ t n‖ < 1`). -/
theorem continuous_fluctuationMatrix (p : ChiralHelimagnetParams) (L : ℕ)
    {s₀ : ℝ → Fin L → ℂ} (hcont : Continuous s₀) (hnorm : ∀ t n, ‖s₀ t n‖ < 1) :
    Continuous (fun t ↦ fluctuationMatrix p L (s₀ t)) := by
  refine continuous_matrix fun ⟨n, k⟩ ν ↦ ?_
  let ε : Fin L → ℂ := complexifySpin (Pi.single ν 1)
  have hs (m : Fin L) : Continuous (fun t ↦ s₀ t m) := (continuous_apply m).comp hcont
  have hzC (m : Fin L) : Continuous (fun t ↦ (√(1 - ‖s₀ t m‖ ^ 2) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub ((hs m).norm.pow 2)).sqrt
  have hdzC (m : Fin L) : Continuous (fun t ↦
      ((-(((s₀ t m).re * (ε m).re + (s₀ t m).im * (ε m).im) / √(1 - ‖s₀ t m‖ ^ 2)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp <| Continuous.neg <| Continuous.div
      (((Complex.continuous_re.comp (hs m)).mul continuous_const).add
        ((Complex.continuous_im.comp (hs m)).mul continuous_const))
      (continuous_const.sub ((hs m).norm.pow 2)).sqrt
      fun t ↦ (Real.sqrt_pos.mpr (by have h := hnorm t m; nlinarith [norm_nonneg (s₀ t m)])).ne'
  let nL (h : 0 < n.1) : Fin L := ⟨n.1 - 1, (Nat.sub_lt h Nat.one_pos).trans n.2⟩
  have hzL := continuous_dite_zero (P := 0 < n.1) fun h ↦ hzC (nL h)
  have hzR := continuous_dite_zero (P := n.1 + 1 < L) fun h ↦ hzC ⟨n.1 + 1, h⟩
  have hdzL := continuous_dite_zero (P := 0 < n.1) fun h ↦ hdzC (nL h)
  have hdzR := continuous_dite_zero (P := n.1 + 1 < L) fun h ↦ hdzC ⟨n.1 + 1, h⟩
  have hsL := continuous_dite_zero (P := 0 < n.1) fun h ↦ hs (nL h)
  have hsR := continuous_dite_zero (P := n.1 + 1 < L) fun h ↦ hs ⟨n.1 + 1, h⟩
  have hflow_cont : Continuous (fun t ↦ (-Complex.I / (p.t0 : ℂ)) * raisingRHSLin p L (s₀ t) ε n) :=
    continuous_const.mul <| by
      simp only [raisingRHSLin_def]
      exact (((((continuous_const.mul (hzR.add hzL)).add ((hs n).mul (hdzR.add hdzL))).sub
        (((hzC n).mul continuous_const).add ((hdzC n).mul (hsL.add hsR)))).sub
        (continuous_const.mul ((continuous_const.mul (hzC n)).add
          ((hs n).mul (hdzC n))))).add
        (continuous_const.mul (((hzC n).mul continuous_const).add
          ((hdzC n).mul (hsL.sub hsR))))).add continuous_const
  fin_cases k <;> [exact Complex.continuous_re.comp hflow_cont;
    exact Complex.continuous_im.comp hflow_cont]

/-- Any `T`-antiperiodic background spin trajectory induces a `T`-periodic `fluctuationMatrix`. -/
theorem periodic_fluctuationMatrix_of_antiperiodic (p : ChiralHelimagnetParams) (L : ℕ)
    {s₀ : ℝ → Fin L → ℂ} {T : ℝ} (hanti : Function.Antiperiodic s₀ T) :
    Function.Periodic (fun t ↦ fluctuationMatrix p L (s₀ t)) T := fun t ↦ by
  dsimp only; rw [hanti t, fluctuationMatrix_neg]

/-- The rotating breather ansatz `sₙ⁺(t) = ampₙ exp(i(k n a - ω t))` with `ω ≠ 0` is
antiperiodic at half-period `T = π / ω` (`DarkBreathers.tex:400`). -/
theorem antiperiodic_breatherAnsatz (p : ChiralHelimagnetParams) {L : ℕ} (amp : Fin L → ℝ)
    (k : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    Function.Antiperiodic
      (fun t n ↦ (amp n : ℂ) * Complex.exp (Complex.I * ((k * (n : ℝ) * p.a - ω * t : ℝ) : ℂ)))
      (Real.pi / ω) := by
  intro t; ext n
  have hreal : k * (n : ℝ) * p.a - ω * (t + Real.pi / ω) =
      (k * (n : ℝ) * p.a - ω * t) + (-Real.pi) := by linarith [mul_div_cancel₀ Real.pi hω]
  dsimp only [Pi.neg_apply]; rw [hreal]; push_cast
  rw [mul_add, Complex.exp_add,
    show Complex.I * -(Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]; ring

/-- **Half-period Floquet periodicity for discrete breathers** (`DarkBreathers.tex:400`):
for `s₀ t n = amp n * exp(i(k n a - ω t))` (`ω ≠ 0`), `fluctuationMatrix` is `(π / ω)`-periodic. -/
theorem periodic_fluctuationMatrix_breather (p : ChiralHelimagnetParams) {L : ℕ}
    (amp : Fin L → ℝ) (k : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    Function.Periodic
      (fun t ↦ fluctuationMatrix p L
        (fun n ↦ (amp n : ℂ) *
          Complex.exp (Complex.I * ((k * (n : ℝ) * p.a - ω * t : ℝ) : ℂ))))
      (Real.pi / ω) :=
  periodic_fluctuationMatrix_of_antiperiodic p L (antiperiodic_breatherAnsatz p amp k hω)

/-! ### Monodromy Matrix and Complex Floquet Theorem -/

/-- The `2L × 2L` real **monodromy matrix** `M̂` mapping perturbation vectors at `t = 0` to
`t = T` (`\label{Monodromy}`, Eq. (23)). -/
noncomputable def monodromyMatrix (p : ChiralHelimagnetParams) (L : ℕ)
    (s₀ : ℝ → Fin L → ℂ) (T : ℝ) : Matrix (Fin L × Fin 2) (Fin L × Fin 2) ℝ :=
  TauCeti.monodromyOp (fun t ↦ fluctuationMatrix p L (s₀ t)) T 0

theorem monodromyMatrix_def (p : ChiralHelimagnetParams) (L : ℕ)
    (s₀ : ℝ → Fin L → ℂ) (T : ℝ) :
    monodromyMatrix p L s₀ T =
      TauCeti.monodromyOp (fun t ↦ fluctuationMatrix p L (s₀ t)) T 0 := by rfl

theorem monodromyMatrix_eq_dysonSeriesLeft (p : ChiralHelimagnetParams) (L : ℕ)
    (s₀ : ℝ → Fin L → ℂ) (T : ℝ) :
    monodromyMatrix p L s₀ T =
      TauCeti.dysonSeriesLeft (fun t ↦ fluctuationMatrix p L (s₀ t)) T := by
  rw [monodromyMatrix_def, TauCeti.monodromyOp_zero_right]

/-- Applying `monodromyMatrix` to `Pi.single ν 1` extracts the `ν`-th column
(`DarkBreathers.tex:409`). -/
theorem monodromyMatrix_mulVec_single (p : ChiralHelimagnetParams) (L : ℕ)
    (s₀ : ℝ → Fin L → ℂ) (T : ℝ) (ν : Fin L × Fin 2) :
    monodromyMatrix p L s₀ T *ᵥ Pi.single ν 1 = fun μ ↦ monodromyMatrix p L s₀ T μ ν := by
  ext μ; simp [Matrix.mulVec_single]

/-- Integrating the `ν`-th initial basis vector `Λ^ν(0) = Pi.single ν 1` solves the linearized
system `x'(t) = fluctuationMatrix p L (s₀ t) *ᵥ x(t)` (`DarkBreathers.tex:409`). -/
theorem hasDerivAt_fundamentalColumn (p : ChiralHelimagnetParams) (L : ℕ)
    {s₀ : ℝ → Fin L → ℂ} (hcont : Continuous s₀) (hnorm : ∀ t n, ‖s₀ t n‖ < 1)
    (ν : Fin L × Fin 2) (t : ℝ) :
    HasDerivAt
      (fun s ↦ TauCeti.dysonSeriesLeft (fun τ ↦ fluctuationMatrix p L (s₀ τ)) s *ᵥ Pi.single ν 1)
      (fluctuationMatrix p L (s₀ t) *ᵥ
        (TauCeti.dysonSeriesLeft (fun τ ↦ fluctuationMatrix p L (s₀ τ)) t *ᵥ Pi.single ν 1))
      t :=
  TauCeti.hasDerivAt_dysonSeriesLeft_mulVec (continuous_fluctuationMatrix p L hcont hnorm)
    (Pi.single ν 1) t

/-- Initial condition `Λ^ν(0) = Pi.single ν 1` and terminal evaluation at `t = T` giving the
`ν`-th column of `monodromyMatrix` (`DarkBreathers.tex:409`). -/
theorem fundamentalColumn_zero_and_period (p : ChiralHelimagnetParams) (L : ℕ)
    (s₀ : ℝ → Fin L → ℂ) (T : ℝ) (ν : Fin L × Fin 2) :
    TauCeti.dysonSeriesLeft (fun τ ↦ fluctuationMatrix p L (s₀ τ)) 0 *ᵥ Pi.single ν 1 =
        Pi.single ν 1 ∧
      TauCeti.dysonSeriesLeft (fun τ ↦ fluctuationMatrix p L (s₀ τ)) T *ᵥ Pi.single ν 1 =
        fun μ ↦ monodromyMatrix p L s₀ T μ ν :=
  ⟨by rw [TauCeti.dysonSeriesLeft_zero, Matrix.one_mulVec],
    by rw [← monodromyMatrix_eq_dysonSeriesLeft, monodromyMatrix_mulVec_single]⟩

/-- Lifting a continuous real matrix path `A : ℝ → Matrix n n ℝ` to `ℂ` commutes with the
time-ordered propagator `dysonSeriesLeft`. -/
theorem dysonSeriesLeft_map_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (t : ℝ) :
    TauCeti.dysonSeriesLeft (fun s ↦ (A s).map Complex.ofReal) t =
      (TauCeti.dysonSeriesLeft A t).map Complex.ofReal := by
  have hAC : Continuous (fun s ↦ (A s).map Complex.ofReal) := continuous_matrix fun i j ↦
    Complex.continuous_ofReal.comp ((continuous_apply_apply i j).comp hA)
  ext i j
  let x : ℝ → n → ℂ := fun s k ↦ ((TauCeti.dysonSeriesLeft A s *ᵥ Pi.single j 1) k : ℂ)
  have hx : ∀ s, HasDerivAt x ((A s).map Complex.ofReal *ᵥ x s) s := fun s ↦
    hasDerivAt_pi.mpr fun k ↦ (((hasDerivAt_pi.mp
      (TauCeti.hasDerivAt_dysonSeriesLeft_mulVec hA (Pi.single j 1) s)) k).ofReal_comp).congr_deriv
      (by simp [Matrix.mulVec, dotProduct, x])
  have heq := congrFun (TauCeti.eq_dysonSeriesLeft_mulVec_complex hAC hx t) i
  have hx0 : x 0 = Pi.single j (1 : ℂ) := by
    ext k; by_cases hk : k = j <;> simp [x, hk]
  rw [hx0] at heq; simpa [x, Matrix.mulVec_single] using heq.symm

private lemma continuous_fluctuationMatrix_complex (p : ChiralHelimagnetParams) (L : ℕ)
    {s₀ : ℝ → Fin L → ℂ} (hcont : Continuous s₀) (hnorm : ∀ t n, ‖s₀ t n‖ < 1) :
    Continuous (fun t ↦ (fluctuationMatrix p L (s₀ t)).map Complex.ofReal) :=
  continuous_matrix fun μ ν ↦ Complex.continuous_ofReal.comp
    ((continuous_apply_apply μ ν).comp (continuous_fluctuationMatrix p L hcont hnorm))

/-- **Complex Floquet representation** for the linearized discrete breather system: for any
continuous `s₀` inside `‖s₀ t n‖ < 1` whose `fluctuationMatrix` is `T`-periodic (`T ≠ 0`),
the complexified propagator admits a periodic invertible factor `P` and constant generator `Q`. -/
theorem fluctuation_floquet_representation (p : ChiralHelimagnetParams) (L : ℕ)
    {s₀ : ℝ → Fin L → ℂ} (hcont : Continuous s₀) (hnorm : ∀ t n, ‖s₀ t n‖ < 1)
    {T : ℝ} (hT : T ≠ 0) (hper : Function.Periodic (fun t ↦ fluctuationMatrix p L (s₀ t)) T) :
    ∃ (P : ℝ → Matrix (Fin L × Fin 2) (Fin L × Fin 2) ℂ)
      (Q : Matrix (Fin L × Fin 2) (Fin L × Fin 2) ℂ),
      TauCeti.IsFloquetRepresentation
        (fun t ↦ (fluctuationMatrix p L (s₀ t)).map Complex.ofReal) T P Q ∧
        P 0 = 1 ∧
        (∀ t, HasDerivAt P
          ((fluctuationMatrix p L (s₀ t)).map Complex.ofReal * P t - P t * Q) t) ∧
        (monodromyMatrix p L s₀ T).map Complex.ofReal = NormedSpace.exp (T • Q) := by
  obtain ⟨P, Q, hrep, hP0, hderiv⟩ := TauCeti.exists_isFloquetRepresentation_of_continuous_periodic
    (continuous_fluctuationMatrix_complex p L hcont hnorm) hT
    (fun t ↦ congrArg (Matrix.map · Complex.ofReal) (hper t))
  exact ⟨P, Q, hrep, hP0, hderiv, by
    rw [monodromyMatrix_eq_dysonSeriesLeft,
      ← dysonSeriesLeft_map_ofReal (continuous_fluctuationMatrix p L hcont hnorm) T,
      hrep.dysonSeriesLeft_period]; rfl⟩

/-- **Complex Floquet multiplier characterization**: `λ : ℂ` admits a nontrivial linearized
solution satisfying `w(t + T) = λ • w(t)` if and only if `λ` is an eigenvalue of the
monodromy matrix `(monodromyMatrix p L s₀ T).map Complex.ofReal` (`DarkBreathers.tex:409`). -/
theorem fluctuation_multiplier_iff_complex (p : ChiralHelimagnetParams) (L : ℕ)
    {s₀ : ℝ → Fin L → ℂ} (hcont : Continuous s₀) (hnorm : ∀ t n, ‖s₀ t n‖ < 1)
    {T : ℝ} (hper : Function.Periodic (fun t ↦ fluctuationMatrix p L (s₀ t)) T)
    (lam : ℂ) :
    (∃ w : ℝ → Fin L × Fin 2 → ℂ, w ≠ 0 ∧
        (∀ t, HasDerivAt w ((fluctuationMatrix p L (s₀ t)).map Complex.ofReal *ᵥ w t) t) ∧
        ∀ t, w (t + T) = lam • w t) ↔
      ∃ v : Fin L × Fin 2 → ℂ, v ≠ 0 ∧
        (monodromyMatrix p L s₀ T).map Complex.ofReal *ᵥ v = lam • v := by
  simpa [monodromyMatrix_eq_dysonSeriesLeft,
    ← dysonSeriesLeft_map_ofReal (continuous_fluctuationMatrix p L hcont hnorm) T] using
    TauCeti.exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff_complex
      (continuous_fluctuationMatrix_complex p L hcont hnorm)
      (fun t ↦ congrArg (Matrix.map · Complex.ofReal) (hper t)) lam

/-! ### Exact Forced-Ferromagnetic Linear Stability (`s₀ = 0`) -/

private lemma sum_left_neighbor_eq_right {α : Type*} [AddCommMonoid α] (L : ℕ)
    (f : Fin L → Fin L → α) :
    (∑ n : Fin L, if h : 0 < n.1 then f ⟨n.1 - 1, (Nat.sub_lt h Nat.one_pos).trans n.2⟩ n
      else 0) =
      ∑ n : Fin L, if h : n.1 + 1 < L then f n ⟨n.1 + 1, h⟩ else 0 := by
  cases L with
  | zero => rfl
  | succ m =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : ¬ (0 < (0 : Fin (m + 1)).1) := lt_irrefl 0
    have hlast : ¬ ((Fin.last m).1 + 1 < m + 1) := by simp
    simp only [h0, hlast, dite_false, zero_add, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : 0 < (k.succ : Fin (m + 1)).1 := Nat.succ_pos _
    have hk2 : (k.castSucc : Fin (m + 1)).1 + 1 < m + 1 := Nat.succ_lt_succ k.2
    simp only [hk1, hk2, dite_true]; rfl

private lemma dotProduct_realifySpin_left {L : ℕ} (u : Fin L × Fin 2 → ℝ) (y : Fin L → ℂ) :
    dotProduct u (realifySpin y) = (∑ n : Fin L, star (complexifySpin u n) * y n).re := by
  rw [Complex.re_sum]
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
    realifySpin_apply_zero, realifySpin_apply_one, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, complexifySpin_re, complexifySpin_im, neg_mul,
    sub_neg_eq_add]

private lemma re_skew_pair (r : ℝ) (α a b : ℂ) :
    ((r : ℂ) * Complex.I * α * star a * b + (r : ℂ) * Complex.I * star α * star b * a).re =
      0 := by simp [Complex.mul_re, Complex.mul_im]; ring

private lemma sum_ite_skew {L : ℕ} (r : ℝ) (α : ℂ) (f g : (n : Fin L) → n.1 + 1 < L → ℂ) :
    ((∑ n : Fin L, if h : n.1 + 1 < L then
        (r : ℂ) * Complex.I * α * star (f n h) * g n h else 0) +
      ∑ n : Fin L, if h : n.1 + 1 < L then
        (r : ℂ) * Complex.I * star α * star (g n h) * f n h else 0).re = 0 := by
  rw [Complex.add_re, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  by_cases h : n.1 + 1 < L
  · simp only [h, dite_true]; exact re_skew_pair r α (f n h) (g n h)
  · simp [h]

private lemma dotProduct_fluctuationMatrix_zero_skew (p : ChiralHelimagnetParams) (L : ℕ)
    (u v : Fin L × Fin 2 → ℝ) :
    dotProduct u (fluctuationMatrix p L 0 *ᵥ v) +
      dotProduct v (fluctuationMatrix p L 0 *ᵥ u) = 0 := by
  let x := complexifySpin u; let y := complexifySpin v
  let c : ℂ := ((-p.t0⁻¹ : ℝ) : ℂ) * Complex.I
  have hc : (-Complex.I / (p.t0 : ℂ)) = c := by simp only [c]; push_cast; ring
  let d (n : Fin L) : ℝ :=
    (if n.1 + 1 < L then 1 else 0) + (if 0 < n.1 then 1 else 0) - 2 * p.B + p.beta
  let α : ℂ := -1 + Complex.I * (p.q0 : ℂ)
  have hα : star α = -1 - Complex.I * (p.q0 : ℂ) := by simp [α, sub_eq_add_neg]
  have hC (a b : Fin L → ℂ) (n : Fin L) :
      star (a n) * ((-Complex.I / (p.t0 : ℂ)) * raisingRHSLin p L 0 b n) =
        c * (d n : ℂ) * star (a n) * b n +
          (if h : 0 < n.1 then
            c * α * star (a n) * b ⟨n.1 - 1, (Nat.sub_lt h Nat.one_pos).trans n.2⟩ else 0) +
          (if h : n.1 + 1 < L then c * star α * star (a n) * b ⟨n.1 + 1, h⟩ else 0) := by
    simp only [raisingRHSLin_def, Pi.zero_apply, norm_zero, sq, mul_zero, sub_zero, Real.sqrt_one,
      Complex.zero_re, Complex.zero_im, zero_mul, add_zero, neg_zero, zero_div,
      Complex.ofReal_zero, Complex.ofReal_one, hc, d, α, hα]
    by_cases h1 : 0 < n.1 <;> by_cases h2 : n.1 + 1 < L <;>
      simp only [h1, h2, dite_true, dite_false] <;> push_cast <;> ring
  have hsum (a b : Fin L → ℂ) :
      (∑ n : Fin L, star (a n) * ((-Complex.I / (p.t0 : ℂ)) * raisingRHSLin p L 0 b n)) =
        (∑ n : Fin L, c * (d n : ℂ) * star (a n) * b n) +
          (∑ n : Fin L, if h : 0 < n.1 then
            c * α * star (a n) * b ⟨n.1 - 1, (Nat.sub_lt h Nat.one_pos).trans n.2⟩ else 0) +
          (∑ n : Fin L, if h : n.1 + 1 < L then
            c * star α * star (a n) * b ⟨n.1 + 1, h⟩ else 0) := by
    simp_rw [hC a b, Finset.sum_add_distrib]
  rw [fluctuationMatrix_mulVec, fluctuationMatrix_mulVec, dotProduct_realifySpin_left,
    dotProduct_realifySpin_left, hsum x y, hsum y x,
    sum_left_neighbor_eq_right L fun m n ↦ c * α * star (x n) * y m,
    sum_left_neighbor_eq_right L fun m n ↦ c * α * star (y n) * x m, ← Complex.add_re]
  have hdiag : ((∑ n : Fin L, c * (d n : ℂ) * star (x n) * y n) +
      ∑ n : Fin L, c * (d n : ℂ) * star (y n) * x n).re = 0 := by
    rw [Complex.add_re, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    simpa [c] using re_skew_pair (-p.t0⁻¹) (d n : ℂ) (x n) (y n)
  have hb1 := sum_ite_skew (-p.t0⁻¹) α (fun n h ↦ x ⟨n.1 + 1, h⟩) (fun n _ ↦ y n)
  have hb2 := sum_ite_skew (-p.t0⁻¹) α (fun n h ↦ y ⟨n.1 + 1, h⟩) (fun n _ ↦ x n)
  simp only [c, Complex.add_re] at hdiag hb1 hb2 ⊢; linarith

/-- **Skew-symmetry of the forced-ferromagnetic Jacobian**: around `s₀ = 0`, the real
`2L × 2L` fluctuation matrix satisfies `Mᵀ = -M` for every chain length `L` and parameter choice
`p` (including open boundaries). -/
theorem fluctuationMatrix_zero_transpose (p : ChiralHelimagnetParams) (L : ℕ) :
    (fluctuationMatrix p L 0)ᵀ = -(fluctuationMatrix p L 0) := by
  ext μ ν
  have h := dotProduct_fluctuationMatrix_zero_skew p L (Pi.single ν 1) (Pi.single μ 1)
  simpa [Matrix.transpose_apply, Matrix.mulVec_single] using eq_neg_of_add_eq_zero_left h

/-- Conservation of the Euclidean perturbation norm squared along any real solution of the
forced-ferromagnetic linearized flow `x' t = fluctuationMatrix p L 0 *ᵥ x t`. -/
theorem fluctuation_zero_norm_sq_const (p : ChiralHelimagnetParams) (L : ℕ)
    {x : ℝ → Fin L × Fin 2 → ℝ}
    (hx : ∀ t, HasDerivAt x (fluctuationMatrix p L 0 *ᵥ x t) t) (t : ℝ) :
    ∑ μ : Fin L × Fin 2, x t μ ^ 2 = ∑ μ : Fin L × Fin 2, x 0 μ ^ 2 := by
  let M := fluctuationMatrix p L 0
  have hderiv : ∀ s, HasDerivAt (fun u ↦ ∑ μ : Fin L × Fin 2, x u μ ^ 2) 0 s := fun s ↦ by
    have hdot : dotProduct (x s) (M *ᵥ x s) = 0 := by
      have hsym : dotProduct (x s) (M *ᵥ x s) = -dotProduct (x s) (M *ᵥ x s) := by
        conv_lhs =>
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, fluctuationMatrix_zero_transpose,
            Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
      linarith
    have hsum : HasDerivAt (fun u ↦ ∑ μ : Fin L × Fin 2, x u μ ^ 2)
        (2 * dotProduct (x s) (M *ᵥ x s)) s := by
      rw [show (2 : ℝ) * dotProduct (x s) (M *ᵥ x s) =
          ∑ μ : Fin L × Fin 2, 2 * x s μ * (M *ᵥ x s) μ by
        dsimp [dotProduct]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ ↦ by ring]
      exact HasDerivAt.fun_sum fun μ _ ↦
        ((hasDerivAt_pi.mp (hx s) μ).pow 2).congr_deriv (by dsimp only [M]; norm_num)
    exact hsum.congr_deriv (by rw [hdot, mul_zero])
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Conservation of the complex Euclidean perturbation norm squared along any solution of the
complexified forced-ferromagnetic linearized flow. -/
theorem fluctuation_zero_complex_norm_sq_const (p : ChiralHelimagnetParams) (L : ℕ)
    {w : ℝ → Fin L × Fin 2 → ℂ}
    (hw : ∀ t, HasDerivAt w ((fluctuationMatrix p L 0).map Complex.ofReal *ᵥ w t) t) (t : ℝ) :
    ∑ μ : Fin L × Fin 2, ‖w t μ‖ ^ 2 = ∑ μ : Fin L × Fin 2, ‖w 0 μ‖ ^ 2 := by
  let x : ℝ → Fin L × Fin 2 → ℝ := fun s μ ↦ (w s μ).re
  let y : ℝ → Fin L × Fin 2 → ℝ := fun s μ ↦ (w s μ).im
  have hx : ∀ s, HasDerivAt x (fluctuationMatrix p L 0 *ᵥ x s) s := fun s ↦
    hasDerivAt_pi.mpr fun μ ↦ ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_pi.mp (hw s)) μ))).congr_deriv (by simp [Matrix.mulVec, dotProduct, x])
  have hy : ∀ s, HasDerivAt y (fluctuationMatrix p L 0 *ᵥ y s) s := fun s ↦
    hasDerivAt_pi.mpr fun μ ↦ ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_pi.mp (hw s)) μ))).congr_deriv (by simp [Matrix.mulVec, dotProduct, y])
  have hnorm_sq (s : ℝ) : ∑ μ : Fin L × Fin 2, ‖w s μ‖ ^ 2 =
      ∑ μ : Fin L × Fin 2, x s μ ^ 2 + ∑ μ : Fin L × Fin 2, y s μ ^ 2 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [hnorm_sq t, hnorm_sq 0,
    fluctuation_zero_norm_sq_const p L hx t, fluctuation_zero_norm_sq_const p L hy t]

/-- **Forced-ferromagnetic unit-circle Floquet stability**: every complex eigenvalue `λ : ℂ` of
the monodromy matrix `(monodromyMatrix p L 0 T).map Complex.ofReal` lies on the complex unit
circle `‖λ‖ = 1`. -/
theorem fluctuation_zero_multiplier_norm_eq_one (p : ChiralHelimagnetParams) (L : ℕ) (T : ℝ)
    {lam : ℂ} {v : Fin L × Fin 2 → ℂ} (hv : v ≠ 0)
    (heig : (monodromyMatrix p L 0 T).map Complex.ofReal *ᵥ v = lam • v) :
    ‖lam‖ = 1 := by
  let w : ℝ → Fin L × Fin 2 → ℂ := fun t ↦
    TauCeti.dysonSeriesLeft (fun _ ↦ (fluctuationMatrix p L 0).map Complex.ofReal) t *ᵥ v
  have hcons := fluctuation_zero_complex_norm_sq_const p L
    (TauCeti.hasDerivAt_dysonSeriesLeft_mulVec_complex continuous_const v) T
  have hwT : w T = lam • v := by
    rw [monodromyMatrix_eq_dysonSeriesLeft] at heig
    change (TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ fluctuationMatrix p L 0) T).map
        Complex.ofReal *ᵥ v = lam • v at heig
    rwa [← dysonSeriesLeft_map_ofReal continuous_const T] at heig
  change ∑ μ : Fin L × Fin 2, ‖w T μ‖ ^ 2 = ∑ μ : Fin L × Fin 2, ‖w 0 μ‖ ^ 2 at hcons
  rw [show w 0 = v by simp [w], hwT, show (∑ μ : Fin L × Fin 2, ‖(lam • v) μ‖ ^ 2) =
      ‖lam‖ ^ 2 * ∑ μ : Fin L × Fin 2, ‖v μ‖ ^ 2 by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ ↦ by simp [mul_pow]] at hcons
  obtain ⟨μ₀, hμ₀⟩ := Function.ne_iff.mp hv
  have hv_pos : 0 < ∑ μ : Fin L × Fin 2, ‖v μ‖ ^ 2 := Finset.sum_pos' (fun μ _ ↦ sq_nonneg _)
    ⟨μ₀, Finset.mem_univ μ₀, sq_pos_iff.mpr (norm_ne_zero_iff.mpr hμ₀)⟩
  have hsq : ‖lam‖ ^ 2 = 1 := mul_right_cancel₀ hv_pos.ne' (by simpa using hcons)
  nlinarith [norm_nonneg lam]

/-- Equivalent dynamical form: any nonzero solution `w` of the complexified forced-ferromagnetic
linearized system satisfying `w(t + T) = λ • w(t)` has multiplier `‖λ‖ = 1`. -/
theorem fluctuation_zero_floquet_norm_eq_one (p : ChiralHelimagnetParams) (L : ℕ) (T : ℝ)
    {lam : ℂ} (w : ℝ → Fin L × Fin 2 → ℂ) (hw_ne : w ≠ 0)
    (hw : ∀ t, HasDerivAt w ((fluctuationMatrix p L 0).map Complex.ofReal *ᵥ w t) t)
    (htwist : ∀ t, w (t + T) = lam • w t) :
    ‖lam‖ = 1 := by
  obtain ⟨v, hv_ne, heig⟩ := (fluctuation_multiplier_iff_complex p L continuous_const
    (fun _ _ ↦ by simp) (fun _ ↦ rfl) lam).mp ⟨w, hw_ne, hw, htwist⟩
  exact fluctuation_zero_multiplier_norm_eq_one p L T hv_ne heig

/-! ### Non-Vacuity Witnesses (`CrNb3S6`, `L = 3`) -/

/-- Non-vacuity witness for a nontrivial `L = 3` open-chain rotating breather around
`crNb3S6Params` with `‖s₀ t n‖ < 1`, `(π)`-periodic `fluctuationMatrix`, and complex Floquet
representation `(P, Q)`. -/
theorem fluctuation_breather_witness_L3 :
    let amp : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
    let s₀ : ℝ → Fin 3 → ℂ := fun t n ↦
      (amp n : ℂ) * Complex.exp (Complex.I * ((-((n : ℝ)) * crNb3S6Params.a - t : ℝ) : ℂ))
    s₀ ≠ 0 ∧ (∀ t n, ‖s₀ t n‖ < 1) ∧ Function.Antiperiodic s₀ Real.pi ∧
      Function.Periodic (fun t ↦ fluctuationMatrix crNb3S6Params 3 (s₀ t)) Real.pi ∧
      ∃ (P : ℝ → Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ)
        (Q : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ),
        TauCeti.IsFloquetRepresentation
          (fun t ↦ (fluctuationMatrix crNb3S6Params 3 (s₀ t)).map Complex.ofReal) Real.pi P Q := by
  intro amp s₀
  have hne : s₀ ≠ 0 := fun h0 ↦ by
    have h1 : ‖s₀ 0 0‖ = (1 / 4 : ℝ) := by simp [s₀, amp, mul_comm Complex.I]
    simp [h0] at h1
  have hnorm : ∀ t n, ‖s₀ t n‖ < 1 := fun t n ↦ by
    have h1 : ‖s₀ t n‖ = |amp n| := by
      simp only [s₀, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [h1]; fin_cases n <;> norm_num [amp]
  have hcont : Continuous s₀ := by fun_prop
  have hanti : Function.Antiperiodic s₀ Real.pi := by
    simpa [s₀, div_one] using antiperiodic_breatherAnsatz crNb3S6Params amp (-1) one_ne_zero
  have hper := periodic_fluctuationMatrix_of_antiperiodic crNb3S6Params 3 hanti
  obtain ⟨P, Q, hrep, _⟩ :=
    fluctuation_floquet_representation crNb3S6Params 3 hcont hnorm Real.pi_pos.ne' hper
  exact ⟨hne, hnorm, hanti, hper, P, Q, hrep⟩

/-- Non-vacuity witness for the `L = 3`, `CrNb3S6` forced-ferromagnetic (`s₀ = 0`) chain:
`fluctuationMatrix` is nonzero and skew-symmetric, and `(monodromyMatrix ...).map Complex.ofReal`
admits a genuine unit-circle eigenvalue `‖λ‖ = 1`. -/
theorem fluctuation_zero_stability_witness_L3 :
    fluctuationMatrix crNb3S6Params 3 0 ≠ 0 ∧
      (fluctuationMatrix crNb3S6Params 3 0)ᵀ = -(fluctuationMatrix crNb3S6Params 3 0) ∧
      ∃ (lam : ℂ) (v : Fin 3 × Fin 2 → ℂ), v ≠ 0 ∧
        (monodromyMatrix crNb3S6Params 3 0 Real.pi).map Complex.ofReal *ᵥ v = lam • v ∧
        ‖lam‖ = 1 := by
  have hne : fluctuationMatrix crNb3S6Params 3 0 ≠ 0 := fun h0 ↦ by
    have hent := congrFun (congrFun h0 (0, 0)) (1, 1)
    simp [fluctuationMatrix_def, raisingRHSLin_def, complexifySpin_def, Pi.single_apply,
      crNb3S6Params.t0_pos.ne'] at hent
  let M : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ :=
    (monodromyMatrix crNb3S6Params 3 0 Real.pi).map Complex.ofReal
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
  have heig : M *ᵥ v = lam • v := by simpa [Matrix.toLin'_apply] using hv.apply_eq_smul
  exact ⟨hne, fluctuationMatrix_zero_transpose crNb3S6Params 3, lam, v, hv.2, heig,
    fluctuation_zero_multiplier_norm_eq_one crNb3S6Params 3 Real.pi hv.2 heig⟩

end Papers.arxiv_2112_04341
