module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héléna Schourick, Damien Tromeur-Dervout, and Laurent Chedot, "Aitken-Schwarz heterogeneous
Domain Decomposition for EMT-TS Simulation", arXiv:2102.02507 (v1),
https://arxiv.org/abs/2102.02507. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# RLC Circuit Parameters, 14-Variable System, and Subdomain Partitions (`arXiv:2102.02507`, §3)

Foundational definitions, system matrices, Figure 2 subdomain partitions, closed-form spectral
expressions, and subset summation helpers for the 7-node linear RLC circuit DAE in Section 3 of
Schourick, Tromeur-Dervout, and Chedot (*Aitken-Schwarz heterogeneous Domain Decomposition for
EMT-TS Simulation*, `arXiv:2102.02507v1`). Formalized under standard Lean axioms.

## Main declarations

- **Circuit parameters & unknowns**: `RlcCircuit.Params`, `RlcCircuit.Params.map`,
  `RlcCircuit.paperParams`, `RlcCircuit.paperParamsReal`, `RlcCircuit.paperOmega0`,
  `RlcCircuit.Var`, `RlcCircuit.varEquivFin`.
- **14-variable system matrices & Figure 1 KCL equivalence**: `RlcCircuit.massMatrix`,
  `RlcCircuit.conductanceMatrix`, `RlcCircuit.systemMatrix`, `RlcCircuit.fig1ConductanceMatrix`,
  `RlcCircuit.fig1SystemMatrix`, `RlcCircuit.systemMatrix_mulVec_eq_iff_fig1`.
- **Figure 2 subdomain partitions & interface completeness**: `RlcCircuit.omega1Own`,
  `RlcCircuit.omega2Own`, `RlcCircuit.omega1Ov`, `RlcCircuit.omega2Ov`, `RlcCircuit.ext1NoOv`,
  `RlcCircuit.ext2NoOv`, `RlcCircuit.ext1Ov`, `RlcCircuit.ext2Ov`, `RlcCircuit.ext1NoOv_complete`,
  `RlcCircuit.ext2NoOv_complete`, `RlcCircuit.ext1Ov_complete`, `RlcCircuit.ext2Ov_complete`.
- **Closed-form spectral expressions**: `RlcCircuit.rmsEigenvalue`, `RlcCircuit.solveOmega1`,
  `RlcCircuit.solveOmega2`, `RlcCircuit.rmsEigenvectorOmega2`,
  `RlcCircuit.rmsEigenvectorOmega2_ne_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2102_02507.RlcCircuit

open Matrix

/-! ### 1. RLC Circuit Parameters and 14-Variable Linear DAE System -/

/-- Physical parameters of the 7-node linear RLC circuit from Figure 1 of `arXiv:2102.02507v1`. -/
@[ext]
structure Params (K : Type*) where
  /-- Inductance `L₁`. -/
  L1 : K
  /-- Inductance `L₂`. -/
  L2 : K
  /-- Capacitance `C₁`. -/
  C1 : K
  /-- Capacitance `C₂`. -/
  C2 : K
  /-- Resistance `R₁`. -/
  R1 : K
  /-- Resistance `R₂`. -/
  R2 : K
  /-- Voltage-source internal impedance `Z_s`. -/
  Zs : K

/-- Map a scalar function across all physical circuit parameters. -/
def Params.map {K L : Type*} (f : K → L) (p : Params K) : Params L where
  L1 := f p.L1
  L2 := f p.L2
  C1 := f p.C1
  C2 := f p.C2
  R1 := f p.R1
  R2 := f p.R2
  Zs := f p.Zs

/-- Inductance `L₁` projection under `Params.map`. -/
@[simp]
theorem Params.map_L1 {K L : Type*} (f : K → L) (p : Params K) : (p.map f).L1 = f p.L1 := rfl

/-- Inductance `L₂` projection under `Params.map`. -/
@[simp]
theorem Params.map_L2 {K L : Type*} (f : K → L) (p : Params K) : (p.map f).L2 = f p.L2 := rfl

/-- Capacitance `C₁` projection under `Params.map`. -/
@[simp]
theorem Params.map_C1 {K L : Type*} (f : K → L) (p : Params K) : (p.map f).C1 = f p.C1 := rfl

/-- Capacitance `C₂` projection under `Params.map`. -/
@[simp]
theorem Params.map_C2 {K L : Type*} (f : K → L) (p : Params K) : (p.map f).C2 = f p.C2 := rfl

/-- Resistance `R₁` projection under `Params.map`. -/
@[simp]
theorem Params.map_R1 {K L : Type*} (f : K → L) (p : Params K) : (p.map f).R1 = f p.R1 := rfl

/-- Resistance `R₂` projection under `Params.map`. -/
@[simp]
theorem Params.map_R2 {K L : Type*} (f : K → L) (p : Params K) : (p.map f).R2 = f p.R2 := rfl

/-- Internal impedance `Z_s` projection under `Params.map`. -/
@[simp]
theorem Params.map_Zs {K L : Type*} (f : K → L) (p : Params K) : (p.map f).Zs = f p.Zs := rfl

/-- Benchmark circuit parameters from Figure 1 caption:
`L₁ = L₂ = 0.7`, `C₁ = C₂ = 10⁻⁶`, `R₁ = R₂ = 77`, `Z_s = 10⁻⁶`. -/
noncomputable def paperParams : Params ℂ where
  L1 := (7 : ℂ) / 10
  L2 := (7 : ℂ) / 10
  C1 := (1 : ℂ) / 1000000
  C2 := (1 : ℂ) / 1000000
  R1 := 77
  R2 := 77
  Zs := (1 : ℂ) / 1000000

/-- Real-valued benchmark circuit parameters from Figure 1 caption:
`L₁ = L₂ = 0.7`, `C₁ = C₂ = 10⁻⁶`, `R₁ = R₂ = 77`, `Z_s = 10⁻⁶`. -/
noncomputable def paperParamsReal : Params ℝ where
  L1 := 7 / 10
  L2 := 7 / 10
  C1 := 1 / 1000000
  C2 := 1 / 1000000
  R1 := 77
  R2 := 77
  Zs := 1 / 1000000

/-- Embedding `paperParamsReal` into `ℂ` via `Complex.ofReal` yields `paperParams`. -/
theorem paperParamsReal_map_eq : paperParamsReal.map Complex.ofReal = paperParams := by
  ext <;> simp [paperParamsReal, paperParams]

/-- Fundamental angular frequency `ω₀ = 2π · 50 = 100π` from Figure 1 caption. -/
noncomputable def paperOmega0 : ℝ := 2 * Real.pi * 50

/-- Definitional expansion of `RlcCircuit.paperOmega0`. -/
theorem paperOmega0_def : paperOmega0 = 2 * Real.pi * 50 := rfl

/-- The 14 unknowns of the Figure 1 RLC circuit DAE: 7 node voltages `v₁..v₇` and 7 branch
currents `i₁₂..i₇₁`. -/
inductive Var : Type
  | v1 | v2 | v3 | v4 | v5 | v6 | v7
  | i12 | i23 | i34 | i45 | i56 | i67 | i71
  deriving DecidableEq, Repr

/-- Equivalence between `RlcCircuit.Var` and `Fin 14`. -/
def varEquivFin : Var ≃ Fin 14 where
  toFun
    | .v1 => 0 | .v2 => 1 | .v3 => 2 | .v4 => 3 | .v5 => 4 | .v6 => 5 | .v7 => 6
    | .i12 => 7 | .i23 => 8 | .i34 => 9 | .i45 => 10 | .i56 => 11 | .i67 => 12 | .i71 => 13
  invFun
    | ⟨0, _⟩ => .v1 | ⟨1, _⟩ => .v2 | ⟨2, _⟩ => .v3 | ⟨3, _⟩ => .v4 | ⟨4, _⟩ => .v5
    | ⟨5, _⟩ => .v6 | ⟨6, _⟩ => .v7 | ⟨7, _⟩ => .i12 | ⟨8, _⟩ => .i23 | ⟨9, _⟩ => .i34
    | ⟨10, _⟩ => .i45 | ⟨11, _⟩ => .i56 | ⟨12, _⟩ => .i67 | ⟨13, _⟩ => .i71
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `RlcCircuit.Var` via `varEquivFin`. -/
instance : Fintype Var := Fintype.ofEquiv (Fin 14) varEquivFin.symm

section SystemMatrices

variable {K : Type*} [CommRing K]

/-- Differential mass matrix `E` of the Figure 1 RLC circuit DAE `E ż + G z = f(t)`, with each
equation paired to its diagonal unknown (`v₃` carries `-L₁ di₂₃/dt`, `v₅` carries
`C₁(dv₅/dt - dv₄/dt)`, `v₇` carries `-L₂ di₆₇/dt`, `i₇₁` carries `C₂(dv₁/dt - dv₇/dt)`). -/
def massMatrix (p : Params K) : Matrix Var Var K :=
  of fun r c ↦
    match r, c with
    | .v3, .i23 => -p.L1
    | .v5, .v5 => p.C1
    | .v5, .v4 => -p.C1
    | .v7, .i67 => -p.L2
    | .i71, .v1 => p.C2
    | .i71, .v7 => -p.C2
    | _, _ => 0

/-- Definitional expansion of `RlcCircuit.massMatrix`. -/
theorem massMatrix_def (p : Params K) :
    massMatrix p = of fun r c ↦
      match r, c with
      | .v3, .i23 => -p.L1
      | .v5, .v5 => p.C1
      | .v5, .v4 => -p.C1
      | .v7, .i67 => -p.L2
      | .i71, .v1 => p.C2
      | .i71, .v7 => -p.C2
      | _, _ => 0 := rfl

/-- Conductance / algebraic constraint matrix `G` of the Figure 1 RLC circuit using the 6
independent KCL equations at nodes 1–6 (`i₇₁ - i₁₂ = 0`, `i₁₂ - i₂₃ = 0`, ..., `i₅₆ - i₆₇ = 0`),
matching the Figure 2 subdomain partitioning and exact Table 1 eigenvalues. -/
def conductanceMatrix (p : Params K) : Matrix Var Var K :=
  of fun r c ↦
    match r, c with
    | .v1, .v1 => 1
    | .v2, .v2 => 1
    | .v2, .v1 => -1
    | .v2, .i12 => -p.Zs
    | .v3, .v3 => 1
    | .v3, .v2 => -1
    | .v4, .v4 => 1
    | .v4, .v3 => -1
    | .v4, .i34 => -p.R1
    | .v5, .i45 => -1
    | .v6, .v6 => 1
    | .v6, .v5 => -1
    | .v6, .i56 => -p.R2
    | .v7, .v7 => 1
    | .v7, .v6 => -1
    | .i71, .i71 => -1
    | .i12, .i71 => 1
    | .i12, .i12 => -1
    | .i23, .i12 => 1
    | .i23, .i23 => -1
    | .i34, .i23 => 1
    | .i34, .i34 => -1
    | .i45, .i34 => 1
    | .i45, .i45 => -1
    | .i56, .i45 => 1
    | .i56, .i56 => -1
    | .i67, .i56 => 1
    | .i67, .i67 => -1
    | _, _ => 0

/-- Definitional expansion of `RlcCircuit.conductanceMatrix`. -/
theorem conductanceMatrix_def (p : Params K) :
    conductanceMatrix p = of fun r c ↦
      match r, c with
      | .v1, .v1 => 1
      | .v2, .v2 => 1
      | .v2, .v1 => -1
      | .v2, .i12 => -p.Zs
      | .v3, .v3 => 1
      | .v3, .v2 => -1
      | .v4, .v4 => 1
      | .v4, .v3 => -1
      | .v4, .i34 => -p.R1
      | .v5, .i45 => -1
      | .v6, .v6 => 1
      | .v6, .v5 => -1
      | .v6, .i56 => -p.R2
      | .v7, .v7 => 1
      | .v7, .v6 => -1
      | .i71, .i71 => -1
      | .i12, .i71 => 1
      | .i12, .i12 => -1
      | .i23, .i12 => 1
      | .i23, .i23 => -1
      | .i34, .i23 => 1
      | .i34, .i34 => -1
      | .i45, .i34 => 1
      | .i45, .i45 => -1
      | .i56, .i45 => 1
      | .i56, .i56 => -1
      | .i67, .i56 => 1
      | .i67, .i67 => -1
      | _, _ => 0 := rfl

/-- Discretized linear operator `H(s) = s • E + G` for frequency/time-step parameter `s`
(`s = 1 / Δt` for Backward Euler EMT or TS `k = 0`, and `s = 1 / ΔT + i k ω₀` for complex
harmonic `k` TS modeling). -/
def systemMatrix (p : Params K) (s : K) : Matrix Var Var K :=
  s • massMatrix p + conductanceMatrix p

/-- Definitional expansion of `RlcCircuit.systemMatrix`. -/
theorem systemMatrix_def (p : Params K) (s : K) :
    systemMatrix p s = s • massMatrix p + conductanceMatrix p := rfl

/-- Entrywise expansion of `RlcCircuit.systemMatrix`. -/
@[simp, grind =]
theorem systemMatrix_apply (p : Params K) (s : K) (r c : Var) :
    systemMatrix p s r c = s * massMatrix p r c + conductanceMatrix p r c := rfl

/-- Alternative conductance matrix using the literal KCL list of Figure 1 (compiled eqs. (12)–(17),
the 9th–14th equations of Figure 1: nodes 2–7, with `i₆₇ - i₇₁ = 0` in place of `i₇₁ - i₁₂ = 0`). -/
def fig1ConductanceMatrix (p : Params K) : Matrix Var Var K :=
  of fun r c ↦
    match r, c with
    | .i12, .i71 => -1
    | .i12, .i12 => 0
    | .i12, .i67 => 1
    | r, c => conductanceMatrix p r c

/-- Literal Figure 1 system matrix `s • E + G_fig1`. -/
def fig1SystemMatrix (p : Params K) (s : K) : Matrix Var Var K :=
  s • massMatrix p + fig1ConductanceMatrix p

end SystemMatrices

private lemma massMatrix_map_ofReal (p : Params ℝ) :
    (massMatrix p).map Complex.ofReal = massMatrix (p.map Complex.ofReal) := by
  ext r c
  cases r <;> cases c <;>
    simp only [Matrix.map_apply, massMatrix, of_apply, Params.map_L1, Params.map_L2,
      Params.map_C1, Params.map_C2, Complex.ofReal_neg, Complex.ofReal_zero]

private lemma conductanceMatrix_map_ofReal (p : Params ℝ) :
    (conductanceMatrix p).map Complex.ofReal = conductanceMatrix (p.map Complex.ofReal) := by
  ext r c
  cases r <;> cases c <;>
    simp only [Matrix.map_apply, conductanceMatrix, of_apply, Params.map_Zs, Params.map_R1,
      Params.map_R2, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero]

/-- Embedding the real benchmark mass and conductance matrices via `Complex.ofReal` gives the
complex benchmark matrices. -/
theorem paperParamsReal_map_ofReal :
    (massMatrix paperParamsReal).map Complex.ofReal = massMatrix paperParams ∧
      (conductanceMatrix paperParamsReal).map Complex.ofReal = conductanceMatrix paperParams := by
  rw [massMatrix_map_ofReal, conductanceMatrix_map_ofReal, paperParamsReal_map_eq]
  exact ⟨rfl, rfl⟩

/-- Mapping a real system matrix `H(r)` and adding `(i k ω₀) • E` equals the complex system
matrix `H(r + i k ω₀)` at the mapped parameters. -/
theorem systemMatrix_map_add_mul_massMatrix_map
    (p : Params ℝ) (r : ℝ) (k : ℤ) (ω₀ : ℝ) :
    (systemMatrix p r).map Complex.ofReal +
      (Complex.I * ((k : ℝ) * ω₀ : ℂ)) • (massMatrix p).map Complex.ofReal =
      systemMatrix (p.map Complex.ofReal) ((r : ℂ) + Complex.I * ((k : ℝ) * ω₀ : ℂ)) := by
  ext i j
  have hm : ((massMatrix p i j : ℝ) : ℂ) = massMatrix (p.map Complex.ofReal) i j := by
    simpa [Matrix.map_apply] using congrFun (congrFun (massMatrix_map_ofReal p) i) j
  have hg :
      ((conductanceMatrix p i j : ℝ) : ℂ) = conductanceMatrix (p.map Complex.ofReal) i j := by
    simpa [Matrix.map_apply] using congrFun (congrFun (conductanceMatrix_map_ofReal p) i) j
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, systemMatrix_apply,
    smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, hm, hg]
  ring

/-- Mapping the real benchmark system matrix `H(s)` via `Complex.ofReal` equals `H(s : ℂ)`. -/
theorem systemMatrix_paperParamsReal_map (s : ℝ) :
    (systemMatrix paperParamsReal s).map Complex.ofReal = systemMatrix paperParams (s : ℂ) := by
  have h := systemMatrix_map_add_mul_massMatrix_map paperParamsReal s 0 0
  simpa [paperParamsReal_map_eq] using h

private lemma sum_var_eq {M : Type*} [AddCommMonoid M] (f : Var → M) :
    (∑ c : Var, f c) =
      f .v1 + f .v2 + f .v3 + f .v4 + f .v5 + f .v6 + f .v7 +
      f .i12 + f .i23 + f .i34 + f .i45 + f .i56 + f .i67 + f .i71 := by
  rw [← Equiv.sum_comp varEquivFin.symm f]
  simp [Fin.sum_univ_succ, varEquivFin, add_assoc]

private lemma fig1SystemMatrix_eq_of_ne {K : Type*} [CommRing K]
    (p : Params K) (s : K) {r : Var} (hr : r ≠ .i12) (c : Var) :
    fig1SystemMatrix p s r c = systemMatrix p s r c := by
  cases r with
  | i12 => exact False.elim (hr rfl)
  | _ => rfl

/-- Global equivalence between `systemMatrix` and `fig1SystemMatrix`: when the KCL rows `.i12`
through `.i67` vanish on the right-hand side `b`, both linear systems have identical solution
vectors `z`. -/
theorem systemMatrix_mulVec_eq_iff_fig1 {K : Type*} [CommRing K]
    (p : Params K) (s : K) (z b : Var → K)
    (hKcl : b .i12 = 0 ∧ b .i23 = 0 ∧ b .i34 = 0 ∧ b .i45 = 0 ∧ b .i56 = 0 ∧ b .i67 = 0) :
    systemMatrix p s *ᵥ z = b ↔ fig1SystemMatrix p s *ᵥ z = b := by
  have hrow12 : (systemMatrix p s *ᵥ z) .i12 = z .i71 - z .i12 := by
    rw [mulVec, dotProduct, sum_var_eq]
    simp [systemMatrix_apply, massMatrix, conductanceMatrix]
    ring
  have hfig12 : (fig1SystemMatrix p s *ᵥ z) .i12 = z .i67 - z .i71 := by
    rw [mulVec, dotProduct, sum_var_eq]
    simp [fig1SystemMatrix, fig1ConductanceMatrix, massMatrix, conductanceMatrix]
    ring
  have hrow23 : (systemMatrix p s *ᵥ z) .i23 = z .i12 - z .i23 := by
    rw [mulVec, dotProduct, sum_var_eq]
    simp [systemMatrix_apply, massMatrix, conductanceMatrix]
    ring
  have hrow34 : (systemMatrix p s *ᵥ z) .i34 = z .i23 - z .i34 := by
    rw [mulVec, dotProduct, sum_var_eq]
    simp [systemMatrix_apply, massMatrix, conductanceMatrix]
    ring
  have hrow45 : (systemMatrix p s *ᵥ z) .i45 = z .i34 - z .i45 := by
    rw [mulVec, dotProduct, sum_var_eq]
    simp [systemMatrix_apply, massMatrix, conductanceMatrix]
    ring
  have hrow56 : (systemMatrix p s *ᵥ z) .i56 = z .i45 - z .i56 := by
    rw [mulVec, dotProduct, sum_var_eq]
    simp [systemMatrix_apply, massMatrix, conductanceMatrix]
    ring
  have hrow67 : (systemMatrix p s *ᵥ z) .i67 = z .i56 - z .i67 := by
    rw [mulVec, dotProduct, sum_var_eq]
    simp [systemMatrix_apply, massMatrix, conductanceMatrix]
    ring
  have hneRow : ∀ {r : Var}, r ≠ .i12 →
      (fig1SystemMatrix p s *ᵥ z) r = (systemMatrix p s *ᵥ z) r := by
    intro r hr
    simp only [mulVec, dotProduct, fig1SystemMatrix_eq_of_ne p s hr]
  rcases hKcl with ⟨hb12, hb23, hb34, hb45, hb56, hb67⟩
  constructor
  · intro h
    funext r
    by_cases hr : r = .i12
    · subst hr
      have h12 : z .i71 = z .i12 := sub_eq_zero.mp (hrow12 ▸ congrFun h .i12 |>.trans hb12)
      have h23 : z .i12 = z .i23 := sub_eq_zero.mp (hrow23 ▸ congrFun h .i23 |>.trans hb23)
      have h34 : z .i23 = z .i34 := sub_eq_zero.mp (hrow34 ▸ congrFun h .i34 |>.trans hb34)
      have h45 : z .i34 = z .i45 := sub_eq_zero.mp (hrow45 ▸ congrFun h .i45 |>.trans hb45)
      have h56 : z .i45 = z .i56 := sub_eq_zero.mp (hrow56 ▸ congrFun h .i56 |>.trans hb56)
      have h67 : z .i56 = z .i67 := sub_eq_zero.mp (hrow67 ▸ congrFun h .i67 |>.trans hb67)
      rw [hfig12, hb12, sub_eq_zero]
      exact (h12.trans (h23.trans (h34.trans (h45.trans (h56.trans h67))))).symm
    · rw [hneRow hr]
      exact congrFun h r
  · intro h
    funext r
    by_cases hr : r = .i12
    · subst hr
      have h67_71 : z .i67 = z .i71 := sub_eq_zero.mp (hfig12 ▸ congrFun h .i12 |>.trans hb12)
      have h23 : z .i12 = z .i23 := sub_eq_zero.mp
        (hrow23 ▸ (hneRow (by decide)).symm.trans (congrFun h .i23) |>.trans hb23)
      have h34 : z .i23 = z .i34 := sub_eq_zero.mp
        (hrow34 ▸ (hneRow (by decide)).symm.trans (congrFun h .i34) |>.trans hb34)
      have h45 : z .i34 = z .i45 := sub_eq_zero.mp
        (hrow45 ▸ (hneRow (by decide)).symm.trans (congrFun h .i45) |>.trans hb45)
      have h56 : z .i45 = z .i56 := sub_eq_zero.mp
        (hrow56 ▸ (hneRow (by decide)).symm.trans (congrFun h .i56) |>.trans hb56)
      have h67 : z .i56 = z .i67 := sub_eq_zero.mp
        (hrow67 ▸ (hneRow (by decide)).symm.trans (congrFun h .i67) |>.trans hb67)
      rw [hrow12, hb12, sub_eq_zero]
      exact h67_71.symm.trans (h23.trans (h34.trans (h45.trans (h56.trans h67)))).symm
    · rw [← hneRow hr]
      exact congrFun h r

/-! ### 2. Figure 2 Subdomain Partitions (Without Overlap and With Overlap 1) -/

/-- Non-overlapping ownership subset `Ω₁` (8 unknowns: `v₁, v₂, v₃, v₇, i₁₂, i₂₃, i₃₄, i₇₁`). -/
def omega1Own : Finset Var :=
  {.v1, .v2, .v3, .v7, .i12, .i23, .i34, .i71}

/-- Non-overlapping ownership subset `Ω₂` (6 unknowns: `v₄, v₅, v₆, i₄₅, i₅₆, i₆₇`). -/
def omega2Own : Finset Var :=
  {.v4, .v5, .v6, .i45, .i56, .i67}

/-- Overlap-1 subdomain `W₁ = Ω₁ ∪ {i₆₇}` (9 unknowns, Figure 2 bottom). -/
def omega1Ov : Finset Var :=
  omega1Own ∪ {.i67}

/-- Overlap-1 subdomain `W₂ = Ω₂ ∪ {v₃, i₂₃, i₃₄}` (9 unknowns, Figure 2 bottom). -/
def omega2Ov : Finset Var :=
  omega2Own ∪ {.v3, .i23, .i34}

/-- External dependencies of `Ω₁` without overlap: `{v₆, i₆₇}` (blue arrow, Figure 2 top). -/
def ext1NoOv : Finset Var := {.v6, .i67}

/-- External dependencies of `Ω₂` without overlap: `{v₃, i₃₄}` (red arrow, Figure 2 top). -/
def ext2NoOv : Finset Var := {.v3, .i34}

/-- External dependencies of `W₁` with overlap 1: `{v₆, i₅₆}` (blue arrow, Figure 2 bottom). -/
def ext1Ov : Finset Var := {.v6, .i56}

/-- External dependencies of `W₂` with overlap 1: `{v₂, i₁₂}` (red arrow, Figure 2 bottom). -/
def ext2Ov : Finset Var := {.v2, .i12}

/-- Non-overlapping `Ω₁` is contained in overlap-1 `W₁`. -/
theorem omega1Own_subset_omega1Ov : omega1Own ⊆ omega1Ov := by decide
/-- Non-overlapping `Ω₂` is contained in overlap-1 `W₂`. -/
theorem omega2Own_subset_omega2Ov : omega2Own ⊆ omega2Ov := by decide
/-- Ownership sets `Ω₁` and `Ω₂` are disjoint. -/
theorem disjoint_omega1Own_omega2Own : Disjoint omega1Own omega2Own := by decide
/-- Ownership sets `Ω₁` and `Ω₂` cover all 14 circuit unknowns. -/
theorem union_omega1Own_omega2Own : omega1Own ∪ omega2Own = Finset.univ := by decide
/-- `Ω₁` and its non-overlapping external interface `{v₆, i₆₇}` are disjoint. -/
theorem disjoint_omega1Own_ext1NoOv : Disjoint omega1Own ext1NoOv := by decide
/-- `Ω₂` and its non-overlapping external interface `{v₃, i₃₄}` are disjoint. -/
theorem disjoint_omega2Own_ext2NoOv : Disjoint omega2Own ext2NoOv := by decide
/-- `W₁` and its overlap-1 external interface `{v₆, i₅₆}` are disjoint. -/
theorem disjoint_omega1Ov_ext1Ov : Disjoint omega1Ov ext1Ov := by decide
/-- `W₂` and its overlap-1 external interface `{v₂, i₁₂}` are disjoint. -/
theorem disjoint_omega2Ov_ext2Ov : Disjoint omega2Ov ext2Ov := by decide
/-- Non-overlapping external interface of `Ω₁` is disjoint from `Ω₁`. -/
theorem disjoint_ext1NoOv_omega1Own : Disjoint ext1NoOv omega1Own := by decide
/-- Non-overlapping external interface of `Ω₂` is disjoint from `Ω₂`. -/
theorem disjoint_ext2NoOv_omega2Own : Disjoint ext2NoOv omega2Own := by decide
/-- Overlap-1 external interface of `W₁` is disjoint from `Ω₁`. -/
theorem disjoint_ext1Ov_omega1Own : Disjoint ext1Ov omega1Own := by decide
/-- Overlap-1 external interface of `W₂` is disjoint from `Ω₂`. -/
theorem disjoint_ext2Ov_omega2Own : Disjoint ext2Ov omega2Own := by decide

private lemma systemMatrix_ne_zero_imp {K : Type*} [CommRing K] (p : Params K) (s : K)
    {k j : Var} (hne : systemMatrix p s k j ≠ 0) :
    (k = .v1 ∧ j = .v1) ∨
    (k = .v2 ∧ (j = .v2 ∨ j = .v1 ∨ j = .i12)) ∨
    (k = .v3 ∧ (j = .v3 ∨ j = .v2 ∨ j = .i23)) ∨
    (k = .v4 ∧ (j = .v4 ∨ j = .v3 ∨ j = .i34)) ∨
    (k = .v5 ∧ (j = .v5 ∨ j = .v4 ∨ j = .i45)) ∨
    (k = .v6 ∧ (j = .v6 ∨ j = .v5 ∨ j = .i56)) ∨
    (k = .v7 ∧ (j = .v7 ∨ j = .v6 ∨ j = .i67)) ∨
    (k = .i12 ∧ (j = .i71 ∨ j = .i12)) ∨
    (k = .i23 ∧ (j = .i12 ∨ j = .i23)) ∨
    (k = .i34 ∧ (j = .i23 ∨ j = .i34)) ∨
    (k = .i45 ∧ (j = .i34 ∨ j = .i45)) ∨
    (k = .i56 ∧ (j = .i45 ∨ j = .i56)) ∨
    (k = .i67 ∧ (j = .i56 ∨ j = .i67)) ∨
    (k = .i71 ∧ (j = .v1 ∨ j = .v7 ∨ j = .i71)) := by
  cases k <;> cases j <;>
    simp [systemMatrix_apply, massMatrix_def, conductanceMatrix_def] at hne ⊢

/-- External dependency completeness for `Ω₁` (no overlap): every nonzero coupling from `Ω₁` to
`Var \ Ω₁` lies in `{v₆, i₆₇}`. -/
theorem ext1NoOv_complete {K : Type*} [CommRing K] (p : Params K) (s : K) :
    ∀ k ∈ omega1Own, ∀ j ∉ omega1Own, systemMatrix p s k j ≠ 0 → j ∈ ext1NoOv := by
  intro k hk j hj hne
  have h := systemMatrix_ne_zero_imp p s hne
  clear hne
  cases k <;> cases j <;> revert hk hj h <;> decide

/-- External dependency completeness for `Ω₂` (no overlap): every nonzero coupling from `Ω₂` to
`Var \ Ω₂` lies in `{v₃, i₃₄}`. -/
theorem ext2NoOv_complete {K : Type*} [CommRing K] (p : Params K) (s : K) :
    ∀ k ∈ omega2Own, ∀ j ∉ omega2Own, systemMatrix p s k j ≠ 0 → j ∈ ext2NoOv := by
  intro k hk j hj hne
  have h := systemMatrix_ne_zero_imp p s hne
  clear hne
  cases k <;> cases j <;> revert hk hj h <;> decide

/-- External dependency completeness for `W₁` (overlap 1): every nonzero coupling from `W₁` to
`Var \ W₁` lies in `{v₆, i₅₆}`. -/
theorem ext1Ov_complete {K : Type*} [CommRing K] (p : Params K) (s : K) :
    ∀ k ∈ omega1Ov, ∀ j ∉ omega1Ov, systemMatrix p s k j ≠ 0 → j ∈ ext1Ov := by
  intro k hk j hj hne
  have h := systemMatrix_ne_zero_imp p s hne
  clear hne
  cases k <;> cases j <;> revert hk hj h <;> decide

/-- External dependency completeness for `W₂` (overlap 1): every nonzero coupling from `W₂` to
`Var \ W₂` lies in `{v₂, i₁₂}`. -/
theorem ext2Ov_complete {K : Type*} [CommRing K] (p : Params K) (s : K) :
    ∀ k ∈ omega2Ov, ∀ j ∉ omega2Ov, systemMatrix p s k j ≠ 0 → j ∈ ext2Ov := by
  intro k hk j hj hne
  have h := systemMatrix_ne_zero_imp p s hne
  clear hne
  cases k <;> cases j <;> revert hk hj h <;> decide

/-! ### 3. Closed-Form Subdomain Solutions and Exact RMS Eigenvalue -/

section ExactSpectralAnalysis

variable {K : Type*} [Field K]

/-- Exact closed-form nonzero RMS eigenvalue `λ_RMS(p, s)` for the RLC circuit DDM:
`λ_RMS(p, s) = -C₂ / C₁ - C₂ (Z_s + R₁ + R₂) s - C₂ (L₁ + L₂) s²`. -/
def rmsEigenvalue (p : Params K) (s : K) : K :=
  -(p.C2 / p.C1 + p.C2 * (p.Zs + p.R1 + p.R2) * s + p.C2 * (p.L1 + p.L2) * s ^ 2)

/-- Definitional expansion of `RlcCircuit.rmsEigenvalue`. -/
theorem rmsEigenvalue_def (p : Params K) (s : K) :
    rmsEigenvalue p s =
      -(p.C2 / p.C1 + p.C2 * (p.Zs + p.R1 + p.R2) * s + p.C2 * (p.L1 + p.L2) * s ^ 2) := rfl

/-- Closed-form subdomain-1 RAS response on `Ω₁` given external voltage `v₆` and current `iExt`. -/
def solveOmega1 (p : Params K) (s : K) (v6 iExt : K) : Var → K
  | .v1 => 0
  | .v7 => v6 + p.L2 * s * iExt
  | .i71 => -(p.C2 * s * (v6 + p.L2 * s * iExt))
  | .i12 => -(p.C2 * s * (v6 + p.L2 * s * iExt))
  | .i23 => -(p.C2 * s * (v6 + p.L2 * s * iExt))
  | .i34 => -(p.C2 * s * (v6 + p.L2 * s * iExt))
  | .v2 => -(p.Zs * (p.C2 * s * (v6 + p.L2 * s * iExt)))
  | .v3 => -((p.Zs + p.L1 * s) * (p.C2 * s * (v6 + p.L2 * s * iExt)))
  | _ => 0

/-- Closed-form subdomain-2 RAS response on `Ω₂` given external voltage `v₃` and current `i₃₄`. -/
def solveOmega2 (p : Params K) (s : K) (v3 i34 : K) : Var → K
  | .i45 => i34
  | .i56 => i34
  | .i67 => i34
  | .v4 => v3 + p.R1 * i34
  | .v5 => v3 + p.R1 * i34 + i34 / (p.C1 * s)
  | .v6 => v3 + (p.R1 + p.R2) * i34 + i34 / (p.C1 * s)
  | _ => 0

/-- Canonical eigenvector `u_Ω₂` of `P₂ * P₁` (supported on `Ω₂`, shared identically between the
no-overlap and overlap-1 decompositions). -/
def rmsEigenvectorOmega2 (p : Params K) (s : K) : Var → K :=
  solveOmega2 p s (p.Zs + p.L1 * s) 1

/-- The canonical RMS eigenvector `rmsEigenvectorOmega2 p s` is nonzero (`.i67` entry is `1`). -/
theorem rmsEigenvectorOmega2_ne_zero (p : Params K) (s : K) :
    rmsEigenvectorOmega2 p s ≠ 0 := by
  intro h
  have h67 := congrFun h .i67
  simp [rmsEigenvectorOmega2, solveOmega2] at h67

end ExactSpectralAnalysis

/-- Expand a sum over the subtype `{k // k ∈ omega1Own}` into its 8 explicit summands. -/
theorem finset_sum_omega1Own {M : Type*} [AddCommMonoid M]
    (f : {k // k ∈ omega1Own} → M) :
    (∑ k : {k // k ∈ omega1Own}, f k) =
      f ⟨.v1, by decide⟩ + f ⟨.v2, by decide⟩ + f ⟨.v3, by decide⟩ + f ⟨.v7, by decide⟩ +
      f ⟨.i12, by decide⟩ + f ⟨.i23, by decide⟩ + f ⟨.i34, by decide⟩ + f ⟨.i71, by decide⟩ := by
  have h := Finset.sum_coe_sort omega1Own
    (fun k ↦ if hk : k ∈ omega1Own then f ⟨k, hk⟩ else 0)
  have hlhs : (∑ k : {k // k ∈ omega1Own}, f k) =
      ∑ k : {k // k ∈ omega1Own}, if hk : k.1 ∈ omega1Own then f ⟨k.1, hk⟩ else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [k.2]
  rw [hlhs, h]
  simp [omega1Own, add_assoc]

/-- Expand a sum over the subtype `{k // k ∈ omega2Own}` into its 6 explicit summands. -/
theorem finset_sum_omega2Own {M : Type*} [AddCommMonoid M]
    (f : {k // k ∈ omega2Own} → M) :
    (∑ k : {k // k ∈ omega2Own}, f k) =
      f ⟨.v4, by decide⟩ + f ⟨.v5, by decide⟩ + f ⟨.v6, by decide⟩ +
      f ⟨.i45, by decide⟩ + f ⟨.i56, by decide⟩ + f ⟨.i67, by decide⟩ := by
  have h := Finset.sum_coe_sort omega2Own
    (fun k ↦ if hk : k ∈ omega2Own then f ⟨k, hk⟩ else 0)
  have hlhs : (∑ k : {k // k ∈ omega2Own}, f k) =
      ∑ k : {k // k ∈ omega2Own}, if hk : k.1 ∈ omega2Own then f ⟨k.1, hk⟩ else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [k.2]
  rw [hlhs, h]
  simp [omega2Own, add_assoc]

/-- Expand a sum over the subtype `{k // k ∈ omega1Ov}` into its 9 explicit summands. -/
theorem finset_sum_omega1Ov {M : Type*} [AddCommMonoid M]
    (f : {k // k ∈ omega1Ov} → M) :
    (∑ k : {k // k ∈ omega1Ov}, f k) =
      f ⟨.v1, by decide⟩ + f ⟨.v2, by decide⟩ + f ⟨.v3, by decide⟩ + f ⟨.v7, by decide⟩ +
      f ⟨.i12, by decide⟩ + f ⟨.i23, by decide⟩ + f ⟨.i34, by decide⟩ + f ⟨.i71, by decide⟩ +
      f ⟨.i67, by decide⟩ := by
  have h := Finset.sum_coe_sort omega1Ov
    (fun k ↦ if hk : k ∈ omega1Ov then f ⟨k, hk⟩ else 0)
  have hlhs : (∑ k : {k // k ∈ omega1Ov}, f k) =
      ∑ k : {k // k ∈ omega1Ov}, if hk : k.1 ∈ omega1Ov then f ⟨k.1, hk⟩ else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [k.2]
  rw [hlhs, h]
  have heq : omega1Ov = {.v1, .v2, .v3, .v7, .i12, .i23, .i34, .i71, .i67} := by decide
  rw [Finset.sum_congr heq (fun _ _ ↦ rfl)]
  simp [omega1Ov, omega1Own, add_assoc]

/-- Expand a sum over the subtype `{k // k ∈ omega2Ov}` into its 9 explicit summands. -/
theorem finset_sum_omega2Ov {M : Type*} [AddCommMonoid M]
    (f : {k // k ∈ omega2Ov} → M) :
    (∑ k : {k // k ∈ omega2Ov}, f k) =
      f ⟨.v4, by decide⟩ + f ⟨.v5, by decide⟩ + f ⟨.v6, by decide⟩ +
      f ⟨.i45, by decide⟩ + f ⟨.i56, by decide⟩ + f ⟨.i67, by decide⟩ +
      f ⟨.v3, by decide⟩ + f ⟨.i23, by decide⟩ + f ⟨.i34, by decide⟩ := by
  have h := Finset.sum_coe_sort omega2Ov
    (fun k ↦ if hk : k ∈ omega2Ov then f ⟨k, hk⟩ else 0)
  have hlhs : (∑ k : {k // k ∈ omega2Ov}, f k) =
      ∑ k : {k // k ∈ omega2Ov}, if hk : k.1 ∈ omega2Ov then f ⟨k.1, hk⟩ else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [k.2]
  rw [hlhs, h]
  have heq : omega2Ov = {.v4, .v5, .v6, .i45, .i56, .i67, .v3, .i23, .i34} := by decide
  rw [Finset.sum_congr heq (fun _ _ ↦ rfl)]
  simp [omega2Ov, omega2Own, add_assoc]

/-- Expand a sum over `{k // k ∈ ({a, b} : Finset Var)}` when `a ≠ b`. -/
theorem finset_sum_pair {M : Type*} [AddCommMonoid M] {a b : Var} (hab : a ≠ b)
    (f : {k // k ∈ ({a, b} : Finset Var)} → M) :
    (∑ k : {k // k ∈ ({a, b} : Finset Var)}, f k) =
      f ⟨a, Finset.mem_insert_self a {b}⟩ +
      f ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ := by
  have h := Finset.sum_coe_sort ({a, b} : Finset Var)
    (fun k ↦ if hk : k ∈ ({a, b} : Finset Var) then f ⟨k, hk⟩ else 0)
  have hlhs : (∑ k : {k // k ∈ ({a, b} : Finset Var)}, f k) =
      ∑ k : {k // k ∈ ({a, b} : Finset Var)},
        if hk : k.1 ∈ ({a, b} : Finset Var) then f ⟨k.1, hk⟩ else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [k.2]
  rw [hlhs, h, Finset.sum_pair hab]
  simp

end Papers.arxiv_2102_02507.RlcCircuit
